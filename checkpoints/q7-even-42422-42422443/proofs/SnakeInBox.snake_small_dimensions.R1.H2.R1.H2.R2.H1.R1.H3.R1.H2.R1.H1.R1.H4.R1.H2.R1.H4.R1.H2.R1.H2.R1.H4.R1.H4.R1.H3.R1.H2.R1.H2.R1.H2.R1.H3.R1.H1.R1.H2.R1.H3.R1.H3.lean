import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s35880 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 1062930883168108564) (lf 57349)) (node (lf 31339370061863) (lf 1117010366271782998) (lf 120952453644344) (lf 31339370061863)) (node (lf 14832722061) (lf 8855401031261475225664) (lf 14832722061) (lf 14832722061)) (node (lf 7449960495) (lf 127550328922182) (lf 7449960495) (lf 7449960495))) (node (node (lf 11476885643) (lf 3244381) (lf 972880879511109668) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 1008908577555300376) (lf 8560262135479863541828) (lf 91277957943850287122169894)) (node (lf 1098999269854691476) (lf 1004421473286946824) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16980582645) (lf 74771488604168) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642899) (lf 113262784528408) (lf 882798990016774186) (lf 14429642899)) (node (lf 35737953443865) (lf 8265069172313467502620) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101304989) (lf 12818251812) (lf 15101304989) (lf 15101304989)) (node (lf 16846250171) (lf 666609715362562060) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572614215221262) (lf 1080959579020197934) (lf 1044938474622779440) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 9150449847353957941294) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443580645) (lf 120959097602096) (lf 16443580645) (lf 16443580645)) (node (lf 8658034801) (lf 8707745985290935238668) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597575) (lf 3473723) (lf 846767993437601828) (lf 1597575)) (node (lf 89464347826477860678565896) (lf 1117024659922944112) (lf 1062964968028782648) (lf 89464347826477860678565896)) (node (lf 100949364644900102929465358) (lf 9150548944137946316878) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722499121) (lf 122609640030288) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1695887) (lf 3178857) (lf 127550328717348) (lf 1695887)) (node (lf 62126769446959) (lf 981902372551442456) (lf 990910671452045382) (lf 62126769446959)) (node (lf 1108007568553951382) (lf 1004410478438940684) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130791) (lf 8707628889501600137224) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946378259) (lf 878301993364799516) (lf 846770193132126250) (lf 1946378259)) (node (lf 138001394393267) (lf 7600842277067709333544) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843297) (lf 118760074313764) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 76971182948364) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1318945) (lf 1080971125167358006) (lf 111056043720752) (lf 1318945)) (node (lf 1459221259480481796) (lf 9150666020136072118318) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 107758515421240) (lf 1908841) (lf 1908841)) (node (lf 9482761497348356702400) (lf 7969939272735994298380) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 1098971775351734308) (lf 4630814725)) (node (lf 837765199679471754) (lf 1116978477548142616) (lf 103359462293564) (lf 837765199679471754)) (node (lf 12470512453668770955282) (lf 8855446079352376918102) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1990771) (lf 1004423677678944344) (lf 1990771) (lf 1990771))) (node (node (lf 1812111379) (lf 3408249) (lf 1062968266563715108) (lf 1812111379)) (node (lf 133603213631667) (lf 6862945485923151052828) (lf 1062964968028782672) (lf 133603213631667)) (node (lf 136354476007638) (lf 1099000914021089292) (lf 136354476007638) (lf 136354476007638)) (node (lf 113643749955258445950943320) (lf 1062924286098341896) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1286173) (lf 1135014318951071772) (lf 1062942977796210730) (lf 1286173)) (node (lf 4094124061) (lf 7896071247040891846696) (lf 4094124061) (lf 4094124061)) (node (lf 827459) (lf 1062954526560845862) (lf 827459) (lf 827459)) (node (lf 9445872510601273245884) (lf 7969759128750899150860) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 352291) (lf 1116999922454822970) (lf 1062970465587003440) (lf 352291)) (node (lf 7047094341) (lf 8855364996966898057270) (lf 7047094341) (lf 7047094341)) (node (lf 1117020816129425576) (lf 122608163536956) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326229) (lf 945837291111481364) (lf 3326229) (lf 3326229)))) (node (node (node (lf 747680011046158471) (lf 3211601) (lf 972875381952888868) (lf 747680011046158471)) (node (lf 3288637453) (lf 927837185984806936) (lf 9002983988851651575868) (lf 3288637453)) (node (lf 14832787605) (lf 1004379691844468744) (lf 14832787605) (lf 14832787605)) (node (lf 16309182643) (lf 1099008066416705644) (lf 16309182643) (lf 16309182643))) (node (node (lf 1243008891927830546) (lf 3473791) (lf 972868784883171366) (lf 1243008891927830546)) (node (lf 93696104730989123407855638) (lf 8855256896282189807644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 945837291984273428) (lf 68725987057755) (lf 68725987057755)) (node (lf 1121531563521933528) (lf 1062924286098456584) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6936696433977169445004) (lf 1116985077504344104) (lf 103358120001584) (lf 6936696433977169445004)) (node (lf 16980091037) (lf 9150566937645734903848) (lf 16980091037) (lf 16980091037)) (node (lf 1990851) (lf 105015306240048) (lf 1990851) (lf 1990851)) (node (lf 2105535) (lf 76971183112204) (lf 2105535) (lf 2105535))) (node (node (lf 96218610196615) (lf 1116999922857476160) (lf 909830483788398648) (lf 96218610196615)) (node (lf 12175328519692063694914) (lf 8043708259921224646714) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1941613) (lf 1044957722250641476) (lf 1941613) (lf 1941613)) (node (lf 3309861) (lf 81368558469140) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155655) (lf 3326259) (lf 7748479269057321205780) (lf 155655)) (node (lf 57728185999399) (lf 1008926176385433690) (lf 111056043720760) (lf 57728185999399)) (node (lf 15906414733) (lf 8855419045659984740416) (lf 15906414733) (lf 15906414733)) (node (lf 16175194343) (lf 134148203995206) (lf 16175194343) (lf 16175194343))) (node (node (lf 1206980094170578948) (lf 3408225) (lf 1098981670956531748) (lf 1206980094170578948)) (node (lf 131403384971431) (lf 927847081589604376) (lf 9003074065242245660740) (lf 131403384971431)) (node (lf 1761367) (lf 1004384090159480844) (lf 1761367) (lf 1761367)) (node (lf 2040053) (lf 1062924286098178056) (lf 2040053) (lf 2040053))) (node (node (lf 963870385950048390) (lf 119859854393368) (lf 990885382684278826) (lf 963870385950048390)) (node (lf 11511056563710617518104) (lf 8265105201110486532124) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1810589) (lf 107758515421220) (lf 1810589) (lf 1810589)) (node (lf 70926889558109) (lf 7969660049559096819724) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1564833) (lf 1135002774548742190) (lf 107757508788272) (lf 1564833)) (node (lf 106115624304800) (lf 9150512897748741242926) (lf 106115624304800) (lf 106115624304800)) (node (lf 16443547845) (lf 129757338239024) (lf 16443547845) (lf 16443547845)) (node (lf 8657969217) (lf 972854491232124940) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335443) (lf 3375425) (lf 1062940778772611108) (lf 1335443)) (node (lf 127554691580040) (lf 1135043456478969976) (lf 1098997064119550008) (lf 127554691580040)) (node (lf 1071978770998050958) (lf 9150566958536455831630) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 111225344864161882050265136) (lf 129757338239056) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13892706439) (lf 3375473) (lf 972888576092618788) (lf 13892706439)) (node (lf 62126769446953) (lf 1135024762163740696) (lf 1062977062656868422) (lf 62126769446953)) (node (lf 53332287348761) (lf 1004413776973873164) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880247) (lf 74771488702472) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107127819) (lf 878307490923020316) (lf 8707709972986590625834) (lf 6107127819)) (node (lf 102816351084699) (lf 9297942731852075089960) (lf 102816351084699) (lf 102816351084699)) (node (lf 106389051217826615441096736) (lf 127556167467044) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 141304224653533) (lf 1062926485121433612) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 4362346521) (lf 1135014320695902262) (lf 118753162035248) (lf 4362346521)) (node (lf 98531217821735768159698950) (lf 8043618185729653817398) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032745) (lf 14965932088) (lf 8121032745) (lf 8121032745)) (node (lf 3285391) (lf 9002983962463372509196) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3457353) (lf 4698013732) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 837761893560287256) (lf 1098981670956613692) (lf 8633913991695749628042)) (node (lf 16309248211) (lf 9298239994716249522262) (lf 16309248211) (lf 16309248211)) (node (lf 7852679219) (lf 1062968266563772504) (lf 7852679219) (lf 7852679219))) (node (node (lf 10134659219) (lf 3539321) (lf 1099008059235991588) (lf 10134659219)) (node (lf 16443220147) (lf 8264898035527627112476) (lf 1098997064119550032) (lf 16443220147)) (node (lf 67626072694859) (lf 1004396185324437524) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445145505848) (lf 846751502105542664) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51131384569877) (lf 878301994170105896) (lf 8560280135584721895466) (lf 51131384569877)) (node (lf 8389140541) (lf 9150449844055423057960) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 882810541734133802) (lf 1892581) (lf 1892581)) (node (lf 1056863) (lf 846753699786522636) (lf 1056863) (lf 1056863))) (node (node (lf 1466531) (lf 927848738507571264) (lf 1099008059235991600) (lf 1466531)) (node (lf 7046995977) (lf 8855419040162426601526) (lf 7046995977) (lf 7046995977)) (node (lf 7315742795) (lf 1098981670956818492) (lf 7315742795) (lf 7315742795)) (node (lf 3522841) (lf 1098959680723779604) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740061028098481635332) (lf 3277139) (lf 111055640920100) (lf 9740061028098481635332)) (node (lf 7315267597) (lf 1116988373152940056) (lf 945863679390826564) (lf 7315267597)) (node (lf 14832836805) (lf 105012487651336) (lf 14832836805) (lf 14832836805)) (node (lf 13724936103172250681444) (lf 6936606350433440595976) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537312403) (lf 107214597963811) (lf 7969840207837843128358) (lf 10537312403)) (node (lf 135801968418983) (lf 8264979100320919928860) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567320846489067610) (lf 1044957719029415956) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8389615731) (lf 1062924286098538504) (lf 8389615731) (lf 8389615731))) (node (node (lf 8117414155484147122316) (lf 878301994572759086) (lf 5369167920) (lf 8117414155484147122316)) (node (lf 516151) (lf 9150666016837537234984) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 107764957872176) (lf 1876069) (lf 1876069)) (node (lf 2056383) (lf 1044912086343680012) (lf 2056383) (lf 2056383))) (node (node (lf 100617059360903) (lf 981897981551394894) (lf 1044938474622779448) (lf 100617059360903)) (node (lf 99740291233317385788735498) (lf 9150566947541339553850) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314408036) (lf 1098986074036666436) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227943) (lf 972858889278455828) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 945837291111759892) (lf 1106053)) (node (lf 57727649128485) (lf 1135026963804553306) (lf 115454224498744) (lf 57727649128485)) (node (lf 129755929673868) (lf 9150593972437638709312) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040943791) (lf 972888576562495562) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155205) (lf 3514795) (lf 1044942872669356068) (lf 1155205)) (node (lf 1071961176664260774) (lf 1080969471201902616) (lf 1098989367538040902) (lf 1071961176664260774)) (node (lf 47834326425623) (lf 860280996711710732) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007269) (lf 8560036922513145774088) (lf 2007269) (lf 2007269))) (node (node (lf 48929945329673) (lf 131954482479128) (lf 846770192461004842) (lf 48929945329673)) (node (lf 1531963) (lf 9150566931048665137180) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 14965850148) (lf 794719) (lf 794719)) (node (lf 68726792364093) (lf 747674506507878412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564827) (lf 878307492667850806) (lf 1062957271447273520) (lf 1564827)) (node (lf 565315) (lf 8855401021365870575662) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 882810542271004722) (lf 7047274567) (lf 7047274567)) (node (lf 17249050849) (lf 1098955282677547020) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 846770192460890148) (lf 1409359877)) (node (lf 1400875) (lf 819740897712504856) (lf 1062977062656868408) (lf 1400875)) (node (lf 62128917192783) (lf 9298167932724164952142) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107241) (lf 990907373118521426) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87970460827784) (lf 3506545) (lf 120952453726244) (lf 87970460827784)) (node (lf 11289920815357025861650) (lf 1135026961187029016) (lf 1044946171204337738) (lf 11289920815357025861650)) (node (lf 8120967257) (lf 972854491702034444) (lf 8120967257) (lf 8120967257)) (node (lf 2039929) (lf 1044909887320358920) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 981874339434151964) (lf 8560172049193664806954) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 8855256902879259574312) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564942040) (lf 134148203995172) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 139104664527037) (lf 8560036924712169029644) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12953329821) (lf 963877535123947578) (lf 134148203872304) (lf 12953329821)) (node (lf 4765294601) (lf 9297996782744185028662) (lf 4765294601) (lf 4765294601)) (node (lf 136904835915945) (lf 122610042732600) (lf 136904835915945) (lf 136904835915945)) (node (lf 3350935) (lf 765693303332306964) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3260747) (lf 118753161773092) (lf 2617319431)) (node (lf 7315267627) (lf 981877083783626776) (lf 972880879511273532) (lf 7315267627)) (node (lf 133605092909203) (lf 9150666044325327929434) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 1044957723861254236) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 3391869) (lf 91264163119142) (lf 12013723795)) (node (lf 16376103090) (lf 7084333436405832597532) (lf 8560262143176444936274) (lf 16376103090)) (node (lf 138003542139083) (lf 122605479067668) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775456473) (lf 882780299124572168) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85837127663781805736280076) (lf 927848736896958504) (lf 9003056036550084984874) (lf 85837127663781805736280076)) (node (lf 106115557187741) (lf 9150512894450206359592) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876131) (lf 105014769614890) (lf 1876131) (lf 1876131)) (node (lf 974959) (lf 972854491231944716) (lf 974959) (lf 974959))) (node (node (lf 1368103) (lf 981891934036115520) (lf 8117414167024857743410) (lf 1368103)) (node (lf 7047159817) (lf 9150593966940080570422) (lf 7047159817) (lf 7047159817)) (node (lf 15906726091) (lf 122608700489796) (lf 15906726091) (lf 15906726091)) (node (lf 3490077) (lf 765693303735009300) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1138699) (lf 3424599) (lf 120952453529636) (lf 1138699)) (node (lf 7315365901) (lf 963870381587218456) (lf 1062957271447289924) (lf 7315365901)) (node (lf 14564237461) (lf 122604673761288) (lf 14564237461) (lf 14564237461)) (node (lf 1675407239156768868) (lf 666607517010395144) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1220741) (lf 107213658325016) (lf 7969876236634862157862) (lf 1220741)) (node (lf 1107989974220062870) (lf 7600923335263932383260) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305051) (lf 1099000914557960212) (lf 15101305051) (lf 15101305051)) (node (lf 8255135803) (lf 8707908112678497615880) (lf 8255135803) (lf 8255135803))) (node (node (lf 270351) (lf 878307492130979886) (lf 127550328602672) (lf 270351)) (node (lf 1564855) (lf 8855256906177794457646) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 14965850160) (lf 7047258149) (lf 7047258149)) (node (lf 1958111) (lf 846753700457709580) (lf 1958111) (lf 1958111))) (node (node (lf 8486285992611741450374) (lf 1080977173353726030) (lf 107757508788280) (lf 8486285992611741450374)) (node (lf 15772377291) (lf 9298276008120105762874) (lf 15772377291) (lf 15772377291)) (node (lf 139104396091621) (lf 122609103093830) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424553) (lf 7969795161945964691476) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1597573) (lf 3309881) (lf 8707836061681529323540) (lf 1597573)) (node (lf 31339370061833) (lf 1117015863829921888) (lf 129749620490296) (lf 31339370061833)) (node (lf 44535523139655) (lf 9298276011418640646208) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 1062960569982378058) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301985295) (lf 3228003) (lf 5369282596) (lf 5301985295)) (node (lf 4362477615) (lf 981897974504865816) (lf 129749620490310) (lf 4362477615)) (node (lf 1108007568621101266) (lf 1004400582834143244) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 8121147479) (lf 7231889363602151653384) (lf 8121147479) (lf 8121147479))) (node (node (lf 84628054252200188107210772) (lf 138551552344088) (lf 990885382684344362) (lf 84628054252200188107210772)) (node (lf 94905178124558541550665754) (lf 9150666010240467468316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 14965932068) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672121417788) (lf 846753699786424332) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826967) (lf 981891933365026870) (lf 118753161953328) (lf 1826967)) (node (lf 1614019) (lf 9150566940944269787182) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1062972119552196658) (lf 16577798375) (lf 16577798375)) (node (lf 17249018049) (lf 972854491232206860) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 972870983906312228) (lf 2483134469)) (node (lf 102816082649227) (lf 963856087935844376) (lf 882808886426894396) (lf 102816082649227)) (node (lf 63228026216531) (lf 8265123247394833252438) (lf 63228026216531) (lf 63228026216531)) (node (lf 132507124990184) (lf 1062972121699680338) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10738581640) (lf 3309941) (lf 972892974139195428) (lf 10738581640)) (node (lf 12550824083) (lf 1117024657037197336) (lf 9002983996548232970314) (lf 12550824083)) (node (lf 15101272279) (lf 1044957718492545036) (lf 15101272279) (lf 15101272279)) (node (lf 66528306077785) (lf 74771488768008) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12550627467) (lf 1080953531236483100) (lf 1044928579018211370) (lf 12550627467)) (node (lf 1548349) (lf 8855274917277769089064) (lf 1548349) (lf 1548349)) (node (lf 1153045214564909216) (lf 122606686961702) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 9445872513900345131196) (lf 6936741460621285212172) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15101075617) (lf 1008913531397734458) (lf 1044953867785797680) (lf 15101075617)) (node (lf 7047159879) (lf 8855301946572114755638) (lf 7047159879) (lf 7047159879)) (node (lf 136905372803241) (lf 129757338239032) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293453) (lf 846758097832935444) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134560903) (lf 3440975) (lf 134148203610148) (lf 10134560903)) (node (lf 4093992973) (lf 1134999473395925016) (lf 8117513251714218213436) (lf 4093992973)) (node (lf 16443449555) (lf 9298240000213807661152) (lf 16443449555) (lf 16443449555)) (node (lf 16577880275) (lf 1062977062656868447) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 3359103) (lf 846767993437749286) (lf 14161436819)) (node (lf 16376103060) (lf 9297942725255005323292) (lf 9003074076237361938520) (lf 16376103060)) (node (lf 9224371956933029675162) (lf 122605479182356) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956185305) (lf 74772159971336) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 103914386186381) (lf 1008898686447255592) (lf 972875381952888880) (lf 103914386186381)) (node (lf 139100906021021) (lf 9150548923247225389096) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892515) (lf 1044940128319766570) (lf 1892515) (lf 1892515)) (node (lf 2105595) (lf 846753699786588172) (lf 2105595) (lf 2105595))) (node (node (lf 88859811120685952419553314) (lf 1080969474624847936) (lf 8117540267814424346674) (lf 88859811120685952419553314)) (node (lf 12101532535098593280008) (lf 8855301948771138011194) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16846250187) (lf 990899676335603775) (lf 16846250187) (lf 16846250187)) (node (lf 3522847) (lf 7969759133148945661972) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10403029131) (lf 3391835) (lf 882808885621522468) (lf 10403029131)) (node (lf 26941189316623) (lf 1116992771199516696) (lf 1062957271447371844) (lf 26941189316623)) (node (lf 16443482261) (lf 1004413776705437704) (lf 16443482261) (lf 16443482261)) (node (lf 16980549875) (lf 74770012209160) (lf 16980549875) (lf 16980549875))) (node (node (lf 3691192343) (lf 107214597963800) (lf 7969939287029645459494) (lf 3691192343)) (node (lf 66524816023607) (lf 8855301932278463594524) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353243) (lf 12818186276) (lf 16980353243) (lf 16980353243)) (node (lf 16980598971) (lf 666609713886167052) (lf 16980598971) (lf 16980598971))) (node (node (lf 778267) (lf 981880387217866798) (lf 103358791122992) (lf 778267)) (node (lf 35737953509409) (lf 7600923345159537033262) (lf 35737953509409) (lf 35737953509409)) (node (lf 7852564549) (lf 6375997488) (lf 7852564549) (lf 7852564549)) (node (lf 8658067577) (lf 8707709956493916209164) (lf 8658067577) (lf 8658067577))) (node (node (lf 26940786663461) (lf 1008923975214694486) (lf 111055641034808) (lf 26940786663461)) (node (lf 14832722117) (lf 9150512907644345892928) (lf 14832722117) (lf 14832722117)) (node (lf 1135039063399416036) (lf 118753631862854) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3408175) (lf 81369229623316) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 90117) (lf 3195187) (lf 1098959680723943444) (lf 90117)) (node (lf 26940786663433) (lf 1117010368419266646) (lf 127550328717368) (lf 26940786663433)) (node (lf 15906463885) (lf 9150548936441364922432) (lf 15906463885) (lf 15906463885)) (node (lf 7449927759) (lf 127558314950726) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624500363) (lf 3277149) (lf 990895278289027108) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 1080966172666970136) (lf 8707836088069808390212) (lf 91277957943850287122169870)) (node (lf 1098997070428668052) (lf 1062972116733624328) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16980582645) (lf 74772159692808) (lf 16980582645) (lf 16980582645))) (node (node (lf 12282159239) (lf 117658683621400) (lf 93463186374698) (lf 12282159239)) (node (lf 66524816023593) (lf 8855364982673246896156) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980386013) (lf 14965735460) (lf 16980386013) (lf 16980386013)) (node (lf 16846119099) (lf 7453151215494289850380) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319067) (lf 1080971124630487086) (lf 1062952873400696880) (lf 1319067)) (node (lf 96718788228421268288176160) (lf 9298023799943902789678) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15638241477) (lf 122610311200816) (lf 15638241477) (lf 15638241477)) (node (lf 8658034785) (lf 909804095509413900) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1204363) (lf 3506491) (lf 91264834125860) (lf 1204363)) (node (lf 128104447402121) (lf 1117024662070427760) (lf 990910671452045368) (lf 128104447402121)) (node (lf 100949364644900102929432590) (lf 9298122896727891165262) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129454063665) (lf 122610042732624) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11745222795) (lf 3211625) (lf 129749620408356) (lf 11745222795)) (node (lf 4362477609) (lf 1008923970718318616) (lf 1044953867785797702) (lf 4362477609)) (node (lf 1777753) (lf 76972189859852) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 74770549178376) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959660571) (lf 837759151358033948) (lf 846770193803214890) (lf 3959660571)) (node (lf 103916399583387) (lf 8264925063722461151272) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555800657) (lf 122610042732580) (lf 53332555800657) (lf 53332555800657)) (node (lf 139105067180221) (lf 972854491231846412) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 2214830105) (lf 1116992774085738550) (lf 972888576092618800) (lf 2214830105)) (node (lf 1876165) (lf 9298239972726016966702) (lf 1876165) (lf 1876165)) (node (lf 8121032805) (lf 122608700391480) (lf 8121032805) (lf 8121032805)) (node (lf 3162371) (lf 8117540246923703418892) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 3758489636) (lf 9463472261)) (node (lf 1053944579064422562) (lf 1134992876326060056) (lf 990895278289109052) (lf 1053944579064422562)) (node (lf 14698602707) (lf 9150593984532266614870) (lf 14698602707) (lf 14698602707)) (node (lf 7986913395) (lf 1044953867785855064) (lf 7986913395) (lf 7986913395))) (node (node (lf 3422724115) (lf 3424633) (lf 1098997064119549988) (lf 3422724115)) (node (lf 133603213598867) (lf 7084306414808068325404) (lf 990910671452045392) (lf 133603213598867)) (node (lf 1794139) (lf 105013292859412) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 1098953083654176776) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129237069845) (lf 783718705078321192) (lf 7969939289228668715050) (lf 51129237069845)) (node (lf 8389107771) (lf 8043645199630836695080) (lf 8389107771) (lf 8389107771)) (node (lf 942183) (lf 1099000915765919782) (lf 942183) (lf 942183)) (node (lf 1056891) (lf 8560054939110678544396) (lf 1056891) (lf 1056891))) (node (node (lf 417827) (lf 1135009371618508858) (lf 1098999263142838320) (lf 417827)) (node (lf 5436383241) (lf 8265105215404137693238) (lf 5436383241) (lf 5436383241)) (node (lf 1117024664621465768) (lf 1004413780195098684) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3375385) (lf 972858889278357524) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3260753) (lf 103358120001572) (lf 1122313)) (node (lf 7315267621) (lf 963865983540641816) (lf 8707908141265799938108) (lf 7315267621)) (node (lf 16443400389) (lf 1004384089891045384) (lf 16443400389) (lf 16443400389)) (node (lf 9224480056519836713138) (lf 630578717038575624) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1243006692703223812) (lf 3506559) (lf 990883183661088806) (lf 1243006692703223812)) (node (lf 93696104730989123407757334) (lf 9150404801462079504412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 1004418175557320724) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315186392) (lf 972852292208951304) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 8117288054694580748428) (lf 1116999921246863400) (lf 107756703383600) (lf 8117288054694580748428)) (node (lf 1135012671898730652) (lf 8855446054063609479208) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990819) (lf 12818251824) (lf 1990819) (lf 1990819)) (node (lf 2056439) (lf 945832893065134092) (lf 2056439) (lf 2056439))) (node (node (lf 127005338443943) (lf 1135012670153392192) (lf 945859281344233528) (lf 127005338443943)) (node (lf 12175256455500754599946) (lf 8855364999165921312826) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8389501035) (lf 1062957277017636932) (lf 8389501035) (lf 8389501035)) (node (lf 3326245) (lf 909808493555744788) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 7969840197942238478356) (lf 155659)) (node (lf 57727112241161) (lf 1080983768276009050) (lf 972888576092618808) (lf 57727112241161)) (node (lf 15906611341) (lf 9150566950839874437184) (lf 15906611341) (lf 15906611341)) (node (lf 16175194319) (lf 134155384815686) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537246859) (lf 3440993) (lf 107756837699620) (lf 10537246859)) (node (lf 131403384971407) (lf 963875879145439256) (lf 945866977925742662) (lf 131403384971407)) (node (lf 48934106587207) (lf 105012755988492) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549861) (lf 747672308155727880) (lf 16980549861) (lf 16980549861))) (node (node (lf 31337759301653) (lf 123156241842200) (lf 1044928579018031146) (lf 31337759301653)) (node (lf 11511308769138242404392) (lf 9298122869240100470812) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16980353181) (lf 122608700391460) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366109) (lf 8117234002149041668108) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826977) (lf 1135014320159031342) (lf 972885277557686320) (lf 1826977)) (node (lf 1153027620231151776) (lf 9298086850338686091310) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1099008067021611204) (lf 134153237332016) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8657838145) (lf 990868890010042380) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1597587) (lf 3408193) (lf 93461709930532) (lf 1597587)) (node (lf 127554691580040) (lf 1135043458626453624) (lf 1044956066809086008) (lf 127554691580040)) (node (lf 130856783569038) (lf 9298140911126400680014) (lf 130856783569038) (lf 130856783569038)) (node (lf 111225898279995991998988336) (lf 134155384815696) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13892968591) (lf 3441009) (lf 1062960569982205988) (lf 13892968591)) (node (lf 11216124835161333678120) (lf 1008926169741606936) (lf 1099008059235991622) (lf 11216124835161333678120)) (node (lf 8120901719) (lf 945832893937762316) (lf 8120901719) (lf 8120901719)) (node (lf 16577781975) (lf 74772159791112) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 927831143905607708) (lf 882798990151155754) (lf 6107389979)) (node (lf 138001260109995) (lf 7084369471799921393704) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095537184) (lf 129755190755364) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304224653501) (lf 1098955282677268492) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6509830169) (lf 864793393975787578) (lf 120952453726256) (lf 6509830169)) (node (lf 5436399685) (lf 8264979114614571089974) (lf 5436399685) (lf 5436399685)) (node (lf 108807751488355205487820840) (lf 122609640030264) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293443) (lf 8707908114877520871436) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 111055640854564) (lf 13221601413)) (node (lf 3288686629) (lf 864783491727163416) (lf 7969903270327254335548) (lf 3288686629)) (node (lf 14698569875) (lf 8855446081551400173658) (lf 14698569875) (lf 14698569875)) (node (lf 7986896979) (lf 1062972122102333528) (lf 7986896979) (lf 7986896979))) (node (node (lf 10403094675) (lf 3187075) (lf 6936741474914936373286) (lf 10403094675)) (node (lf 16443138197) (lf 8855193845887406506012) (lf 1044956066809086032) (lf 16443138197)) (node (lf 104576584825608357357961242) (lf 105013292957716) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955257345633878072) (lf 8560136001704948105224) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 51131384569869) (lf 878304193193394216) (lf 8707854088174666743850) (lf 51131384569869)) (node (lf 68723839311901) (lf 9298023796645367906344) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 1004410480452206634) (lf 1925349) (lf 1925349)) (node (lf 1007735) (lf 882782497342357516) (lf 1007735) (lf 1007735))) (node (node (lf 2751766533) (lf 963875879145463872) (lf 846774590507515954) (lf 2751766533)) (node (lf 7047159889) (lf 9150566945342316298294) (lf 7047159889) (lf 7047159889)) (node (lf 7181262891) (lf 107758515437636) (lf 7181262891) (lf 7181262891)) (node (lf 3375389) (lf 747678905225494548) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11342520455) (lf 3293523) (lf 5369167908) (lf 11342520455)) (node (lf 4093943821) (lf 1135002771930857496) (lf 972885277557702724) (lf 4093943821)) (node (lf 16443482329) (lf 122604673695752) (lf 16443482329) (lf 16443482329)) (node (lf 1675407239156768882) (lf 8707493781512778776584) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1220755) (lf 89620666875928) (lf 8117414160427787976742) (lf 1220755)) (node (lf 855784546461073558) (lf 8855274910680699322396) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1567305453124927516) (lf 1062930883168428052) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8389615723) (lf 8560262102494514708488) (lf 8389615723) (lf 8389615723))) (node (node (lf 8117414157133615890572) (lf 837765199141748782) (lf 115454224302128) (lf 8117414157133615890572)) (node (lf 516143) (lf 9298239969427482083368) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 107758515421232) (lf 7315726437) (lf 7315726437)) (node (lf 2023663) (lf 1062926485121597452) (lf 2023663) (lf 2023663))) (node (node (lf 127005875364007) (lf 1008919577168183374) (lf 1062952873400696888) (lf 127005875364007)) (node (lf 14698537163) (lf 8855446063959214129210) (lf 14698537163) (lf 14698537163)) (node (lf 139104396091627) (lf 1098986069003329604) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260711) (lf 990873288056373268) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 1062930883168223252) (lf 1138821)) (node (lf 31338833158153) (lf 1135026965952036954) (lf 118753162035256) (lf 31338833158153)) (node (lf 129757137682572) (lf 9298167925027583557696) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040911055) (lf 1004421477716131914) (lf 16040911055) (lf 16040911055))) (node (node (lf 1286285) (lf 3539297) (lf 1062957271447273508) (lf 1286285)) (node (lf 1071961176664260750) (lf 1116998268757737496) (lf 118753162035270) (lf 1071961176664260750)) (node (lf 103367511432038939215151126) (lf 765688908842614796) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 8707610875103090622472) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846101) (lf 136350381572120) (lf 882798990016839722) (lf 48932092846101)) (node (lf 33539064487979) (lf 8855446047466539712540) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 111063492804644) (lf 778331) (lf 778331)) (node (lf 114852675792889672658419804) (lf 765688905285795852) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826971) (lf 927841589735833654) (lf 1098986069003108400) (lf 1826971)) (node (lf 581699) (lf 9150548926545760272430) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1004410480989077554) (lf 7047274535) (lf 7047274535)) (node (lf 17249050817) (lf 909804095912099852) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 882798990016725028) (lf 2483101701)) (node (lf 3959808043) (lf 837755296490422296) (lf 1099005860212703288) (lf 3959808043)) (node (lf 7584096337) (lf 9150666037728258162766) (lf 7584096337) (lf 7584096337)) (node (lf 141303419347177) (lf 1044950569250971730) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 87970460827784) (lf 3539313) (lf 127550328799268) (lf 87970460827784)) (node (lf 12550856883) (lf 1080987063388209176) (lf 1062960569982255178) (lf 12550856883)) (node (lf 6510288921) (lf 1004421473555382284) (lf 6510288921) (lf 6510288921)) (node (lf 66528440393833) (lf 1062924286098276360) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698127515) (lf 981891931620196380) (lf 8707746001783609655338) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 9150404808059149271080) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1013431976714764448) (lf 134155384815652) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139104664395965) (lf 8707610877302113878028) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15100813469) (lf 981886984287633466) (lf 972892974139195440) (lf 15100813469)) (node (lf 5973352519) (lf 7600923349557583544374) (lf 5973352519) (lf 5973352519)) (node (lf 136905372803301) (lf 127550328922168) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211529) (lf 81367081975828) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3293515) (lf 120952453464100) (lf 4764803079)) (node (lf 4093992997) (lf 1008898681950502936) (lf 1044938474622943292) (lf 4093992997)) (node (lf 8929206034056095482002) (lf 9298239996915272777818) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 1062970465587028060) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161207443) (lf 3416479) (lf 972868784883105830) (lf 14161207443)) (node (lf 134153036513428) (lf 7600842270470639566876) (lf 8707836095766389784658) (lf 134153036513428)) (node (lf 120410684874907) (lf 846758098034458644) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283625) (lf 7969876220142187741192) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663780156267462668) (lf 963862690173468712) (lf 97860293378096) (lf 85837127663780156267462668)) (node (lf 139101174472891) (lf 9298086847040151207976) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925351) (lf 1004418177033715754) (lf 1925351) (lf 1925351)) (node (lf 974943) (lf 1044912086343614476) (lf 974943) (lf 974943))) (node (node (lf 30239724216359) (lf 1008911880586788928) (lf 7969876243231931924530) (lf 30239724216359)) (node (lf 12101532530699875680264) (lf 9298167919530025418806) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 15906726059) (lf 1004418178778546244) (lf 15906726059) (lf 15906726059)) (node (lf 3522845) (lf 765693304271880212) (lf 3522845) (lf 3522845)))) (node (node (node (lf 5033271307) (lf 3473751) (lf 127550328602660) (lf 5033271307)) (node (lf 11068532865974057385996) (lf 981884780365135896) (lf 7969903274725300846660) (lf 11068532865974057385996)) (node (lf 16443449493) (lf 882780300131205128) (lf 16443449493) (lf 16443449493)) (node (lf 139104933028083) (lf 8707529810309797806088) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237015) (lf 95668450738200) (lf 91264834388006) (lf 1237015)) (node (lf 9076653868811560468630) (lf 7896071240443822080028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810651) (lf 105014500835364) (lf 1810651) (lf 1810651)) (node (lf 16980599027) (lf 666609713080860684) (lf 16980599027) (lf 16980599027))) (node (node (lf 778273) (lf 927837191689322542) (lf 129749620293680) (lf 778273)) (node (lf 1564847) (lf 9150404811357684154414) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 111063492804656) (lf 7852630117) (lf 7852630117)) (node (lf 1958079) (lf 846753701128798220) (lf 1958079) (lf 1958079))) (node (node (lf 8486322021408760414342) (lf 1117005970372755534) (lf 972885277557686328) (lf 8486322021408760414342)) (node (lf 14698504331) (lf 7896134310629814681664) (lf 14698504331) (lf 14698504331)) (node (lf 16175177957) (lf 14965932102) (lf 16175177957) (lf 16175177957)) (node (lf 3162411) (lf 8117369114535909539860) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 9003074038853966594068) (lf 1138823)) (node (lf 57728186064937) (lf 1117015865977405536) (lf 134148203872312) (lf 57728186064937)) (node (lf 61028331806791) (lf 8043744299713359953998) (lf 61028331806791) (lf 61028331806791)) (node (lf 1974385) (lf 1062972121162809418) (lf 1974385) (lf 1974385))) (node (node (lf 1171595) (lf 3260771) (lf 115454224416804) (lf 1171595)) (node (lf 7583703087) (lf 1008919572671741976) (lf 972892974139195462) (lf 7583703087)) (node (lf 999917878962176150) (lf 122604942196748) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8121147447) (lf 765686708141637640) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252200188107210760) (lf 878294296783290396) (lf 1044928579018096682) (lf 84628054252200188107210760)) (node (lf 94905178124558541550600218) (lf 9298239962830412316700) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 115461539381284) (lf 1827035) (lf 1827035)) (node (lf 114852565098911132447113276) (lf 882782497342259212) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1564815) (lf 1008906383028650038) (lf 127550328717360) (lf 1564815)) (node (lf 1663171) (lf 8855446057362144362542) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1098976173398679602) (lf 15638257831) (lf 15638257831)) (node (lf 17248952545) (lf 990868890010124300) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 990885382684229668) (lf 4630618117)) (node (lf 129205167055019) (lf 981870486713761816) (lf 8117450201319434911804) (lf 129205167055019)) (node (lf 12470512453668972421186) (lf 8855419057754612645974) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 140753663541484) (lf 1098993765584724050) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10738565256) (lf 3342709) (lf 1062964968028782628) (lf 10738565256)) (node (lf 16308986035) (lf 1135039055815114776) (lf 972892974139195472) (lf 16308986035)) (node (lf 16711885015) (lf 1062926485121916940) (lf 16711885015) (lf 16711885015)) (node (lf 66528306077753) (lf 74772159856648) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111115) (lf 1080971123422527516) (lf 1062942977796128810) (lf 14698111115)) (node (lf 4362575931) (lf 9150422822457658785832) (lf 4362575931) (lf 4362575931)) (node (lf 843877) (lf 1004410480183771174) (lf 843877) (lf 843877)) (node (lf 9445872513900345000124) (lf 7231889365801174908940) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1335331) (lf 1080966176089964602) (lf 1062968266563715120) (lf 1335331)) (node (lf 5973270537) (lf 9150449851752004452406) (lf 5973270537) (lf 5973270537)) (node (lf 1117024664621465828) (lf 134155384815672) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178773) (lf 81368558370836) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 97860293378084) (lf 11208302727)) (node (lf 7315365931) (lf 819750793317302296) (lf 8117540273311982485564) (lf 7315365931)) (node (lf 14564352149) (lf 9298276029010826690656) (lf 14564352149) (lf 14564352149)) (node (lf 16577880243) (lf 1062977070374420584) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 882796790993584166) (lf 7748434236364146507923)) (node (lf 1499191) (lf 7084369465202851627036) (lf 9003074085033454960744) (lf 1499191)) (node (lf 9224371956933029609626) (lf 909808494965243924) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360920) (lf 972852292208869384) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 103914654638221) (lf 1008913530189774888) (lf 1044932977064558640) (lf 103914654638221)) (node (lf 12953559197) (lf 9298122875837170237480) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 1044957720505810986) (lf 1990891) (lf 1990891)) (node (lf 2105591) (lf 882782497342423052) (lf 2105591) (lf 2105591))) (node (node (lf 88859811084653856798556166) (lf 1080969471201927232) (lf 8707908135768241799218) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 9150449853951027707962) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 990899676537126980) (lf 16846250155) (lf 16846250155)) (node (lf 3178789) (lf 8117333085738890510356) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11476770955) (lf 3490139) (lf 103358791122980) (lf 11476770955)) (node (lf 25841409253391) (lf 1135007169977434136) (lf 7969939303522319876164) (lf 25841409253391)) (node (lf 16443285653) (lf 122604673957896) (lf 16443285653) (lf 16443285653)) (node (lf 16980549875) (lf 74770549080072) (lf 16980549875) (lf 16980549875))) (node (node (lf 5838675991) (lf 107214866432024) (lf 9002983976757023670310) (lf 5838675991)) (node (lf 31339772715033) (lf 9150449837458353291292) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832853149) (lf 14965669924) (lf 14832853149) (lf 14832853149)) (node (lf 16846315739) (lf 6567707499954620760076) (lf 16846315739) (lf 16846315739))) (node (node (lf 188431) (lf 981891932828155950) (lf 103359462211632) (lf 188431)) (node (lf 70922862534705) (lf 8043645202929371578414) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852564517) (lf 115461539381296) (lf 7852564517) (lf 7852564517)) (node (lf 8658067569) (lf 882782497476739084) (lf 8658067569) (lf 8658067569))) (node (node (lf 31338833174565) (lf 1008923977362178134) (lf 5369282616) (lf 31338833174565)) (node (lf 15906463941) (lf 9298086860234290741312) (lf 15906463941) (lf 15906463941)) (node (lf 1957999) (lf 122610042732614) (lf 1957999) (lf 1957999)) (node (lf 3457327) (lf 945837291111645204) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3277107) (lf 846758098504220692) (lf 155653)) (node (lf 57727649128487) (lf 1135024766928781398) (lf 129749620408376) (lf 57727649128487)) (node (lf 15906611397) (lf 9298122889031309770816) (lf 15906611397) (lf 15906611397)) (node (lf 7449731119) (lf 129749620613190) (lf 7449731119) (lf 7449731119))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 1044938474622779428) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 1116994970222805016) (lf 8707854102468317904964) (lf 91277957943850287122137102)) (node (lf 1098999269451923604) (lf 1099000913752653832) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712114405) (lf 972852292208590856) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642887) (lf 117660831105048) (lf 93463857463338) (lf 14429642887)) (node (lf 66524816023577) (lf 9298086840443081441308) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101304989) (lf 105015977410596) (lf 15101304989) (lf 15101304989)) (node (lf 2072701) (lf 666609716033650700) (lf 2072701) (lf 2072701))) (node (node (lf 1319063) (lf 1116988376039227438) (lf 1098981670956531760) (lf 1319063)) (node (lf 96718788228421268019740704) (lf 8265069182209072152622) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443613413) (lf 127556167467056) (lf 16443613413) (lf 16443613413)) (node (lf 8658034753) (lf 76971183226892) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335435) (lf 3522875) (lf 972868784883023908) (lf 1335435)) (node (lf 11342758024) (lf 1135039058432458864) (lf 1044953867785797688) (lf 11342758024)) (node (lf 130856783569098) (lf 8265123242996786741326) (lf 130856783569098) (lf 130856783569098)) (node (lf 111225898279995991999184976) (lf 122610311200848) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13892706443) (lf 3260781) (lf 134148203790372) (lf 13892706443)) (node (lf 7583703081) (lf 1080981565829988376) (lf 1062968266563715142) (lf 7583703081)) (node (lf 6510288983) (lf 122604942311436) (lf 6510288983) (lf 6510288983)) (node (lf 16712130743) (lf 846751500763267080) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107144219) (lf 878304192388087836) (lf 7969840210036866383914) (lf 6107144219)) (node (lf 138001394393259) (lf 8855220874082240544808) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555735073) (lf 120959097602084) (lf 53332555735073) (lf 53332555735073)) (node (lf 139105067049149) (lf 990868890009763852) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 4362346525) (lf 1116999922186387510) (lf 1044946171204288560) (lf 4362346525)) (node (lf 1613957) (lf 9298276001523035996206) (lf 1613957) (lf 1613957)) (node (lf 8121098345) (lf 14965850168) (lf 8121098345) (lf 8121098345)) (node (lf 3187075) (lf 8560262104693537964044) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3375433) (lf 103358119936036) (lf 10000343173)) (node (lf 1053937981793255562) (lf 783718697226534936) (lf 1044938474622861372) (lf 1053937981793255562)) (node (lf 16309215443) (lf 9298167937122211463254) (lf 16309215443) (lf 16309215443)) (node (lf 8255348851) (lf 1044957723592818776) (lf 8255348851) (lf 8255348851))) (node (node (lf 5570207763) (lf 3449251) (lf 1062970465587003428) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 7600815248872875294748) (lf 1044953867785797712) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 122605478903828) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950812216) (lf 7231970428395444469768) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 33537050976269) (lf 878297596123529256) (lf 8560262121186212380714) (lf 33537050976269)) (node (lf 68723570860061) (lf 8265006128515753967656) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 105014769352746) (lf 942187) (lf 942187)) (node (lf 1056887) (lf 8707628891700623392780) (lf 1056887) (lf 1056887))) (node (node (lf 1368227) (lf 1135014320964337722) (lf 1062977062656868400) (lf 1368227)) (node (lf 7047159877) (lf 8855401025763917086774) (lf 7047159877) (lf 7047159877)) (node (lf 1117024664621449384) (lf 1004418178241675324) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3424537) (lf 990873288056274964) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1677795335) (lf 3162451) (lf 107756703383588) (lf 1677795335)) (node (lf 4094042125) (lf 1008901980485435416) (lf 9003056046445689634876) (lf 4094042125)) (node (lf 14161584277) (lf 122604673597448) (lf 14161584277) (lf 14161584277)) (node (lf 2007157) (lf 630578717843881992) (lf 2007157) (lf 2007157))) (node (node (lf 1243008891726479364) (lf 3539327) (lf 1044926379994841126) (lf 1243008891726479364)) (node (lf 93696104730988573316399126) (lf 9297978754052024352796) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718605853) (lf 972858889748545556) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410180968664) (lf 990866690986868744) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 8117414157133615939732) (lf 1135014319756378152) (lf 4698079280) (lf 8117414157133615939732)) (node (lf 532543) (lf 9150593959243499175976) (lf 532543) (lf 532543)) (node (lf 1597603) (lf 14965735472) (lf 1597603) (lf 1597603)) (node (lf 2056431) (lf 972854491232010252) (lf 2056431) (lf 2056431))) (node (node (lf 100616656707719) (lf 1135014321366990912) (lf 972880879511109688) (lf 100616656707719)) (node (lf 12175328513094792527882) (lf 8265123232001670463546) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8389533805) (lf 1062957271447494724) (lf 8389533805) (lf 8389533805)) (node (lf 3162407) (lf 81369229557780) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 8117414150532183326740) (lf 286739)) (node (lf 31339370061861) (lf 1080983770423492698) (lf 990902974870536248) (lf 31339370061861)) (node (lf 129757137682628) (lf 9298140903429819285568) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175194287) (lf 945866978798223434) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155211) (lf 3473761) (lf 107757508788260) (lf 1155211)) (node (lf 131403384938639) (lf 981890277923356696) (lf 972888576092618822) (lf 131403384938639)) (node (lf 65426915254355) (lf 122604942032908) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980549861) (lf 747672308692598792) (lf 16980549861) (lf 16980549861))) (node (node (lf 31338296188949) (lf 123158389325848) (lf 1062942977795948586) (lf 31338296188949)) (node (lf 11511308765289750265880) (lf 8265123215508996046876) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16980353181) (lf 12818366500) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366077) (lf 8707529812508821061644) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269911) (lf 878304194132918326) (lf 990899676335603760) (lf 1269911)) (node (lf 140750441922720) (lf 8043744282121173909550) (lf 140750441922720) (lf 140750441922720)) (node (lf 1892455) (lf 134148203995184) (lf 1892455) (lf 1892455)) (node (lf 17249050873) (lf 1044912086343794700) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 801734195516096548) (lf 7158066364012550996100)) (node (lf 127554691580040) (lf 756690501989793816) (lf 1062970465587003448) (lf 127554691580040)) (node (lf 6510223439) (lf 8855446074954330406990) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279995991730552880) (lf 972892974609006674) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9597722761) (lf 3457393) (lf 115454224498724) (lf 9597722761)) (node (lf 1466419) (lf 1080983764853276696) (lf 972888576092667978) (lf 1466419)) (node (lf 5973401625) (lf 1004418175020449804) (lf 5973401625) (lf 5973401625)) (node (lf 16577781943) (lf 972852292208689160) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 927848736091652124) (lf 882798990822244394) (lf 10537361555)) (node (lf 138001260109979) (lf 7600878305864728363048) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471084095471648) (lf 129757338239012) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 141304224522429) (lf 747674507715854348) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6510092321) (lf 878307492936286266) (lf 127550328799280) (lf 6510092321)) (node (lf 5973270597) (lf 8855274924974350483510) (lf 5973270597) (lf 5973270597)) (node (lf 136905372803303) (lf 118760074313784) (lf 136905372803303) (lf 136905372803303)) (node (lf 3318163) (lf 9003074034455920082956) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 5369102372) (lf 13221666949)) (node (lf 4094042155) (lf 927833887449874456) (lf 8117477222917199183932) (lf 4094042155)) (node (lf 16309182611) (lf 9150593986731289870426) (lf 16309182611) (lf 16309182611)) (node (lf 8255332403) (lf 1099000919121363032) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013707411) (lf 3219847) (lf 7969759143044550311974) (lf 12013707411)) (node (lf 16443220117) (lf 9150341751067296202780) (lf 1062977062656868432) (lf 16443220117)) (node (lf 104576584825608357357895706) (lf 122605479002132) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554793) (lf 8707709954294892953608) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85835946946058649289785356) (lf 864783498371137576) (lf 9003001993354556440618) (lf 85835946946058649289785356)) (node (lf 8389107741) (lf 8265069178910537269288) (lf 8389107741) (lf 8389107741)) (node (lf 1990885) (lf 105014769532970) (lf 1990885) (lf 1990885)) (node (lf 1007727) (lf 76970511958028) (lf 1007727) (lf 1007727))) (node (node (lf 6778331173) (lf 963877535526600768) (lf 972875381952938034) (lf 6778331173)) (node (lf 5973352457) (lf 9298140897932261146678) (lf 5973352457) (lf 5973352457)) (node (lf 16040960235) (lf 122608700407876) (lf 16040960235) (lf 16040960235)) (node (lf 3391773) (lf 747678905762365460) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11342520453) (lf 3342675) (lf 115454224302116) (lf 11342520453)) (node (lf 7315365925) (lf 864791188308672536) (lf 990899676335620164) (lf 7315365925)) (node (lf 14832836757) (lf 1004400582565707784) (lf 14832836757) (lf 14832836757)) (node (lf 1675405039932162148) (lf 666607514057605128) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10537312389) (lf 107212852920344) (lf 8560136018197622521894) (lf 10537312389)) (node (lf 1107989974220161190) (lf 9150422815860589019164) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1567320846489067548) (lf 1062972117538930708) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 8389615707) (lf 8707836055084459556872) (lf 8389615707) (lf 8389615707))) (node (node (lf 270363) (lf 878304193596047406) (lf 118753161838640) (lf 270363)) (node (lf 1581247) (lf 9298275998224501112872) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 122608700391472) (lf 7852597349) (lf 7852597349)) (node (lf 2023647) (lf 1098955282677432332) (lf 2023647) (lf 2023647))) (node (node (lf 6715398561535624495238) (lf 1008919579315667022) (lf 1098981670956531768) (lf 6715398561535624495238)) (node (lf 15772278987) (lf 9150593969139103825978) (lf 15772278987) (lf 15772278987)) (node (lf 16175177963) (lf 1099000917779185732) (lf 16175177963) (lf 16175177963)) (node (lf 3309863) (lf 1062930883168043028) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 1062930883168305172) (lf 1204357)) (node (lf 57728185999397) (lf 1080987066810892384) (lf 120952453726264) (lf 57728185999397)) (node (lf 1062970471896088716) (lf 9150666030031676768320) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040911023) (lf 990902975072010314) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537246853) (lf 3162467) (lf 1098986069003108388) (lf 10537246853)) (node (lf 1071961176664227982) (lf 1135012667535654936) (lf 120952453726278) (lf 1071961176664227982)) (node (lf 103367511432038939215052822) (lf 1004396184787566604) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147507) (lf 765686706665242632) (lf 8121147507) (lf 8121147507))) (node (node (lf 48932092846089) (lf 136352529055768) (lf 93463857528874) (lf 48932092846089)) (node (lf 94902964506261946789871642) (lf 9150593952646429409308) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778327) (lf 122609103093796) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419772) (lf 76969035464716) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237135) (lf 927848737836482614) (lf 5369282608) (lf 1237135)) (node (lf 614467) (lf 8265123225404600696878) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 122607492448306) (lf 6912794663) (lf 6912794663)) (node (lf 17249018097) (lf 7969903243938975268876) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 93463186325540) (lf 4630585349)) (node (lf 7181033515) (lf 864776894657298456) (lf 1099008059235991608) (lf 7181033515)) (node (lf 1513271053890756686) (lf 9298239990318203011150) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1153054011731837160) (lf 1044957723190165586) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9530605704) (lf 3178869) (lf 129749620490276) (lf 9530605704)) (node (lf 12282388627) (lf 1117015860944044056) (lf 1098989367538090058) (lf 12282388627)) (node (lf 66526963769369) (lf 1004423672578670604) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528440393785) (lf 1098953083654111240) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12550627475) (lf 1008895937198424092) (lf 93463857643562) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 9297978760649094119464) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9445746397716005191840) (lf 860280998456541222) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 139104127525053) (lf 765688905688498188) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1581217) (lf 981891933633462330) (lf 1044950569250865200) (lf 1581217)) (node (lf 7047094343) (lf 8043645207327418089526) (lf 7047094343) (lf 7047094343)) (node (lf 132506789388457) (lf 127558314950712) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293449) (lf 801722100888141844) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3342667) (lf 127550328537124) (lf 4765048839)) (node (lf 2885984269) (lf 1080956277062172696) (lf 1062952873400860732) (lf 2885984269)) (node (lf 14832836819) (lf 9298276025712291807322) (lf 14832836819) (lf 14832836819)) (node (lf 16443662547) (lf 1062972122370768988) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013756563) (lf 3506557) (lf 990883183661023270) (lf 12013756563)) (node (lf 16376021140) (lf 8264925057125391384604) (lf 8707854113463434182744) (lf 16376021140)) (node (lf 9224371956933029675210) (lf 882810540257738772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283609) (lf 8560172030501967134728) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85837127663781805736230924) (lf 963877533915988008) (lf 97861232902192) (lf 85837127663781805736230924)) (node (lf 12685107357) (lf 8265105207707556298792) (lf 12685107357) (lf 12685107357)) (node (lf 1990887) (lf 972882534281707562) (lf 1990887) (lf 1990887)) (node (lf 909407) (lf 1062926485121531916) (lf 909407) (lf 909407))) (node (node (lf 56628540203047) (lf 1008913531800387648) (lf 1062947375842639922) (lf 56628540203047)) (node (lf 12101532535097922191368) (lf 9150666024534118629430) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 16040943819) (lf 972885278027612228) (lf 16040943819) (lf 16040943819)) (node (lf 3359007) (lf 6936741465019331723284) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5033517067) (lf 3539287) (lf 129749620293668) (lf 5033517067)) (node (lf 1433647) (lf 1008906378532012056) (lf 972885277557784644) (lf 1433647)) (node (lf 16443482309) (lf 1004410478170505224) (lf 16443482309) (lf 16443482309)) (node (lf 16712114419) (lf 747672307484622856) (lf 16712114419) (lf 16712114419))) (node (node (lf 1677910035) (lf 107214061027352) (lf 972868784883367974) (lf 1677910035)) (node (lf 35737953558569) (lf 8043645193033766928412) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353243) (lf 105014769303588) (lf 16980353243) (lf 16980353243)) (node (lf 16980599019) (lf 6124985642184786214924) (lf 16980599019) (lf 16980599019))) (node (node (lf 221207) (lf 927848737299611694) (lf 134148203675696) (lf 221207)) (node (lf 1581121) (lf 7084387489496965791790) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 5369225264) (lf 7315693637) (lf 7315693637)) (node (lf 9445859000902036996286) (lf 7969840193544191967244) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8486322024707295297670) (lf 1135020368882270286) (lf 990899676335603768) (lf 8486322024707295297670)) (node (lf 15772246155) (lf 8265069192104676802624) (lf 15772246155) (lf 15772246155)) (node (lf 16980517101) (lf 115455096930374) (lf 16980517101) (lf 16980517101)) (node (lf 3457325) (lf 81368558534676) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 91262686642212) (lf 1204359)) (node (lf 57727649128457) (lf 1135030262339436640) (lf 972892974139195448) (lf 57727649128457)) (node (lf 61028197556295) (lf 8265105228598277226574) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722695761) (lf 1098989367538212938) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171591) (lf 3309923) (lf 118753161953316) (lf 1171591)) (node (lf 35737416622121) (lf 1080977167783411736) (lf 990907372917112902) (lf 35737416622121)) (node (lf 9076798002144061571222) (lf 882810539720867852) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 7969759126551875895304) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107194376) (lf 783715955829489692) (lf 1062942977796014122) (lf 84628054252200188107194376)) (node (lf 103916399648939) (lf 9298275991627431346204) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 115455096930340) (lf 1827031) (lf 1827031)) (node (lf 114852675792886373586534460) (lf 76970511859724) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826959) (lf 1008913531129298998) (lf 129749620408368) (lf 1826959)) (node (lf 1728707) (lf 9150593962542034059310) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 1099000916571226162) (lf 16040911015) (lf 16040911015)) (node (lf 17248952513) (lf 1062926485121794060) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 1044928579017981988) (lf 2483200005)) (node (lf 129204361715851) (lf 1008892084880637976) (lf 8560172059089269456956) (lf 129204361715851)) (node (lf 12470404365078690807826) (lf 9150566962934502342742) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 140753663541480) (lf 1099000918718709842) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1204243) (lf 3252619) (lf 990910671452045348) (lf 1204243)) (node (lf 16308920467) (lf 1135043453861691416) (lf 990907372917112912) (lf 16308920467)) (node (lf 136904298930391) (lf 1062972117002059788) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528305946681) (lf 990866690986672136) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698373275) (lf 1116999920441557020) (lf 972870983906623530) (lf 14698373275)) (node (lf 35738222026781) (lf 9297996775047603634216) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 122606687141926) (lf 876645) (lf 876645)) (node (lf 9445872513899808129212) (lf 765688907164893196) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 303139) (lf 1080971125435793466) (lf 1098997064119550000) (lf 303139)) (node (lf 7047012361) (lf 9298023804341949300790) (lf 7047012361) (lf 7047012361)) (node (lf 9150666052579048063144) (lf 882810542942093372) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3277077) (lf 909808493555646484) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 97861232902180) (lf 11208351879)) (node (lf 7315218445) (lf 837765192095219736) (lf 8560262131081817030716) (lf 7315218445)) (node (lf 14832787653) (lf 9298276037806919712880) (lf 14832787653) (lf 14832787653)) (node (lf 16846315731) (lf 1099005867393450088) (lf 16846315731) (lf 16846315731))) (node (node (lf 1220629) (lf 3408255) (lf 91264163184678) (lf 1220629)) (node (lf 31339772796967) (lf 8043600157037493141532) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 1004413777510744084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284712) (lf 990866690986786824) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121508719730837) (lf 1080956280485314600) (lf 1062947375842476080) (lf 121508719730837)) (node (lf 16980123837) (lf 8265123222106065813544) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 1062954526829281322) (lf 1925315) (lf 1925315)) (node (lf 2105583) (lf 76970512023564) (lf 2105583) (lf 2105583))) (node (node (lf 88859811120682653817520134) (lf 1080971125838446656) (lf 882808885621522488) (lf 88859811120682653817520134)) (node (lf 58829979639883) (lf 9298023806540972556346) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772246187) (lf 1004423676336767044) (lf 15772246187) (lf 15772246187)) (node (lf 3195173) (lf 8707628896098669903892) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13624254603) (lf 3178845) (lf 909830483788398628) (lf 13624254603)) (node (lf 61026049810471) (lf 864793387331960856) (lf 8117513256112264724548) (lf 61026049810471)) (node (lf 1098999269854691524) (lf 1004418174752014344) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007283) (lf 846751500763168776) (lf 2007283) (lf 2007283))) (node (node (lf 5838921751) (lf 105564055535640) (lf 93462246850602) (lf 5838921751)) (node (lf 66524279136297) (lf 9298023790048298139676) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843421) (lf 105015306240036) (lf 1843421) (lf 1843421)) (node (lf 16846315707) (lf 666609714423037964) (lf 16846315707) (lf 16846315707))) (node (node (lf 778263) (lf 1008901984982138926) (lf 972880879511109680) (lf 778263)) (node (lf 96716463925156082222497824) (lf 8265006131814288850990) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6778560549) (lf 118760074313776) (lf 6778560549) (lf 6778560549)) (node (lf 8658067553) (lf 7969876222341210996748) (lf 8658067553) (lf 8658067553))) (node (node (lf 22542605918217) (lf 1080981569252753494) (lf 115454224416824) (lf 22542605918217)) (node (lf 13624713357) (lf 8043744292016778559552) (lf 13624713357) (lf 13624713357)) (node (lf 7584211023) (lf 120952655151174) (lf 7584211023) (lf 7584211023)) (node (lf 3522863) (lf 972858889278521364) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 286725) (lf 3309875) (lf 7453331363877431509012) (lf 286725)) (node (lf 31338833174537) (lf 1008926174237950042) (lf 134148203790392) (lf 31338833174537)) (node (lf 14832672909) (lf 8265123235300205346880) (lf 14832672909) (lf 14832672909)) (node (lf 16175194347) (lf 129757338239046) (lf 16175194347) (lf 16175194347))) (node (node (lf 1155085) (lf 3375457) (lf 1062952873400696868) (lf 1155085)) (node (lf 96218744414351) (lf 1135009369000722456) (lf 8707908145663846449220) (lf 96218744414351)) (node (lf 1098999269854576788) (lf 666609717040283660) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16712114405) (lf 1044909887320260616) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429905047) (lf 119857706909720) (lf 972870983906361386) (lf 14429905047)) (node (lf 66524279021593) (lf 8043744272225569259548) (lf 66524279021593) (lf 66524279021593)) (node (lf 2072797) (lf 107764957872164) (lf 2072797) (lf 2072797)) (node (lf 68727732084845) (lf 7748299120674179547148) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319055) (lf 1116999921649516590) (lf 107756837699632) (lf 1319055)) (node (lf 141300197728417) (lf 8855364992568851546158) (lf 141300197728417) (lf 141300197728417)) (node (lf 15906676933) (lf 129755190755376) (lf 15906676933) (lf 15906676933)) (node (lf 8657969249) (lf 945832893065248780) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597579) (lf 3350935) (lf 1044926379994693668) (lf 1597579)) (node (lf 15570641062) (lf 1135039060579942512) (lf 1062968266563715128) (lf 15570641062)) (node (lf 122059683872910) (lf 8855419053356566134862) (lf 122059683872910) (lf 122059683872910)) (node (lf 111225898279995991999184944) (lf 127558314950736) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 11745222791) (lf 3285391) (lf 111056043720740) (lf 11745222791)) (node (lf 7583834161) (lf 1117010363385823256) (lf 1062970465587003462) (lf 7583834161)) (node (lf 66526963769431) (lf 909804096918732812) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880279) (lf 882780298319101960) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959644171) (lf 864780749122306076) (lf 8117414162626811232298) (lf 3959644171)) (node (lf 138001394393243) (lf 9150368779262130241576) (lf 138001394393243) (lf 138001394393243)) (node (lf 106390194929471084095537232) (lf 122610311200804) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 141304224719085) (lf 1044912086343516172) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509830173) (lf 1135007172595253302) (lf 115454224498736) (lf 6509830173)) (node (lf 5839118407) (lf 7084387493895012302902) (lf 5839118407) (lf 5839118407)) (node (lf 7584161833) (lf 122609103093816) (lf 7584161833) (lf 7584161833)) (node (lf 3219847) (lf 8707836057283482812428) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3424585) (lf 107756703318052) (lf 13221568645)) (node (lf 1053944578863022218) (lf 819747494782369816) (lf 1062952873400778812) (lf 1053944578863022218)) (node (lf 14430134419) (lf 9150666042126304673878) (lf 14430134419) (lf 14430134419)) (node (lf 7852679251) (lf 1062968272133914712) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570453523) (lf 3506553) (lf 1062977062656868388) (lf 5570453523)) (node (lf 12685041813) (lf 7895963154052764991516) (lf 1062968266563715152) (lf 12685041813)) (node (lf 67626206978123) (lf 1004393986301149204) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643491687329514818043960) (lf 846751501434454024) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51129237020685) (lf 819747502097350696) (lf 8707836073776157229098) (lf 51129237020685)) (node (lf 4362575901) (lf 8855301938875533361192) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 122606955462698) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056879) (lf 76969572433932) (lf 1056879) (lf 1056879))) (node (node (lf 1400995) (lf 927847087293972544) (lf 1099005860212703280) (lf 1400995)) (node (lf 5973254153) (lf 8265123229802647207990) (lf 5973254153) (lf 5973254153)) (node (lf 1925227) (lf 1004423675799896124) (lf 1925227) (lf 1925227)) (node (lf 3490073) (lf 1062930883167944724) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2751668233) (lf 3227987) (lf 4698079268) (lf 2751668233)) (node (lf 7315365937) (lf 1080959575597105176) (lf 107757508804676) (lf 7315365937)) (node (lf 16443400341) (lf 1004396184519131144) (lf 16443400341) (lf 16443400341)) (node (lf 68727597867123) (lf 630578718380752904) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1243008891927830532) (lf 107212852977692) (lf 1062940778772758566) (lf 1243008891927830532)) (node (lf 100617327796375) (lf 7084387479601361141788) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 1004421474092253204) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056315) (lf 1044909887320621064) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615939724) (lf 819750800632234030) (lf 111055640920112) (lf 8117414157133615939724)) (node (lf 516155) (lf 9298167911833444024360) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 105015977410608) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056415) (lf 990868890009927692) (lf 2056415) (lf 2056415))) (node (node (lf 127005875314855) (lf 981897979403911246) (lf 990895278289027128) (lf 127005875314855)) (node (lf 12175328519691862294538) (lf 8855419042361449857082) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8389501029) (lf 1062972120760156228) (lf 8389501029) (lf 8389501029)) (node (lf 3211559) (lf 945837291111579668) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 7748515297854340235284) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 1117012567442522202) (lf 1062960569982206008) (lf 26940786647049)) (node (lf 120959836651660) (lf 8855446067257749012544) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040943823) (lf 1004418179181199434) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537246853) (lf 3490145) (lf 972885277557686308) (lf 10537246853)) (node (lf 855780147877691534) (lf 1008911876090232856) (lf 1062960569982206022) (lf 855780147877691534)) (node (lf 65426781003847) (lf 860278797688422412) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072821) (lf 747672310303211528) (lf 2072821) (lf 2072821))) (node (node (lf 31337759285257) (lf 131952334995480) (lf 6936777505910978658346) (lf 31337759285257)) (node (lf 11511308769138242289688) (lf 8855419025868775440412) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1826911) (lf 6375915556) (lf 1826911) (lf 1826911)) (node (lf 68727329235005) (lf 9002677717688710758412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269903) (lf 864791194952532022) (lf 1044942872669356080) (lf 1269903)) (node (lf 1597507) (lf 8265105211006091182126) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 1004406082942500914) (lf 7449944167) (lf 7449944167)) (node (lf 17249050865) (lf 1062926485121712140) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1089541) (lf 3473729) (lf 93462246801444) (lf 1089541)) (node (lf 15570641032) (lf 783712100156669976) (lf 1098999263142838328) (lf 15570641032)) (node (lf 7583965263) (lf 9150593980134220103758) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279994892218925104) (lf 1004421478253002834) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10805682313) (lf 3482023) (lf 118753162035236) (lf 10805682313)) (node (lf 11289920813158002606098) (lf 1117012562409111576) (lf 990902974870585418) (lf 11289920813158002606098)) (node (lf 66526426882073) (lf 972882532268441612) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577650871) (lf 990866690986606600) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 963877533110681628) (lf 7969876238833885413418) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 8264961092519480180776) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471083827036192) (lf 134153237332004) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 139104664527069) (lf 7969741114352389636108) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319069) (lf 927843788759089210) (lf 129749620490288) (lf 1319069)) (node (lf 7047012421) (lf 9150422830154240180278) (lf 7047012421) (lf 7047012421)) (node (lf 132506789404841) (lf 118753631862840) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326211) (lf 747678904554389524) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3244363) (lf 115454224236580) (lf 1006706695)) (node (lf 3288686605) (lf 963862685005709336) (lf 8707773033276978577468) (lf 3288686605)) (node (lf 133605361377491) (lf 9298167939321234718810) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 1044956066809110620) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 3375485) (lf 91263223595046) (lf 14161191059)) (node (lf 12617924756) (lf 9297915703657241051164) (lf 1099008059235991632) (lf 12617924756)) (node (lf 121510733439179) (lf 1004400583371014164) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554777) (lf 882780298453483528) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85837127663781805736280084) (lf 878307491728326696) (lf 8707908131370195288106) (lf 85837127663781805736280084)) (node (lf 12953559227) (lf 8855364989270316662824) (lf 12953559227) (lf 12953559227)) (node (lf 1876163) (lf 122606955577386) (lf 1876163) (lf 1876163)) (node (lf 1007711) (lf 76971183046668) (lf 1007711) (lf 1007711))) (node (node (lf 10773348921001831055364) (lf 981890282822516800) (lf 7969840214434912895026) (lf 10773348921001831055364)) (node (lf 7047094281) (lf 8855446061760190873654) (lf 7047094281) (lf 7047094281)) (node (lf 16846266603) (lf 1004413780731969604) (lf 16846266603) (lf 16846266603)) (node (lf 3440925) (lf 7969741118750436147220) (lf 3440925) (lf 3440925)))) (node (node (node (lf 92368171745412) (lf 3359063) (lf 118753161838628) (lf 92368171745412)) (node (lf 7315169293) (lf 927841584031383576) (lf 1044942872669372484) (lf 7315169293)) (node (lf 16443449541) (lf 105012487716872) (lf 16443449541) (lf 16443449541)) (node (lf 1675407238955417700) (lf 666607515399782408) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1286293) (lf 92369915805720) (lf 8707709970787567370278) (lf 1286293)) (node (lf 1107989974220161174) (lf 9297996768450533867548) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101305051) (lf 1098959680724262932) (lf 15101305051) (lf 15101305051)) (node (lf 8389615675) (lf 8707854069482969071624) (lf 8389615675) (lf 8389615675))) (node (node (lf 270359) (lf 864786796906020910) (lf 120952453529648) (lf 270359)) (node (lf 1564859) (lf 7084369475098456277038) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 12818366512) (lf 7047258181) (lf 7047258181)) (node (lf 2023615) (lf 7231970430594467725324) (lf 2023615) (lf 2023615))) (node (node (lf 8486322024707362447522) (lf 1080977171206242382) (lf 107756837699640) (lf 8486322024707362447522)) (node (lf 13893197963) (lf 9150666026733141884986) (lf 13893197963) (lf 13893197963)) (node (lf 16980484331) (lf 111057050353734) (lf 16980484331) (lf 16980484331)) (node (lf 3326247) (lf 1098959680723877908) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 8117513229723985657876) (lf 1335429)) (node (lf 57727112224777) (lf 1080987068958376032) (lf 127550328799288) (lf 57727112224777)) (node (lf 129757137633420) (lf 9298239982621621616704) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040714415) (lf 1044957722653294666) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 3195235) (lf 111055641034788) (lf 1171471)) (node (lf 3288719401) (lf 963883575726948376) (lf 127550328799302) (lf 3288719401)) (node (lf 119311441748119) (lf 105012756086796) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 765686707202113544) (lf 8121147495) (lf 8121147495))) (node (node (lf 84628054144109948558278664) (lf 138549404860440) (lf 972870983906426922) (lf 84628054144109948558278664)) (node (lf 94905178124558541550665770) (lf 9298167905236374257692) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778319) (lf 12818448420) (lf 778319) (lf 778319)) (node (lf 114852675792889672658288700) (lf 76969572335628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564823) (lf 963877534855512118) (lf 115454224416816) (lf 1564823)) (node (lf 680003) (lf 8855419035764380090414) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 1004418177570586674) (lf 16040927463) (lf 16040927463)) (node (lf 17249018081) (lf 945832893065330700) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 93463857414180) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 927827290380009496) (lf 882808885755805756) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 9298276019115222040654) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 1062964968028889170) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10738581644) (lf 3277173) (lf 134148203872292) (lf 10738581644)) (node (lf 16308953267) (lf 1135030259721961496) (lf 8707836091368343273546) (lf 16308953267)) (node (lf 8120901657) (lf 1044912086343999500) (lf 8120901657) (lf 8120901657)) (node (lf 66528440295481) (lf 882780298319167496) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14698111123) (lf 1008913529384468508) (lf 972870983906541610) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 7084387486198430908456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564941984) (lf 105014500917286) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872513900345131228) (lf 765688906225369100) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1843361) (lf 1008908582051905594) (lf 990910671452045360) (lf 1843361)) (node (lf 5436399625) (lf 8265006136212335362102) (lf 5436399625) (lf 5436399625)) (node (lf 136904835899561) (lf 129749620613176) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178765) (lf 81367618846740) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 129749620228132) (lf 9597689991)) (node (lf 7315218469) (lf 1116985074618007576) (lf 7969939299124273365052) (lf 7315218469)) (node (lf 14564352197) (lf 9150666047623862812768) (lf 14564352197) (lf 14564352197)) (node (lf 16443662515) (lf 1098999263142862940) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161240211) (lf 3539325) (lf 1044926379994775590) (lf 14161240211)) (node (lf 134153036513428) (lf 8855220867485170778140) (lf 8707908156658962727000) (lf 134153036513428)) (node (lf 8191345281055680184474) (lf 1004410478975811604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905641238745) (lf 8707745983091911983112) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 86322065875085) (lf 981891932425502760) (lf 97861903990832) (lf 86322065875085)) (node (lf 16980091067) (lf 8855401018067335692328) (lf 16980091067) (lf 16980091067)) (node (lf 1892547) (lf 1004421475568648234) (lf 1892547) (lf 1892547)) (node (lf 115457138689183988937637950) (lf 7969795157547918180364) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88858040197222780681601030) (lf 1080969471201902627) (lf 1062947375842721842) (lf 88858040197222780681601030)) (node (lf 12101532535098593296392) (lf 8265006138411358617658) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16040943787) (lf 1004421477313478724) (lf 16040943787) (lf 16040943787)) (node (lf 3490079) (lf 765693305882492948) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597722763) (lf 3359067) (lf 134148203675684) (lf 9597722763)) (node (lf 26941189349415) (lf 1080963973643681816) (lf 1044942872669454404) (lf 26941189349415)) (node (lf 14832672917) (lf 122604673875976) (lf 14832672917) (lf 14832672917)) (node (lf 16712114419) (lf 765686706262540296) (lf 16712114419) (lf 16712114419))) (node (node (lf 1677910023) (lf 100066497314840) (lf 1062940778772955174) (lf 1677910023)) (node (lf 35737953558553) (lf 8265006121918684200988) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832853149) (lf 122606955348004) (lf 14832853149) (lf 14832853149)) (node (lf 16980599003) (lf 6272559594774731063308) (lf 16980599003) (lf 16980599003))) (node (node (lf 221199) (lf 963865988708352046) (lf 882808885621522480) (lf 221199)) (node (lf 35738222010417) (lf 8264979110216524578862) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315693605) (lf 12818448432) (lf 7315693605) (lf 7315693605)) (node (lf 2105473) (lf 8560136003903971360780) (lf 2105473) (lf 2105473))) (node (node (lf 1384489) (lf 981902379597906006) (lf 1044942872669356088) (lf 1384489)) (node (lf 8634058124478159274122) (lf 8855365002464456196160) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484325) (lf 122609640030278) (lf 16980484325) (lf 16980484325)) (node (lf 3359023) (lf 909808493555810324) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 91263223513124) (lf 1335431)) (node (lf 57728185999369) (lf 1135030264486920288) (lf 1044950569250865208) (lf 57728185999369)) (node (lf 43435743043599) (lf 8855401038958056620110) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722695729) (lf 1099000918181838922) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1433743) (lf 3342691) (lf 120952453644324) (lf 1433743)) (node (lf 62125695688745) (lf 1135020364117164056) (lf 1062964968028782662) (lf 62125695688745)) (node (lf 1108007568621101206) (lf 882782499154460684) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16712130803) (lf 8560054936911655288840) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269787) (lf 878297595318222876) (lf 7231970447087142141994) (lf 1269787)) (node (lf 103916399648923) (lf 7084333443002902364200) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 122609640030244) (lf 1827023) (lf 1827023)) (node (lf 139105067245805) (lf 909804095509135372) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8191210140627507527822) (lf 1080963977066709046) (lf 134148203790384) (lf 8191210140627507527822)) (node (lf 1613893) (lf 9298167915131978907694) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 107764957872184) (lf 16577781927) (lf 16577781927)) (node (lf 17248821441) (lf 1098955282677628940) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 1062942977795899428) (lf 4630683653)) (node (lf 129205167022219) (lf 1080949679992307736) (lf 8707746011679214305340) (lf 129205167022219)) (node (lf 12470512451469747699730) (lf 9298140915524447191126) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140753663525096) (lf 990910671653404760) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1543675923) (lf 3375481) (lf 1044953867785797668) (lf 1543675923)) (node (lf 102816619585683) (lf 6420223628153316507676) (lf 1044950569250865232) (lf 102816619585683)) (node (lf 16711950553) (lf 1098955282677751820) (lf 16711950553) (lf 16711950553)) (node (lf 66527500640313) (lf 1044909887320424456) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8043618171440365453450) (lf 1134996726765027356) (lf 1044928579018293290) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 7600923341861002149928) (lf 68723839311931) (lf 68723839311931)) (node (lf 942181) (lf 1004418176765280294) (lf 942181) (lf 942181)) (node (lf 9335178535360133824700) (lf 765688907835981836) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 319523) (lf 1116994973108994106) (lf 1044956066809086000) (lf 319523)) (node (lf 5973352517) (lf 8265069186607118663734) (lf 5973352517) (lf 5973352517)) (node (lf 1080992019110461608) (lf 1004410481660166204) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3293461) (lf 81369229459476) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 97861903990820) (lf 11208417415)) (node (lf 4094042149) (lf 864786790262095896) (lf 8707836083671761879100) (lf 4094042149)) (node (lf 16443482323) (lf 127558314950719) (lf 16443482323) (lf 16443482323)) (node (lf 16846315699) (lf 1099008059235991647) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944596496403) (lf 3441023) (lf 91264834273318) (lf 15944596496403)) (node (lf 65424633258023) (lf 8264961085922410414108) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 122605479264276) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284696) (lf 1044909887320539144) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 121508719730829) (lf 1080971124227833896) (lf 1098976173398310960) (lf 121508719730829)) (node (lf 139101174472861) (lf 8855419032465845207080) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925283) (lf 1062972119015325738) (lf 1925283) (lf 1925283)) (node (lf 2105567) (lf 909804095509299212) (lf 2105567) (lf 2105567))) (node (node (lf 100617059377319) (lf 1116998271643877440) (lf 103358791123000) (lf 100617059377319)) (node (lf 50033081278475) (lf 7896134307331279798330) (lf 50033081278475) (lf 50033081278475)) (node (lf 9224444023324234301610) (lf 1044942872669577284) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260709) (lf 81367618945044) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11476787339) (lf 3195229) (lf 103359462211620) (lf 11476787339)) (node (lf 61026049777679) (lf 981886979388424216) (lf 8117540277710028996676) (lf 61026049777679)) (node (lf 990910679371776148) (lf 972852292678778888) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 139104933028069) (lf 882780298319003656) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159251) (lf 107215269134360) (lf 846770192460939306) (lf 12282159251)) (node (lf 66524279136281) (lf 8043708243428550230044) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980386013) (lf 122607492284452) (lf 16980386013) (lf 16980386013)) (node (lf 16846250203) (lf 6936642381429482881036) (lf 16846250203) (lf 16846250203))) (node (node (lf 778255) (lf 1008913530592428078) (lf 990895278289027120) (lf 778255)) (node (lf 96718788228421268288241712) (lf 8855301942174068244526) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906709733) (lf 122610042732592) (lf 15906709733) (lf 15906709733)) (node (lf 8658067521) (lf 8560172032700990390284) (lf 8658067521) (lf 8658067521))) (node (node (lf 57727112241189) (lf 1080981571400237142) (lf 118753161953336) (lf 57727112241189)) (node (lf 15906611403) (lf 8265105220901695832128) (lf 15906611403) (lf 15906611403)) (node (lf 7584210991) (lf 122610311200838) (lf 7584210991) (lf 7584210991)) (node (lf 3244337) (lf 990873288056438804) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p35880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf8a1f3c39507cd0f861ca83e088830e5c220452b8a2214aa293c5110a4d14a62888528a793146c9e453c1835a4f029dac36f276939ae28d8e6a871b06e41c65399838a4e629d1c1c727454e4e1b79392a70f024c9c3536b8b064daa9a4c78b26914e860da9374a6cb19849b2532787224c9a9a2c36726894d4628d9350a61b0dcc986429186e60a42120c1c7048109160e382448487071c12144d58a3613521fbc39b07ed109e28f8426884b147c212442b8a3e10aa176c37105d90bc61b882f085e70dc4179433786de0cda198c36f06610cbe1b7832e83e707140f941ef838a07ba0fac1c503e9091e0e38246a5df01fc9774453873a114a0f6c1c503d9128628e84a0893f147424f449d8a3a1272175c37105d50bbe1b882ee858b07241624249838e092224cc51d0931126e28e849a87130db41c445358a3214d297dc60b25f5137628d84dc89b3146c26c44d78a36135a26dc51b09b514ce28c85328a63146429845378a3214da9c2c1c7270915962b293a0a6431474990532d86e24cb29eec2af26d203929edc0b900ba07c29ecc8b50cd94f5e44587c5918a1f123f8c8c50fe12036462880ca7ab4f4433653d38c1a18da9e8c83b11714f3e3df88b8a79b167c2cd86dca79717ac2f88566a79304ec735428d8eea0a340cf53c783921be437982c4a78b029c051802ca787155c01081f0a78314443c5852aa77f0dcc04f930ca77b069419e93bb8246053a9dcc13b0136067a9dbc57f0b811f4e41a87d2a74f06b49d353b58df20cc2297c5110a5d4ece2cd85c0a76318243038566948f222c461c8c511850bf617e93b114960be452353b1860a0bfc59542fd860e0bf41818a6ca75f4ebc4788305129d4ebe183830311fd4eb62cd85bca73f1d6c3b18736a73b4e7c9ce53ab873a0e6424153a992c627841808914a74f14443c5852b274b4d3c97b53a3873617742b353a18aae00840f9433386de0cca9cfd39f06020bdc599539f96920bec5dd539d94f2295c17a8a92a7374e5c9ccc05b03e54e5e2cf859d0ee90abe0e182aea72b099c1388f14a7271be419947b5910a1ed29c8c95112020c044e4538f808a01ba9c6c2f1020601ba9c5c1c50b3607ba9c3c1af06b214349c3433586de0cd29c4c36f0df20cd29c3c13102cd4e162ee8083048d0a561b98294a7070db40d88388a70318543088566871b1e7c1c6537f9fbe3a8c088916c9fa73a5c7e98111222d0e862ba83a09077221441d47bf910a1efa434c57b037a21a443288a711961f7c45a81cf060e19b23e0c8270f814df62bf859b26bd4dee3cf8536a6f31e4c39e53778f3e06e41c55375813e02da9b9c79307150e0e3be8365035a0d241c153718bfe1794315536f8efe0e029b6c1b507154dae2bf9092a6d302ec3dd5367a6be1e343ba4801836e4d6a29cc79f0a7102ee4658800816b02ec0c380b48a7314640dc8538a51302840595095a12a15ec2bb9288a12b424c2b99094a6cb036422942e186d20b829a4c36526914d4e28e8105005a04b40cf534d86ca1e1c9a6935310521fde46d87f6a6c706240cd80b2a6c322243e6c8d30f994d7e37a86f30acd4d760da935b813e02e29acc5d50c3107c60e281f0a6af0db43cc838ca6ab0db41c653538bfe074c14244298a3e02ac21453518df6112426c534f9062223e448888ea69b0da417a9348a69706d405c5349835a0e129a3c049019200b29a2c6f102560c629a1c6810e7505ae04f81b5016105a60b4818302d54d062b881ce8f671f7446687b2a67f183431d5333a6664894837857f265d1b9637c87748dc31b943ad86e0a67b21bc46d87c2a6771c2c337533987220e8299bc05900ae02bc191819ea66b445c125916ca66747fc1da9212a6631c34337532fa44e098c8b65329a65247ca3d4c7a9116e19ba996c6af020e0bba995d1171eca09548375329875e47fa993c579007e0e82992c6330c621dd2991c0c501c94c86357810709394c7e0d381810a561f5446d8886a63b0e5c32380c508814c6e07287bd8fbe229c3de53198d9a1b4c3ba531781f61a6498ac11b0d924c4e3e38891118d4c46305863aa61f061c0c282950ed60bc2986c60d05294c1e1b480f90d360b8c364880b11b622fa735c6f709b1398e731826304c239aa731ce6304d23a2231fc5190a7118e636886d90ee9032e31c875d0c7d001e0038005260d032606580c9033d4c2e2c18587218d4c2640088cb116910a630b842885270dcc149474184b640ea39fc73f0eb21d02983c649055d1fbe28f84288f631ec43f7484b916a20fe465884a8f4b1e9441f5305881242d23f9c8cb0fe5228e3d488688f4f1e9c45148058f522012981c84f117a219a3f3c7e7119a200a429c8cd0fcd0a3e1b9828e8f5b1eb442953019e36160c79347e591961f92082c101020a00b297fc10301fe00b21c5c36d07154bf631d857f0c794bee28d83eb08514be640d88db119d4bde1b28382a5eb01ac036802ca5e73d1479a826f22193d16131826104963d12978cf1520ae097481552ef838a0a1c12052eda18241441348f22a5d7432482c82691e554ba6311862124614b9e0e280210aae07d28edc1c50aaa0b040fa515d8ec21d640988332a2b7456c8ae862323b5456e310861d22b54b963b0875f25c7017402f819ea5c309c4133825b1e694b7e12d826704da40aa96ec1ad0701) (ReplayFast.packedGroup 6 0x538655e84e1155d0256284809501d200b2a6fc7870bca1bb42708718a9170914307948aa9bb10bc61754db812602d2a6ccc5729af10b461954d58c2e02ac21554d384aa33e2a06c0a5281953468228f4904aa43faa57c0fd295d508e19d82332845533e18d92f7299b207441554cb80f652862e98244a7af0d649eb53fd835a4ff22e2c1230de2138c18d94a102a1170e2e185490b8907a605381e905295326221849ca963185ca5854c78bb6091aa62c6ed0e31530e07f82eaa9830a3c11c92fea97f0afc9e254bd90b62232074c12d01d2058aa5dc107093d52e6295938d0e2d52de0f09444a72b1df49ca54b5873a0e6c26b54b388860422a58c0ab052952be34e82e0a95b10a49c293ae87e70fcc09d84daa94f0faca535449a8922162a55c7d510bd52a609b819ea94f1d643ae84db294b063c3f7549ba6aa1d6c3ae949aa947509c0a854a18fa2208aa14c1230dde50a40a8549f824a132aa4ec18f09b552660ef8291051e1daca4c549b83be0a54a4cc19505e1525e2219320a75f02ac9d7549580c607442d0822ca927024c944546d86de51b2a48c045268600b2a47d38d0a5552360c780b8a91717743f754118dee50429f9c1ad27e552262058536a90f4bdc0a894858fa220c2a41c86f110e14baa40c79d26d951fe096812f25e951f6045947b811e4d4aa2ec12328b951e6096812f005951de09a819ea8bb0d14a2e5373836a4dca9ebc1312711047629793d7023951d62fa873ca8e708cc87f54718d4e1dd2a37c605084151b637e83330cb7196c3ba546b83621e741c554698c0a08daa33c83128cb223c297546386961dfc97b546189ce1df4296545f82465176377831aa8b7174c121544d8c1a027c31e944d01713cfe1308f3ea8b31e6c9b854578efe514aa2ac79d0c79514e97b8719116e20aaa28c3d9289f2124446544d84464c329fbc78f27ed512e225802ca89321c424a462f812e05dc31753d9a7b218aa076c52f27ae046a04ac09501da058aa17c789285d511e03181d10451140e3c8850327cd511614782950c22091aa21c063017151061c093e5023550fe97f82f0a87b0264211543b8e061372a1cc4a5286f0e9c34e943581fa1252a19cf211e7e092c7a742c38dfa0b0aa18c09d01710b0e09a82c3066d50bea0293e90c5550b609e84daa8570fdc20854298e32509e3e988d6a84b09bc79f542382561bc418d54219e8209bc8a3541f82561332a0ec05b03e1506e1228336a72b4e5429654198b3607c2a0bc0fb023550562818536a6e306cc9b85413831e02caa08c3eb09b5503e04981af280150361f78084a7c31bbc46985ff046622a43fb881b27c208daa05c0a12813024c05b540787d61d1e09e870309b518be18d8231052518a631787470c5150160d294038f124bdaa00c0a1016d4ffe04f8292a7fb1e2c97b53fb8bee1a2c39b53f9a6c205429fbc5f526214fd60928150a773027c9dc53f38f164bdc9f8d34f0a594bee05092faa7df22b431653ed824605429f5c5fd074e108a9f4c83311654f9e0db8536a7b34f6429753e58f8e20c29f1c3a707ad4f860bb831aa7bf14b49ecc88f11614ee63068292a75f185c14953a9914620e29cec86527b14e6e37684caa72b1c649c6c8b711114df61b6838ca6f7024c0b153718a0a14da9b7c89b110d4d360d89354a687015c02c819e8f571eac3eb53418afe16f299dc181113d4c7e305842aa62f411c2bc9058a61f139c295530781f62392412c82511254b7640d8318851b0dcc14648e58a224c7a471c371271923860e2939a91bf12bc98b48db85524d32469c77b26e1234617f9306919b15cc99d48cb8a364ee2462d3af275122f6136939485fb0bf49ce48af8a324dea448c1c526f90e861b2936e87230e441d0488583124c3a43dc1bd26810e163c6934285070d941c2423786d60a0a0e0c1c1046d0fa61ca83e88a5b144429642e386d20b8a0eec1bf03b907660df81d883b706fc0ed41d7837e075a142c36b05090f961ca83e485cb0da4172431786ce0c5a140c36b0501073e0de81ce8563070c158483586ca4b721c0c36507010dfe1b2837e86fb0d941be443f872e10fa1d4c393075110ee1cb843a887b0e5c21e44cd8a261332210c51708411f5641a87d4906720d44194825906a2092408c83510211ff641a87fc8f9320d43e44181912206023e8c8910fa12176448885c904f224443d47c791221f1a007c827001d1f8e41387e29013209c40447ab910a1eaa3dcc8850f7121ae442886a915b22bc456485b915e216a424c8af10911fee45787fa8feb22bc3fa4871918a21c2423c8c5108d22de46988d090f3234c43c481d91a6207244dc8db11351ebe46d87ae90ef236c43b486f91b621ba42bc8db10ad206e46d881a9017236c40548a7914e22da441c8a71105205e4538816910322f4440484f917a213a3ffc8bd0ffd21864668860902b233440a4895919622523d1c8cb0f45219646588648eaf23843ab48dd91ca1d5a46cc8dd0ead227e4718756913b237c3ab489b91b21d5a2a3c89b0a8d226644c8546912f225c2a34895912a151a3ecc89f0a8d1f5e44e854683031f5c0c047d58fb206023d7c7d50301003e3d7800e8f571eac00747a38f46003a18ac36706290c661b3831886370d9c18d44cb8a26132a249c5150925125628a84948847145c21143e3872a)) (q (ReplayFast.packedGroup 6 0x35a46c38d450812095464b4d5d991e54d4130824b2ab232442048d5caabb044c06280e2a7170dc464783732716088caadc19b031202e2aacc24b2a6a3522aabc6d70b75555606180c519fa34dc68d55538982191c358866caa6b0dbc1b8837310e7090ca9a824090b7216c4394dbd9a92094c6de555186de0dc4aa7c0cd0589553607d95032a974c4c08c5549914e19b2aa3c4730dc5551603d8248aa871da41b7877306e20dccaa185530bbe07d400d8240aa870dbc1b9826304ae090c6a25541806621eaa32c5cb07c9203ea32880eaa7f12d461c4d358ada34d2a9ec4a9189954ee2bd81ceaa73145c04c81808f7b030c3de4d358c9234d2a9bc03d021e1ef2a9ac553003607d2a99c0750b960f9aa98c15f06c554be41d93389a6b1ae43364cf386e20dcc1b68b6f05fe297a647ccf31a6a33cca929523191d54b6204816282c3058420381649a6f0dbc1b880d981b219841624d359a6a092c69b552b977a0bfc54a5529982a0bfc5dc5527915218b2a92c36f06e65472a91c36f06e6516aa90c0e3279e19b2a8fd511039d547603d82408f7b038c3de887aaa2b00f407187bd039d544e32780c7087d54463368d41914e1f7a647cd4104de323aa80c6490cd953b61b8837300b607b25d5c4af1755539e1b386ef1135537e81983af2069535e0e381c50521114622884a0a9731e542dc86368cb7197c32d54ad8dde1c62a4dc2bd01b6195416a546f8f364f9a345c6790d164e02a2fc75b093d512e0db879b0c7d50a604c946e82cf024c0d781668f671ecc0e75415827a1c0c26c53f98f1a1a0436f535d8efa52e29a3c7970dbd2fb604d809d00591406280879717d9316e3c8941497e3048c3778318915f06e44574bef8d5a0bca5f6c1b30a692f9e0da9356979b0d34119945e84e706d404f827329d92ec62738150975703ec34c84929753207446c4b1da3360ec48c74b158cca0b5a3abc625115a1d5a588c21320a92b961a2942895bf2b7c10d820d218d2b7e82b821523892af655e8adf20e6083c8b84adf843a085c8214abd9d463afc1088e7a9023024c9d047f59022224a139c1b5013e4e8403d87f50512071c13981e926aa0e243ad834f048e15740488a85a5fe00b415a82ee8feb0a543ae838b069e5112139c273274201ec0e3809f036a1fd41c587590eba0a542b2935d0086016c9cc802d0aa6091c09a82b90665232e22c84a08feb09cc9d0807b013e0d3ca2282470aa61fd2139c27326b9112e03d81c7268d0e367608111200109ce0da93550eb2027c3ae829503c24e840218389069e0db43af807b048e15740e392f501ae544ca5682232936174c0e8835b06721e743cc8777071a021ca7788cb089609cc521c43329ad232e031823114862af454286ef15be048ca2f881f1046206c3e287d1119e232c38c81510bca068c5594adf95be28f45898b0105fe179421792189487290c2588ae5160710cc2168b0295cb069c53f8add09ce14ac443881b28be10cc5f34add8866314a53fc1a7024a138c9fc852a9487290c0d584b515da14bc443888910361f3445b8a7f15ba2f342e28bb095bb139ca2f8151024a2ea253fcae515ba537c5704a43948629fc51f85a5150f17949664a7f834e139ca3088871112206c3e6945f02a2049453f4a439562290c54385c5834e1712542cc59156e2a145e94aed85fe540255ecbeb15022eac542c4b72a29232e03184df09ca232c5558bc703460bfc07c84b70235232e9c2806d00d6071ca8984db073a035c04092f4889701b40358231038e112c5f68c5718b62c5450d86ef28be179440d88cf0e32137c2728c4d2a260fcca25444b88962a145208ab9157a1bbc0d384e72a21112e9c2806d00d608c40e3806303562bb458e8bf1145612cc091852f110e206c18d94e72a26232c225823d25e92bb60d58bef15da2c6425986ef0bca14bc9ca888709be138440d8b110636047c26d4bef8356139ca30888b110e22243e2880d103622dca2f8bef175e12cc2f2950f01f2045c9ca866501ba1d2c16a82ad05c90b8e17f80f90d360b8a7a9cf5304de09a482a4f539ea6098c793551baa363d1c1318f16aa3709bc1349042aa333dac1309074a5b7431c8e282611f5548c6a8c92310d7a4b6aa8cc6b90d7e48d2a8bcc43156a12ac5514c43895a12dc62155158b4a2342a4fc6ed293d544e9c281c709ba020409b82470aba00b25f0c6ef0dda2f82a88c5e5272954162599504a5db4bb4a88826f04c63d42a88d1bb04c23e9aa87c5e50e394ca69949224aa1b041c25040ed835603b2a85c4e1148554263769394aa0f06ac08d550589622a9e2528aa6aa071a64362550181f253da06bc0d701a6067aa7fc04700dd53f613490c4a967110c24c48cba70a091c0118081119652cc26e54fb81de0582a7cc013003601baa7bc783035612d407654f58dde1bb45f34273813e06d4a76808729de316c1a78bed0dde0d6c58a81230672027c50c8a1b046201ec9c28247063653cca2282730bb6206c62b82a5119e17943bd8b650e32078426f84e501223134016844b09a953ce0da94f18f3a4d52a77c35d26e51fd69cc935c84e70d341188bed048e048c37785d3063620843fa82730bca315c3ce933ea9db0a4c3ae9354a9d704c41aa8160a9d30dbc098819ea9cf1bc43778c54a9cb1e7498854e38eb21bf438092fd0acd) (q (ReplayFast.packedGroup 6 0x91a558c0510f4529ee2e484c507c129461d68e02946f146c28f8757810617741fb44918eae28dc722846d08d211542358ce91bc238d472e80c5091f00fcab49326883b1244247841f083a4cea51bd559094a28dc3b684a30ebe1b6caac851909562ad251bc7572ab2117c71a848b1c0528ce28e851b2a85241e9e7866e8eaf39443b3875f0eda146c6da8a7b0dba2ac439b873b06c20d74ab98757155e138c52047579ca236d43af876d14f61b7455887670e6e1cec1b0835d2ae60d5c72e8c5f0332146c3c186b50eae24244838a8d05f20c0c539957114a11d5e2f0850f0a3e138c51b8a330de217d43ab8a3eaae71d9c0cc875f0a321db4486890b156a2a3c17c830314ea294cab8d3fb0bde55be17782f1056e53860f385668eaf17f421887569563394428c851b1476062c0c980ef26f529ee72885190a3629ec3478a3b9476538455584e71561538627184e5156d29ee6da8e510316064c53d80ef02c929ee0cc876d0a360d84164835b05de29ec5398a8d05f21a245574a7b8a32146c53d8a8f14ea0be43448ab494f7138454a8a7b05f21a24a70556b8dba1302ab4cd4d107951a604c9468aacf550c2425565983a10bc6205563885a307aaafc5190a3a146c28f8c39187610c460d53efa7de20baaacc7710ebe18f428f851d152e14645518aa50862389a621c6b10a32147425a8c42aaab016c0375551819e114aaa1c39d26c954e617f80e2aa631df438e552f8d3203ec3c28305050620b43e288711186046c24a83bd0d91514e3bf86ed28a5193632686ef0561542e0e28226a90f0d5c9c94a3b9476542c51e54138f2a1b8a372c78f0dc94da6061864901c64da415853dd8306504a9d4c79727cd4cc618882469bd301540ed4807991621ac4034dbd8dee13526cfc2450aa607c21f2c07307c93646261843a87cb17241f24d4d8f82038a697c7630eb61a3439c47ff8d5e54323f4c7ff0fd134a69d493389a4b214c3ee4d1b8fc220ec020857d26711f9e3f38007800e34162be80412ac533563ec86c48fcf001c2a08c8f1b22327466a9525007a030c6a48d050fce35340ec4d178af619240e782af1a2702ec3ed47e7aace323a0eccd130fb6073c29f853b055e1f9c0ec4d138fca02ec9984d058a82364464782dd1b3d33f6a3187af105133d60d294869917031c3278440975f54e444f48a5aa4a35223ecc8331191118645388a486270ac440487d8800f15046838d0119fa323c16e8c8b000e14fc2ba85791a5634bc6948cf5062611845d78cc308ce346c0638d1299e713142204baf818600fc0719369055d11866948cf5191e0b741b7837106da0c146798233174d0c4e6948cf506de0db423083131a0a1cc41b182cd0282330c061803f27b911861b783710d122eba003ccfd1bd2330c0038c8f05ba36f46978d251a36118468b4d258c92323c16e837106da031c1578807017621ac45a84410cde19b435e83051a4203bc2368adb09ca34926decc8f05ba119c2398d1b1a42193c06382af100e21ac256843e800f330c64782dd000e031c68d8d1708ce1186697876103120dc43b7846108b6349429b8d210dbe1af42918bd0800f330c68b80071b7a54bc6974dbd991e0b743248dbc800f323c16e80012a5e34bc003880310a6205467c820103ae0a64184552f88e60efc6904de9991633f401f80c3191e0b7467c82011bd2050407295250f7633d43f280bb04ee4cc60ec8543055d37a606e836f06da0b3c16a868f06c536f6157952f100d15066de8c8b0a8234bc1648d052a4a33d41268cf88a8336f464585412a4a33d22a0cdbd1a0e15046458de92aa2330c01f836f06e20b1405e8d371a36191c686866d1a264c9c695883d26621f0407280e3034655bc6804de99a6e346c323855b2ab233d46f48d2b2a62344e20584031a4a344c03a85cb098a110498183e6aa63156caac8cf51a6e346c32380052aaa330c1638d011a0a4ce441c88a70cda557c67c4de98ab6556467a8de919860b1c12d8d049bd334dc68d86472ad622e4337870506de0db4386870b1a0a54c46924d0daad622e22a0cdbd0a8215e468345419b7a0dbc1b88d071a5e195c16282cb017a330c01f85750a82323c0df82c91a0a322c6958d011a5233d46f487bb0806344c03a87a300aa34326f4c0e301ca044c0a48d2108d634926ded5430afa15ec2bb8c9d1bd2378c1648d291b79558e99c883d0fc601040e79563191d550eab49565191e0104aa1556f8cca34dc156836f06e20db417f8305174e048c24284df02a21f2c40d831917e21914337556d8336062405b5569aaca55a46a8556b90764c9a6a8c0411aa155a664781f91ac55596ab28c9caacf07e46b45565aaca35a2998c64726615596a92824b1a91558e0fc81fb1ac5558617c830514b5557e647837704ee33caaacc36f06e65512aa1c1fb1aa335440e7538b8d7619b26acc6410cd93546a9787e09a9b09dc6b44d2986de0dcc2e99544992301cc26283e6991f323ca9a8d591aa235346a88d29049632446ac83c11ad1354664795351a5235441258d769abb008c1624d4d876a3532648c39f1a52323c6ae938b1921357664795351a52098412a8d449923323ca9a8d291922095c6ae538b88120ff4aa18d5c9ab34e2c6478d851a52092ca9a8d589a534e2c6948d0d076a345a46dc09911b5357664795351aba) (ReplayFast.packedGroup 6 0x14ee6888ca51bee2bfc70586470a7631dc01982170ae2146428e83d11bf6073c3ef88a72ab12bfe29d8c770b422bfc56e847307a237ea57fc53b18ee085c57f95371b49329629d8c770066085c28e851b0b420e749b28d95194a382c233845915ba1ef40888dfa994b147428d839d26ca365429d8c77042e55043ef88a71a6a37ec32485712ad12bfe06280c315fe37dc3308d948a7737cc29d8de1079637342378dfa95ff147428d80bd018a114c6fb453b95fe155c705853b0a3a146c32386491bee4d946ca453b9a2206f469e805b1c1615b457f85590aae15542a9853b0b4235c46e087d715ba32940228d5b1cb637dc6f88397112a172c6a7807b005a02f4066955f1b2937066888e0b0ada00f46d286bb042a547a6b8c8b50ada4e2c6d24aff9a2235c46ca85a11b8e353c6f08dcd15fe32941fe8df11b862b7416382531b812bfe6f08dcd1ae236546d282150ae228cc6fb85a115fe00e40e787e10fbe1efc453955d1bf611bc70586bb1b69371e6b88d951a7a016c0e285a11b8e1f5c56e8ca5008a033403d802d073237846e64dc7946e37c46d282150ae200f40e787e11076370c99c8dcc9b8735c46ca8a331bee369401e82150ae2073c3f087bf2aba37ec6e1846f0c8e382a6e1c399042a15c401e81cf0fbe229c3ed81bd146637dc1cb8d3d038a14ec44a85c70b92381c2c385670cae4e2c7054d719a7a016c29d8771033a06643b682ad1b4a0bbc0f981f503ee34446b882930ae2370c7058dc7018600f40e787db0fc21efca6c8df70c9e557c1308ca4aabf28dc6f8839500f64cc2a6cc45901c6044c6fd53318176070c44a82b10b8e4cc26e3cd111ae2168456e82cd04be37026e1cd711b4a1dc43af85190eda147c2d086650d761b746f9863d0c4653626accb63085a2d3a6a0c29303e933a66a081ce954f00f4071453b8b2255ec6fb8da50b422a9c6e1821515ba1f5c65295771bf614ec2a183c51b8e0ff46ac847b1c16557c45a88bb10ca1f8c0e78005088213142038ce8aaf716845538add0b2255dc6fd8465078a371a553d5770b2237ec6d281130eda16843af86e30d7e146455a851d154d55de3af85190a3a1db42d08a512ad555d610a81ceaabf14ec2a1938aaaa3085caa0553d80f6091272ec05b29fd396e28d851f00fa0fda64acc95146e32a2728ce1b098a38e2629cc5316353626063864f06251f5e3eb8aff1b120fec2488de11a1536266c48aff0fae28dc67bc25d19ed1f4e3e988dc9c8b1c2c3344d899b1212426dac6470cd936266768e0707720ebc72584711bcd2bfe3eb8a3715fe357a629cc5309c631626afc26f04aa357a57fc4911bc21f5c1fd82611ad91f5e72282610fae2b747228aff04de362257fc49108da10146da826115fd39163eb8e451a5a39442028d0a9ca337842484e4584d233ea720c5d3048d380e16e8d3a9bc30ebc1e08df29b8716446884c8b835a1e2c141934f27811f5e3eb8add8922337c1da8cd88faf2b7464587d71bc2380c238846509221d7c3b686db1c8211946e184c5077237da720c5190a36147c71784c5189a30a471ac42d1c45380e6458add0fae3784232849108e2380c35c84911c4f37ec70bc3b51c45380e28c851d0a36393471e84c5096212ac61c4de1892237842388e129bc30ee46f84d598b2237c23ebcadd2aea3562006c4c5072a324442887ad11461f5c00684409b8f16446e64d59892235646da4dc38a32147428d8c3d189a12a45574db59bae0ee46e64d5995ba12446da8d590d761ae46d84db59b6a12426accd591b6b0f147264d5b8a3a146caa84d59807615bc99c8839114e11f42b7851d0a36033c6ac84529917356c6454d8f8a3214742604d5b892211c472083b91bfd33a62c88dfe999b174c2fc4cb98f0e128c9ec4c8b810e103a56ecadd198a09846664c43898a322a56ec46708f6124456e8d0b1a4e347c68a856f00764ce4262883710ca322c1658cfe95bb119c23d8add09212bfe1e28d7e95bb00e42b8826b059a36fc6e38dc51b86131499c883710ca322c1658d8e89232b742488e4514a3146428e8689098112462488a511bc1124656e87710ebe11d4231846f1ca238d47228e03091612441fe84091c2e18d471384c52abd124656e84631c6a11bc722849108f633a4701848b08ea394428c851d0316064c65c8163028e12cc58449078c8e241c9914add9cba1dc43b3875f0a32146cabb8de115fe310c72284071ca2115c71a8e2707fa102470b8e5b0e6e18d4262870b15ba313a621caff2aee378472e87670ebe146428e8c430812101c6ad4c43895a124257fd5771bc2124457f8e45095a3974abb8de115fe39143b6875f0db654f46218e170ece146428e83f907f6356e7288e271cb61cdc291870b1889310e70184911ab6394422e8e350916310c20c8e269887147428f8c431841356e24884c51c6a119467481131b692bfe7018cb90a3a062c0c9851b0a3e11a422b84711ca238d46748163028e356c70b84c515fe0e9c58355798a36147c20c84c515fd356e51b83fb1ab6097472d557794a23914abac75f0a3214743b6956aaae7291c364553fa7aa4ce2a9ec4910ebe146428e876d0a36391436d953f2a7a30f2a9fc5190a3a146c257953eaae3192433755698a321474aacc66d0d6213029e7c5c910ce228c427883907ce000c1c84c5f8a96)))) (q (q (ReplayFast.packedGroup 6 0x944851564ba12609a478d56499e3a591e13490a2ac8b40a41348f10ac870f0478d5641a16a09a4790563f8b06152c05a953d2c4a587caec83c32c7b0944819563b982a2ee4607869b0f0655cab1cc4f90e6d58deb1b9639079a0efc73f5639a11a0f1c74156379d0a42bc1e1908eac37586c153829b054a2c7ab1acb6309662952b19c13d066d58aeb1590c6ac37586c5a38299164958c62a595e92c423564151962f97ee10b4607562da182094481c4f29a07e093c794562b84a240f2b14d0b52c3e09a4aaf8f20ac4f094482055f3814657cab12ce891cef094473b562384d209447895621a16a587c13482892a7a3c82b0fd0b504a240daafbd5f7070158067419601211957de3ec86c8978b03ec07c8bc4a983063cafb828ea97f52fc0ca94c0a97f1dcc3b8876b033e52fc179561d981e0a645cd561b85460a5c5bf546796c6519c5a356198c3e49e2b0bc4b51a9d58563ae876b2c271a1c36e5611a9f20912b07c69b01f24ceab06c1a9096610b4a33560b80b6016417956098f0606ac25a852eabfb4194afe8e7aab8f431cae390a2ac0f12cc07655d9abb24daab01c06f0ee61dc400d93432c06575ab02c1ad28cd580e1919444ac030ec484c53e3874e4f8c24a95ff90de2112aecd5d91d1157f61d89066a6174c2c35d90c8abf71d743b586870b6e1b72afcd44f0a5d57a60db854b0a922004af455db8f02576aaf1c1b70c7d5726ae495e3218d57de1918081288957d61918246ab93187cae455ed835257b2af9c07b051d57c61d38494abdf06b42589466abdb12d4a3355eb832a02c2af4c0b92bcf028430c5271877a0f2493855e1a7824d3c41a54678f16519c41a55df836a4d52a16c6bb25b14dbe378936ea113141c39b473d8a9e152c39e942d04ce0944add908520c640c42c0807b048a0a24af095df04ce0944818854b2b7601ec12282892042080430b858121121d943ae873916d62d3c3859083080241f483f841920f5578613395e0aae712c4ab9852eabcb1a6c36455e38c4242caaf0c62120fd57760988332a85b1cf42a7854b210e5774a16824d2b7640fc03d82450512577e11282d905a2033497a542d8e7a421caee907506ee1d749b687650e72093481f954d20520804a168b46abbb160486355db8d36189436488c3115557661e190b4abaf027c147542dab761d7415280932859575644695d1915a189239ec54b0b42574413382512b7640c403d82450512089c39e907eaba72d1c5b4830514a957463ae936d0b42152c84395bb20ea093410d8377207e01ec1228289044e57245a355cdab9a573e60a829917415736153829b1701572e5b482a71691572631190b4ab8f0ebc84955c585121862ae1c09f2b8306bc05c473d8a965704add840707fa1cf2ae0c3c120f156fe1e08f6eab7b2dac1a48b46ab7756ec13382651e5156ee78c8269210d55362a585492a9950b6153936d2b711cf63b2875d0e7a420c843861f04a240c403d955f048a0a24810820501262dac56584e5285a2d7aadccb4b069a2b0aadbc1af016156d60618df0aa9b0a240f8801b048954be14482429b130e5c6c4550f895e553208ec1ab0239538e3b294e2a71715b49c54e458ae63912a84c4ab2a5d4b6e27095088f7b00f43de4f539ea64b6aa76c77b2a1d2ec60d38bb0a7c30d0c9f048e1a9da2382ac4c5972b1124160d38904a907138ca414aff894e2bfaad9c03d039d1b961b786e4ab6300ec99c53fb8a0e4fea9f5c42f27d5234e14d88d2ab3b088cace55878206561aa86c6af2a1955de1a3957697e30d145f85463834a518aa30c1a728c1504627c9410906b1e2c41a55af897e140298fc0a1263d56b60c1818f016d448e12f824b224556ae1da83c1211556a61e583b52139569e14c82971299569655e820d04363a1aad1c07b00ae016c99b95a1a88a0902acfc3ef014a109aabac56f008255d2a5dc6af297556762c086d72765566e2cb85990ee9566634d82e0ab2f01ec03b8292ab2b032c20480b4a5434a8494d84c5251906ce0d98532ab271dac3b28663276156462ab854f0b753b4e76983c3076e49aa769cedb07563b4a228c10108a1563e2ea83f6ab1317342bf8566ab0f07941784b118432087c5884edf835e02740cf4ed5ab1e3b54ac483bd2b0d3b56ac78edf1da20ed476a558fab225624ac79586ab233b7c767558fab120f3c9335587ab0e49daac4c3c32b1156361d783c12131562e2c981daab130f241d89296ab0f0f3c1db926e9dbf3b7c77383af1db13b7e1e083ab1dbd561628f80a1033d5436a86810708b2127a482c4e30a55240e48189050acd396e2538e5aab0722044334a01940212a450c55818c1e159aabfc4f107d655f6a5385370306061c26d87650fdd55ee2f2877b0c5555de1539404837306e43cf8534aabf01ec123555d8eba1d9439b54a98a3652a2aacc1b7016d524e0d79492aa831a2437055378ee21d7c31d5483824a520aa6cc1a7029d520e0d38150a6cb0be417b8ab4a63706740c580b69cb71e0ca814e0790664d22483c03d120d37c632482ae95ff1e0c0d59483175514ee29d83b915fe385c29d4cf3818a33ca6f0c865087d371e06280c31b2d370e28e851b0caa114a652c03d2636073a57fcaff08de32926e0cc8d028e349a6b2c2111ac935c618e82ee9a9f1e0c53f4ca58a760ed46e84aff875e) (ReplayFast.packedGroup 6 0x27c2a8854f0a961dcc3b880af2be6557c22592f5026a067c06882d4a267089414494be9ae314843ae85510e7a0984125826304be05542a4876b096658ac0359133044e07d4b2e8f791e8a3e9c6b881072c261302b2ec0af2cf544ce130824b04c6097c0fb854b0b02160c8998f791e8a3e9c1218245063a020c16a846d082944ce2a585692a7a3544899562b8a9652fca9e80b4ac47032408455e99822576c5db55e7885e2fd27b5c09125fd3cce0d585fb086612ccaea48478aa20554afd875d2bbe0a9c42384b309461d7425b95e31821211e153829b0aa21cf4130824b04c6097c0aa9681108e089cb2e8227045e1d74aef82a705362df4b3f81b72cf63d4a423c5a10b02160caf482231e66579caeb809f0c2e01ac3ae95df108e43dc7b582ff085e2fe27b5c54f0a961dcc3b88f6b23d602bcb1150f7885e2eca423c06b0eba577c0fb85690bf6211c60881b7013e02dcb159254908f1e0431288ab108e43dab24c69b05fe1b2287bc0632cc60f6402081cf0fb61f946f490f6abcf1d74aef854b0a9218645be8b8116de02840db82ff016e54f488e4f3380da1d74aef81f70aa2153c2b4876b05e24bfcaf395f31a4b3ccc7c7966d1a49579e2a585490c32579c5be55e98eba577c11281d12bd20a24b24965eabd357a45be56818eba577c12582630bf606ac21995d50b42089cb3f8289228159fe153829b0b4a2e02aeac7872baa14ba348c6910b1559f63c59606ac9f1a44b2755e7836e01b42a8854f0ee61dc43b580a12bce59dc97a92ff2cf20bcab3dc0ad00da01ac2a8854f0a9615243b987710ed618640fa967725ea4bfc177967981aa067ab3bc0a100fa109a917c7110e1a48bab3ac4b30f165102b39c443098159c622d84a0acdf046c98986c4acdb010401c8f809a4b37a469281ceacd70ed47ce5669820e0bc2b33c05b044d599602081ceacc7481495586bd07ad59861b18ecca97f3a848a083cf078652fab2fcea105123a4ab2ec2892282188c8a756599de24a1c1d892a8a59b3ba496683bd25315926b2491329bd316546f45653830a18faaa6c2ad07020ce4199415582aa55340da9652ac2b06941a583a0aa9b055439e96152a9921e643c882aaa9b1cf4b0d82632a99593634e93e2aa9b055439e8617013e0984aa695591ab23e72aa6c261054e185caa68b3eac8b0bdcb06554d885e3e720aad63f02a952fe8a78583226552a609294a3298905560aa94438eba475e27e93e682ab1cf4125826302aa08340fc820f23ae023402190e70a9e59728ebcea12a9a3a4a0aac73d2c36024cb2281550496097c56591d7168e2d8c3c5809f0a9e1dcc3b8808d012252a4a609445297e067c079810516ae2954afe84a928865102a54c091011a021c2a787730eca1dc43ae80b911c2016c97f802d033e52a409a8b5f0b8a2ce28ebca55030a2d8cb0d8617169e2d1cb22809f0496098c12f876b011a475caeb9445063a0bccafe960ca3af55346ac914082ab185c125826304be0a9c1528155168a2b0c3c391d7034e027c043854f0ee61d943b8808d012259340e894c1288a52fc0cf8b2b01e604145258b4109521a7453f852f1686222c4388493086e13742009414ac9b4504aa690f6ac930ec489d51d78a961dac0c291412a9a557c18e90f705e6475c59582dd24315916b0d86170496098c12f91292a9a43bc0fc96451ab24952b22d25502ab0a9cb2c415382a605b40aa47d38a221f4c5d8561583f2098c7a282612a9a3ccaae5c175029d53b62739461271a53b2985c4e728c24d840aa4d718a9615243b5805b051254bc6b881f48fd312a4623473da616572c39e961500d61fa2b1ec50908291fa6b1e87e92c820eacb24563d9e52152c2a4876b044e0a24a97861903ea0c7405082ef030a02da9b5c31d06c51fa62d087e926d5579e2a5854926ea579ab10c4c108aa1282b0ad30b2b961cf42a5806b015a02bcb1085810b06088cb15953d2c2a587ab15c54f0a961dcc3b895d72c47557c2259602ac434c2c2a582272c4258aca9e9622ac57089c1449623ac4658aab12c251205d588e1da964cab4704d497a530b8eba4c2caef961b0c2e3ca4aa695a2ac070c7416a55a3ac4a5914100961b013e590405b95a3110a57f2985d5cb0e7a1d7402195df2c364c2c05680af2c06160cb1155a3854e0a942178b3ea6171cf4ae580430a9e152cb0d80af2b92568c98595d72982557ca5f95fd2c4f086c1009026a617152caa696212c564c2c2c483c12c794c2eb15875d0ed61b742c5930126161aecb1355a380861dcc3b8907504a240bcad1806eacbb1d943b8875d0ed6238402d8a84acb71e14a20563f8eba577ab12d51b20e9572e3ae95df2b96089411785830a965884b1f82892c4a0f0cb1e52e9a5d2486430f9216acb32cfc2188b44acaf303c57c8d4f18115956aec82a32c030c1c54855d994aa0c145a355cbabb2572aafeca55168e0bdc59855d98b06586c30b95e92bb2588cafe96010c423564b18c219040239d2b11c54b2a9a5884b0ad63d07565932ae5d6232c2a572ab11ce7b20e60f3c83555cb85fa586c04f86172b9202e4b188884a603572c15182a518293ca6b118f288fd309a498042abab161fa415556538a9615249d095e7abce02dab28caa5074e2a72a20c1a9288156a685795a9217d593e1d1858aac7b58f4849564da06a)) (q (ReplayFast.packedGroup 6 0x502207ac3172c36185c04f816f1a4a018c0aa857f0b0a1d7407a82a32bb252245a78b631ab258d43c5960d2cfa047419c833b01f2037459c8b3101ef0acc16b40f582de0c5cb0d861717ee05542bf85850ed61d742b485871a4a027c36e8b470eba17ec98085a92caa522425b89db13ae018c60781ab085a1e0cab9968929ee14bc08e963b24ee1a5434b8c0102f603d407b8887007e1ffc42b8421088630241ee83df0f55311e0c184d8862f05542bf85850eba1dac36e831696e35124211431782aa34940b7831716e20c5c3ae81552bd244ca5b8d1330c2e17ec5488a9d15722acc3c281ad096210b4297888b110e21c442b8b712ca22a94211869902f657c25b8c1ad0f0a12c430b8a9d085a14bc44588c3013e01b403585870aa2153c3b98f3314ee0be4af295ef06760d1c12f824d150628fca6f8239035e4d4a18bc155062e15fc2c286b78ed61d7436e4317862e0a640b781550eba1adc5b895e917ab12cc25b8c5696e312dc5d046b782aa1d7435b809f29122dc25d6c30505ee2f525b8c6b70c2e0c5c0b78d2500c605542bf876b175a2dc46b88c571486311c3c580fb01da0bdc2638bd49ae31dac0aa8d2502de0c5c35b8617175a2dc4031857f1ae144ee12f82651e4535c61828785098e2f14a20825f2b512dc60318f33093e03cc5b88c5714862f5417b967c975b185c04f806b00c616142608f33175a315c5218bd505ee03e4b3e4bad975a0c143b2875d179e03e4b2d833906920d1c62c967b16252eb618287730ee22b842168d7117822c0c07c83472cb52b8618295ed2cfa2bb419d80f315c22eb40d794e88d6f349418b829902de05542a585490c322e8489d86b716e30c1499946b785322e842a585490c32028403580630ee613048a886b716e1454618280f92cb60d1c6b88ad6862f05bc0aa857f0b0a1d743b58317094612dc36d8c14862f597c18b4ba9a11a42ca18bc1550afe16143ae876b0dba05bc6078d2500c6055460a83170c2e2fdc2168aed1e662ee218bc16f181e30543c18d250356018c0aa8587062e45445d48c0101f6237cb0383c1076a49aa5d4c54b0a9218640508c150f0601ac0d580630ee62ea28a8c16f0a96152430c8c151a4a01b403585510a9e1dac17f8bb92b3e2a1218bc54b0a921864050816f181e30543c18d2500d606ac03181550ee6130418b8ba997522ee407c811b0f8a35c44458af90bee14ac2738c169753152c2a48619014201ac3b98d7115f230543c181ab265a0ab42fb8c1709ce14ac443881b17e20acc5ec46b78aa2153c3ff84472b3e4bd218bc16f16fe0dac2a585490c32028460a87831a4a01b403581ab0a2205542bf85850aa2153c3b985fb0ed60bfc1138bb9265a2a1415682b32a5e2f6411986b7062e35c457c834102460c54411881d111e236429589050dde137c60493c9182d0c5e221845b18120b64378833917520c5a35bc6b70d6a4542b44c0fb2c564cf699e811aad0f139c1a595e0acf7142c39d416f854e05bcb0d809f0c2e59ec0aa4d71835e35c405b567b854a2cfc2bf858514961d743b5967b054a17843ae85fb0b4a12dcb42948916895a16218968383565752b40c2611f3105be0b7965f82aa152c2a4875d22761864af4c09f2911563606e8484a913556420593e6a27706dc3ae80a1291202da0b7c29b054e05bc2198b7d085e185c5fa416f82aa15fc2c2876b0eba0a9c0b7829b16fa1b7454785e10bf630442d284b71e6644d65db82ff2bd105be69281550afe16143ae876b0dba01b403580630bc21cf404f816e9e6715fc263c1df044d05be2f0873d0c2e1e1c28882a70afe15442a787730eca17ec113828903be3ccc5368a8915260da434d85a509623e3c312817102de06840d388b111524f8c51a888f10ba226c545935322761084263812f09be0f6c26d8a8c9e6717847998587225b42341259135075e44b239ec73d2cbd4236ac6908cacff0ebc8f8562b896e03ecb1555d98eba1dacaec967b8dba4c02773c2b3290d0876773821d04223a0ab36c18d05e54fc607c9598a7db069c1a093ec9dcf42cc1078ee6906b1e2c9f88834acd72b845dc562b874e125634c849495c32f5453b8bcf15c20d1caf6480f8356203aa3ec7870a5d475607c8118a2771e1c2934f8f8b4a58aa6b8c5510a9e51f2407c2e3096a203a692c1550afe161c76a484787920ef4845473d85360a9cb3f8f3316f905563ae95df02aa154439e826104c63e3c692966b1f5505566928d710aa20554b368617013e01b403588470e7a092c13181f70a9e152c3b98771015e44ec03d955f08964bd409a819f01a20414131967b153a2a941d392a923aa1ef4809567b854e2a24545842f074e4a62692c55102aa59b439e82610496098c692566d908e598eb1f9133a266597e14d82a714bd44ce548829914cd35c62a8873d0496098c0aa91331ae11ece3d98068acbb10b4b02562b89625752a5fc041267135c62a8873d0496098cb154847908e154439e82610496098c0aa8d71297e1d742a895df0e7a092c131825f02aa153c2a585490ee61dc430c961d014258ac0db8537016e54f4b3d96772252089c97a815f0b020324281961385aa0ae41b14d718aa21cf4130824b04c605546b894bf9a4a089c144913ba29e44ec1da91409a4b44cc13a81f70ad2160c1118d252266088caeb858100d6) (q (ReplayFast.packedGroup 6 0x148430b87712caa2b8410e87a92dcd2b862908d59085a0a8c5fb47a981ea569430682732dba4e04b729655013e12d40d596990a421dac10e82b715fe582c0d7806f008602da155c2ab177259acb488ae0855706ac799888b118612d43c1869b15da203caf286c500ca562c2d182ab0fd654bc3d456eb8a422774a7b8ae1068e018cae0893aadd303d4b1656e780c62b845768bb895ff1e0c57f96e70546546ca7b56e7ad063002b72c1ab01ea1834b4c96e4ac5b569404f876b2c595b962fd816f0bc2098cae456e3adc6099c126911cadc7444412891eaa96f158c2b082bd057652dc01656d184a240c2a33c67b0e71087605c81af043a2d1ca33951b868e2b2a442c28911095466a8d9518abbb1d943ae873908161cea7eec26304963f72ae8c3552bb953b62f28787069a5184a76888d0d765742b3dc3612da1577615d95dc974f1d943b58bb5174e540e22482bb0cc52bfe0d58f331116230c25a87650ed62bfcb3d9502948f0bfc52356e191fe0bfc4c856df93c20a9c51156ddadba2774151895eadbb0a94153894eadb712fca2550f5a15e07e487a56d9836e12fc31f56d7811a02daa1ec42d074e50f429754bd8b2e16faa1ed4bd28792dc604c842d16e15b560e28224ad8b15542ad86188627068c1898380ab97181c3b282bb2d890c4e41688310f8a1f44ae541218d3603e41b587790346202c3d7889b05c656640908312ada703e434d8f8eada3024c2868167025e04b497a93dca92b142c0d780930bea525420b95ad08f6058ab67c68f29295b362fa840cad9706bc074410385de0bb408181f0ad93587c0c2819501fe5b1e05c80b7011a4bd2b62d6b706625b0e09c8244ad8319e4a4ac7650eba5252b5fc195017103a60498509016a02dcad680e902c601145f656bd832a02daa4ac5f52111291e0d58f33148e5252b3dc4372cf55aee1569682a92b12d43c19494ad7317d439c56b78c0e1d94199833503920aec122802727615ad607984a0ad6717d439b5347897e1a249a356b18aba1862b57c7650eba142c33c8736ad5b17342fc485b90b64faab55c13106aa0acc19956a9838a072417656a7866e5a962eb953cad471d943ae96a18a0e1ceaae5d5cb02315a7e3e388c72d3b1694364569b8a060d8ab4cc5970b755a5eaef961aad2b1a2436f55818c265602b49c42d1e655a4603195c0ad1f0aec199568dad124e02b16c1df2c5a0bb2228c76b2702114497a568b9186124c3329502ad131dacb0356838eca1dac222867d0cc559fe0ef810705e619843ff565f8caa1b7ab03c1df2cbd5536224866291a31a6c07c830503522344b0381d1117e2324a22880b10665534170567b8cca198a116c1df0459597e15b82ecac770e7424c5635881602d2b16c2b705664e0401394448cc307241ce86610acd58a60438410a92b203c57694952bc9587e15b82ee90bb21749f5560785f25792af7c04300dd57b63ae876b0cee1b72249c69d01fa1d943b58871101a124aaf4c2c10665576e33b86deabb342841d89090ab4b071c0e295d68d97041424f4493892652bc21b82ad0cc51b1e36587450d8d1a2e34585072ab953a6ad2821915791bae375961ea1e742640fc90f2a27f10b45bc512d885a2cfa598c4f909b505d603f824481eb03d43b2875d27f503d6b1f817501ea183459485b51662032a5d4d12d1752092c89f4b2996520a6414b8b4a96532e0c1518b28a88f4b1493a83af25251bae13186eaa84f511cb16515181322dc607e8b7082eb03d40ba84fd28dd2926a13814e948b03ec34c8bae8dd7450412590b482eb03d430681750dd645445224a2d86925812375c0f522a205d407a860d0dd6294c14b8a648dd703d4a40833902ea182c306854b0dd618c4aec8297149a10b44ed834f145a53a452455d98672298421689db069e28bc52e94e9ac52139c0d386ef04c64e52375cf1b01e905d607a86eb2c7e03d4306817522a250a6a14829729d150a65be82a3164505d6b1f80f522a203d4305860d29be05d414b8299167e0a6414b81ab0efa1c142a585f30196160c2168f33110e222442b88b728520f6c208840d2a7a024c26f84f32c3e56e45a18263298905d6305860d02e951261a48305074105d62f980cb0b42160ca2483070546019c5bc842d02ea2b440498509082d512658f83052891523ea4794acaa63299414c8a8eaa5f0d24a7bc3052bd9291652282a3052e297a522ca450532292aa74c29916892dc61d3869d16e1537ea6f82a3052e2e02a6fcb2705322d22a24cb1f16422c8c1a4960ca7934f2426054478496098c8a346eb8b663c6a076c77d01d90c4e37581d50625502690b967f23f532960628ca4a7b7115c25053c988861ffa9b0d41d27b53a861258ea09e8b090c794cf451e514d4e19c882d070145462da8f1a9f1f552c3624f37863a090a799c4b50f0614ba78dc5f3019505d63bc834d0346518427394f72ae622240ba874b0f9a4e541348bb09ae30acc9964d25820e0bca598c5f301e9276e1ad946a93af068c3bc84e7096a1a5ea47953082f710cc258817a8d2b57cca2245a9a88e2bb22b4d3610a5510863c18b6887bf0b1416a43dd87ba3c5c1258f3687bb0984127902e862f093c78d417b8b4a576a0b7c4331f1d03d63ae95df01e90556219968281eb055418b80f502de0a8c52a415581ea05bc548411d835e) (ReplayFast.packedGroup 6 0x1de40d1836b0bf605ec15d8c072d0604943768a4517fd048607a816f0c4a0a64569860b15b204844f289e317f64ec404c84b50f0605041b5827905c22f744e5c3630466444213cc17b05763034b4188d101f63012090c4b50f0614440d1829901ea1d9454384e70a56222c4438889116e227457f827902424ec213cc1c70392273cb1989aa82431d9457f8ad50c82230c40685fb0d3657949f882e32d161b142b681c3055a09e4090968313952b6625a87830346182c312829906d603d43b582ff15b22c644f28bfb177a4ec404c82b72c3e19f4079959311a211246064b1985321e0c07a816f15a61d9454384e70a56222445b889d15aa2bfe1ce839b13a22bb627984d495ab1dac56c8609276219f45d38ad5056e06140ca80ff2d8e040a56cd6a9131d2b563b5867d2c3e2e9a569c6070c120ce41a0834d13ca278c5ee95cb0acd28b64ea89d305fe5b245db46258c4a05bc1558a2d15ae06bc4c1898101d128b631282ab02de28b45d181a3130626045d087650a06141cb1f8b9b16fe586c3c184b5060a0d1c1c095e1105a138c4388b9707e62b4c7358183031e04dc97a80b895a710dc2218bab172128b6a2182ab02de18945d0963f17362dfc25a83052d0d1b1e34e8a208c4b58fc0b780f50c4a1b1c4c3898514591b1e312816f01ea1b1ca4a96c1123a247c9d846c78c4a17d406585a10a0605bc07a86c712fa25fc51646c7834617d43b2875d0f0612d45698305068e0e04af0882d09be230c39b86650d8d2b4e07a896f12e228b2312c16f01ea1894a6f8ba517020d244c389852762182c5c4875d0ed62b4c8eb8b9c95a758344c2898705ee5b245b9468b830a5af2312c75d23ae18940b78ad30d16262c4c496cb15b12b4e0b78ad512fa25fcb65468b8c4a182c0b780f50eca12d457683050692578426f84e10d162bfc56993b095ff59744b94ad38eca578427084df0d16182c2b196cb2cba2b4a576c96f12e25b2c568462582de1d7457691d703462df45cf8785289220b4418882910e2209c07a881b12fa25fc9d8860b170a145c2fd862516ee539c5f88699055a5a0c5c7462592fa25fc9d8867d057605ec31284e517292bb6305816f096a2bb45c58b83060a0d1cb2e4aed896a1e0c0d1814101ea0d34273852b1112224c3e688b710662274a248b7b12de25c49d8817b09e60d8c1708b75224e4fb412e94ac950f139c5e68a87104609a43e893ec950f0d345e68a6da5f252b2516d6c127612886288936f12092396224959282f704f40bd48d189c6049447248ab89e6505244ec4e70f06353c13494c48e7b0e74a0a8a128cf319e47d8468b873a0e6c26a897a8cf309447e34625a762564cb41843708922eaca4f8b8c8ad3139c2b48bb085570aac281816f2c7e0aac34785072aba178439e42ab8eba475c15542e18bae090a155c16f05360a9cb1f8b830bca1cf20b7c60d02de0aac170944315650b86155827302de183430b80f5054e2a4c54796990a062a2421785a52d5a2a1c54a42ab8c4a140cad28625055609cc0b7860d01ea315c50b8c0f27020a8c0d48785060a2d8c33c96a305c24d4a053c01b014e5112312d443055609cc0b7860d01ea315c62c8c0f0ef20d24151830503522d8c1c0882d05c32034438860d142a285c9c08617185a315c30886150ed658ac620967f179e1a6c07c96bb05c10aae15585032b4a0aac153827302de275434580f5054e09cc0b78c110f02185c5fa82a5168a184430a85fb0ed6178425b85a5085e189445588712c562ffcb3f913488a3552c36442ab854e09cc0b780f50eba0aac9b8860d2d5a304404996990b4a3d4a155c2a7054a09cc0b780f50eba56948eb86170eca1dac6088af713aa2d145fa8c130f020d349c085170bca19f4b038bb705fe03e415586ef0dda2f5ca818c0685571a6c1b487650bf61dac44d889d119e203438c959909ca0ab4aa68c06843b098c1308f0c82f713cc9a8416f8c1a0874139816f15720a9c549416f84e6087407a860d0c2e05bc488890f153a2a44258842d054629540bd8a7705f258145168347157659ec51f417b8c1a243c488968c82df09cc10e80f50ee61d943b8875d0bf60a941538433149623fc47e9381013e58b4536869b02f605bc1558a35035e5704035806d08a252dc01680c9059d114615382ab146a06bc097845082df169415387830a221d942fd833902de28d4ae8836114fa2a542f294e7115218920b7c4b1054e17ec0d394ed02de2a542f082690cf6353caae84f91519114615382ab146a022ca7d42ab834e53b40b78a950bc2519a0bdc69b0b4a1e0c2fd817b2ae617842f281a7152a5abc51a421d81ea18342908617043a290c1558a2114462f54619938104e630549809689175a5834516834718ba59ec58c42ab8c1a185c10e8a43035603d4b4c876b054e1e1c155827313be5b7c5fc84b32702027c297888b10e258b45dd9439180608bc22887a9030a5b5a3d4c44509410aae306827326010876306861701ea1d94ad296e504e608740fb87a915c20aac2168bf7178227c407c88d100c659d41a4834715da30d2468c0f9013e12d43c180b9016a57040c1808d160623441a383cf28812bb6b3d8b028557183457095a5013e09d43b896eb055619049c04ae185fe0c145dc42ab8a420aaa3d4d6e9043b09ccb72809f096a06ac07a860d2d32))))) (q (q (q (ReplayFast.packedGroup 6 0x138c9d3412f8eca1dac9c0802d296e198c067949a825b08a42fa81af06c2024c2868167281604bc09693dd14be1fa497a42298b9a17d411485f70ed62fbc345936f227e5b143f4930aa887127c58c9411a37246a41da9198a27f08a4ad6868b0bea2fbc2e680b50bee140c3ae95df0bc21dcc2fd876b28865044ac281a1227e168453e86830dbe128ca8281c905a20ce4a4388fd13b205544e954878bf6521c14c82a71301521ea4393e329f64e9aa82c6830c2617dc2e6856700da01acacf8a61057a4bd289fc2290d1617342fa8bef0bee1dac9b7913eaa073d448288255220d53ee49c84e3141508a62fa84030b9a08a405694fb0b2e109c30c54fb845201ac2fa8bef012202343b5950b150a44faa76d1b923520f048c542298bea100c2e6822917b61862a70c7890505537e24f8b189db73b6c18296e08b53285c48885a9134153763c4862aa93f0ed41e09186a92b06a408b548f979e0bdc559548da2da46e435d91bca90f24d44db8a15067a4f8aa33c1c50455510e1ab934528860724ac0544386ae0aec9a254399526305460881ab086612cca00c78727b123de18282f911ed4fb60d6934f8f1614bc9a793fc95d30d1c19d8ae88c4f1e243134bc98eba1dac556c6830db9124e61d8bc9155a0bdc24953e38f12189c9c9d3e928053dae0468f6aa6df5aa4ab75353ad52041cb34961f29c14d169da96c327254cee5d281a9034a28f262bc4470981300e3b2813518060cda524ca490e312b8e57182f714812096a30882528b92f469b28bd09487290ca6e8c56a29b128c8a649a5934a2452987c05503b94c2eac4913ea6031de425a930ea5f303ec9f152c58a2a1a6499d4a6d94da51728a6c6cb163145260d6852ea27f08bc113805b0d65203e45b87128b531e0c2d4880e8e0f300c01646c191361c1c3604a458566291419951358696448e34d82f917613cce3188a7c9e1b3a141db909c9dd73cbc13b8f40946328d417c8a309db75b8417c88f8934b278417b89a49da70e6c1cc84109d4347cc1d591fe986710cc2178a9a981b139ca474c058cf60adc1684c038ee61dc4068967896ef04e4ad14b75836e500256cc78907010f5eafc83d694332864259891294b7072406a92f48fd315642af86188f0b1e141c0407995b21fa403c8b75094e2a923f4cad914b61fa45bb4ad995b201e45ba84a715160a845314079896a12bc03c4ad994b62ddc2548ad897df0e6c52f8bdb8142109a5ddc7830f0a303a5d8c7852bed018604e8060975b29dc17c8a9097572eb4a944ba7888e12725c6cb8d174e0f3c1da8eda974f3bac1db92a2974b06b40d381ab14692e8eac38a84973b16540064b938bae09225c8ced31dc649d41d89292971b3b8c96283bd25252e2ea5d8b1897131604b4c4b838b065a625bfc1852bd52dde55c8a93054229a25bacab3151e0a845324b19aa0a545a365d63b0d95207e9a28493103d2bfe0c296be95eb2a3c0d18af695b32e4c1508c0280f301e45c742298b2e16741144ad5834e4c2a53ec57f2d3129863b2876b0ac2198c226802c94bf155cb5846b38ee61d943b8875d0d65296e62b8c1105422e7203ccc4105422ffa03bc07900ee067a510cea11d11272e2eb824491cb2d942528b58913b02040cf46b3a72e07d2170d13f16f909e6131912882df10b44e4412182de0484b31963f024205bca2195310c161acc216827905c21896049850901de239213cc16f01ea09e42fa86ea85c317ec0b781210c1658fca2186252a620b84258889c8c4b54c4359842d05c212c4260862525260e9c531489d8f0603d444e88f311ea29ac5178a5f27625a1cb4182f9056e296a44ec0f5053223fc47e8a95146a4ec45439683057629f2359ca6105322a22312c78305322a2451a8a8b034e12c4a1e42e194d20a6454942ab875e4a52090c16f0eba0484b4b82e102421894155875d2bbe0a644e5431583065232170c1210c4a0a643ae95df0556305457c816f2886227460b8c0f0d1e1d9428387370bde03d4b51835717b2048c11982e1067212d43c181a313ba27641b585fb2d320c5456a8183282230242718a21229a1acc8a44ad581421dcc3b880b70172102404692f501d6035c24243158a220dac5fb8619013210b42ce8f33110e206c3d7831501e603e41568bef1771227614c8c0f096a1e0c0d1834d09ce2a1c2958bd91116222443888b7113a3024455843708862eac6004ad38566521c522c18d05dd272e4ee89d92d9504864e581210c4a0a6407a89db13c2277c9d881af0ac2158c0744a2dace213024e5c1210c4a0a6407a875d2bbe27844ef93b12d82189414c875d2bbe048460c80f513be27849d8860b17f22bec4e591d71821272e14c81a30bf61df454384b3287a2f6c60182bb2d050486b67812084f3181c121824506ae0204b5b417ba24641fc12690368243189414c81212c7e05ec4f289e32d962bf20bdc27901ea18941b58299024258fc0bd80ef012623960d795ad02c509e607a862506d60a64090963f0a1205ee3bc860b0eba2bc449389292762475c57b81ab02f609e4443969284f324a449393b10cfa182c57885170bf6539c44d8ae70dda0aec4728af482f71a6434d8af315b60adcb4141218eba475c07a816f0c4a0a64b1f8ad30c161dac0908bf513a62754a1493b1145a304c0a0817b05c2272c5eb417b8a2e) (ReplayFast.packedGroup 6 0x2f2473a812d0ed65904023806f0a06115c02c964589421302b20cbc9024258cab1fc1ff219d58ce8b491710782458ab17c3b522c958b687881fb211d471ea4686bd0d7e471a00ac015003a01ba500c02100dd129e2538a011225129e253890b095e27e2253c4b5094e240a979d18b23524bc61d59198a28f4bc48a392f304aa3d52a76c5972283160c2df4f9da62e45047ce825521694b86970962c9f57431ca768faaac5b09c478c82571e7109c61378270a52f4a5c93383b924ed4a5e1e283ad252d005e00b801f00dd58ae1d683c5077e4a5ab05c5970c31581e1d583c124894f9608d93e506f957e60c684d89f4f051c072800b01112bd67d38af4ab8b0d74a40554b86062ad28a0d317228154260db9288a9bb06ac47f41ef8b3a07ba313c62729c130062548c00a8cb2edc17d8a8ea84b03e407d8bc2853f0a7c14e82a917354f7e3c393df0c552c8e5918b44a84329542548b56a7d31674ae25317a62e095ca1253179e42097481b4e939d2641d498b8e889d274fa498b81fb1d254fa676081fd21cd4c5e10982072051451e978825725e509c612e827120613e9ea10903904ba3c8a57ad1471f4e09548604ae995d22bd2313d3e90c4d409e81394029ab335642178433169944960d49508a04f4fa4a6e4e9180ea5192745cf75210209548924e75aa9602d23d5c0550f5527f648789fd0952285210fc2131d15085e10b821f1d0e39d41048e7a843f087c10a81fb1d21087e98b8ebe842f085c10f82070426409aafbc2072039085e10b901f041641ca10bc21703fa4392af5c5750ade431aaf3c5710aee15f494355e58b3a07c298bc1ff1d19464e98b857b0afa464aae8d10704ae46eaae5ceb1042a39e2ad1c6470cdd55cea14912d052e0a8c170512d885a44b4590c29916414d969b291892ae63a9a9b2d3652ae60eac7545365a6ca3aaaac2ceb31cf2095c74a513fa27e4642ab9c3b70786461aab7d56f079a0efc753556f9d560f1c8c4554da3323ab41de91b8aa9750142fa812d2a5e54c62048ed4aa5f165c2bf85be853f303c14f8b7c96472d8c1508b22929f253ca9789dd053e25c2a97c2a9053a260a4a7c95f128a0a844a7510ba21646041299054aa531ffc2604b1d963a3ac475483af1d4d2c7658e83bd0792461a575c33d15d5239647284ab09622d52747d5292a5e3a3c741552f840e084c8115529a1be41ac0fe8eba9d1f07ec7475517a3e23aec1e49216aa0b541425884b314ad541652984b716c93b16a828ecb1d8a0f047645505aa0a0f3c1e49238aa0b48f41e19252a9db09548a7542184ae5082a5bc289139552be8d48ead0786462aa43cfc3021e41ba383c1c90e0d04b60969404a87315dc0e7540b8aea425257acaf515ed3a5e74b82571cf550163b2875d21131a3c84453db8b722f229b2c3b123294cee8b1916507623a8a8c7d64104c63e74130964097a341341378f4e978b53b45e2919b075a463a5e2c3b9078a461a346cbd11789162e346858aa6173ac41e3918ea5f341548858257238944fe8808257208d3b6e824825722052fbe8d7910504ae41325f1cbd7293e463c1d5919a97af46248ca83af23592f4696f910d04a6415a40fd33b103d2f1687f918304ae41125d2c78927de501257ac34117ad2bae0918cf495c32b845484ae3a7b6130253ed40914ef0f041da91ee8d8f1b1c57149a5a8462e6a422c8210ff651a240fcba515e91ea61a3833b15d51b1e1828a308cf70be41828a7687e706b40d4890a851b4d945e8830514e908a676d89a4825f049427194d8825b04b404f85f50eca1d7489f8229044629f4341812f004e51141ab96a0825f1d742fa822914fa1a0c89f876b0dbe128c09682232bae168430b806d00d6018c04f95a50bee140caef85e10e0a1d942fd93812cf6581c98593750d1656b40d0812f010608e4283840f0e760fcc1cf847108ae0ce425d82d5055a0a3433d86c70b5257545478bff176e2fd434e92f88d8f2a445fb8bb9180216a45e2964c8cf717ec15387a90f160d9433d8b03085a2f045f18c270d8e307a3d4d48f18822f3c5f5881f189519ee1ec88451092202c446867b0f1614ba33dd48f09273104a578bce851b0a3424985a9ac5e10ccaf344938bf64f8c2d493fd274e2c0c2718493105916a6a478c41185a0e9c8b2428d9e9e41348d591b11fca469c2bd8147120d08a6096913f00da5694281876b1792048433d839b0732009c8a682290d16103cb1094ec845317ec2f0875d2bbe140c2fa812d0c2e44fc5e481210cf61dacad2806d004e45342d4839b073a027c3b28093081602bc26a933b0d1e131c2b0802b004e2f24090861700c61d943b8875d0bf61dacaee833906ae5114162813f051a0b5407980dd045116a6a1c89dd0b4a2fba114c2290b52500c416882f0f8a22b408b8c3329b916a61cc8a23293e16a233dd13f1792048409686172b4a17dc2fa85030ed64e0433d930b0d161ea458c84c123525234521530b80da027cad287730eca1dc43b5808d015e4bd4a5b80d70cc544fe096809f2b4a185c2fb85f50a061d74aef85cd0bc21d942fd876b2b8202d405c831515fe1024201840b011a02440d084db1daa168453e86830dbe5774251833906ae557ca22949903c204bc5f78229054e285c4d089f12c8a24425f7c9c911fe2774b4289d484534f8c50b893b141a)) (q (ReplayFast.packedGroup 6 0xeac6ef4b0787c221346878d6b1cb2228c1fd84031072377c65b85792b6121f628b85130a22309443e803b086a128c1f08ca3155622042888513189a0ffc5ae839b0a2e30941f68a0709d605cc5838c4f26a62f1c17f885100c6321ca729493180e44d45864c87880602d21ffc06707fd2c1e28885130a2e4fdc6124881ad3221fe050842a90fb00ec25d84358a2a144c2888c39115e2ff428b8c1b09460f843a98173086a30f455083050a062ec44288c3f00c60d2ca498b06886b144c2888515275230e21ffc30710a100ee1fc803b07fe37942008435193d2186b4c842a90a31d4c0b9817d0e924c5201dc45508da21342bc840110a235ac4518839264e4ce401d8c8690a30ffc2008cab1c6e09bc68e44e98a2e144c28884e889d71664353856689d312e4612443584de34221f0c4e9086a21341f083c1076a372c6fe8d0f1bd513a621a83c1076a11a46e54435909a0f841e0843510a213ac2748d0f079638b2428c3cb1ba913ae21a83e1109a0f2c71683f91c2235ac981887c89d30f2c71f4435879621341f083c11baa187428b851108ba38fc274843510fd0f861f083e9878234c21f0c84d0a2614441e583e1081210141fd83e9196238fc708886110a2228c44184eb1ad6051c716846519c90fa642685130a2211c422b83e910ce35ac6558e311c1a3384430814710a2220c27543e98a2e144c28a8511109e220465383e307d201c464994a11c8210a43a38c250972306a440c881109e144c28888611c2a366c66d43e18796213428985111c920f8465d8db710c238641fc8e5308e2115c6758e37028e38ec6b54db7879639246db884c87c30f2c724884d07c236de42888a31ad6115c71b43e1880e394c1fe8e190796392442685170a260f842a2847108ae33ac71b8db719e521ae43588b887d3145c28980750b960fa26f7c7912bc5328e1d18ca29b6f219445a938b1b6d37ae22b8df49947328c42648618a2e144c4304dc981860b746f84d6b8a261454323843a9947328c6b583c1075638026b5cca31bbe34c61da8dca9a1f144c28a864709d2560c21d44e98a2614442744cef80fa00b265fc0af00ed328e6518d090afe37941318d6a99470eac65f8d0f008233bc1378ca299df144c2888391106e20e441f888310fa37bc2008dfd09d31c2c2744cbf8afe381243ec5170a2617241f04863842a56ca430c07307c521364268e091bd521364318cbf1a6233bc43e8e5f0a2e144c28896c307fa38742e483e1109a10d643084349b1b15dcad948639a6233bc6c688631b9138eeac184ea9b9334c4677887d1cbe145c28896c69b1b144c28888a31106363471d845d1cae366e0a384ea9b1b144c28a80c5087921f628b85130a22102465f840507f6395c70e814700e613ac1f1883f10f934c67048deb1a62397c2048cbf2d7e3632698ce091bd634c470e85170a2617241f0885111465b2443e851108ee119472b8e3b09d2310c3888d9b058e3722b64c5170a2620fc1f083e30b9201cc72f8409197d033e067802cad831e6c2984d319c1237acb608e5f07fa34c465f56c7886a5b0e3108d8c9a6309bc69856c19c120fec6f556bf84c234c2704c3ab1c115af632782ae87cf17241f355d98f0e14b241ac1ad10694b8e1b886a50ee944c6306965ca25712dcb244e998b6616b42b34e87a5c607d2740d12b22620ef474c4e7f9efa3e241d78fa4908f39fc42395d89cff3a1c73f83af1d01531e355849e85230c94a6340a38c1a4c340518290ad77154c2a585c0960b0e9c615465d874e2c1232cc65d0cb21dd2329c6a70eea197425040a38146091a328c6530ca21dd2b5bc34925ed5ac63ca933e9b630d2c0974dad9b6236b40cf569d8f1606b4141882d11861a64b4e56af8afe16eab51c6a10d3e159ab50c79926995a5e3ca93cb0d3e19cc36e46db8d4612ec36d449581f612bc24a56938f1a1cdab48c30526910d7e1af9480ac7f1a8c24f530ba6163ab48dc83c923154c2e98583d1078a3a9a5e4d63f17920854104901cad1b17441fb568bab3616eab44d67b0b85535e8b9870b22e94f16a6b802d278a016c14a50e583f2083487256838ac2158ca4d802cacff0e6c1cc855d0a9e17e4206567b844a166c2dd566b8a92154c2fc563fa2e258fc82156698b9e17e2a67c2a90bfa10bc31647f98eb21d8c556431b8eca1d6431d423781ba4ef20bbc299067608cc3c485ff063608dc0b88177299d0c6e3fc87f7103a20a418d816d280514ee29d8490acc71e5c31f565d8b721e5431e56558afa039e062951481c3039c00280e0aaaf165caab4ac1867e2b02b20c30105ea29d2b0fcac316960d1459b540989ca301a591cc4b18b213945894ac996ba2d9c2728ac8853f0a7c5915203a81229f653e91f70756480a483c57b120d4f8614d93e0a28f3ca48a353e98bae4fa2af5c57d2bd5502e2f0940a97771e045dd54058d52587a9f8c2ff27e1435e3579668883b145c20e4e75aa3245cc821826f1e8d2f2686b81fb20a92f16a0282b78a0639d415b812d29de54bc5e481210ed6590417e965500b601bc0238bc4acab238c17880430d1559063b287710eba45b48219171163254140ff90cf2976238215bc503025a54bcb208e7529de0adab26c2cf0e620b5215bd52f179217343b5801705fa23142609669265a0adc2ce85f70acd54be318952eac83) (q (ReplayFast.packedGroup 6 0x19943a9851702e605f43a48515097211bc25f8c2117e62a5c1828ca72cdd04ee01d8c7308ea2f7c0bf4137827604da18cc04319dd05fe1f485170a2201344f689eb0a2a30742898c25007605fc639846308ea113ca59417f8946144402685170a2a307401d86650ea605cc0be8749153605fc617846f2a1a329c6498bbe82ff144402685170a2a12ec60e4179a9461c5a026c3e1009a13cca53404d87c21d6c01d851302f21ac40bf83190f361e7c22f8aa1009a232c228844521ae088c2e1445f89722a8218cc5110a2605e40bf8515187200ec555830505fe301c5e3932d05920a160da838882ff0a140bc83e10a26144418c845f189e1e4c3c78c0702fe312a22fc31902f21b0c4648833117e202c14283e10eb2144c0b9817d0a221d3c603845f0f091d3e1f085130a221e742f28c4a863305e436188c1116e0a141f0803b0cca1d3c289817d0e9214443aa8c4b06321e4c627940f0e2a0d3458647558f1e1e746278755180d1b0e01d86650ea61d2436283cb0d851d563ac88bf1182202c45b871508bf0ce41a5833f161a2f948ae96ab055a56645e3431982f21ac41f0803b0c3616943d08727014239645ae85810b750a160bc83e10eaa144c0b985150f361e7c4fc8bfd187605fc2d282a70c4d013625c846308ea013424e417f807619943a981730e92187431087d882f30f840bf879f02f229ca0bfc3e108be1d7401d85130a2228245038c4d0daa31fc0508b5d17621fba0bccbb50eaa1d3c289817902fe1e5c3cd879118aa302c6288aaf05ee0c045e58b61265a435c6b882ad03a2077c5f48b99067e0c6415088210ff60a12539c3e114e62ed628985150a2230e43cb8c3c94e727e41f087610eba1d6401d85130a1e144462686d5263236cc1e58dae93f312e462d48cb91960c1417c8a7291972a3417f8bb488bf19f401d43e1919632c401d845f08d60f82465c03b0cfa475c65889f90a2614441f48cb7140e282401d9581085606541f685670d56232ca6343e987d200ea65bc03b0cfa475c4fc8cb70a22144c5038a092b02109265bc03b0b1232da4fcccb107d6110c4fc4cb78b0a1032658ccb123ae144c288851518720fac28985110a2a2bb461c4cb1a3ae1454288851309e630e2550c5130a2a2ff41828aa0994f0f0c1db8dca8fb30a0c3ec86c287d316241f44ca3a91e303a649c2ff2cdd0fa62c083e896bb184c21543e987d22d7263fc03b0b121604228c4511baa0f2c6ef445187820efc721404d830a14ca01dc03b08a201342778bde826f04dc0164451809a00ec65185170a2a14442288c1d13d627b463f84f30886113e35586fb089e159c1f884d498ff00ec288851708a2145460e94b30099113e22786a7093131ce6398dd5075637e2639c3b3077e372a426c75d0c161b7cb4c4451809a0fac5ed4445888a37541e18c7e888b0f341df8c7287c3126c24c81950ed610aa026cca30076111464985130a22145461c9321178e145c61283e1009a3134228848109060fe421285130a22313428b8c250c165a6455584b71c851146289851101ba2aac17f8450809b00ec22285130a2214546498c390d4612745038517184a28244268ca7196201341fc8480809b01341f781049963144c2888515192630e428b8c25088a00ec351849d032a1fbc655c75d0dbd329e2888c930a260efc222803b0a2a30e45559321178e2f9c60382f71b41213664985130a22111401d851518721a8c24e86b1140e145c6128a09109a38b43238d6b10ce219442788b5194e37542bc866c994f145c28983a5020a01c41f783e31c21327ea42838088a312dc2284445888a324e01d8c5b89fa2f7e0db8532888b14442898a070a2e309428a8c39073a328c5ef842b088a56025efc5110a26281c28b8c250a2a30e401d8ca3032a531c24f876b0d4e10945d8c3ed0acd2c1e21284270ed606542504aed884a109c3b2949c93f3135426b87652949112609e943a886b13d46de403b886a00ec28b85130a22112461284270a22144c28b80a11849112601d8449088613cc26b84d5031a1d8c250487d8e32178420844498a2a144421a803b0a2e307465184250a2a14444fc8517183a144c61c89fb0eca56042248aec886b12fc27e84b9086a00ecabe803b0e8e22bc25c84a307c21d4c28b81730a2a30845ef8bf3152e0c145d8833f0a06308a37dc6fb0dfe159a428c60b0fdd0ffe2bd870f2b4500ee28b85150a2221f41f583ff183a00ec25f8c20807700ec1f08c5b1c9e21f41f5851507fe145c2888c1d115e2fcc2518b071c662a5c22b83051bbe0f0c4284c5b8a2e14541ff887d07d60f8401d8c93193e30842888c1d115e2fcc2518ca3109a1d4c287817318b6308c54b830510a22ec41e1870d1bb60fec7294c9f8a2a144428b93a91839324e28a85110a2e21f41f583ff183a00ec1f08ca3109a12fc28a85170a2230744578bf309461d4c28781731842316c54b8c23060a1c3c5d843ff89720ffc43e83eb0a2e144425d8c2e87ff21f401d83e107fe393c1f08443160e38ca1ffcca310fa12e401d83e107fd321e3c796b287ff14441f5851707360fc44f584eb0946110c54d83ff169a4d4c5df82ff10a2114403180dd090a0ff405a4c5b98b61e4437b81892d665a2a228c75302e605f43a4845090fb00ec21a84b900760f8443e8e4f160e38cc22b8b5d9c02) (ReplayFast.packedGroup 6 0x236246ec39b0862431246cc4ff13aa1f544948e0513a2138415589710bfe0a6c9ef44ff8faa24a4382850509fd1f5670682ab12e20dac6ec89e11c621de471f914b13aa1f5446e88d9103a2f3246ec5130a2e2744abf89c88fab3854706839d073626b422489d1024a37644f087791c620aac4b8836b1c7e144c46e91350faa264489d89cc93230e7447fc7ff132203e447f4e0d87360e743778e0ca29738fc6ec89e10ef238c4155897106d60e6c1ce8511034e139c70c852b110e223c44f94e71c1938fe1558971073617ec30284251391376689a8dd913aa1df471f89d11c32395c4e682ab12e20dac468913b81f623fa89ac2ab12e20e6c04c90c597b6272271fce57139a37644ea84e70efa0aac4b8836b07320e6c1ce844909e626b426a94b502461d940c787ef13920264344847d11fe128c9834dd9897e13f472448258736343a155c2ab192609cc4f28e3f1bb220944ee80ab1392153c2ae839b06c617e42f290c49c7f37641558c9304e6279441289dd0ef624a42a7855d07320e6c1ce844913a213942fc85e50822021ca548e15834623fa6eccc93055609cc4f2834d125120961558c9304e62794494834d19260aac139892918e627540d393b9046227941cc839b073a3764a308825111226b43e6844913a24b6ca4185e12c5137661398c7313aa02ac0b74c738c1a31ca20fce371c7e2502155d4ef1c2a141c64989290a06275487280ab1392049427181a70bc2145c1cc839d085a38642948887112644d42fa89dd0bfa1e1caea82ab24fa376493684c9083e0e9c44d87d5139a1a4cb5a42ab885a138c155513589c60e6c95750e587320e6c283840ca18b491c927841924a9424e5d889209eab0e7407c80fb1e632674788c7ff13f5397e2f294ac9cb3396450d8787144539663c08783142d395e25d8e329cab0e641ce80ef08fd38fe71f8a1e9ca7285c2718a0c9c9f16fc76a4e4987320e74344847c9c8f24843ff892e9c87060c3ac838a9c7f138c5094293804e15743b286f9048e0a4a71dc5fd280138de71b84e509ce282271bc93709c224ca719c6a32c7538c61ce869b0d3226443ff89cc9c5b1994712c0ef0909387628489289c3312cc47f44bd8d4612f4b1d4e1593a210d61cd839d0869384627d8e048157185c0554e0d935a1bb422489d081570e6c05587ee82d3024c0b4485187362142704c5b90db91d06704874121893826129826d2295381609994b49c0306b419f92da89ff5164b3f41b1897213fa0b2c1b106b605923fac1ab26021fd49f84df99bf23c9a6ffd13b210137f6b0182d89bf3590c7904df59ae2091a6f5c50709091c8639487210ee937962c28db29bc70acc3a742f385660bca698c4e7034e4e52556c78d1559349e69396271a6108166f181f90409378e79882111e21377e5f3961a9bbb06dcb314ddb8b9a173c3ba4dcb9b96586a6eac4b501f20bfca834dcb8242345a6dbc28728ee39026d9d3810ace174c1494dafa8f206bc0cf80b701164bfa6d0c5cd0ba64ffa6cdc2a3054e2d8a600d08104c23dd2308ca911802303a11ec23d0c224ffa6c1c69d01f64cf4a1a4ba78d462e9a2b5d5e72bd6424c2b590908cff19cc33f85669afb35f431196189afb49dc31092869ad7098c90c4d69a85a4b5a6aec759066901363ca804c9aab0a5498680f52d5934862e98d20840b08147934d498c920ac2698cd27203e08148394d2784224392692c75b0ed618f2690ce41048601fc14a4d1d895e03ec99e84949a2f027c14a4d0f81422142684c5d32abd341e2fa878f27a522f619c88bd04be56ea45ec8bd20ae09ac7aa4d058d5e3492677c701066d13fe27f87910a6933ae2d996a299d315542a685ba99cb0114670c05b19b7088c0374cbb8f7e038265bc1df052932d627294a8995f32ec3a48cb7195e54946aa8cb50812391a65bccdb1aaa548c65b8e4699b7093c6be4cbb9a0a348265bc26f1a4132d61288d7c99633e241d58f7c994f1474a384c9d8aaa15342e04c93813e0472455c443115531fe32d82c498e7027caac8c558f3651bc205863a98a317949ef4c4f84d21c6261ec647018a548261dc31f058930861118f3305292ae65d58ab8819f01140674c1b86d203e43ea4bfd8efe04942728cf497e71e649b64be98dfa5a3a5f2c6f926f12f2eb359340978f178439c4bb58f2606d41a9838a97630d6c9c1489d848201fc44e4b9983f607f4751421f843e433a5aec4b30a5d2c3614c8be29557031cb5e4aa1818e345a0e9c29d03a529ce91e9239076a48da4fcc5b10b6e159a4f5d623033d2306207968d082d22fe2ac85510b752296544842f15211f662f2945286070c0cb0047ab95720c0460a479f8aa6152c2de47558aa6152c2dd41b38a0a06ca3a9c5b9282503fe1b880ff2cf21d3e35282ee8e931d246f18d6904d209444528c9c83b3156c6ae41d783b21f6c00487e503ad1d266b495231a92092c68346c38f2a18ea34bc60522a1074e17a81d3219d113e2278d268d0b06fc3d5445f84463972227c44f1b06098465a84091bba38941d58dfe88a315ec67495a2889f39541318d82888b1df434b43e98c8e11021f0c4e7034e4d720bfc18526a905f6351849882e71a1433a856682770dcc30a8774809b4ec431e403b8a2a144c28b804d027600ec2748c1a807705fc27888af0276128c0bf804d0076)))) (q (q (ReplayFast.packedGroup 6 0xd2c8ee91e12396479c831854323c512ae4d684a31c9212b42558914939315842a7855d0aae12944e449dd8f161dfc50f49d192fe0a8450b49ad935a12944d689dd13a126b627e89dd135a27ea6ecc7131a531bbc37689b49a270f2c9374ce586ca0dac155897e99b709148a34bf18f120a843164a0189ba28224f2c5fd0bfe27b4055897e93bb13f44eac4a31c66275425984b7143527562518e33121a12c448a49d18ac2153c2ae8557139127362848507128127262598902935b12b448649638bfe27c2450c9b1089227da412c6ed0efe1c5a409d4cd17e11cbe397826b04a63d02397cf2304b240e2327d4272ba241422d5c223019515d61588509073216ac847864f218215d41ce90b9018e41bc15881d708f23f0c4b19339106e20f405d87c12a722aaa327c5ab213a0e6c85482b109be1994156854f0aba178439785f908f213f416790af104a0ce420c89f513da24b40d384448b57075c15884df055a153c013855d07320e742d58479059e0ce432785f9081613f44128733048a0aac409826105463d947be8f091f420c14b2a4813873646648d191a9274e10644f647338e663d0413091068e67092c12a8f508c9f0ce426f80270aba0e6c5ed84fd0c9e098cae89199234646a4122841913da4e9c155464f87324b1c94183ab254916ae158872f0e66228412f826d23750ac640982b107320e6c939927f073a49ec4d6926b03ae00842ab8c4310da11fc3d8880913922aac87882db05f20aac0fa42b1804e15741cd839d0b5642a485c90bd018e193c262844110da219c404884f056254cc1888247207116ae3d382cd0b56097c8db89d5073a46cc2a1c0410afa150a2d5c0410afa0e6c1ce92570b56492a409c39920de47cc2be80411025075e4e681d707320e7483791f3243a48a42be864f0cda22ec3f1830b03ee27924e6c6890732075c99481d7073a487432780c720de0e648f9857d23fe24a4013838f140207dc111966521c245b43ed859504964cc488b4963873200fc01e908e914345f4131826124be102c7ba481387320e6c1ce91f3243a482c2a192228f4f0e641ce847e8b57496c2a1cd291885075e0eb85430b23164410682012049164682881fb21a5159670c88c48a87075c0fb839b278602ac15582a30602468c8cc8901083246a2185c57d2cc9075e0eb859112520e7482891b3233215f41d7966523721f6c05d8aab05b60b7486982230ac9075e013855d073a16ac0eb82ab0616091440980bb155642e4125914283af16ac2c8892900420064153829903ae1e9c4508cdb0a8522862c885ab0532075c3d389290042006484e83af19b642fa0ebc39d03ae42e46ec909c83af15f402081d72cc91e9e1ce902521f215f45558d132cc916ae010855705b60b743d382ab054e16ac4af81f3277d1e9e013855d25ce0914812824b219916ae16e859112c624a41ce82f7054e0ddc2d5822321f6409487c90e92caa0b347e745ab93ba150e013855d073a15f412596650fb61f7405d87a70a864b448a280c70c9e22822a1c0270aba0e741d785ab253644dc2a180c71143091c18882b08b2324a40108027071e0e642ab839d24d649ec84780c70c9e26b44e682db05ba43c42b281f50446462c155928104960a9c2c88571225e16ac99888a0939b0e644d6908f073a49ec93589291556200c42987a7102a1f5418590f113ca088c940918b0b2215c415385aa935b0e644d6908e92c70e644e6896313a215949e182db05560a8c70e8ce5231538761ce91b299cb15e43248ce493a3258c3248399073a58b42bc89d105ba07ec85c8ce59556202445d866c93a3409410690d292c727343248665055a258c37082d51c3a27442bc8ce5204a38b6a88966499cb339449449d192520e644e84e1d855a074416e89491c331a9417649cd939a24a41cc839d03ee3864935927b2502088c87882dd1bb337645554e1983ee273432489290af2386433688b5117602ec3f18aab05ba59948128223217d38660fb8929073a4a6c85c92d10082088c0e790f90fb60b743f287d4939b19244e64e1593ba423a4e6c9cd075e4e2c84e88bb0fc655d2706c3992651376640188530fa9349e0438ed2979304c41974a018a9e155c2e049cd8732273493549e59252006450049e1a88e0eac1e092a293bb42741d790be93ab0e6c8d149d199ca43c24e6c3b524e9272602a859503ba0b7416591d2935b08348c549918efa23424b8c77d0ad124a61cc8b9091ff0ce41bb8bf302d923764aa83a712a11d4e352875291b31d8c3ac86de8fab1654987452d93521ffc50244cb9a4e2f22246c0270aba09149eb416d891a27541cd8bdb139210b415589710132181470c851102da27941b5839d086a132c27f89d11252138c0d38529110e215c3d78423074e23fc4e644ff886a009c1cc850d01262302265c16d13ca10d44e8811f024a04ac49489ad0a1a0d640b3448d82da140c4f2416f8bea43920b6c16f02da1784769416f8faa024c494416d89fe27543be87d512523834155897106d638fc0b788d91c0a274427088dd1c62278472b89cd13221c4c46a888f104e14b4293816d091a132a4c8c8d90faa24a41cc839d1c5923763be851107320e7444f889b111e233c29387130946199423e48d98faa38720b7c8d913ba13fc4ea882502dd23663ea89290a1213fc4ea88dd29ba) (ReplayFast.packedGroup 6 0x12ac06f804f09ce1df40d3852b11121f34063806512121bb409280511b6204bc0b68339050901461a684ab0efa069c028856880cb0e641cd839d089213cc47d8485068a048c06e814e80a3021c25584e70efa069c2958889116e0e641cd814510f9013e0638399073a013c08b88ec809f031c1cc839d009e045c49e404f8356037c3be80c70a421444255839907360e7402787c30f8a21bc44596090a56137c24280ef0a8638dc22494b509aa2bb4492818d0ec624b4a7384a108361254497404f81be031c1cc839d009e1ffc02881170a4212ac49780fb2a0e018c260892880a3037c2a780270aba0c14155816d1762247caef879d050a24ec1a78925049217e4119829b0bca4432027c04f05fe424c114404f83561df42558399073a014424284df0a56222c461804f1baa1424490405189560374077811901f22482027c1ab0efa1444255838f07320e74406804f00ca049c07c869b27e2592417181190d8a070c061856d0416164c02880dd00624c8c24287bb09be1f9405d88950a56562c0b488870c02539a093c399073a248408bc0ef0a121212032c64b0cce1b12027c80d095606ac1cc839d009e046407c892101de403c1d89010809f12ac0d5877d0a220e3c1cc839d01ba00c424284df0a56221c449804f018203943dd80bb024e045c095812902d223a403287a282d31a6c9f88d490d89049e1c7839b073a112427b892511ce24840938ab105c5013e43b84df006212ac1cd839d2736045c22484f7124a150c49094e70d924fc460d82e304fe163c061804f0416076c07287bf0fd9045e2558399073a2664b2483bd079249a206fc2b1139a0e6c1ce80df024a048c50984491389037e2558919035628ac3c182b109be14ac44588c3101a1f140638399073a045c06e80df27560d9c24487ff13520bfc9f88dd52256168c0b48649077a0f2433792691bc222d21b3c5210981045e25581ab0f06137c29588890f9a222c3e283670232045ca6c82ff00c60ce44d4892908da0b4c159834113890ac648c8367145606ac063852109560e641ce847d090a037407789410562222c3e2811905fe54a44d44367873a03ec07c852c85631e0c0d5851109560e641cd839d120a5824509873d296a13544e28aed023e06343b186e706ce27d4206840f094210c46848a05144e03ec34c93b9083a262a063c3990736031c28481658126103a063c0c714561e0c48c81ab0cca12ac2a780270aba25040b284df08d614ac44588c302d20c14155816d048a0ac4a7985f882cb05940b694f32cfd05a63c184ab073a05a20b2c783035612ac1ce830502ca05a63628e5b0d3614b20b2c4ab118e23244478833120a0e0439e833d1389031e063816502d20f82326c5a5134115d61ce89550ffe25222a1c39d0d321a6c723444586720e2a1f0c665088a0f8223cc32f1c860cc2222c77d0a421444255839b073a139c71b88ed127a1124a5a84d50356249408f818d031e1d8c373876506ce1fbc250892d125e03ec34c841d123e0aaca24830519a910763028bae87c31df425580270aba0e6c1ce8445055605b412283e1069a1d042a188ed0bc211240d589330a561bb420e43e187320e6c1ce83e10dce1bbc37686e909aa26d4507893312120d3c4eb80df2476493492c93cf08811116255839b073a06b41a493c126ba222444986e70dda22dc41984d508f224220b4c6650956137c23585750c9a06b41a48169088a4e9c164826320c1193625584df004e1574155816d048a0ac4205872f09e60f84745834f1a510ac6255864e82cb031c332850902c905a60d683492102111413193a682cb03743be84ab07320e6c702816509c2283c48481ab02d20d24a248305105a20ac46188b7081a1b142f0874b0e29059606e84ab02ca4f040b4c16d06b605a20b2ce050efa222444988b710660ac40d5847902da0d6c0b281311bb217946948717068651ac4de4479869251244128a0e8563381448486ed0e2e0d0c1a488fb02da04c40b240c78562031c07784791c0a1df433280270aba19342708a0f121206ac3898305055605b44bd835b02ca04c44da8233048a3f52389c4ab073a543cb6989f70ffe2662326c4ab004e1574806835506b6091c7e2816d1fb6092c9d344799c0a1df433284ab004e15741a18349055605b41228165026226d447d86ed09c206ac7ed852b04b610764078888856312ac013855d08d611e42ba8fc31fe20b24805834904a60aac1228fd8818f1994290839d056211cc20e833905921c4c20f90171fe6031c1f086ed100e19321f0c4ab07c24d740d588ec8e271df4255839b073a52d426a818d0ec61b9c25082ef07c224bc49088ed127a03ec34c82ff03563e3a20ec77d0a420e6c1ce8713200e40146699009201a139c71b88ed296a13540d5811f031a063c3b186e70eca12843f7892f083a24b2389c77d0cca148425587a7083e0d34476893303561bb42958889116e1c4c1338fea8f4f0e6c1ce8449296a13540c18759135a0cfc3d349ad924a0d2c3d3c38b02d9150e1a6834312490ac629084ab07360e7415887a705960b348ec91cf09ce38dc1a18449124912ae1ce84a3135a12acb1d849b0eb6061429a89d4895726b42518e55135a128c4e484ab13f606e40b6855d0aae153c2b0890307320e6c1ce892f08fa11fc7248a030d1e0b341658305140a)) (q (ReplayFast.packedGroup 6 0x181421893d928fa221c44987f7106651a412d940281bf013c3528097083a0c040d48365073a0e6c2248de305662b4c079818d032a386417181df01be15944ee835f0fde0a04091435f809e378c0c682b3004e157427f4123895627a44f688d11259037e02786a5083a06a4180809705c64d1c02782b31c32077c3528ad3073a1ffc0d4839b08920c4425589dd01be25ec50480c706bd037e02786a515a60acc70c81df1bc60634079839d073611243ff80df0352048c4bf8a1f050224dc14c85428503009c2ae82808247013c3528ad313ba378c07981a906ca0e741cd8449095623442b4852b09be048c20f4569809e0acc70c81df1bc606344498833004e1574122832f06720d549fe8299123d0b8e02782b31c32378c07986a515a60e741b283750736112418884ab05c6255c4b2877f0dda15a44ad88d109c2246c1aa82d1069219949ae45698a9e0e642ab801918e655547274565809e1a949a3428186aa0a022a1c365024a33f2140c245065d025e140841d05ee025c4ce852d836e013c293c4bf2cc5025e140841d05ee06a41808097129213244d080ab132a145e217878916ba224c4198c932aee248228ac6f906ae141c1c24511809e12ac34986a32be2265a264d131009d0a0620e82f70602025c02780191bc60acc70c81df2aaa2bfa04bc04f092a1a94569804f092a1a9404b84c905021e544288515013214444a84515809e1e544a285118b72142e34486dc89ef16e45864281850213da27fc765283513de02784950d4a03dc27b934712fd13de02786a501324d1c4f644c9809e009c4c580991bc60acc4fa818d09923862140c495009e009c14089831bc60acc04c818d1c3227c4264c3dd0eca52dc19b4281892a0e741cd8449050225ec27080f7028a25d421882a709564f0444688ad2af50a0604c82a10bfe0e741cd8449009e12ac6f182b3031a38640e880f713d213849e093a7110e0ce43fb832f04620a0224ac969013203dc4ca448d8d4a0bc2222cbe7009d10760b6834f17e6013a20dcbb502d90e3e18a8ee686bf0e6c1ce88a085c74f0c4a582b30ac90b4e1b5841c85630e744d887ff131908de3b1873a84532f1431d4145828a258c4ba416f873617ec2fe8425125905162fe86051305045e3be834927824e34a62404f822e12ac1588a1b02de08dc4c382ab06ea0514b02804f1189051608b82b1143608dc4c381450555013e08b82b1143608dc4c382ab06ea013c11481df178a345a11bc16f022e24540d584ab046e05b43c59149028a0a649d2416f822e013c1cd8bdb13e610c40b78a22846f53bc0274145822e013c1a382371279045e08b816f009d045e1ce82d30ffe0ac408b804f0736564458383e10f0610d425581452c12149c48484e309fe23b20a2c7830a2210d41cc839b073a222c44387c51daa018c171890911f20514488890106d216942fe92bf2562132444d42e3886a0e6c1ce8dd51332193495f92b1098a141c965420b86ba1cea08bc38f009e12ac1ce811713f61ffc4ce890d05fe082c72c8a17046e24dcb4f890d03460e743ff899d01f2013c2558399023203743478dea8417082c0d181a9126e0d7c0b6420b8736343c4f682ff01f210d4504851319ca082c40582e303a24efc4bf80990f5e04940958937091a26e2105c829041626e420d8237126d106eae2816d067a1e12105c20b126e57140b683470f09082e285835904150f86216843313e10f761cd8424871f1224169c04f0d1e0ac40278399073a141c260847c8563140c027427f90ca22d4ad142378a160e641ce868f1c49082e3c786f928e905a61ee814082cb43f4821825722e5053e0378ed4828b15842a7855d0aae0e7434c869b12061ffc47c4141a1fa410c12a8f46825f027c65b412987322f8a063c60528790196055931f129d013e0278065018e24dc284812387320e6c0b24117873a1a6434d8f3081bf145428989f6818f013c0638065143d031e0278065121a286c06f897f01ee27b404c8605018d03de1cd8bda81bf1de40d18f5509560e6c1ce80ab055627b41a5830501be145cb2d8831105220ac03187d1103622dc07b8a1713ca045c504844909e613544dc94b50ec6539c0c684a10d3227ea08bc4e50bca531207bc2ab069605041cd839d277208c405a945d010e26e4224841f27ea282206fc3052c29031e3bc81a31eaa33941cd839d018e282427994b509aa047c0c687630dce128496289fa818f1de40d18f5519ca0e7428986ed024a0604b07889f133a1a64788406589fa51bcb3f40518f3618ea027c05101be013c0638065022e0aac0b684ab09ce1df40d3852b110e206c0918a0f12f604a406e80f7179a26d207bc34f01ee26643fa82ad05a503de1a780f6825312ac273877d034e14ac44487cd024e26d41a780270aba0e249b6824503063572093c3452775048e25584e70efa069c29588890f9a0e641cd839d09e61214a5a84d501ba047c0c18759088a053a08bc4ab09ce1df40d3852b11121f341cc839b073a5a1c1828a0f089213cc4e082370909019625584e70efa069c29588931066222445b86ed024a01940b6834b28c6313c2b4406580ca0ce4273877d0956069c2958889116e1bb438c85e1024a349c2b4406586ea0aac09286ed0956139c3be81a70a56222445b80270aba0d3412285690e3209a412e90fe80a3) (q (ReplayFast.packedGroup 6 0x19402786b109561584015839907360e7471980f7058a1124063921d20de47cc2dc857d0082073c4ff8a0d0fbe1a2421c88a70cda48a207bc04f0d6212ac0eb80652399031e25580651c1900660638021003201bc03283991d6e03dc75c40df8c0a2dc2063c0df00ca0e641d883b723e1025e063809712be244403280210a9e0e642ab801900de16fc033814f1d6d025e0638021003201bc08480b50732019499d804f091a4f0c9dc860d0e9e4c7c3ca86a5073a1ffc1b88097028a1dd46d2816f876231c20a2c32b1a1218ea084c019004201bc57f40df80ca0e648f783c323f5031e02781450736037c50b858f085a031c3c5806509564524b02833b068e15a44de40df8212037a0a7ceb9075e3afa0a2c5b900ca04a61cc920281ef0eac75d40f39d2e3b0206fc0650956009c2ae906f01be0aac122933481bf037c488839d0ffe27fc07d84ab1252018c032804f0d4a06a408d87c501e620b44de833b27f20e8451340f38956019402786b103ae0acc8e640df895624a4027802100321d4c037409780ca0e648f78eb720ca083c46e4065812e013c032890d09560064079802100de037a032c0f702520514063806509560e641cd93a709be5b320a2c0c706720cec04b88fb02521be407b804f0f2a1a0cb5c4129812e246406381ad00ca12ac1cd8349269e4e9c21684e709c22f6c4968e1113d103de2a780f30aae16fc01083990032053a079c0c7012e03cc07b8129028a0d2448680c700ca12ac1cd81ad269e2f6c1f04145812e246207bc04f097a03cc0638065012e15842a7855d0aae03dc480890312320d240948911085e17f42f2957b204e22c40b8885c8253019402783990b722f8a079c0f3012e24442fa804f0b721e349ed8636821312fc02740f38a0613dc28180f3012e2432079c04f0f1a031c03284ab004e15740d6934f045a0ce41a380f3013e0a4c08482470d061ce42f09401270e05ba084c12d27fd03ce25580c70f1245244498833035a01949a78339009e1e34013855d048a03cc9eb86f90c0217fc3418bc7280103ce04b88fa818f14b40274065809e14b404b80f300ca23c414e88f480cb03cc04b806518e623c4154891080cb0dd4079806506f60de404b84ab0ac2153c2ae8557073a23c4480890d0436086417a842d07ae23e41d380c681e7013c04b82a70532244489888f4818f1ffc4814097812e04a42a783990aae393c04b8129009e031c3cb8c732bbe4f0c0b68517083d025e02780c70252025c5f3816d05ee03cc0a2810913410516013855d083a092408489bd1306013c07b89f1097a27fc1d38be702da0a64119910281e704a406381b726b6186c0278be702da0bdc06380f7097a1e5c28c84ab14be03cc3a586e725c6265c4ca849501f6216caf840f3809e2f9c0b6812901ee0e64079897505424d92079c0c7012e013c5f3816d03520bdc21780f70c3605143c482a701e602640bb82b127d6217c42b87fd106622a4a34940304b618aa079c2a701ee186c0a2896d0676409c2f285031315031e2558097009e031c0798543035610cc5f3816d05ee2634116c2a70a2103ce063861b0956025c027854f0aae0b6c352844502da1a240d4830101e6256c2df8575129610cc55686dd28fa25943ae8887067e1bbc1ee881b10ae4d3c9c8894f0c5e4faa079c0c7088a05b40d4804f02521a9404b839901e610cc2c98aad045a159427f88ff16391806abb891e8b27031c04b8129088a05b40d480f30b421596255843328fa22344568789004e15741239499054e4d3c316833b0bfe25b2079c44502da1e244dc89e509ee03cc2d0833b054e4fbc97b40f38c360e6411689d11639031e02780f30d4a1a24222816d018e0c0450b856512b5031e0d580f305b6025c25580270aba05b4180878b0b26257c2ba931f2722031c4a282472771164e0d5804f0d121a942b2839d0ffe27fc3c584ab004e15741cd82472932260c063858f97b627c22b2c7951c1103ce094804f073211140b682f701e6107a2a1c04f133a0bdc296cbe702d9145e57f848c89ff12ac9a782a112da262c377878909564d3c150861f272a380460684df12f6381448f44f7873610bc2198bdb13d904a600c802100de013c5f3816d03520bdc04b84ab004e15741cc82470a5a13dc09485a10446575c27f8a17137a260c19d823305324d3c88183ab220113feaeb804f17ce05b40d484ab054e13fc4b6897f067610cc9a744ff809e2f9c0b6839b073a17fc27f89b9133a05dc24686e70de2063450044ff895613fa288c33b269d13fe15381a90866055496f934e82530064010806f004e1574123804f17ce05b409482a705322684a4c898289ef013c00c802100de13262dc87952cba1dac285441f85ee0c044a4421f9732087a20ec04f004e077c246819528890f263238e2c86bf1654062868485c720543ee42818eca1cea091c3c92271042602785b9045d03ce76a85b91341037e25f8928812f0e741cd8449083a0bdc06f89990a260c044a4809703520d941b7804f0056008407b899501e6027c26489a10246267428c84bd036e04244cb819f01f64fac08f94aa8247107417b80df01ee26541808949012e03cc26489a10352145a079c949009e0e644b480f309ee2682079c0f7132a06a402784ab01e6267425e899701f64fac42c88710a224d1a079c2a10f12) (ReplayFast.packedGroup 6 0xbdc17c8912828b07240a9836502890de61f989d3035623f21b2c0dd16290d160e481c51c310cfe0e481c5038e0cc419787632cd90ade865902104ae43ba13cc02b038a071c1198343219506e604981d682ff15442ac85be82f307240e28d050ac615442af85591c32129a0b6d4fb142904f609e8939144a2ff4505413d8f12179449f8a11024a33d2096c9e3068626aa093cf2d1e2e07f4733402bab4a00aa08bc5510abe17e2015c16d024e25bc015811702f2128c09e812d1bde25f49fe84b10a46141c4188985104e1a040dc412d805604f42fa812d038e3e7209ec98102fe04f2116c5e1228d05fe0bc84a3005610cc6f7897c827b049c4b7813d123a2604abb882f115a05e408b802b025a05fc0e3850312fa3e7498b84b1094a1cac3988629130a25dc2d086da82f300ac0bc850312f905e609e891d022e05e40b6812712de4e9c9a784e3086610b44bc898125f625ca0dcc02b0bea1e3c0968413089e4e7c39b955d07b61b9437386f712d6507c4bc413d80560d840bf4117805604b4093896f038e0a9c79485f5130100ae096816d024e25bc0e481c50056045c1538981281e1a2ca2c897311e625f4b0682f70279045e08b8979005613ec099812d01de05460d78162822f00ac4c4812d0aa2157c2ac81c7022e13844be94592b5e26042fc89850b7617942d28faa822f2624093896f0efe05b40bc92f71062209c015817f28a6178408b835512d5045e4c486ed005604b4a0f83db0a12104a015c98902f205fc0b6812712de24741b1804f12f21394015897d23ae1e6c4c082a70fb100ae093896f123a05b44c4877f02fe0d8c0278979024a1394376817902a217840158a49022e235c4198381022623ca0a8c12d038e451a096c17902fe049c049812d02a2013c1b1412d8126247413c816d024e25bc281897d03721f3441593fd2aee0a8c4c089430f1e04b431d41b98126140c4be891d04f2021c0b6812712de520c4bc86f709f21a3c116873682f3049c4b781a911e505464c489790dda144c093896f0efe09e4043817f02da0d940e481bb038e06e42f185e70bca2604049891d06c604942728bfd062205440bc82a304a2098c3e787cb0f9a032c4a1902d2076230c43b882b0b4216e4200939b070226146878d890d7a1ad44b986030d8106e6093896f0efe021c0b68cb5037109e6043817f02da049c4b785e104f226243bf8093123a0d8c0d2804f196a25e213cc17f04f20d8448e4279824e25bc2fa8981054e05fc398872b0e46100c204840b0bc2021c0b681a52aee20c49f387d112fa520c4bc8b31023e063c15b814d0fde03744b984870bfa10c465c417f82da071c0eb817f0d1a0cfc1258278867f071c195d6d1210d075e0e381d704b60a4e78c824f2061096e12582611e71075e0e394d082ff05b42a8855f02fe17e438281d682db049c4b7833b069225ac0b6898882ff05fc0dcc093123905fe0e3840b0bea51bc4c4897d09ce45fc841824b224d04f61758966824f23cc5f3898504b60d741ad8989123a068c1498be7130a096c1ae89890ef204f44b586ef06b624740bf896711e60bfc0dc8127103a22dca2e871504ae0944821425b82fe259c4798be7130a0bfc0dc81c90aa2157c0e382d12902418c888868f04ae17e48f5417f8392071417682eb0eb605fa0dcc339027a25ac0e482d1059e1a3c4c4834501de2472093c1c90cca049c19c82d0824f049c48e866503920d6c07782d6824f19940e4812713120d741684127827a25ac12d88f303460cac06e81b9024e1f4446a82ab29e626020dcc4df09ce25f425f81b886571994158c1c905a90aae3bd8e5e84b7199447982ab09ce096a155c1a3130a04f44b581c905aa037409387cd05272224980825ba6fa25f209ec1c9038e0d3c23c404f827a013a116c50312fa1e343c78985130223cca7b8431294e25ca0ebc98902e31a3c0e482d082db07240e383572769053e3bf82a306fd051638e87430e3504a61d3885710de108c3a895f082330afc19b41098b36088c9cc40fd86660cbc07bc5db2a7903b625d963e818f1b3c36a877480cb15f42b7905480c32e440328061077e0eb476c40ab80321bf43808e98812f025c1dd83cd2529025e77283b31db901960308ecf07663b42030c3bb079a0f1c933404f8392071c38183368057139c38c4027820e1abcb1094ba804307840304019803200840138065073258cc1cc806522c60e748b581f7009e1ac436b917523260f248214021804200ac02740278042013c013802b854e14b2013c4ab00ca45b2010c0650252013c00c80c7012e01942558021004e15741cc855707360e742dc86d7134203b48f78e57097e27fc50b80fd074e27c4055898303ea436c07b848509be00ac2248245141a444c13b8109191624ecb50816c8213025c4d0836900ca12ac13b827b1916264420d8a26805703dc0278097018e1b5c2b0802b07bd03de02780190b72031c25f8a1701da01941cc846d01de47d449d8e5309ce10d451340ed809e00642dc80971342031c36b80650d6212ac1cd839d1cae12fc4ff8a1712221a7407e81ab01da47e490391fd1b0650d43238579078621d4437866d0f92221c45a81190a52219467940ed812e013c00c85b91342395c4ff80fd018e244425f8a1700ca12ac1d883ab01da59f451394ef02d9031e00c81f7012e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d7c28c851b0812346439b86351a5a1c2c30e809318a51e1606e803d039e1f7c45387851466115c64c8d3519651e1626f85190a3a1204aa98cac8ef728cc67f477983fe35423a1c56f007e4ce238ec71d04c61d0ca658e4a8ea7346c18547519b8233123a5c57927aa52fa3a1ccb31a4609846bf47418e861d0451b8d5f19ee34b23a0ce5104de1d023a1ccbd191a32b412b84c519291d0668a84c51a3d1cf670984c51c5d1cbe0a48dc488fb121c6ad847c8e3b35fc6ab824b1a451c6e32386491ba61c5e5198d928d03141c340939e8e2b1dac3ae86130c1e1c4e0b986de8e0f17b42f984788e07146c5e286830f1a1bdc39b87750bde17dc2c946fbacba16e4af684f68de353cc17e46ef808632fc01646e9821e30f2373d39d2a251b6e062843e8d8b1bdcb1c46b589ca1ad2119c233108a2f3227dc3ad1f1904ce27d81330d891b562bf85f884171e4c347820a8d9f06bc04985090d9318040b146c78106177412246c5835e4dea360c0a900591ad6092939b10f25852000c0010012038a34eceed25060f0c963469b95b628d457b8a4715f51a5e5688adb15e21a5c5794699977e448c6174693809e0dbc2b08495015e02b415c82cf06661d9c0644449a82a100422446859a1a19b233fc4ef097214d40c294c8809b166c0e28438803300640264667803236ca326c0191b5d192e00c8de48c5f006433f462d803233aa067c019019d18ae00c89f882e700640b9431980320c6230fc0190df513ae00c84ea826f006409b461b80324f12301c01928f5180600c94788bcf0064b4b459380325a8a2c7c019287d15d600c8e988ad30064383456780323daa2b2c01926dd158e00c93528ac300645bb455d803251fa2abc0191745154600c8a5a8a9f0064ac040e9803203a22a1c0192b2514b600c95888a5300645f6451780322a1204ac0190129112e00c844a8a2700649c045118032538a282c019292113fe00c93ca89ef00649d844cd8032224225ec01926cd12ae00c935e894f006497f41058032041224ac01925e900b600c802c88f300642b3446788ce092c79f4467a06e093c790442388464baa222d5ad010910e600c93190bb605ca21ac26104c63e02211c26104c63eb220fc4f1115d040e0158275039207142ac81c7020510760d493e48837266c4c98431133d040e1758103031a1d8c19b43f385fa05a21f0c7650c790f7e0d38970829f0d240a7402180d600821eec5ff17e10e860d58b5c873b0d2c5fe439b83f22e621ccc5812aad037e25280de87031e5cb6c4119826a04621bfc4bb174d0dee3c5914886d7035461d43698dee2cc21b2c57110c50cfead3802a865f01ec148403b807635e216fc3692c1d0aae01b8fa684fb158c530427986ea1b1a138c77d150d0556259815483af17f4b4241d5ab5642320ddd525266d06e610f901d2086081c73c4177838e2fba0b8cf3504a63c520a2c5590b7504b647b83651345013e0b88177028a137c027812d03760a1401581b928de4ea40ea82331356248c4dd89bf053206942ff85e50b4a4f8a0eac5510abe17e40bb804f025a06ec14281c7206244a413185e5137624e44ec945d299a518a0dcc177028a013c0dd8285005607540eb82330371075e49184e7136d075649384e713a506e6096802b038e0a6487f4177825a06e20a2c04f050a00ac0e3817713560a641bd802b050a013c0bb89ab0532051409681bb22fe141427d89b7136606b4a294177825a00ac0e38233224e05dc0eb912882ef071c096802b046640c4131837a828b013c09682850056071c0a2892712460a64a39414582ee013c09681bb050a00ac0e38145135608cc5e69031224e208440d87fb119e0aac4ec92fb138e51a4131825b081644a20a2c177025a06ec015829928c620a43fb881b179a07540a2825709e6420a0a2c02b053206eca3188290fee20ac40d8bcd03aa22dc41887d104e204b40dd908304aa0512138c02b0532071c346812d03af102c0eb41d582ee013c096802b0aa2157c0e3912728d226bc0ea912925f617e20eac04f0376071c2f292e1137610046874177809e04b40dd82850056071c0bb827d050a06ec096804f02ee00ac0e38271135608cc13c912703aa102c16f41778056249c498892305321bb41199423025605dc41188211272209c3fd84cd28d20f6c687892a84fb273c4d9877f053208cc5368aeb04de40c2138c125025a06ec01581c70efe0a640d28cf504e2514a027c1c9038e0cc43ac832f0262013c0dd827d09be4f9c15bc33f09ce0ada13ec1c9038e0cbc09881d5010e00ac13e829903761dfc08f83310dce04b467a836b06f71784346436ba8ae06a4475433f9262138449a42b789ca281a13ec1c7025a07140ea827d056e0b7e09681c705be40c489482630d190b7e01581c704ee1a3213ec1c9038e0cbc0988087050a249c0dd804f139e139419f898f0306047c19887590dce04b4015836b038a102c29b91d1224e43ac4e982df04fa1df43e941d583ae04b60dd82850392071c1a4834d025a2f2449341bb850a07240e389e303760cec1a389c3179224fa0ddc1c900560dec119823505a21a240e482d1059e270c233833f134e0a144f1802b0376071451482f908f6472c83190d923c647740ea857d1b110dee14289e3039207140e390cb221e444416e89a7068a28a4182891686cb) (ReplayFast.packedGroup 6 0x2aa2085c4090165039603c805308e2115c6718dab00ea31f4087846f1c7a062c26f85190326146c382870b147654b471c407580f2014c22b810b1a3e042c03a80e50292050a085c07900a60e94670845708e211bc0858da51c1633646fb8d3d007a01d40fd84508217014c1d28ce1021605bc0e1807502c603920e1c03d0eda0664178807900a6115c2378dab1c7a34fc71c857b03f61c2c0e7826d0fb61f843ef8dc50fca1efc45387d50cde19c43a082570c820bfc6cb8d53154e0c7405e82c482df042c01e807900a60e94670845708de178420483fb01ca36ac71e8d3f195a383c2bd81fb028e01cc0e787e10f720222085c07900a6115c238846f19c6042c39e4163829201e4029846f0ebe1d9c26f85e10e6e058c70f83fd04de33020b1c0c50a32147c3238907119a22d443283e9087e138c3d3414980f2014c237875f0ece137c2f0873708e2147428d851f098a30ac61f83a71c1633643238cf310d623320a1c07900a611bc3af876709be03942f0873700ea01e4029847109be062c0c98d111a2a0ff40b187510cb90396072810d80a6062c204819d016d042e03a810b00a601e42388cc48217014c1fd840900f211c4237810b19b233c46448cdf19ba15ec20c84c500e6568c42583e28217137c0c9807900a611c40c5840902c60fec237810b028e241c7058e1f2af238aa085ccc11952191c2bd827f19e5039603a807900a611c42378e6119da191c696857b120e568c0a388b5197a21941fe8cf31c3501d6029807501ca1c2c08584091a59042e072870b00ea01e4029847109be062c0c981630216345468887512af23462085c05307f634b2072c07500f2014c2378d3280eb4c6c03c805308e210241fe80750c8e1c2c6768db91c36031401e8cf310da21a46a6407580a60ff403c846f0a32146c28f8e0b1c56387c2628419184a024c273957880a701e428c805301ca147426086b108e601d46f6845b1ba6191c3e484df0ece1d7c28d851f1a1615ec33688b50176042c163873b1b7e1c3c135826d1942379c2018dd11b9e131420c8c2a8217368c0cc876d05de364c0848e031555039603c805308e601d46f6845b1ba6191c6d185190a3631d40778d0b006615ec10980e3039e1c1438787df147636fc45382c70cda364c17f8aa081c700cc109845080eb01d43e483ab1a3101d62be8d5100ea07dc109820d18d601e40298473008a555423e407580a601e42398dbb08b636ac32385190a3a1304358874b1a05014e3e484df0fea1214029807501c60eac6d440e381c600fc0cc876d14660bbc08480e51b3a350c16e810b267215f4699410b8186147428d88370fca02ec3ea82af03ee190400a845281cb06643b68a3305de042403c851d0a3615e49938839114e01c407280bd08a61554320854d0cda1ac42e081f71aa233fa072d3271072229c41e87c10af200fc2518771033a146428e850f0a36147c24780e5021604340a3814302921304358866d0ce20a5432286430e121c2c1ef8cb5172a0b4c6124071a64e20dc05d80c300e1038e0cc876d14660bbc0848cd119e2333c663857905ba038ca5f8cc481c7192428e851b106e20e43f280bb114e1f546f8866d03ee02f43588c9d08a501d602984df0fea12143e4880700ea0ec4631407582de28cc03a80c3076231b203ac1c300ea1eec41b80e3264e043c64241c398da3674087848e80eb02ec03a80718c9201c4ada407587623212038c579264e123c41c82ff2a91014e0cc876d09be1fd42428a3305de1f241c9851b0a3e368c66b8ded1b26070c06186491016200c63a8053021e4da407183110f761efc3d188b900e223346f3968d1b9e01cc03a8ca11a12352a401c0c31b461f240848d3b0b2a015416e8df11006214c0ee82011ad9202e66b803d1a15201e403803f006a318a403ccd7006231d23fdcaa70592371a397caa701c2031439747f580f21f7636b8d8e8f9334446e6857d1aa201e46d284df033214743b6851b03ee07ec1098d3d18ee5674084805b05de4e3cab3471d85ba2aaa23eccfb1a7207ec3e4407988fa1f7403c85ad0fea16e400b87072a6d11f623e819d0ee20a5428c851d163235fc38e8d228f5f1ebc6fd40798ebe146428e876d00f235fcb4a8b1880f311f40ce8771052a1d7c0c593550eda066417885190a3a1fec40380790a32147c7118a430b520a9c33d4807833a066428c851d0316064c3fecb191b591fee3af876d2d291fde6fd811319b111f623e82230fb911f623e875f0eda5a549d947d98fb232041d88dd688fb160423e47dd8f5e1f723fac75f0eda576a3eecdfb1be60f3463b47d987760eb463a447d89be15342c1847c8fa732143858c828f9f166c2df465d8a3a147c32e8b0a8f9b0ec468847cb8ba61cc42fc47c9a32633ec6a88d6c8f5f1ebc64083b318f51ebe1dd83b71c450f9e1f3879d80160fa23a0c57b2ae11cf639e8ced08e2392c1d98e288e7b1d7c3b384df0e6e147428d851f0e7a11c422b8cf10e161d045828c3e8e83338c262874119b91cf63af876709be1cdc3ce851b0a3e1c2c3d78ce708ca1f24582873d0e830ff43a047c98a32147428f8c451c6a308a3d7c5190a3a1ebc62284b315511ebe28c851f094a1e9e1d38c308ef7191c324877b1a3d1e7672683b31c551e2e28e851b1b32550c71c46359a66124426f87710ece)) (q (ReplayFast.packedGroup 6 0x1c0c09f43d5956631046168bcf095a0f523afc5a92c820c0421996508ea312b462247438bb20fda3a0c68104fd1cf664781bf1b0e35cc6c08d8b072a35ea124c5c12d76114c1b7824881570dbc055819c8e5f459c1ca916a86bf0e4c1af43d38c8e33ca0e9ca8f14ea294c0e98a6487430e841e98849111a14bc2528a970e5e2a921e9c3d307b259442528a970e5f298c5278a8b11b629c21d0c71f28a20e82390c71f14750f9e8dd91b32346434c8db83e723791c7e25684b3171e2f0c5aa81d317fd151e82c904b20ae4074829904f07cf06fc1cac5730b920e5426286471132151c42788a307cd0d7e323857300e600dc2e4835e8e3742a485383b3212d1c5e7df87099f860ecc7dd46ef9e2e41c40a38fb68dcb02dc203808d0902035c0164139827204d401646db85aa0b641b5836303320ae4294466f8b0621fc30594bc87ab0e9ca1b95ff07a91976a63963f0c89196e2998531030a517a32cd297288d194e98884031a1d0dee219837a825310bc09495268ca31944219842f10fe2d32328cb63085a21fc5a7464d8b0e199a322c5830b81017e02f805d033118e633e864a8a23166c08486330a2211e4354819c896b12d43c196492626375231ac289172513362bf84cd2cd115be2b78635022a04447db46359cf6044c736456fa90e3a12029c0530ddd0136029804c818f014c063453b80a636da28fc0531bb5147602987208a37014c326451980a627aa287c0530c71142e029889c8a0b014c63f413b80a604ea07fc05301fd12f602986528923014cb45407780a601da247c0530cb1121e029865088fb014c743447380a64b8a22ac0531dbd114e029959a889f014c372444b80a6196a21cc0530895035e02980d6874b014c282431180a651b2185c05326850b4e0299396855f014c470427f80a612f20e1c053263106ee0299324833f014c0dd40c980a603220cec0530ee90666029819e83272c44a7495ca8317014c2c0863b2d1503a60d780e882df069419e8c9f277905262c986de8287418416e902480f3014c2eb843880eb014c0e2871f0e4e17bc9cb847880e30c741598d4080a701c403a807900a6113c1d583bf08da37ea038c07900e201d41d58cd882170c14b4e407180f201d428e851b07560f041df8dfb09221f746d28e0b0af24c9c03888391b2a229caa18df70c8e55a203ac14900f2124403a83af0ade050c56e803f02de018c029844f08d611543a18e0b1bee20dc41e88390c8e031443287c1114e4e2c24786db2646042c3364149828605bc28e807900a6113c28c8cdf0fba00fc715857908aa388432381490981050e0a1816f9c4601e41d68df282c7016c111941880f3014c2278079080e4c6a0a1c05308da113a03cc079194235b41308d0a80f301e46f38d6d04c6342a05ec5550a9a16fa03ac0bd00ea1d7c28c851d0eda050c029844f08d201d463a818b190a15ec0b18053089e146428e84c108aa1ac463e86470cda22ec3f1830b041a31aa03ac18b02c6014c22785190a3a00cc109819302de11a422a84c10d6201d42bd951f0e36191c1d88df682df05bc3d7419382de014c227846b0f5d062e0c58c6502de348a0c5cc6500a6113c23487cd1a1505be1dd83cd1be5058e0ce81990316064c63881631b5a0eec6d2416380a6113c2348da3076236920a4c6b12a7d050e36f8142821b192416e95b526124e2a05ec053089e11ac23a80bc8217068c68e40e58bda18ea05ec7d91bf631dc1e38dcc80f3014c205844e80eb32146f683b11c15014e03a80790a321474260807500f2014c24885190a3a058a03ac0bd00ea28cc16a40bd94a2014c56e80bd01ca044c2488e170fed0396029849109be03946d1856f0216121c29d87791a05042e28c851d0982014c3af876d0a150396029875f0a3214743b6814900a606740cc875f0a3214740c581930eda1b8c3fe40bd80a602f456e810b0a32146c34780ef147502f6029810b0a76124407281ff0ae256cca8a87e1017a1efc6e187fb0e5d042e029849101ca15c426f810b021a08540b780dd0f7a12146a8871682df014c56e805309220394086821502161db43af86dd0ae2146428d8d511bda1aec0778a41155e138c55a410d8216014c24880e50ae2368c6dd8041297e20f43f18d652a75042e086805302de2b7424880e50ae208541b287bd2a2a1f843ef80c50f7e229c070814702161e1435d84090ce21c2c3c5416f80a61db43af86dd0922146428e847102c72c64713414988de55aa0a1cb19190104366d2805309220ed46d4410b9c16014c24883b51c55039607280530922340c685810b1a6618d43bd8c8d0fae051c9c58cbb1171042e029875f0a3214743b6846f0dc62c6469140e580a612441d78d1080f3014c3af876d2a8e1b7203ac05309be1d7c28c851d0eda1b74260848080a706740c5805300ea042c03a807900a611c408680e50286320a072c0e500f2014c238810d02c605240e1816f19ba28dc1fe8cc904ba32220e1c05300ea31e451b83fd18ce0974630416f821e369c51b83fd1a8e097464d4163821a01d403c805308e211bc3e981430e1636ec0878cf0828733b40878db8821b01e4029846f0ebe1d9c26f8737031611c428c81930a364dec51d40e580f2014c238807508ae11bc26f87670ebe147428f8df719c636ac63e810f01ca043439b8a9f074e) (q (ReplayFast.packedGroup 6 0x9a477980ad011a0ff405784951f7a035c1ca8fc0800708d40ed81d30296088c0fb840907f656b40018fc51f763bcc7d78fbd00e60e5c3f687d51bd20b7413a8fb504ca093c7dc8fb10743174c79b439788321eb41f183b3098a3f0c22b8fc0800715ec130825f04963c0477a8f0b1e063bdc77f8419072e073c00183a10fda1eb41f183b3098a3c2422b8f068743174c3ea8de905ba09d479b8efa872f3c2c3ef88a70fb620fc3f2857b08323a4477b87d51bd20b7477d83970ba609d479b86710e1e3bfa1cbcf0b0d7a3c2422b84d71e0e0bfc2628a98846b052c7e482350812098478742359f92052c131901a83b7052c202840708d2087438b414b83a6088c023806b0296101423b84071fda3ecc1378ef8829707dc39783a103b611c40a590d3076643420a5c46508e207dc2c1814b07b211c423281f7046a0ecc8249197233e15ec323866d116a22ec05d87e30e3a073c8aa8039039203347a682f9811a00b211ac1bf072e466482891bd236616542bd86470cda22d445d87e5017622543f18de90e3a073c8ac82350072072406691071ea201ec016414b97be1ac417c814b0aa6156c2af85bb0e0e03a4072875b0f1e126458c919922da46dc1f387d505fe0fc451d414b87b2052c3ea91990d7a467a0a5cbdf05b60b7417f83ff236e45640e480cd01d200b4163808d050a45f47a8814b14610ffe35886bd1632457c24c81c909d50be61ff82f907b10ffe8de83b3233d0be63f58805114e1af482891b723660ffc38e917d058e45620edc1f70e5e0e842c18fcb1fc23f7c7d98fef037e01542ca83930af618645ef946f0a0622bc9f393a908ae1d742dd8fe71a2e154c32381db053e1f543f58853114e568cb3588970bc63fb214fc2ff05f222920edcfb31fde15ec0df866d05aa0b6445a87e5112a0a7c0ed46198c32115c1d98fe88c333ecc7f7857b0726165402a81bf199607dc2c184811fce191c3dd848909821ac42d885b90db219b445a82d50fca22540e481db0b8e09d423c861908951eee323857b0e420ea420c8fe307fa0fec77c826f1fd91c8642188410fc6228c39043a188de11ec1d0473d8ede1d8436f472fa09a45a48ca8fe508e211ec23291a92362469c35e857b0916191c33688b5117621943f18721887e1c4e00281ce872f0e4c1cb91968c0f45948679173037e1654303414982e60522303d1750e5e45ba1ecd16d076645921d0c6071fd10c86b359146853f08d479b8fd083a753fc02c829d03a6015c02d877b003a007c00d858301d20c84204840707fa02bc14f8bdf07b211ec23287130f764d5c1f383a10b7e53b4328858d0e7a151c1d28515091a236426a872121aa07ec8b743a188f60e821f3d19921a616541f347bb8b822c642c683e68f4f09143d796ba8e2753fc00f8059053a015c02d877b0036160c389847b26ae0e84b0d475f9632193a1ecc321080e0a7c5ef840929fe016414e805700b61dec00d83d90e275aec58c82450c9d0f66a7f801f00b6015c3bd8059053a0c84204829f080e2f7c5f383d92c3616b43ca863b01ca1dac38943d99fd23f2c7f08fb31fbe07ec1ec429f864202bc1fe8407081253fc00f80e900b20a740e9805700b61dec2c1846f08e2115c3d385c329da0e0436c86512bbe123414f8fe10ebe3f7a3d3c01d003e006ca3784c10f5e1b64aef863b0eca1dcc2a184d5061604fc18f95730d191976151829716f10c86a7f801f01d2016414e81d300ae016c3bd801d016e55640c481b50f4e1a2432e84710db20b5416c848d064203942ba844b057614165e283628643160c2df94ed08a60c84282465d8b0653fc00d805700b61dec0e98059053a556405b81b50f4e1ebc00f865d0f76586c1d99049220609547a647bb8d12160c1d0460787663f82072c60701c91ebea5082451396154c36185be8cbb53fc02b805b0ef6074caac80b7036a19723d3c05b00365aec2608b19048a197632e85910f0b45b483781f921c119763999051225a50a214ec58301da19742e084570b3212820e9d4ff00ae016c3bd801b03a63f947df824b04c63f5ca50901483a753fc23b847117be119423d805b03a642bc96492c325761e1438f87050e1e0a7238fc57b08a2568c0028039116a3e6443283fd07d2131495641d388ee11c45ef94ff00b2197458c847b003e03a42c18be703a60e863ca86df0ed603942c941d3903e53fc02c865d1632016c24680570ef6160c2d08063073e16fc2cc86df0eee0e8438f81d28f1741ac8b481f921bd1e1687a91a88ef74c34a76829487b30f645aa84b3149d0f66252878a853b1deca7f80590cba016c2d08063073e0a748d4929321ea1e141ec878b874e2d321ecd29329fe016c8d490f50b42018c1cf83d9074e21245a98ac5111a51823c2cac716aa2d6c1ec944f28c10a76a7f805b053a12b42528a9b14a60e9c8799194853b53fc58c805b00ae16843c28aa316aa2c246228c1d17ce2ffc3bf83012c2a20bc45694cf18824c345c7829d22d11e162598a39149e2aa4273878517ce2a2a3c2c83527e6080410690228ef71deca7f47838dd62fba233d433010e119c826825522091dee00f80e8855350543ab429f8b520a7c14e82a90ef310b45c3477586961db63b68c35086630c23b8cfa907663e4228ac191003a007c00d85148edb10bc2168c588ecf10bc58045158a2a) (ReplayFast.packedGroup 6 0x8740ee4235a0ea488491390e70af6191c24580550b2a1c841d4421d88320f9442a87e31b1a08d20e9d0df24123d848fd921906be4842006c45f001a0ff41fc83fb03a6118c154400fa9fe007c00d83f907f60ff42c186450b7e1e5431d958f09ee56b49a8400d8006003410e921b08de118c8b490df23f641ac9049215242648440df8055072600f4262848b018a10f4436800f00e63d842048d6a843b11d490d41d3a0ee48d41378f6c801b00348b2917508de0ecc8b6414b8766482a006c00d029611bc0e9906704c23d720e9c1dd04c208d20a5d07704c23db2006c409000a0034237907704c648d2002c00520cd00361d9922704c641ba001c003001a052c0e9847108f648a41d9920683a73fd4801846f07663ff20a5cff908f6486a006c0030296074c111800d043a48247fc90df23f641ac23b8465037e165490a9211072a4864204827784c23d8210ec3fd07f6463a006c0030296003410e827708ee0fe47fb42779ffe48042388276843b0e847fb8fb707fa0fec10e43a188e211941d083b309be11848fc43a189be1184905400d800600348338fb708e208d61d9906e801b000c0a58261001a08d42388477240209de1d99222846b3bf42038ffe801b000c006823504ee11948fe83b3243909de7fe83b31fe908d623884571ff500360e9814b04c206f40018223001a11c47e68ff51dfa16542048395200100360e9814b04c2000c111800d08123d740eec3b31ec900360de80050766438421d9226800b098c90240038296074c0fb800308e211dc23d8465001a077413b8005046a15ec13183a107d2191c26283db254a1af42e588b5117621943f1871308810f6e26283db0826088c20c83b30b8e135c26a8747031e1d9437f82952a8a193a2e3c9e701d614f6046849487d34b4c1d9929e87434a9c1d992d4846b098c95583b325b1001613b800d000611ec0a5823504ee0034001846508ee11c40a581d303ee0e842bd83e9039e0014131857b0b924b0435e848b0c8e4e7421f43e98af61f7c45382630b924b0435e8db48743098c94c427783ba0034001846508f611dc238814b03a6088c0fb840907420fa413b82611f0909de2bd82611f323e5c7cd86bd0916191c262827687d309847cf43a1874209843b843a184c20fa435e8f891f463e8420c84c507422154436861887433cbc3d888091bd21c7413a8eeb1eae097c1d08c0087d30fa47c383b31f410fa62bd86470cda22d445d88650fc6073c00283e9098a3e8c1d98f8a83bb0034001846508ee11c40a581d303ee07742bd85c70a7a1184946928b0d7a191c33688bb0fc6073c01c82631f06102494745cb8cda19c4323929d0e164a7a2e3c00d0006119423b814b08c2171a2e4d2c725764b0c385871e8b8f171c13192b28b8f10241308f928a7b0034001846508ee11c40a5826308c214f420483b304c23e5229ec3b3256d11861fe83fb0553451c154938483bb000c23d814b03ba118494841dd800611ec238814b03ba4ae4230c3fd07f6108a0eec00d000611ec0a583b303ba08d613192ce83bb0fec95a400d800611ec23886e5000611c423b81dd000611c400682350296118478e909707f6591a230c00308e211942e3800308e2003411a846121520fec97644618c8e000c238800d046a052c35e848b0766118429e8f21216a09747229037116a1d5c4328d908a7b3c7c13490aa88c30fec853423587fa1c6a006c00308ca11ec23b84710296074c111800d0dca07742048235213a428c84c909b0d7a18842e485730e16191c72284610bd108d620485c7046a430481281bf087716541ca42358c8e131435e848b0876219445a8e4507664c12006c00308e200347918f1d07663c82006c0030e12119423b84710296074c111800d29fa08d484e90a321361af42e486471c8a212c6484235846a09a485d42358c8e08d486090250b9215cc5ce42358c8e131435e848b046a09de9ce843a801b000c384846508ee11c40a581d3044607dc00681dda16242f41d9909e82871a2c24d400d801a427484d86470d7a050c4338865109e22d4648853d0cd9050e621905d04ca0b1c83d400d8b8e003481183b32049003602a8595001a14f411a8c91091621543d881dd1bd2050c13a827720720e846ff45c7a15a0ecc85c400d8b2a015403984c50c8e00342e385cb0cd242bc81c841907c621543d881dd1bd2050c13a8f371bfd19a632386bd09161b9c21d886d10ca1ec445a8de90cd209d41d9870f206e417c79b907e8e1311ec23886e5a14a430c1d990b68c331e741f145e3843a3f1c1348ef2872f1c2c2284235898a14f429f8c91260610ea001c14b00063efc11a82611e0908d67df840904c640520edc1050935000e0a5800308de118c23a8bdf03b610241fe8397031a135c11a85e31f8a3eec7e08fbd0a4610642628c248bc70ecc1319012846b08d47e1439789361a243848b19046b098c80c41db800611d42378bdf08c6052c345849b0e121a2458c82611e11000e0a581db046a000c1cb821d046a076c001839703a6052c1f38fdc87ff0b540e48551092a0fc6068819887cf02bc04680ad00d6088c2c18047038e549424a86e52b4215840cc810501a20f6468b827d0a250f66a92953d2d4a154c2ed850f098251bc2dd43978296074c1118fc51f8e3eec7d78cc3037e16541288fb1038e)))) (q (q (ReplayFast.packedGroup 6 0x1a4c744811522650f8e349822e87b70e1c12f826707b20a14b0d82490f2a143c31b43d98402086456f902902c63a22124c38706ee0a141ec961b2b721e3c1248636870f0e1c12f824d04ce0994817907529963c5a1ecc04f01d10f565618299157d0f4e1c3820d0402086410d90211cfa058c842439f8be617b42ba8018870f418c125826304c244448f594cb1eb1030e3858711230901e6a798362800b015c2134003800a1a2403c800f000a2f9c03585b10186000c06e804705aa0b640e486cf070e0d8c18e82b905761584294802d0c560fd404243878b06141c3c684ab0e6d01e600180dd001e001403c808d015a02bc1fe806b0186011c34482d5039215442b4849501a2526c0cc862b0ed2177a03cc4070b62071ca9283e700f205ca0a2c61f0e8500160b48407028a030c00180dd0b06011c002846f08ae0234a3784c1001a0ac4082418b86de0ae403b802c800b05a400180dd000a0514061800f080e1204b60804700d602341f3864f1632111c158802c800b05a420381452d820e1c061831b07fa021c007800508be000c06e85a108c6062c26a8b190c9e32bc0e3807b073e02bc05693bf29e61254ad0953d103e158407281990eee159c06882cf06720ea41e992a107aa106485491a304c64ada1eac69917e90f4e4658c4c875310b41d48a7f119630a21d4c27915e10e7e0498168870f05a4203814501860e1c23784632d82062c58c8389a58e42bc13191a8870f05a40618783080e003c00180dd07cd077615f823f005905a600180dd08be003c061814500d64efca798047228e071c36386cf082611d428382d926d60b520a2c0c308be000c06e8583008e2e0c2dd855303ba05a468b8cdb228e008c0418243028a104c18f847505b10c7e1b78357064a1e84229429fa31e2f448d74169880e07742c185bb0b3215642aa85531706030c007800508be000c06e804700d6345c36780af011a54f424a858f0f0605a45218bdf27ce140c237876105aa034436d41dd850a2e0c22f8d1706da160c2dd81dd08a60e1c9be85990aa6030c18f80b7046a05d414f8af4863f2e0c22f800f1a2e0db42c185bb03ba114c1c3937d0b3215642a980c3008e54f4056808d092a453406b864f098209de08284a083bb1d64aef414b8e46114a061c0c317ce53ccaef81b507125abc395966a81871024345800f00d6001422f800301ba160c023831f029615640e485bb05d617d4061414b88121a2c007806b000a117c00180dd0b06011c07481dd01860bc40a585990d521c1a0eec45f001e011c00180dd000a1024202806b063e3ccc68b868b0b06140c2fa814b04ee5abc14f94c703ba05a4521431faada1a2c2c1848d0b62030c2f7831f0b260e4e5e2827e863f0724b2640c38b06030c2af85f90b720a7609689df11fa0bfc4c740c3ab5a0fec2c180e901860b5406182d906c60c7415c8529010a00b2061c6890cfa007cb3585ba803f16bc383400f800a117c00180dd0b0653fc00f801d00ae016414e800f081254bcaac80e9074202dc0c480c308de130428786d10db2123418f85f501560d8c16c431facd24f1cb2640c3808e030c2cc88e305fa4fe42d6966a801f0c7c234800f070251bc2e1400f863e115c234846f075200141d094ff003e03a42c1801b08be016414e801d09821b6424683930b5a18ec072800f08f21dcc2a1841306be02bc18582bb027d0e4ea5e8392863f0ea400283a129fe016414e801f08be000c2d0804700c60e7c06185970b32238c17e8ddd0b5a0c7c2c88650875353fc2c1801b08be015c3bd87a70f050e865f394f30b850e4e2d486512c820bd40a4c43302910d7e30f84d48317126c24c81970eb61d8c3b586cd03150c7e0898c33154a12941ea42ab81021542154c10105890a7e2dd8b190d16531a13bc5830b76166411ac45709821a2c250421d84f21a6a0eec4c103ba3e640a392c283bb09e434b41d397562eb455c41bf85424f8a0b4c29f02d219ec5704169a1ee0c142178a6e8297123417885990b7505161c09559028a14a20a4c42d178101ce76d919c80ab414c88482572381001622f8583000a07dca7f805700b21dec14e80550812101c1fe807308de115c3038093015e0f640a48ddf0b85052600e801f003651bc26086d90c761d943b9854309aa0c2cb71831f027d01ce002845f00e61e141d9878a80ab015473a40c38b0619142df879501ca052202ac00503ee53fc22f80570ef6006c02a4073a0ce43740fc916480ab52840b44005800a0ff41fd8e74806f12e432d400d897612843ad87630ed61dbc31d8490800b0014835800d081209dc8b4400d9ad645a2002c14b001a117c0018005006e41a4906916701121f843df87b904c6483c20482ab1ebd00de01b840900aa407c8738263219d015601b8409037e165403987db01120ecc02a40898af656ca039c595037e21941d9805500e6115c99740738cca181c131922107a648b202ad07520e241bc1ca845720d900de20c839301ba074c80f8f170dde06fc02a8595006e01cc04487b70f4a20fc3d183a907c603140618489098641b4aa1905a83a715ec01e81cf0fb61f843df87b903a60984155916e83a721947b383b31eca115c1e98f62800b419c8b2800504c210247ae414b801a117c001840508ba101c23481d30296419c7ae826f2409052e0a58419046a) (ReplayFast.packedGroup 6 0x1ec0bd809f277e1a5414a80f50c2a117c2df838702f60c441f18001013e0a5407a93bf0c2a01fc126807b0d2a0cac22f85bf2b9252c43b2820507aa099c14990a3083242aa1f1c07f0656010c670831107aa05ec1f18267070d0f8e86383b521450f56188817b20fe099c85a432b862205ec195826707c50cae74490b5076e428a188c07f00020f9c03f800106220cac9dc80af06ed0cae188807f00020f5419543338ec61d6436e432bab2e016c9ff8d090d2657ba188c07f00020cac2bf859b066618cc18843338656166c2bf807f081205ec000837307aa13342dd850f2c6d0caea98807e840b17741fb820509a617749c282050cc20cca126c17b049a0caa188c04f013e199c30693b9062a0c4468443e7813e0fe21eac04f01ea04842e683d486ef1834acb80430c360dcc0278d090a7604d425380d102120ccc3ac863c85272d3c151827317ed09963b5875d01ea04842e696ad0c5e1b72102c07b0bba4e1422483f680ff05ec14995bb00020dcc02780b500fe08143068247277d08160bd95bb00fe15fc000809f0526174c027844080ff05ec03f820502f601fc132837687b356e41a38349159d0b5e243844b05ad096e1b985850c96096c2fc425f8afe174c1f4417b8002097c125826304c205ec7bc912900f60f9c04f83d9277e0a54ad080f5297a089422fc765009e010c057806b0ac215a419943d987ce098c12f817b08c248fc22f925507b23b32230d2550756491a21dc66f00050f9e12f817b04c6498c92a83b5248d05ee000817b08760f9c23093bf0c6615fc684860d0ba60dcc027859b0a2211e418a831088c3000421d93bf08760004306863d0eb205ec1f3825f08123b1403d8d0906e6013c021805b005a04d419980d1015e14ea1f3c00108764efc000843b02f60f9c12f82611ee618341b9804f048e39a41db8f70848f15fc2e982230a2253e412343e784be09841f3443b82f6174c000804f013e10ec1fc84610afe0fa61f485f887f3013c1fc446184be05ec21d846108123b14684807b0d2511862048ec5089f016caf7443b8002027c0bd85d3009e10ec2bf84418bf20fa45e2829487d30dcc144859b07d110ee000809f04c2097c0278f770876355414a875d0eca03d409085130ce61cec20295bf1ee510ee12f82611eee000404f817b0ba610ec0ef81e31eee15c4108804f00263dcc3118f5903a605cc37082d908e235447b7443b82f600041448211013e098412f95590ca23dca1fccd55052a17dc09085130ce657721f4c5bb07b7164c13f425b8e4e121a0bdc25f049605ec12d43d5ad5a167431795dc87a74c0c621424d849a099c81f4293852609341328f12849319741ea407fa10a099479340698c6252842e98d21010201a2009c1b5016d000600983db00020f8a009c2490d8e00041ed907d050a0f4c00996a5084a41fc1fc907a802709241ed95bb2942174c009801b0102090c1f4806f07ea01fa184d6c50a5901fe12483db2b76528403f83e90afe174c12186c70002333437c830920f21014001838502421fba184c30920fd0fa61ed8001210a00041ed837786ee41fa1edc2490002098c1f4843b29963b34a6583da887702d41f4c263050a0924363800107a60fa4a6596a5249e109492a924707f310641f283d487eb18c403443e9800209241f486c704c23dcc5ed8f7100060eac7b743e984c200041f3cf771ee60ed47b843e39cfa41fc1db907a87b749541ecc3b7248d03f6021805b01f90f565908b3e81fb54f403d855301fa09021c3d08506ef0ed483d4249800209248188251049e421c78c907f081241e4184c3ab20f50926000824b04c6096c894817b82f6102488f83ab22410006132824d04be00047898267207e40dc2049033075640d206fc1730d6d00be16981f480030e1c1bb804f00025284a9185d3003601fc0408243050a00bc06f83d5061216e411382492cb90f563ca86f90be2164c0ce81bb0c12179a06fc6c7005e343c14280010ba6090ca50808100fe097c13294cb070e048406f80691e4e081678e83b51e41037e090955904ca0ddc027942906121e3c227831109fe1664356859f0d5608145958b41163e037c59f430996520d3408e8ad1052e0f52017c2850002174c12194a10036548ca65804f2c3600bc18486f90f1a0f642c98bc503390f662a485b701ea089c23981f48613586c132825f0bf216dc2c38df8805f0a1400094cb2942586c89985d30486020400d95230d8e09941c3837704be0afc17f802f0bf24e1c37c934506d2140c18484b71bfe5abc24884c10b361ca486b8f2511962edc2718ada861300bc1138f2723b61aec03a8f2a857f2e0414d8c148493013c3b280f509ee57a43594069809e16bc2bf8633062211e2017c57f0b0a3c9c35d8f2a80031b1c133838706ee097c45e8d2b07b25a94a9e807b0a96176c00083db050a0924b0d8b1f1a1e1e54a258b3f033a11cca1486a31656037c5a04001917a01ec120953d0bb6154cb52838704be099c1ec86c706ee0f8c14283e5044a3a2415f8011005e01240fa8fc705b6043c18488190f7e1ed40008068857f099c12f90ab117a0ddc07e809d03ca1fbc85190b508322fe45d982ff151103f6027802d03ea04d415f80fc87cb01ec120804f008601ac2b080fd057200b21f1d4b904ce097c69588bd070e0a141f1850f2182)) (q (ReplayFast.packedGroup 6 0xd64049850d270a56dc20a94ff00b6029a08ec265008a027c0088275005604ec9c28bc5052a04740f481f3046108e63528aac846302d472e841083e700045e293850a0608c4043832f0122031c0f9813706d107ce000833903e60a9c1528b3715862d0c2e2844083e7000419c81f30546302457c8c151522585c60741f380020ce40f9411d84ca027c022800102762f1414a938500220dcc11c80b50826016c392872d023908e60009385065e557c2a99399010e140c18a8ed506d2101c11c878d0d061cda11cc00106720bf4a7492e903e71974220413b808a0d5c00040c78f1a11ca022c265013e00440008045270a0d8c04995b729f20054ad086350c36011cb1e404580020d5404f813b0eba0a543ad800104720c7413a802b018e07a40f582ef0a2e159c5bf80452ab217a43d040c78022099406395191ea6463c10d86232bf9031e1328001063a0c9409d875b0eba07cc04f82950f2e0244aaa826506e63b5417680c708e20b52176caff016a3b5424f840707fa2e3404b8747147612cc2568d9b17fd07ce04f875d052a1e84aac80912aaa200209dc00106aa0004192823b063a004413a802b06e6593c09d856b033a0a24176413b8022000411d8323064a593c13a802b03e6164c09d848f82e61b720f9c265013e09d4015837300020ce40908dcb05fa07cc16982af00be11e40db8ed5091e196ca8c8441010e101c1fe84d725d2197652a8b5f1596585c5b441f384ea00ac1b9819d052a15ac2cf81f28cb7132c15794e88c97183413a802b06e61e542c9819c8883366c5a243a585ee2cd212dc4a31715047616981f2802309cc2e9826504ea00ac1b9800100220d5c39585f50e4617dc72084d3003634840ce82d30ad607ca008c011013e3552008c25b05120e9402d828704ca0044000811d06c60c74a7f868b0c7a1e543ad826505de1bc4220425b874a016c144828704ca00442e9827500560004b35825b016e06bc1b1831d271e0b521d2c0b50023099403d83a50c1a54c400895ee874b10241d280011a120c74666858505a90e96000807b0aea09d40158373013e3b5405780c907490c5e18b9032849f3c7412790348c8b0cdc16a85850c1118e615c83368c13173c37e847884cb0994683826529e618e203fc34f00010046008807e89f7329c3558478878b18243228261078a3dec1dc8f7e878b0f1427d46458c8a422c1dc90908c8b0f141d690a08c730004132822f00e3027c9df81e30c1a09d4015811d01960d8c31c80708c6f54ac60c453b976e14ec608461f9632130497646198e0211e230ad2311ad1133e26787568bb31cb40ce458b864605641b1456b8d5a1aa423c45499fba19e21f8c5d903390996139854904ca0fc411381e303be3d4c2b5858b26e90aae04f837301920aac2f482d50d060d8a2c5cf291ea600040d7918f07964bb423885e906c61a04556454987e208bc035809f04ea00ac1b98001015e093421c807b092a0aac11381e304ea00ac16a858901261a3c33e8363047611e21f8c27304ca152421a8f530782463a155c2ab07e110d621a964a8a931524126c275005609349ff4549845e15241328c9300d60dcc04f80af0872000411381e3051209d401583730bd20d8c2c587408bd309d4015831d047617260b982d48ad754640e98623231d152609082651a2e077c2b581f72406074c6be8d512b91106642382630831110622085c884cb09cc13241d588ce075412582611e860f0479d41d583aa1672132c275005609942f4822703c60dcc2a48da10bee0f6a2e4cf6104c241aa220c5c904c211047b445c9a0ca0f048394549844e078c13a802b04ca0dcc000809f1b4215242c384090c9a17e4aac87230e56172465385c7963256a41308fa51f120ed47cc4549844e078c11781e10bd209d4015826500020dcc39a93ff013e368412d85c70a9117a600085e919260d8a304ce7f04c238522f4c001045e09d40158265044e078c04f8da104b601c22f3c5d308f11736035806d04720c7413e45cb9a2e1d943b5806b00da027c13a802b06e657cc05784950ad2035c33145c9813e09d401583730bee55643338ca7098101c69ff809f03c2078c13a802b047201c424a80eb05a9171e0578d09087201c416a459da07a093c79345958e663c8c12790388b2341ac12591148aeb0c8c0408e408ab30c8c0cc4549881e0d5c9c245438e461cac0ce453b85fe2a3a27fcbb905362dba269cbc52d59130e28f85f9178a0f6a253d0d70981122e0c685610a1511862348412810b1254294808488bf2be41a08bd887c70f8c22f92650d7a497222fc6bb0d7e4982224c2992ac22dcc17b8a6888833d841e08f5a875f29ccb039253075e4902133c26722651066b2c92711dae0ebc77041239d0210640918e9a88330ebc1d88e9e87f3315cb2243bd877a3b2c1fc8ec8877b0ef492283b724a50ef61de83f9876a0f3c76343e98b261b721dec3bd24810f9e59c8b2515962d8c1388b6a87c747b48f486b923c90cae3fc832a84cb185413243db87b617e21eac6af020e01dc28b426783a60a9c15f829b04cd0e1e0e88c8f0332129c23e432b8d060c463c68738849b03d41264293819644cc0e982a705364ba45c0826785fe2dba126c1212bda144a102c08d0aad05ee0f98601094e066203fc01d0c35000600083e306560f5403f8311049a) (q (ReplayFast.packedGroup 6 0x100c21382e10242194415282970ef22e6a170c123026e0214057801105be4d5cb0d42df826e048c20580af263e51bc2ec8085026e102400894cb049250a42168ba884a315642854137826e09420ead4a10aea548c04d8198826f0214091801129f252840ea4085810a004409b812105be512c17080cb08125154274825b0962480a274c08505be0b8406584090022532cad489e1049644ba258c4490a7612c42598a9285c30b7c170875b0d16127c274451bad0242ba274c08505be512c09b85c689af484c245d225076a47fa16fc1370242048c036806b010a004400084a30916032ca65840907c218f4a2a87770eb61e6c3c784c1012601e42018d0f08161d1c2748f1b0bda186c2b1802b05320b7c5d4448b810a032c09b8121010a00440ea86c72942026caac863d0eb61a2c23f42e1810a04dc090863c85bf004416f82e10b8a502457b42e1885a2fec2738af085bf207c091806300220b842458a8f182217145db8bf515ee301c3028099024a1bb416f448b8a5610b44458a8917f22ecc3e28dd4890b000419c84490c6e14ec2958889116e53144658c0a88ff2b8cb10840e83ab167412783b508cd04de042950b0022048c0358795044e0c8c34386fa810b021409b8250810b02145f3812300d604dc113868b2b5a0004008848503aa11fa242c72b0e620c8a23fd66b03ea1d3c6f182c702a20d8a0eac0110002101439a966b03ea378ca2d81d487ab147c2fc43c5895a3102169c02b05360b4a09bc123010a04dc057852686474f3436e86a503e90996a658735057104de04280010022048c132950b002202145f38123015a02bc0358227026e0c8c26b86eb011a125407f86b3194621fc15fc42d0b520a645c34265aa162f9c03594cb05721cac39887230d6e1b74239876f04c90a4e2598119ac3a0a9c14d8b7c814f022c30140858232021400080a706da06d41a7937d057e0a4c58c92ec857f029c9be8001069e06d41b68119010a0a4c2604271947e2a0c5338ab304e22aea149c0111e52089c43981070a15029e0089133023202140fb95191ea60a4cae784b70b461aec976842308de10d40538d512b8d0aa62ed85f085270a9c2d282be84a3004479486c71ea6463c1e58411082611a49764137aa16048c00882270646188a08cc251024601ac0428503002200041ae83572a3a135c1698123002200041ab951d09ae0d7489983610086021c08c8bd50dee13e409b84d92ce6193a029cc57092e014a128c12300d60214008950b044e0c8c14980010246010c9be80af2bbe1d6c1ac83c5055207446478011069e0f540fa855504a10f161ac808d0d950aa622c84190941094609186eb024221fc52183590c46010c128861505520f145718419811a0412154c46d2c420aa416a43c5878a0b5406c8484878b03ac18c840c8527021400881232a16089c191862303a2323c05680af00d6010c000829303ce146c1b183d50566158419b83590eb21c0437e93e708f2101c348432383a2323c05680af0086122ca9e807b06450ba62b0810503310b4e015829913b10466008913317aa0932042c12102460044000806b08fe542c042872b0e4604642c3956d0bde06742b58265805e089a08cc001010a1cac391873508fe048c035956d27ce04840ce8011044e0b4c0fa82e9265a0f12042c0112cd6048c035822703ea542c23f806d010a577c3ad85170136004a042c0112cd6048c035822703ea542c23f806d000209942c383fb2b5a3334b3480e9010a04641b14265802259ac0fa800104ca03a41b18d71078b13041e2424f849e092c1308f3c84cb0044aac809b29420752126c0010672099420c8299049911fe091806d00d6004405780ad081218841b6950b2bbe4df43c9966b0816023401680c901ae11fc11384c10ffe07d2310c00102460044a65950b0572089c00087230e560044204812103a2323c901819d0c42099a15cc0ad015e01b4035966b012602341b1802d06de158406482b90c89188e311911d049641d2311c2632c4909461318251207a40bc35d904087cf004426b84cb07cd18862fb85ef0ad504d609a819901a20cda30dc08d012600b41b181350c710c5e18b824b04c23cea2f8c325048516762ce824b04c23d0a2f5c3ef0fdd17166098299173d048e05a80930246032c05a81230b8a06d42ecd357024251522e2c22f067e0044a65812300023c6c2fa840b08060c541f0836328de343c19b942905760acca7480190de244b42c843e18eb20f82176c79908e5048e09180b483af17940eb412382460bb4aef875b2d5206d404680912862145a091c2ed045e00041ad834f06ba048c20481b506da0044046840704820c5445784d706d2085c1f344d78f06572431086230496453a20ccb9b15ae2e5c5d0961714cd0da602f81ec86b313043af424d857e09342588c0e8247004442384190496532c09143238aa60e1a176c011045e586a132c00106720a9c14d8265057e2df46a78b7a84d30b4c23e4265854e0a6c568424d80020ce4b2b82be846328841318e7683e71c942ec4187aa6a061c0ba855308f90046008824c83d31e3c0f48723055d07a6306827500560dcc2f5878f0be21c8c2b5819c82771d6419b411d8f324d5c4428472802309cc00840a784d2098c6fc404585fa5462008c0450022032a022c04504ca027c0088001023a) (ReplayFast.packedGroup 6 0x4646d085f90e560dcc391845305a604dc2c984c282330044010857f01a60b4c00094cb226608c403180af0572099439587230a6e046412586d10b62532c15c87230e6202b4057840900d6021c2bf8093011a17bc24a862b0486033c1ed85410cc5092e00087310e5600442bf82d30dbe17bc2c94119823200442d0800106720484ae68491096a0dc427f887f037653da118c0110042034c1698137046208940e884cd191e143c18480a10806109a118c1370042034c20494cb08164ea4b1b829304963a7489783c3227904de0698021002200042bf85bb2cd61cac391955b092103ae15983628043034c16980110002008409b85b701d6088c79482312962345c001876b0eba144caed86d70b9a14149c2963c8463004479486c704622dd413042319e521b1c8c78bdb0375057604d8094826f00840ae80d3002204843aa80eb04463ca468b81752ab2187a075c0b50043034c16980110002024c0468021044602bc24a80eb053216c409b82ab2bad04de00880210446034c16980eb0532023424a80ad015e024c00081370486098c118836f2d35090e28296a5180508c616980110002098c43f952503761baa09bd6630526509c1c4948b037503ae0468495015a02bc1b88567298615440cc4021811a024c048815d01a60b4c0088001004203ac1b981370b6e098c11285050a260a240f082c3005904de40084c081d7008404980d305a60044000913301d608940e88c8f04c65a941188623021e1524163813681d7034c010815d05a60044075800083170b54235867d0d1e103423c8363274633ba075caff0126024426080eb036e140c05c8363013a062a09dcc5309ce13845874137aab60c5413187652d4e1412075c08d01261d5426082450a06475c18a813b06c50086008813701a6090c2db808d01260244169800115fe008401680eb0a0a144c161826785120892075c09101a60b4c0468011026e16c41218aff004200b41b985b7012600049ff874101d617a41b14243811a0ea46ee83fd0526509c1c489cb084a06ea0ecc76b195506ee08c8433057d04de04680d30376004406981211a2e078c09b41bb80221d5412282310c9e0f34375415d81a60b4c0088001037606bc049940f05be0dfc11182670aba000c86b86b10b6e1a8c36b8435084615e40ae8373013e345c28981990eca190424b8663058e1a142f1415d9e520004363841506aa0574120824303b20b521bfd4db03750b7e0dd809301a60b4c00882df0446099c97685b70d46140424c82931a2e144c3ae965e85bf06ec0498b7f2c7e0b7a0ddc37f09760dfc0dd868b2c7d0a4e149913286ff06ec05a82678242034c008822321ae345c133951885bf034c0088b7f298e16ec2c192ed05be398a0ddc0d305a60044048808d020a06ec111849521ae0dfc14c40cf819e1f9c06b429981a6004409087551a2e54f41338622843b1abc2ab41bb837612ec10e42638b6e1b442d8827f0a1e0d8c126c6fd0e0218aa10ec1bb097206ec09084a301a60b4c048808d020a021c0088001062a08741268d1727fe07840f1802d0b76315c2a5955f063a03ac06d421dace622ac2798e6b06c506ee04680d305a60244082963f0122023400880d305a60414a6381378b76160c1d440d3826e00442dc812118aa04dc0498087002216e409085b50b5e000440f80d3098206ec2f086330bea102c20180790e8e0dbc1f387070c12329a0ddc0110b72034c26084a3026e02340498091010e048400083390c760c6c3b0878f00f206ec05780ad05d2071c0e4802b066e0a6408f89d313c60f7c49341bb81a606ec57f80110b72048431d875b15c506ee18a8aff002216e406984c1000204dc04981210c761e3c03c88ab0eb61ddc18d84a3010e4c7cb10840d0eae4ffc11886eb066e0edc1e182b3043a47ba069c1370126207c04380110b7204842da85af0002034c2f086330bea102c20180790e8e0dbc1f387070c12121c22581bb194e1aa4131806b015e02b42b0851905a90f9e000833900560a644e989e3139e249c3be8cb487af0244304861a84c71024030424f81d600b2091c02d01d65a0a069c0110b72048431d875b026e023404883d70446345c98f81230006034a091c24f229a071c31140d3802216e409b808d07ae02bc05681210446345c00080930c761e3c3b0875b0eee0c6c40f80910712193c0e386c70b16155c24a840d0332034c26f84dd0246098c242922687af00442dc81210c761d6c57f849f16320e247868263254a0f1e1db8eec875358dc13183178d3a0c5c76b83bf1dd10c5e1e383cd24f10b8604994cb003e17d403c86fd066d087640f80110b42000419c84490c6e14ec1d4821d15aa0f5c53f810f151904de09b80b485bf0f1c21a4137802204dc2dc81210446345c79482978d8e343c130c0030821093e12d84b0826f00442dc81210446345c000868b026e51bc0db840503aa021209bc0110b7204841118d170b6a0044ab68001263e000c04281c70552174c0dd84eb1632130428d8cb104c2048e84783ab2139021612783170756119a008c0850022048c09b82970196586c1b680af00020054a7c95ef061605641a7813f083e048c09b808500220a5c065961b015e00041a7951d06ba0db4af7830b02b2010caaa83e6852f0214091813708120044a6580ad08160b7cb0d88af1752))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4319863105c2112c00f407980e2024c02883152daa16bc2da801100020c6c0698079066e0aec27b84790bbe0ff49b2405180e2004402883e1019601b4035950b29e617d430d405180e202b4028863329120144038840929e600449dc81630b5e16d40358001012617d403c83d702be0a7486b817909824bca0b2d2f12315057e8b1916907564592028d4f300224ee40b18071015a02bc036806b02820594a37805102be1dac121808d092a5aa414e416582820c6ca79835921ae0a74069861a828300040b24071816a05041f095ad002206ec03693b92a16089c038879b2ab206dc31e826901361dac2ab40718282089c00893b900e2542c000868b00d617d407a84c101d201e46b881f50b3e08d45f140f581ea2c6412d94c703e906ee0008d4529a6325a0a0c07100224ee431981632ada1a2ca79812da63e475c000814108ce18c431985b5037617b40f484c1097a007c096853b085a271a0f4c0f51632127c2758a19025a12dc47e41bba1ae096c26080f58002540a038d147002301c400894cb277e03d40c5c40902d300049b240f58002088c2048be280e302d407a94f302d2341c038416980d603d400882270ba605d4aac86c71e6e071c345808b0247048c0fa408b85de022c3ad876b25f9048e000859f024311fca2140f58022174ca9181c703ee00042da85af0c6618c423c80b5090e088c68b82a90d8e05d46538d0f2ab22c64260816920a2464c6a8918a8023032c00893bf0b6a03d42d5807b03c2078c0e3933f062a570c57f878f00f208ec23c8091024503d605a80110b564efa008d4f3002103968268d5123110046065801101ca1b1c6878261002202d4072c6c7038e549403d953d01ca048407a816b815e08c2090c46d08e21032008c01102421b1c6878003082201b40e395252d4a01eca8e80af015a014417484c082431b1c68780110006512c208806d038e07dc000952500f6547405780ad05d22c648288753231500460b580b50b5e16d40e396a52a3a048402883550eb62bfc571801082d703d405a8121ad4a18ea07ad44b00021d6c57f849f16320e2475683b72331034e3c78228811715ac177408188a64eda024c0812be90116278942a8043104420b84f10ead004631d878f06c6162c18e818a801f034c112400180220004010800f008a15fc0248be72c360dcc6d085f90e561c8c22985be809315fc5e593ad0e56372c1b6808e808b011401081210022022c04f800f01ea0a542cd939917ce0dcc0248f29000253e414884730a1e1e5c0b592ec8117011400780211bbd011600780210115003e0248021002200040078373013e56949df860d008a15fc6d093a1016a02dc28881e902f706bc1b14045801e5ac4008800f277e166c6398049004253cc2e0858302420114a7c825b263e4bb426080270ffe110c4604121809202d2042c4470935003e0248011024202d4010931f001e15fca7c87a70109048609087950092008405a863b29f2272c7944121824201240108011016a1a2c31d81630eb60bc43789518811f023c5e5416ba97605ac15182a50c2105ae220816b054e50820b5ca4b09522d020a5c57f07a9023e0a593408117170c00840498022012401083a08093012404f837300420cfc0088001037605ac0d7808b02b2023c0bd8295277e03d20bdc59b00be05ea0ddc09f0afe3684a97829527fe4ecc197864b04bd05ae0248021067e0044000816b0022008404f80f5052a00049ff832f012255540dd40f581ea52f20ddc0110b860dcc14a850f0b3645041d4416ba77e4ee403d8c730122555499f96b115fe1d6c3c793b306c6160418e82d505de1bc48a68a2d266504662d680ab04fe0d8a029d53d0a961e9a024c0212c3602340498091067e004400080490c6618c4a65840b0bea17b4329946f06c60924a1480530c5a02aa024c0212c36023400880490b661e543d786530dd6092421696db2851014e008857f0042586c19f93b7276610b42cc858f0de21642024c1210042586c049800100a218ec3c7836300225aeca9e862306b235c417e4021804206d4a78801117ce0484024811906da00440008755026e06ec0004049811a00440108be7036a53c445f800106da04dc3aa95df0eb64df40298273009254f40b58358846302b4064849482d70414b3886ca823305ac1118d1680a700840088be70232014c000836d026e1d5413981bb869e3d1208cd4f30041029e2bc857d2816432203fc3370dfa1862029c02104e600849be81b529e22f9c1b68011000206ec03580ad0eaa04dca9e8359117e029c008802117ce06d4a7881bb117e1d54a9e800106da04dc2a4807f26fa0d6431195df0eb61ddca7780870232044ca13808d00da01ac029827683770894b6a80212bbe1d6c0da836d00220c54048808d0aae034a03fc07f004104661388119053629945358a5d034e139c2f28ae4823309c414d8a2e81a7166c23e40218022034c010857f0462088c08c84d31a2d046600880d30042046412585b103761b64368857f05a655b426141bb8022092c2bf82d3000255b46ee82930b2a146c2e987cb0376164c42683da84970044000956d026d08c608c80b4826f15fcb57966b0e561c8c2484119802200842bf80d305a6000408c8373013e36842fc872b0e621c8c2298667026e088c2e5413780420004008857f01a6) (ReplayFast.packedGroup 6 0x5760ae8a94852f0e9452c4249ac3e0d2c19e8b3c848f2b3c5608ac284870aec198421f951e12b45ff4217947a12b458441ff80da125408280d7094107e68b4962f22e1062e27d819c80bf0744647805b062a017a0b8c139208639ec101901e82cb57dc73c4139843e0e6c107820d1d1904b60e287630ad60aba091cd6303f2340204ac095054a0592069c2f10ace1a2a055c0ab20c6408410490848157062c10a81fb21d9022e238846f05b1020626086af15c501be3008138802309242fa80d3049200040408249025a18c4319857f01a601bca40804f0022022c9dc8163024617b4049801901564edc2cc95ef00b20bcc17e81708247034c124840900de048a096c12d01a5022e06980af00de0924a65808b277d034e05a824900de01e42e980d3009e004410b857f03fd085e124806f00f2174c00880012c224efcaaa804717c507fe3198631048e4efc69080ab048501a6000806922f5062e86c81ff23d1046619680d50589040e352851f091d01be08c87952bbe092416982a300de046416182d3049217d419c801100020b040e28103042e23bc4a68959128e12cc9f682f7057e0a5c1e7840903150b06124806f023217b43ca85f3058105765a582fb177902ce04981af26c62dfc9ee80b308aa05720a8c09327ba0542169c06f02321e5412485f30bda004400b82c085871e5412485f30bda071c160c3e90cee0e7a15fc0f908390ae61e88ea88567294c5a282f7165d064e0c98abc820707140e4810305d60d8c0498b7e8557159c5bf42a3ac6a51ba08cc11900de0004aca8b1c84e3196413889e124d60ed49404271ac560ecc68941d5897a531c23c418ba2363da412a90728203475c26040858202021208cc11904921024021806f1a4a0044000801704e21bc40af41198232011c345806f1a4a092400894f9002a005caaa8529277e004ca5082aa823303f4037c249000201bc05a808188124d92037c06f049218c4319857f0022020415180930bda046400b80ab8b2602aa08cd5df06c502568ca9189075a46a2040c2490c66577c12485ed2ada1a2cad6806f0c6218cc2bf801129f2005c2c98119035e115404a406f80de0754124406f8102024c15180810492062c1b182490c66004402180af06de01bc9db830b064e114a040c2490102075631995de81030a8c34580b5002207549dc816301021d8c155c2f107e5020612480110c6655b404042a79e96411c12a9100854b0efc1d9918683ab1a2c1528249035e324c0ea42a5849215fc2e981c7002202d4ab6863106c614449df8242854717d4124c24901950a7601987b28537545c14bc297079e0f0c8fb429987962bd214bceb707823afa14ac2b3066d0a2612b826f1e8509fe36e846f0dc505ee18e817b0a1509c6aaa8270827304e41b14263a59a098c95483cf1dc1098e1da83b71de1092698f827f04c65ac4124800105125a948248783076e0eac73c800304c90a4e01886e885131b0c131427f84fe0a241498001233a0edc7594293a63e0004001919d07564642144c27f000246ba029c0530f0509fe12b827f04c61e5412480010c765ac4b5280731d2a0edc3c1427fa63e098c3ca82490002000c31d96b12d4a01cc3c183ab04c909c6a7c858e84c7098c138827780021e0c0f483b700e509c613180110f0610ec134c26500020eac0394265800244fa131c0112d760924000953d277e4ecc2c1844f26c90986000825fa09a45ec13691ae84bb097495283cd1dc109761d983c6803f11dc20940198032007c573834315f90966aa58a8e8497399c73d826f1d81092600880b5228e09242d996b129f21e9a124c249016a451c00896bb048631cc30f94f91be9092605a914702124efc14b4243816a5aecb084235a2c2410c136917284633c9c12e903c84530dbc18e81c305a907a6000958483c713048be41bb800235146c3825719f1007e19d834915dd00661a3834d06822f72008c01f0032062c00c8011000206ec0f18e7920920edc82641e3800209b475991af076e46720ddd17b1d4a0edc8bc40ffa37609b4828401f816a0066008804f003e00642dc965d0ee60f843ca80af289a02b40358227005e03fc29e4069a3020ed48bc40198022014400f85b900d6013c113965d22621a2c35b86b30e9e161432b8018803f01a400f812d8196102407ec00117c5022e1bb80fc803f022c0348223277e532c008812d003e05e60008d4504a633e200fc6310c6602bc027808d003e08c416b41718002410c12990fc825b1024091c00101eb45ec8bb83ab22f1022e11193bf00d2004400083e50d1901a6008805100f201a407a85d30d16013c045822703be079ca2d82c10e0d01a611193bf00d101e60008079024609ac12c902a824700040b8412187821d4c82a40f5aada0044028804f01ea1d643b285cf07c24bf42d78479090e197c16840f58022014407a809f27724efc639860d03c6308431e875b0d1656b402780010e0e2fa49c2812081eb0044345956d00d600040918467025a089c88581f5005e167c3cd80f5046a527a096c0110d1655b40289481044618cc096412380221a2cad6805100d6174c363945b02ea0fd4aac8123044d034ea9181ba80f30004a684071800245847a3826b2085014600088bd208a3d24137918280231324028822f00a201c400893b92daa08940e88c8f062a)) (q (ReplayFast.packedGroup 6 0x1a2435193f90dbe2d9c36a87990bca39cc1598b4501de35c41a4966083fb0004b5b41d5aa8200042d081d5094a12cc52a8a4f08661a8c9fc868914b21b7c0aa87991166381c52541d583d616840008a5316c612b45aa86890d461b7c9fc879916ce1b545a285e51d8206a4a7083cd105e22b40aa41ad83525382078c0f1049d05660ac9340833f3ab4109905082b73af40fe90e282b3166c0b8415790660bca0aac0010bca18a208cc5ff02a9045e000916c812b07ac2bf85f90b7e16642a14081813e05d2032c00114b229545298a4d149617940d685fd27c50166000823480af153c2124053882e104426887428093156c08b4017886238ea00ac001002a35dc6b783b50756361421d8748802b000400a8057002e11c423b8bdf08f610ec00880432aaa132c370808f2a0a2da45b2843323510056000801700ae02bcaf7830b00b2010caaa801529f20a9c9ab848d17c602542368011017a07ac34481570a2a01241688119058a143c194952f0405012602494c106c60c9c287952f04d2014a00bc00100ae02bc00b8081027e57bc21d840900b20044021955517ce1234265806508de1adc199865122d2101c8d791b12d2646ac3858108827f1e5c203853680cb015caf7843b081202b4021955529f2504409f95a1033e0194130413f850e01cc1da87828103005c02b80af2bde0c2c02c80110086555403880fd017a1b5c24682c080e3000404a401780ae01c40ac8017080e22ba00bc0810002005a040c057015e57bc203805929f2115c571875b0ec60e2c9a6834f07fa135409f401780ae102400885c3015e57bc02c80ad008653e400b83fd2822081c1d1875b0ec61dac13981d5071609442ef40718022170c02b80af008600040ad8159080e0ff404085370eb60cc4038408188de015c20384092bde016402195550102115c17e860682b7004402b80010b86010caaa8159080e2f7ca0884cb2a090566008800104a903560ad81590331034606880d4867b1ea422f433b86e20bf46b1431b8ede1d8436e42df8baa0fc2157cc33153a10b4559429f8a9e21fa10dc21b041a42ca108c21120d50a5e6f78bca82c7164c9fc415d8f1a1cea02bc16300ad042614b815c80af000416f80472aaa0abc21d810908de1adc00a80170a52015c00884cb2ab2194414f42df80ae0b7c14f83ab1e9a4674137904886071a9417042af800200442e18015002e042434582a7008e14a4aac808100e10a9e00882558b862f8a084c001021210ecaa0825484b7574c18187aa84ab042421d94110212011c21d8017002a555429484cb2ab254120f5c5530a9616fa084c109002209c4a5e85c30d0e0762084c10902c70db402b82850d1609cc0da834f0a16451a084c01129f21a2c12a82712c36058c0848d1682c7170c2468de302c607ac9ff8c5f0b7d095602b825481d70b6407582d480cb0f2c0324255853e4bb41df82de802714a400942438ed607c63b286630a9d04b620884cf082d011602284168207293459682f7167d03965818767162501961d9919a80af015c03280110afe10ec00b94f9297a16fcab6887f0d4259ac28e87031181019600094f9002e015c081868304721e3455683330d420abc07280650b0e17bc1f4410380ae1a2cab694f9002e0044b3581030996039403285870486119c090c3810ca103962e994a102e61adc68b40658d16015c00b94f92ada040c26582a700ca0484072410380b64e640f881031bc61d7472093fe822f15342fc410b8c921d2a02bc01100ae53bc1428bcb04e659aca0e84cb069e516caef875d26fa1944233408fa38e52348b886b922e901e62a7842a80e30bf40fc405780ae01c4aac809b013e01d6a50807880e3015c03a82fd00e101d612d810b094e015c602837100b601d4047410b84b6129c008966b00ae016ca0e8da10bf21614047d38f05b1015e008808f2ab2140c34580570136027cb3581f129420fcc28182eb05e203ac3ad9370811f0004008808f05fa3d1c821810b178a0d5c391872b055e348412a90fc8217410c01c8bcb2cd645c49cc85710996095443d90fd0fc2333441d85872672458a047c01106e2045c39585f70bde0c6c047812d0ad61abc26588ef129a25644b089530216257208bc25b00221e8408b83631ae2040208bc011022e03a212dc0110b8609c412d82fd080a2f7c72e84cb2a0a135a12dc271080a2f7c12d868b0b0e004472e82eb05e207242b585d31b96540a198d55511c50cb689e82551f3109ae00090511ea209ac8be431b978a150a09dc52102750c26ad2864c83bb071c0ee405580020152039c00100e501d62fb8074860f026c222428780024be2096c75b0259061e1438186848700442694177800205da101c0010d190806100820283f71bf4121412383f6048a08cc65f02310bce0008382821712bc08542e9aade52ba170d6a90a2d03fe00080ff22f90b7e823919104de3d2a16bc2d501b2120a169c41107ee13cc20b42c38ea649d2160c2d506d60b6209fd5ef002a04fc185425984b20b02107cebb041e41aa12cc25906020c1c60842c1968a2d941828a528423084490b42a38982315c3ff428dad52163a124c28d0a75081e25194de81ab03540cc4201991e081c1008c688407323c6b1820318dd07ee64781fb040233e2091c123191d075658c914d0ede0752123c249048d) (q (ReplayFast.packedGroup 6 0x540e382e3004206dc9ba8023294100865ba800300410b8e0368529092a01ecaac42d789de110c33f85350ec6311a0b2c16503e905e60c78178858744945ab42bf8a1a1cfa15cc43315d10aa605094b1054f01eca45428985120ee415c40c38e1e030c8e4428ba3821c348e141298eba1d9439c40d581aa2b3204cc099025101be037828a801f003c11740a7814e425212bd11920e2095c9164297abda0a56afd854e8517034416742899d620eec8cd4231979e086e2178bbe842b3eac11882891f55083e0a384ec82f3065406d80a480cb05e46b3406180ca01841074211842a086c1084215a35a413410a916885031d9426d4279ac82519201bc4b9006d07f63bf81fc830f063c0c341758bae05d2130c1c70bcd09560088a1484a700444ec4251802227ba127c011133d08de008890e846b00444ae42218022130a067c029019d04a62fe8128843f07141c3421989f21c0a10bc2f7057d03565b084e316c9032e06580d482c7058cb56420d8ba21b520bac28b02e9081e0ef90d682b31d6c0ac42018ad61592054c4290151075e8cf83b71d69075621b86b4806f075422e803683ab126424d875b2ca5073622d9528837310cc09d419f858642ba0c5c02d014a17aa0c1c0a50632109a0bdd4c72c7e5aba0b8cb6d16ca139c56640a9884e109405495e482df085c25984a51471029605286c082cb017421541638eba0a020afc75b046d056e3ad87630ed6062a0acc7630ed61dbc0c5415782ae304c1a68af682af0d241a38b16828b12ac39c41398002057a08ad22f246a1c3c9164109a30a460c385917e81ff000499d40d584f22b6c51a82ff15f5032e1a683470c6d02c62ee8083028a062a051c21f09661294545408f85a2553c16c4061841a0864741403f807e37740304075861e0b8c0e740618146000403a8061011e00fc9be930b02ae0fcc08481b30b0e10146f7853306c659a40c182948147018401f937d000215fc2e193b727661e6c2cc863f2d82061417882fd080a057a047c03f027202c414b40618002023c0308f5325da0f4406a4061811e000401f937d067601d42e196bb0f3601842c1914727661704229832501460aa2047c00100ea0454065811501fe064c03d803f26fa0cec04781b715fe578c6f7831510020bf40bd82eb25ca367a07fc1152615032e0c9864f050e07a407f8140811f032c8b8917322d218745b48a55011e11ec9bf415782ae1e4439a853082af161c6668109880a5b02058c40b2d8101d601f81b7021202c404f809b00ea0424028413988124c2a084c093007e04549bb81930a06042208ac0110b85042600083d9230245f4752916101ff1afc08a8a56812b0b7c2084065a09a3aac109916880b302d404882f8809b06e40b881392c6100fe0ab9541000200fc0ab8011195e019402681d900b2441c0008caf20a2094c04a917c80b315fc0e3805880cb1684000803f22da055c00891bb02b2160c0cf905101fe193c976826d038e01ec02581eb07fa1ebc2df955f0b26058c214859b069e0a34084806482b300fc5c84109abfa0acc08481d70205055e01f800100223ab400085c323720f3c8d4412b865a42ba03ec07d0e85047682982131d5d007e00f8410807f00440ac812b007e000408e859b0b7e160c174414f869e09cca8e411d82720592085c5830f9d03567598e7904de399201fc159007e1a242e1404d8b021b34369868307a900fe026803f05b101662e181eb02c61b52026c159007e05bc095820100020164085832f00f6053c35881711d463f7c82194b700620734026822905aa45d4a8e92ef187a45ac06c80c7023a0b9c06a80ea829f1e7caaf834f1bfa0c7c2c085bc8217055c0a0405982ae39d201fc1590b86053c02c86b100020b34163803f22c645d4821810b22a500fe0ea803f0256160c20387cf02b5075673a814f83aa053c027857f0bde058a0eac12b04020b340ec809483970344162416f896600fa0abc15702de053a0adce8f0a46056c838416f8afe4fe435085be807f00fc0acc193025500fe01f85c282af0564095403f807e5502093ceb30426415a01fc127007e2adc55985e50256055c18b85830f9e3a4a0abc127029f07ac36a412782564fe434187630d421a9401f8ab314ea16fc2bf85831a5e5a4c1b0835706ba137c51e8a81151e0b5c17a878901ba05ba01fc12b0d1223640ec8207007e0c0417d81d50d1223640ec803f06020bec0ab811503d61b542f280011d6500fe34481eb0daa1684000803f078a316403386a31d863b0436f870b0f323af4607850909e6053c5898c4b105a0e743f8826f044100fe358868903d61b540e58127071a17940338ec31d6e39bc0ce803f04a1049e0f585830ade16fc2cd8e9304de095c0938fd31bfa557a0e5c6b10d1207ac36a8001046a093c2f2806720863b0c75b81cb033a09469e88390849f019c76042358b0611942df859b1d2605f42f28750840f1a2446c93f90f1a1a849fd85be83ab303c1768bce833b19c429f866a82af304c1768bd282575414aa081d5040e04ac2d084a5033a293c21986a327f21a2452c86df02aa1e6445981571495067625982068257295434484a911b2076439e8b570d464fe40ce8b6b0f3257f45a395bd1ae2525c99682f3167253d45af82ad105204ac96e4207aa8207545298113022a2d8c0f584ad16aa) (ReplayFast.packedGroup 6 0x20b40cb80012691065e0318011055e064c0cc85a90342065c0d484ad282e1f1441681bb085e06b41508c93170906ee0318011055e064c0cc85a9035212b4a0b87c5105a1f0c43780fb185a57c43a28001050506860d484ad282e1f1441687c310de03ecb3a944115b21d14af88c2c832f00440cc85a90326018c15781a9095a505c3e2882d01ca58543b681971486003419c819f8d06141c1998384833306d4006935709822c642454197977634741da88de832755942199562831700cc01e8e7081b30b546fe80d882f707dc00a41758a1e00fa0b9d1890ea6413209dc75700f6103a084d18d0ea6414a067c13b1645030e9428eef07624a9a032c10901860a2a003c08700ca001c3a4406580ca033c238873c819f065c0c484710ec218fc657876f08ca033a032d525059a00040324115822a47b48f3870b23d505162bf966b028a16ea0a5c7730eba1dac318814a82db027c029415b884a05d421341458db21b440a54135845600fa016c0d1039600b41738076825b41cc30e906a81930324195412ba9aa059208cc15b09310406047859b009903de2bd80330426073a067c49d16310326027878d0b6216dc0a2402d805a079416240958e6e025437a86f30c55031e1138014812b0ccc39b408f83ee00540c940858e7e0a44b49407989660dea038c0c70de61bd4315823880ab005401f4053802a02e2014c0290f0e1082014cb630f022d92011c36d06e20bf2010c81328c5003600a8223001a008c00180290d161234010402981420ff4213402180a600540068be7004201b42db80230006503c40f80a100d61684ad6868b00aa00a4042822d01290156001940d0dae11c4b4182d5039201e2029c01500da00342db802300060284111806b038e0aa4ad6868b005211c403c959f2d0500a621580790cea0762012c2a127260f72011c139002a088c010800d004600a4345848d17ce0094233804580220abc2d482f70292004415782f7008900960128015001a00a4ab685b70b6200440e382610d3e0e4c02440458436523a012c015044600840068023005200942db85b100d601b48a38411038e020c2ee93a3025a00b40298593057a198a012d56d0b621b34369802502e60b7c28f8410804b1b5c345848d2ada2f9c2d08011004a56941bc87e90386014c04285e1012900a600686890046005400680210052023402240298052015422d807080ab005435881f70002464c8d8904d23120f248d34029802a2f9c035806d00c6004415785a9011a0c0c0148339008a03c420d8001054a085a022c0af015a021c3f383fe8053013c16c82d1019a1252011c00d0d12023c05080230802109a011c08f281e003406784a3004200545f3802300da01acb3b802d06f2088c0148e190b42018c07b8045084a10343b285e109aa0322022d40f09460fac201887f009e0ce40e380012aba01543c18a3b008a085c03740f788b60b52067c00d03b221fa02ac1c700a900a60e496770929008e00a80a100d6023c0578023010e033c006806d0b6e00a443f876b0ad207c2047c015001a16dc035806d2ada023c011802901ee21fc2a782bd04f903de01486d70d9a1b4c07b8425090e0b7c31540f780521c52047c01500d601b4acf802d038e451c00a806d00d6567c01680a1016e06bc0d0800d04461a2c2468be7004216842f0808f07d60254064c1010022032407b823705ee093a080c02b13a623f408c825281ef013c19c80c904aa05b4af04095812a032412a84b3046d03260278339005617fc0df409593a612cc47e408f802a01b4035959f005a013c2af8011081e1cd436a4085838e04ac022806f010a242c2198236810b0bdc995406f93a610cc1294045933610cc127400d802a01ac036801119d222fc042800d00460234022818b07de14b42084045802a01b400888bf001a02340118013010a00840fb806f008a1a2c008817b163203dc0cf406f801a0234ab6868b2b5a005400888bf010a1d5401082230982435c037857f012a13acb39845908fe1d5c0088ce90eaa04dc36a9389011d01be04680458822020c8a3400d810a004445f875500420054035806d005a011426081050192003405080ad05a500360108011117e0054036806b005a021402284c1020a032462b875502020b4c00683f9015e1d6c3b1876f2bbe4fec0cc816b00dd04060108011117e0054036806b005a011426081050192088c86b8ce90eaa52c4430948b0b02336c05781bb033205ac16040858022000c2c18880808b021402292ed195e004409b826a808b02146578011117e0054036806b005a1d5411180ad015e05ac0688045048a193c09b82ce810b004445f801500da01ac0168021010a2c6207bc011055e290c2d483051d41032600896af012a315ca634095917e1d542bf84eb094101160088d1717120b52010c02116ea5564ab68003013603246ee87970da203dc04a804481ef00443cb956d1bba1b44281814a819300840088b750eaa000caac809b16ea004428186d50089008604680150022008424a8381117d008627e8503036e02b4010937d0a6e1d643b0813501920344167809306c500860db80150446071c1718021015a008c00880f706e6345c06880d70ed61d743b285d703fe578c1cc86630c56040207bc021002a071c1718023002254f44e5952501ee1d542878ddc8043)))) (q (q (ReplayFast.packedGroup 6 0x22b40a68155024a30aa012c01101ce0e0401783390006074420484070b4200ac158809317ce11c4232881f02fa00cc051802513f9039e1c08099005e0ce400181d10812012c0328011011a024c5f382af01da039440f85a9000201141be882d0f8a039c0e382b1083603cc06e83cd0245039e01783390b06074404c838100ca2f9c025808d01da011400880010126207c2d4837d10621f4407285b10006073c20483fd080e021c04a83630eda09340ba80e701ba054c385825c81cf05d416a80fb037e120204cc099002253b2071c6b10812101c36f81cb08ae00c204cc5970812101caae875d0ed600bc00181d1039e160c1fe804b010e168400896990d620e0436f81cb0946115c25d82d505620d7c018876d055e02340498be7000203b41b180e50b52011415d839d0efe5a1c0c08c39184a2e546259425013100c601880e30ae6039c45d87e328723a0c8358fbf052642b2073c573033a19b438586472579038e774930524324054960857b01cd019600881210b8500de2a391ab234246bc0ca91a6805f000416c8465080e102439f8003039e01940178eab22d2469c071904c805f00443b6802f070200dc0eb842f1576305c62e91251891075e54f8bfb186e449461141d183ee003402680110215073e00081cf001a075a0e7c001236106f691681bb20e906560de8394831b00047ef4105802a128c01f40078ab606340ca8105000e08fc19a41cd9632078a0e5c47108f61b7a0e1c279056500ce96390af25863b8c95d92c900660e5a0dfc5df0cc106ee01e80890fc21efc3ed886508a24c742729322836315e499c4147828e3f920c0c2750056144a01dc03b030106b634780ef06c20b6204ac78d012902de05a80b70142004a0b0c093281e004c05a410fa42a48b430e922a81cf043c0734107820e1d6c3ac81608077000401d40b98bfa10bca174081810202e2086c09f1a2e043414741a3800231420d0c09f03be131c68b828f001a099a0cdc0032ccd0666112803e800f001c0e54145800e051208cc0070231003e003800e81a3001c0684197800e0e4a0c9c0070a85064600381f2826f001c09b418f800e0da20c5c00704410626003821882eb001c2874077800e01da06bc00701ad0586a6484432bf1056e00381748247068c8ea40538142014a086c0110c2e4fa4133800d044d036e0db81b08163001c2bf86d30d9a16c428f862f07a90276a6a86c702b5020600880b1021a020405681eb044a00440868081016206540c3809d0e9e1d5204ec09f021a020404d81870482027404881dc8163000405880ad1cf241341e790548163043404f809b0482071c00080ad032a063c9b2804b0162098c294847108ae09b406d831d07790436056827681770f0c13240238fbe229c6da40078002358c0868d85004605846c580070ede1d8436f847119961ac46478cf9024615ec04487db0fbe02ec4538db51af634dc6e48d6082c31a240868d850047001c2c18c8f03a2066c011822500060044430410d800e323c0e8836f031206441b685a1041204346b0818b03260b241138d6702c2091c3418022832716840868d610316332c69b8d7b1b1615b435d8db511761f8c1b28cf88317323c0e882cb044e064a086c007021a11ec64782dd041216840e883711b160c6c35d82271665043664782dd1996062c0868d8a83171684003876106e21dbc237827f195e1afc0898a78800f00043a48007078235da003c0070fce021cab64007800e062c006936283270c6c011418b800236120c1c01114a905ae0008ea482b302840db80528063062c7df80311d0504fe5a78b2515962dac09f8b38829f084ca8a4009aa2a002414e4149800e05aa0a1c16d26c103b61a280ec827f0004119413b836e04fa099c0070871046e1a98be4820f12e416b40fb864a08a2021c043030503e61f5842481db1a942ab40b185125532036ca430b520c14157402f915e11a429c402d8b0e0fec02b402783a610cc1244013805a0034009802717ce02c2013c0fb0026041c0764013805a03ec008802f06e21abc86b96a92976009c15193c9039a543400a80e900da079c0098495040e023409d830701d60b6420b93590a8500be016800d005e02c60228a7c805f577c3bb8011148600b41578063096e02c417f80f9176203940d1811b0f8e231c53b912a805b003407d802d008e0054a85802f01da04ca058c149046100be20c868a802714f4009402d8eb6577c07d802d080e11742348142805b03ec35786a70d5618943b7876b0ec61d6c1d18047001a0054a8580c700d60564017809f06124ffc11e9089016208ec078841306c602bc01682ce82672b8c24f40fb832e04cc0228011055e16a41828a430d4a0d14006823901f6039400a806d0aae02343458de306c6053c3b6834b075d053e0459540826700340088be7098209c41578285032612b4ad48133029e10241ac4133850a0d3c13981b506da1a2c285873281f700441578bb10b5206a40088193055e12b404981af032e03ec006806306ea0c04182804514860d1411c876d000207f41a4882d105220ac3e2881b116e525406e94eb02660664219842d274e13846134199802204cc1a4877f03322fac6258c93134906660998093035e10bc2f28b4d17c21c64035806d09be1b220cbc01103260abc03181990b5206a425694170f8a) (ReplayFast.packedGroup 6 0x1762c18094801f0c549ad800e80b7004458d8347182d015612d843304b1014e219800880731d7401c4051864207d2020c561043d00f6008800d0dae039a01dc433159100de2d4877501c900160f6805d000900a60148b47050a00a45a3834f00522d1c01d8037007a06d4029813e807b00a45a3835b00520a145a34037805253bc5a34029800201545658375030600a4028801704b600f402080db006e12e45b58b5f03aa4c82014cb63020a0154a8d93a727da015456584e300522d7a02ac23501d1014625f8054807b005c2e184b7008212e4aa0803c8097141c0af404387a629ea020c01103060b0c5a3403d85fa045a01ac035008239e2003c007002900ee0da816c806f12e4032402f826e54bc0a286d1032500a601484df005e0fac576402f8022137c29080130eda139c07280ef02a100a629284df0a421bdc3478043190e2f1407c85a900260abc219842d00020944059818901ca290c1a391252d22307c41884430fa213646de811f27ba021c1fe958d0299005e00b8b6526fa005c5b28503002200dc4b080a2802f00f400b8b6d00762b34219802e802f012c290801100522da401d8acd034e000402884df01aa22aca038b510862239400b852f0bc2224c08d88332aee2d22028c04b0a4200440148b6900762b340d38051112654142954051906655dc5da8b48809700ec5668b3b068200040088b6929de2d249fe8831111e01e452b40438dee13d4105403d80222da201dc03b16920004290803d035a2db41a4950527d900ee01e803b13b62da201dc03b008620445934043a7c2234c59d88b102620d44447816714ae137c0d595d8807b00442198b68807706b45b6403796d22db45a48acd069600dc5b28171086600049f9403796922db45b4834b02b22d4400085e5017100be1a681a709ce17940d1874d1a61008604080b4803721fc009400b8d060322003c1c9007900160f7842a8007022c00280032a820084003847708f61cfc002800307c61194023804f005e006c02d800b03b602ac5a88b6d16b20e9c92492470e16490a017c0070042014401080ad015e04cc101400b800a066a003c00505b21624023846318b6004c017804f0ffe126c24c8119030a1d8c00382ce800b013c01b800b0076012c1d1804707fa101c2a78005090211340528426800b0ff4002846504860334021404b8076002c01b804f08ae0e8c1218015007b02bc0468096807700dc01cc3fd0849002e01b8047009e11ec2c483fd001500de02880218042000c0344021804211bc2028587006e182c0b1403787f61092010c00d004100be58c925080430084011800107964602015c0012301008e0008008804300048be400b80ae109c32a865702f10026010800b235a034400491b100463f94826857108c6469c06282112a29008601080231fca00bc8d48111006d008682681f7001646b42b880231fca00f400491b101a2118c8d380c508ea46ac01791a92a2a21ec65287db009621941fe91a1098a12b421e400b80160034755400b8016469c00491b108c60342005c063001608942cd916900464134b6a8fe5002200bc8d48113001246c4062814f0aee46bc058802a80170034017803e80130024005800d0421002e0118fe5209a00f401791a922d2044c2bd86bd187a469c33282d5055a35d404480752a2a1f6c3f087df0016030405f87f30f7e229c40b80e1033a19b41868021034a518c2a2864305b620b441880d9101a00ec88282e504f60702004c0231fca00bc8d49169022641342bd8eab00c20022011c02f2352038c8d680ed00461ae407d402381da03dc20480ed020e455c16591b101c641348d6857108ca469c011904d1e9e00e4071821110f646b2083c0ed01ee038c108904d235a03ec2b8950111761f8ca9d803908123d3a07bc0e3209a46b42b8802f235246bc07b91b10d72041c8ab950111761f8c13795511e9e3aac0bb8783002a01ec0a44107858e097a07bc47b01db2f5c071c0e301da469c826802f235211ec8d8800d0c8e3aac8b4857b0d7a544407b40fb88f646c2076c46501c700bc00682e8805f00bc22b80e281cf1604b4440cf8b064d92017c02f236211bc068402f819e3aac01780e7209900be8d386470fb61f7c43280ed08e211a47f291ab018a33cc21f91a109120ff41fd8f4f005e46ba076c7e11076033c7559189006a06c2073c0f722d1038e067806102e5033e00680cf08de46c4826857b01c63f948b491ad06ca1aec3ef88a71b6a115c8d340e388e2033a068d365019f05ec0b940a3802a02ca015c57f0055026615c833c812f125405680d0812b166c015406589de041a025c1471e9d00de00a8eaa8067154c2a5802a8063488480081bd246900be38588a71106391410786b106cd00ae00885ba804b0ff45ed80250132074401580030b0600bc032402b804a000c2c1802b005f0044b3d402b804a000c0e7858308120ff420385c127661634000803f08ae00da012c099000607440e780e7004a056c3b1875901c500960738099000607440e784090b060ff420385b100562f9c012402b8d62012c16a803108ae198446c85df00f603b406c40258812101c01280950b6200440738583070200bc00181d107fa021c2d080dd08e21194077835f02fa207c19c803302de028c01580cf012d00ae0008ba52aee17f4418882f0fa2)) (q (ReplayFast.packedGroup 6 0xa9c00f40178006524c005800917ce001c00b801d29aa00142db85b103ea065c02a9612802f002400c801703c2043200bc0032926002c0048be7000e00142db85b1032e0d8c00b855b0576172200bc54f02ca005a00cc00300b1005e004800300ae00561f68018800b002400180050455002e018802302c2000c1a282ab000e00245f38de306c6141403040078c4a002c00382850062008c0018011002a0e3c04c4015804a002e0038285002600c4011800b033e009a005c01300120a1402780310046009c341800b0f1a16dc2d8804b0315001e0038003002e05ac011802b000605ac00080b5003601448bb4007802a0a140098031000d00560108003002e05ac011802d0056002403180a1009e008c00180150b0602d41538268802b002400182ab280a0054100402d809e000c0088049005200b47624029802208340a584248043005c01080258012000c05a80290d4a561c04880248053000c05a8009009e00c4048808d000208740e64025811a0c0a010c285002600c40228022802f005c00940198c5608aa00bc009050a0064027801710fe02743b5876503f60a54034401780620a140118011006d004e09c8003016a0024117805100060024117822500ba04e2004c0030012004401880230026160ca7685bf02021942009c025001200442e180310046004c157806b06022f9c2d440138042004c0548025002e000400180b508020472010c0130152005c0018001016a10040844013804a000c01f80090022170c368817f0042014c06980290046000c15480128053000c94481b50071009600480110b862f9c01280090022170c01080030062008c014815b005e0abc035806701e60cbc125402f90fe00a601485fb005e1c140128339001200440f585c3002e000c01f803d0b42128c000803100460abc2d4960b035207f49d3877f013e20b4ae0880d01ca0c4c06e80eb05aa12ec15684930bca189a017c025001200442e18031004600a43b68bc50012000c01f86d9007a008436286d1002e056c0c886f904ae010c197806480530024001801102fe017c2c180fe804b0024008817f000600040188023004a00a43b680cf00bd00a601480090022170c5f980210062008c1a485a9013a0502014c003004605ac1db91de804b000c01f8009007a008400885c306221be40948031004621fc32882bf055e0094033816a8043005c001803f001200f40008031002200bc0a2857f0a0e058c9b9803322dd005e001803f001200f4018801109be008419c8029002e05142bf816326e600ca014c003016a002400885c300420ce426f8003007e002401e80110126009401481450df20572014c09300420ce45f9800909be000c01f803d0062008c39f811502ae10cc02d402586722fcc018802300220262010c003007e00240008011001a005c017840901e9005e004800d09be000c01f803d0062008c008801700520c5401081af006a170c012808d008200ec0428012806b00c40354017801200442e186b1000600fc01e8001009a042c0538047006a4ce441c88a700e2005c8ba407180e20672023c04722c501c6a6b870b024d011e82382131d4d005e82c82131d69002603880090062023c03589590022000c01f80230982011c3284009800600fc25d808f002200a400b807300620004004917080e700c4047806b0142000c9a540718046023c0088433005101ae01180111ab100ce0118011006621fc157405f802202f414f40518d120092019c0230022194443f83010b5100c6019803100060e04117805d000605a2019c031036e050c2cf8003062a05b40c7805f036e000c05a8aff00ee02441704031806600c4001822b26fa02d4048808d0702475c17e875b051900c60298023000600440068051045600a409a806b081211bc22b8471080e0634018810f0c3a04b491981bb243d01ae001829b00a3000c0088c5b044a0142019c033036e000c0104055807a0662019c1b7002215fc28185f9028a598c019405380060132028c4bf0b85011e307861301bd010e206807d082d01061f5828101f10016a6a8005052e21fa01cc0110052008c001842f0866040ca8481c280370f0c01140098012008a00ac3ed00ad004e05d81e8801b000c05a400980220152001c001001200e4009801500060034a858297003600e600a800d0006031c035800d0f2e06dcb3180fd027611bc9ba83228007000c00680fc804f00440134003807200540118003002601ac023801b0ed6567c1704039800600e40388007800200440e980530491000e0039559000606dc003801526ea01ac281800d018e010404d81b7008e11a4170875b0a6d0106008818700a1000e0038503007201c40068bdf2bc606cc202875b0eb201a4001836308ea11dc6fe821505323e7201cd37d036a001c00080b70011001e01c800d002a542c063840900e2011c0088073000e074c14384c703ce0102003c409001a00048e280152a16002405680af085e001c046840707fa456c24a91bf234a035c02191b480e700e4000800908120ed4039861d233900e6000800926fa577c01c801280e7004400680152a16031c2048071008e074c26381e700e6010605680af002a01ec020951c80e3000400681f880570f3c01540698672006452280ca80cb4e1423040638c2e04ba030c34500e1005e2d285a7002d) (q (ReplayFast.packedGroup 3 0xc4011801100d9001e00480032b0e0aac17782b500b100160048003036a577c05a96d5001e1d6c0488204800300140e4800700060024a3381c500aa0b545f38031004601bc0e3800b00260114a4980a10002004421383eb10fe1dac3ae8765178a07640a5850503960cdc23693dd010e00540dc82b71439005600383390006004409e80c2800b00245f38023001600c40098045000600143b5869f0d4210940958014800b00245f38023001600c40098045002e00149d7810d0852020c0f080f0800b001c0048be70046002c0188013008a005c16380032926028400285b70b62065c014836300320c5403f40198d8e) (ReplayFast.packedGroup 1 0x900065b540098023000a000401880270012008c0d080070ed6003400580a1054e10941fe840304d1002e00280010026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35880 : (runProg 6 (evenMask 217) (s35880,get4 s35880 0) p35880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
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
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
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
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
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
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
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
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h72 h76 h82 h86 h88 h90 h92 h99 h100 h102 h104 h106
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35880 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R Z7116 u92 92),(R u1 Z3 1)⟩,⟨Z975,Z4686,(R (R Z7656 u92 92) u99 99),Z975⟩,⟨(R u102 Z1959 102),Z5740,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2821 63),(R Z6591 u99 99),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3745,(R Z7243 u82 82),(R u65 Z237 65)⟩,⟨Z1151,(R Z4998 u76 76),Z7760,Z1151⟩,⟨(R u106 Z2185 106),Z6012,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u106 Z3003 106),(R (R Z6755 u82 82) u99 99),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4092 u76 76),(R Z7401 u88 88),(R u79 Z551 79)⟩,⟨Z1411,Z5168,Z1411,Z1411⟩,⟨(R u106 Z2387 106),(R (R Z6186 u82 82) u92 92),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3165 127),(R Z6892 u99 99),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4358,(R Z7519 u88 88),(R u15 Z741 15)⟩,⟨Z1629,Z5462,Z1629,Z1629⟩,⟨(R u113 Z2569 113),(R Z6386 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3269 63),Z6999,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3594,(R Z7177 u82 82),(R u65 Z27 65)⟩,⟨Z996,Z4722,(R Z7676 u92 92),Z996⟩,⟨Z2001,Z5826,Z2001,Z2001⟩,⟨Z2875,(R Z6632 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3793,(R (R Z7262 u82 82) u99 99),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1191,(R Z5042 u76 76),(R Z7787 u99 99),Z1191⟩,⟨(R Z2241 u99 99),Z6064,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u127 Z3049 127),Z6791,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4140,(R Z7435 u99 99),(R u15 Z619 15)⟩,⟨Z1480,Z5214,Z1480,Z1480⟩,⟨Z2454,(R Z6214 u82 82),Z2454,Z2454⟩,⟨Z3211,(R (R Z6910 u82 82) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z758,Z4460,(R (R Z7539 u88 88) u104 104),Z758⟩,⟨(R (R Z1737 u38 38) u42 42),Z5506,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2647,(R Z6455 u92 92),Z2647,Z2647⟩,⟨Z3316,Z7022,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R Z7201 u82 82),(R u1 Z45 1)⟩,⟨(R Z1070 u86 86),(R Z4919 u76 76),(R (R Z7698 u99 99) u104 104),(R Z1070 u86 86)⟩,⟨(R Z2108 u42 42),Z5857,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2912,Z6676,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z411 1),Z3859,(R Z7285 u82 82),(R u1 Z411 1)⟩,⟨Z1274,Z5061,(R Z7821 u104 104),Z1274⟩,⟨(R (R Z2293 u76 76) u100 100),Z6100,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3092,(R Z6827 u92 92),Z3092,Z3092⟩⟩,⟨⟨Z671,Z4188,(R Z7472 u104 104),Z671⟩,⟨(R u22 Z1508 22),Z5262,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2512 49),Z6286,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3229,Z6941,Z3229,Z3229⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4508,(R Z7562 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1830 36),Z5629,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2697 u100 100),(R Z6500 u99 99),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3420,(R Z7047 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3690,(R Z7222 u82 82),(R Z139 u99 99)⟩,⟨(R u22 Z1088 22),(R Z4958 u76 76),Z7726,(R u22 Z1088 22)⟩,⟨(R u106 Z2169 106),Z5956,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2958 113),Z6712,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3884,(R Z7338 u92 92),(R (R Z482 u26 26) u42 42)⟩,⟨Z1364,Z5124,Z1364,Z1364⟩,⟨Z2351,Z6147,Z2351,Z2351⟩,⟨(R Z3121 u92 92),(R Z6854 u99 99),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z718,Z4246,(R (R Z7501 u88 88) u92 92),Z718⟩,⟨(R u90 Z1545 90),Z5305,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2537 113),(R Z6350 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3252 127),(R (R Z6975 u92 92) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z949,Z4548,(R Z7635 u92 92),Z949⟩,⟨(R Z1892 u38 38),Z5682,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2753,Z6560,Z2753,Z2753⟩,⟨Z3495,(R (R Z7086 u88 88) u99 99),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3561,Z7122,(R u1 Z9 1)⟩,⟨Z979,Z4696,(R (R Z7660 u92 92) u104 104),Z979⟩,⟨(R u102 Z1969 102),Z5744,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2837 127),(R Z6599 u99 99),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3759,(R Z7247 u82 82),(R (R Z269 u8 8) u38 38)⟩,⟨Z1168,(R Z5004 u76 76),Z7768,Z1168⟩,⟨Z2189,Z6032,Z2189,Z2189⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z6762 u82 82),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4104 u76 76),(R Z7407 u88 88),(R Z562 u76 76)⟩,⟨(R Z1415 u26 26),Z5179,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6195 u82 82),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3189,Z6896,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z745 79),Z4366,(R (R Z7524 u88 88) u104 104),(R u79 Z745 79)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5486,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2575 113),(R Z6396 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3273 63),(R Z7004 u99 99),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R Z7186 u82 82),(R u65 Z31 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4730,(R Z7681 u92 92),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2027 u104 104),Z5830,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2882,(R Z6648 u104 104),Z2882,Z2882⟩⟩,⟨⟨(R u79 Z344 79),Z3826,(R Z7267 u82 82),(R u79 Z344 79)⟩,⟨Z1200,(R Z5046 u76 76),(R Z7794 u99 99),Z1200⟩,⟨Z2249,Z6072,Z2249,Z2249⟩,⟨(R u127 Z3057 127),(R (R Z6797 u88 88) u99 99),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4148,Z7442,(R u15 Z633 15)⟩,⟨Z1490,Z5221,Z1490,Z1490⟩,⟨Z2476,(R Z6222 u82 82),Z2476,Z2476⟩,⟨Z3217,(R Z6915 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z764 15),Z4468,(R (R Z7547 u88 88) u104 104),(R u15 Z764 15)⟩,⟨Z1791,Z5593,Z1791,Z1791⟩,⟨(R u36 Z2667 36),(R (R Z6468 u92 92) u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3324,Z7030,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,(R (R (R Z7206 u82 82) u88 88) u99 99),(R u65 Z66 65)⟩,⟨Z1075,(R Z4925 u76 76),(R Z7704 u99 99),Z1075⟩,⟨(R u106 Z2115 106),Z5861,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2921 49),Z6683,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3864,(R Z7292 u82 82),(R u65 Z434 65)⟩,⟨(R u90 Z1321 90),Z5069,(R Z7826 u104 104),(R u90 Z1321 90)⟩,⟨Z2312,Z6112,Z2312,Z2312⟩,⟨Z3096,(R Z6832 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z690,Z4204,Z7483,Z690⟩,⟨(R u22 Z1515 22),Z5266,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2525 113),Z6310,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3235 63),(R Z6948 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4524,(R Z7566 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1834 36),Z5644,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2706 49),Z6531,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3439,(R Z7052 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3703,(R (R Z7230 u82 82) u92 92),(R Z162 u8 8)⟩,⟨(R u22 Z1092 22),(R Z4964 u76 76),(R Z7735 u99 99),(R u22 Z1092 22)⟩,⟨(R u106 Z2173 106),(R Z5974 u88 88),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z2986 u42 42),Z6720,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 Z492 106),Z3922,Z7348,(R u106 Z492 106)⟩,⟨Z1382,Z5134,Z1382,Z1382⟩,⟨(R (R Z2369 u38 38) u42 42),Z6160,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3125 63),(R Z6867 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z722,Z4320,(R (R (R Z7505 u88 88) u92 92) u104 104),Z722⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5310,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,(R Z6362 u88 88),Z2541,Z2541⟩,⟨(R u127 Z3256 127),(R Z6979 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z960,Z4632,(R Z7640 u92 92),Z960⟩,⟨Z1897,Z5700,Z1897,Z1897⟩,⟨(R Z2774 u38 38),Z6566,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3501,(R Z7090 u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R Z7139 u99 99),(R u65 Z19 65)⟩,⟨Z983,Z4706,(R (R Z7667 u92 92) u104 104),Z983⟩,⟨(R (R u102 Z1973 102) u104 104),Z5748,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2847 127),Z6611,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z3763,(R Z7254 u82 82),(R u102 (R u72 Z286 72) 102)⟩,⟨(R Z1177 u88 88),(R Z5009 u76 76),(R Z7775 u99 99),(R Z1177 u88 88)⟩,⟨Z2204,Z6042,Z2204,Z2204⟩,⟨(R u106 (R u90 Z3011 90) 106),Z6776,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨Z580,(R Z4112 u76 76),(R Z7423 u92 92),Z580⟩,⟨Z1447,Z5185,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6200 u82 82) u99 99),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3197,(R Z6901 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z749 79),Z4428,(R Z7529 u88 88),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5496,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z6410,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3293 127),(R Z7008 u99 99),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R Z7191 u82 82),(R u1 Z37 1)⟩,⟨Z1023,(R Z4908 u76 76),(R Z7685 u92 92),Z1023⟩,⟨Z2038,Z5834,Z2038,Z2038⟩,⟨Z2886,Z6659,Z2886,Z2886⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z3831,(R (R Z7274 u82 82) u104 104),(R (R u72 Z400 72) u88 88)⟩,⟨(R Z1260 u26 26),(R Z5050 u76 76),(R Z7800 u104 104),(R Z1260 u26 26)⟩,⟨(R u36 Z2259 36),Z6083,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3071,(R Z6803 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z647 79),Z4170,Z7450,(R u79 Z647 79)⟩,⟨Z1495,Z5244,Z1495,Z1495⟩,⟨(R Z2501 u104 104),(R Z6231 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3221,Z6929,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z787 79),Z4492,(R (R Z7551 u88 88) u104 104),(R u79 Z787 79)⟩,⟨(R u36 Z1822 36),Z5597,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2682,(R Z6476 u92 92),Z2682,Z2682⟩,⟨Z3328,(R Z7038 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3666,(R (R Z7210 u82 82) u88 88),(R u1 Z91 1)⟩,⟨(R u22 Z1080 22),(R Z4932 u76 76),(R Z7713 u104 104),(R u22 Z1080 22)⟩,⟨Z2125,Z5866,Z2125,Z2125⟩,⟨(R u113 Z2940 113),Z6692,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R (R Z7311 u88 88) u99 99),(R u65 Z446 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5091,Z7834,(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2329,(R Z6124 u92 92),Z2329,Z2329⟩,⟨Z3105,(R Z6841 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z695,Z4224,Z7487,Z695⟩,⟨Z1529,Z5290,Z1529,Z1529⟩,⟨(R u113 Z2529 113),(R Z6322 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3241 63),(R Z6954 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z917,Z4536,Z7584,Z917⟩,⟨(R u36 Z1838 36),Z5648,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2732 113),(R Z6544 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3456,(R Z7068 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z194,Z3719,(R (R Z7234 u82 82) u92 92),Z194⟩,⟨(R u22 Z1096 22),(R Z4985 u76 76),(R Z7739 u99 99),(R u22 Z1096 22)⟩,⟨(R u106 Z2177 106),(R Z5984 u92 92),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6741 u104 104),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R Z4056 u76 76),Z7357,(R u106 (R u90 Z505 90) 106)⟩,⟨(R Z1392 u92 92),Z5140,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2376 102),Z6168,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3140 63),Z6881,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4328,(R (R Z7509 u88 88) u92 92),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5440,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),(R (R Z6368 u88 88) u99 99),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3260 127),(R Z6983 u99 99),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z966,Z4640,(R (R Z7645 u92 92) u104 104),Z966⟩,⟨(R u102 Z1905 102),Z5707,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2790,(R Z6572 u99 99),Z2790,Z2790⟩,⟨Z3510,Z7102,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3586,Z7165,(R u65 Z23 65)⟩,⟨Z987,Z4714,(R (R Z7671 u92 92) u104 104),Z987⟩,⟨Z1978,Z5752,Z1978,Z1978⟩,⟨Z2855,Z6623,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z320 15),Z3769,(R (R (R Z7258 u82 82) u99 99) u104 104),(R u15 Z320 15)⟩,⟨(R u22 Z1184 22),(R Z5031 u76 76),(R (R Z7780 u99 99) u104 104),(R u22 Z1184 22)⟩,⟨(R Z2236 u99 99),Z6052,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u63 Z3024 63),Z6783,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z588,(R Z4120 u76 76),(R Z7430 u92 92),Z588⟩,⟨Z1470,Z5190,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6208 u82 82) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3201,(R Z6906 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z753 79),Z4452,(R (R Z7534 u88 88) u99 99),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5501,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z6444,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3297 127),(R Z7017 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R Z7197 u82 82),(R u1 Z41 1)⟩,⟨Z1063,(R Z4915 u76 76),(R Z7690 u104 104),Z1063⟩,⟨Z2095,Z5853,Z2095,Z2095⟩,⟨(R (R Z2908 u88 88) u104 104),Z6668,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z3848,(R Z7278 u82 82),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨(R u90 Z1267 90),(R Z5054 u76 76),Z7811,(R u90 Z1267 90)⟩,⟨(R u106 Z2269 106),Z6092,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3085,(R (R Z6820 u92 92) u99 99),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z658 79),Z4178,(R Z7458 u99 99),(R u79 Z658 79)⟩,⟨Z1500,Z5255,Z1500,Z1500⟩,⟨(R Z2505 u104 104),(R Z6240 u88 88),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3225,Z6935,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z794 79),Z4500,(R Z7558 u88 88),(R u79 Z794 79)⟩,⟨(R u36 Z1826 36),Z5605,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2691,(R Z6488 u92 92),Z2691,Z2691⟩,⟨Z3378,(R Z7042 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3683,(R (R Z7214 u82 82) u88 88),(R u65 Z116 65)⟩,⟨(R u22 Z1084 22),(R Z4936 u76 76),Z7719,(R u22 Z1084 22)⟩,⟨(R u106 Z2165 106),Z5870,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u113 Z2952 113),Z6703,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3880,(R Z7332 u92 92),(R u65 Z452 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5101,Z7848,(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2344,(R Z6136 u99 99),Z2344,Z2344⟩,⟨Z3114,(R (R Z6849 u99 99) u104 104),Z3114,Z3114⟩⟩,⟨⟨Z705,Z4238,(R Z7496 u88 88),Z705⟩,⟨Z1536,Z5301,Z1536,Z1536⟩,⟨(R u113 Z2533 113),Z6338,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3248 127),(R Z6971 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z939,Z4542,Z7623,Z939⟩,⟨(R u36 Z1844 36),Z5660,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u113 Z2743 113),Z6553,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3467,Z7077,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3735,(R Z7238 u82 82),(R u65 Z225 65)⟩,⟨Z1135,(R Z4989 u76 76),(R Z7752 u104 104),Z1135⟩,⟨(R u106 Z2181 106),Z6000,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 Z2997 106),(R (R Z6750 u82 82) u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4072 u76 76),Z7383,(R u15 Z518 15)⟩,⟨Z1401,Z5145,Z1401,Z1401⟩,⟨(R u102 Z2382 102),(R (R Z6178 u82 82) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3154 127),(R Z6887 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4350,(R (R Z7513 u88 88) u99 99),(R u15 Z734 15)⟩,⟨Z1623,Z5456,Z1623,Z1623⟩,⟨(R u49 Z2549 49),(R (R Z6375 u88 88) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3265 63),Z6990,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z971,Z4678,(R (R Z7652 u92 92) u99 99),Z971⟩,⟨(R u102 Z1955 102),Z5730,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2801 u86 86),(R Z6583 u99 99),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3538,(R (R Z7111 u92 92) u104 104),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3555,(R Z7117 u92 92),(R u1 Z4 1)⟩,⟨Z976,Z4688,(R (R Z7657 u92 92) u99 99),Z976⟩,⟨(R u102 Z1960 102),Z5741,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2823 63),(R Z6592 u99 99),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3746,(R Z7244 u82 82),(R u65 Z239 65)⟩,⟨Z1153,(R Z4999 u76 76),Z7761,Z1153⟩,⟨(R u106 Z2186 106),Z6024,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u90 Z3004 90),(R (R Z6757 u82 82) u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4098 u76 76),(R (R Z7402 u88 88) u99 99),(R u79 Z555 79)⟩,⟨Z1412,Z5169,Z1412,Z1412⟩,⟨(R u102 Z2388 102),(R (R Z6188 u82 82) u92 92),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3166 127),Z6893,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4360,(R Z7520 u88 88),(R u79 Z742 79)⟩,⟨Z1630,Z5463,Z1630,Z1630⟩,⟨(R u113 Z2570 113),(R Z6388 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3270 63),(R Z7001 u99 99),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,(R (R Z7181 u82 82) u104 104),(R u65 Z28 65)⟩,⟨Z1006,Z4724,(R Z7678 u92 92),Z1006⟩,⟨Z2002,Z5827,Z2002,Z2002⟩,⟨Z2878,(R Z6636 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z340 79),Z3794,(R (R Z7263 u82 82) u99 99),(R u79 Z340 79)⟩,⟨(R u22 Z1193 22),(R Z5043 u76 76),(R Z7788 u99 99),(R u22 Z1193 22)⟩,⟨Z2242,(R Z6067 u99 99),Z2242,Z2242⟩,⟨(R u127 Z3050 127),(R (R Z6794 u88 88) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4142,(R Z7437 u104 104),(R u15 Z621 15)⟩,⟨Z1481,Z5218,Z1481,Z1481⟩,⟨Z2465,(R Z6216 u82 82),Z2465,Z2465⟩,⟨Z3212,(R Z6912 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z759 15),Z4462,(R Z7541 u88 88),(R u15 Z759 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5507,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u36 Z2661 36),(R Z6456 u92 92),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3317,Z7027,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R (R (R Z7203 u82 82) u88 88) u92 92),(R u65 Z62 65)⟩,⟨(R Z1071 u86 86),(R Z4920 u76 76),(R Z7701 u99 99),(R Z1071 u86 86)⟩,⟨(R u106 Z2110 106),Z5858,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2914 49),Z6679,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3860,(R Z7286 u82 82),(R u1 Z414 1)⟩,⟨Z1280,Z5062,(R Z7823 u104 104),Z1280⟩,⟨Z2295,(R Z6102 u82 82),Z2295,Z2295⟩,⟨Z3093,(R Z6828 u92 92),Z3093,Z3093⟩⟩,⟨⟨Z678,Z4194,Z7474,Z678⟩,⟨(R u22 Z1509 22),Z5263,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2515 49),Z6292,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3232 63),Z6943,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4510,(R Z7563 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1831 36),Z5639,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2698 u100 100),Z6504,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3432,(R Z7048 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3692,(R (R Z7227 u82 82) u92 92),Z141⟩,⟨(R u22 Z1089 22),(R Z4960 u76 76),Z7730,(R u22 Z1089 22)⟩,⟨(R u106 Z2170 106),Z5960,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2961,(R Z6714 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3885,(R Z7339 u92 92),(R (R Z483 u26 26) u42 42)⟩,⟨Z1366,Z5125,Z1366,Z1366⟩,⟨Z2352,Z6148,Z2352,Z2352⟩,⟨(R Z3122 u92 92),(R Z6864 u104 104),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z719,Z4248,(R (R Z7502 u88 88) u92 92),Z719⟩,⟨(R Z1550 u86 86),Z5307,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2538 113),(R (R Z6354 u88 88) u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3253 127),(R Z6976 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z950,Z4550,(R Z7637 u92 92),Z950⟩,⟨(R Z1893 u38 38),Z5684,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u22 Z2762 22),Z6562,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3496,(R Z7087 u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,Z7123,(R u1 Z12 1)⟩,⟨Z980,Z4698,(R Z7662 u92 92),Z980⟩,⟨(R u102 Z1970 102),Z5745,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2840 127),(R Z6600 u99 99),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u72 Z275 72),Z3760,(R (R Z7248 u82 82) u99 99),(R u72 Z275 72)⟩,⟨Z1171,(R Z5006 u76 76),(R Z7770 u99 99),Z1171⟩,⟨Z2191,(R Z6034 u82 82),Z2191,Z2191⟩,⟨(R u106 Z3008 106),(R Z6765 u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z568,(R Z4106 u76 76),(R Z7408 u88 88),Z568⟩,⟨(R Z1416 u26 26),Z5182,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u106 Z2393 106),(R Z6196 u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3194,Z6897,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z746 79),Z4368,(R Z7526 u88 88),(R u79 Z746 79)⟩,⟨(R Z1656 u88 88),Z5487,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2593 u82 82),(R Z6398 u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3274 63),(R Z7005 u99 99),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R (R Z7188 u82 82) u88 88),(R u65 Z32 65)⟩,⟨(R (R Z1020 u82 82) u92 92),Z4732,(R Z7682 u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R (R Z2028 u99 99) u104 104),Z5831,(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨Z2883,(R Z6652 u104 104),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z346 79),Z3828,(R Z7270 u82 82),(R u79 Z346 79)⟩,⟨(R Z1207 u8 8),(R Z5047 u76 76),(R Z7796 u99 99),(R Z1207 u8 8)⟩,⟨(R u36 Z2250 36),Z6079,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3061 127),(R (R Z6799 u88 88) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4158,(R Z7444 u99 99),(R u15 Z634 15)⟩,⟨Z1491,Z5236,Z1491,Z1491⟩,⟨Z2477,(R Z6226 u82 82),Z2477,Z2477⟩,⟨Z3218,(R Z6916 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z765 15),Z4470,(R (R Z7548 u88 88) u104 104),(R u15 Z765 15)⟩,⟨(R u36 Z1819 36),Z5594,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2669,(R Z6472 u92 92),Z2669,Z2669⟩,⟨Z3325,Z7034,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R (R Z7207 u82 82) u88 88),(R u65 Z68 65)⟩,⟨(R u22 Z1077 22),(R Z4926 u76 76),Z7707,(R u22 Z1077 22)⟩,⟨(R u106 Z2116 106),Z5863,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2926 49),Z6684,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3866,Z7296,(R u65 Z437 65)⟩,⟨(R u90 Z1324 90),Z5070,(R Z7827 u104 104),(R u90 Z1324 90)⟩,⟨Z2318,(R Z6114 u88 88),Z2318,Z2318⟩,⟨Z3097,Z6836,Z3097,Z3097⟩⟩,⟨⟨Z691,Z4208,Z7484,Z691⟩,⟨Z1516,Z5267,Z1516,Z1516⟩,⟨(R u113 Z2526 113),Z6312,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3237 63),(R Z6949 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u22 Z876 22),Z4531,(R Z7567 u92 92),(R u22 Z876 22)⟩,⟨(R u36 Z1835 36),Z5645,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u49 Z2719 49),(R Z6535 u99 99),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3451,(R Z7054 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3704,(R (R (R Z7231 u82 82) u92 92) u104 104),(R u72 Z173 72)⟩,⟨(R u22 Z1093 22),(R Z4965 u76 76),(R Z7736 u99 99),(R u22 Z1093 22)⟩,⟨(R u106 Z2174 106),(R Z5976 u88 88),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6729,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z4050 u76 76),Z7349,(R u106 (R u90 Z495 90) 106)⟩,⟨(R Z1388 u92 92),Z5135,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6163,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3126 63),Z6875,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z723,Z4322,(R (R Z7506 u88 88) u92 92),Z723⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5311,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6363 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3257 127),(R Z6980 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z961,Z4634,(R Z7641 u92 92),Z961⟩,⟨(R u102 Z1899 102),Z5702,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2781,Z6567,Z2781,Z2781⟩,⟨Z3503,(R Z7091 u88 88),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,(R Z7143 u99 99),(R u65 Z20 65)⟩,⟨Z984,Z4708,(R (R Z7668 u92 92) u104 104),Z984⟩,⟨(R (R u102 Z1974 102) u104 104),Z5749,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2849 127),Z6612,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z3764,(R Z7255 u82 82),(R u102 (R u72 Z288 72) 102)⟩,⟨(R Z1179 u88 88),(R Z5010 u76 76),(R (R Z7777 u99 99) u104 104),(R Z1179 u88 88)⟩,⟨Z2212,Z6043,Z2212,Z2212⟩,⟨Z3018,Z6777,Z3018,Z3018⟩⟩,⟨⟨Z581,(R Z4114 u76 76),(R Z7424 u92 92),Z581⟩,⟨Z1452,Z5187,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6202 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3198,(R Z6902 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z750 79),Z4438,(R Z7530 u88 88),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5497,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z6412,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3294 127),(R Z7009 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R Z7192 u82 82),(R u1 Z38 1)⟩,⟨(R u22 Z1025 22),(R Z4909 u76 76),(R Z7686 u92 92),(R u22 Z1025 22)⟩,⟨(R u36 Z2047 36),Z5835,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2896,Z6663,Z2896,Z2896⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3832,(R (R Z7275 u82 82) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨(R u90 Z1262 90),(R Z5051 u76 76),(R Z7801 u104 104),(R u90 Z1262 90)⟩,⟨(R u36 Z2260 36),Z6084,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3073,(R Z6804 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z648 79),Z4172,Z7451,(R u79 Z648 79)⟩,⟨Z1496,Z5245,Z1496,Z1496⟩,⟨(R Z2502 u104 104),(R Z6232 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3222,Z6930,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z788 79),Z4494,(R Z7552 u88 88),(R u79 Z788 79)⟩,⟨(R u36 Z1823 36),Z5600,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2684,(R Z6483 u92 92),Z2684,Z2684⟩,⟨Z3352,(R (R Z7039 u82 82) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R (R Z7211 u82 82) u88 88),(R u1 Z92 1)⟩,⟨(R u22 Z1081 22),(R Z4933 u76 76),(R Z7715 u104 104),(R u22 Z1081 22)⟩,⟨Z2135,Z5867,Z2135,Z2135⟩,⟨(R u113 Z2943 113),Z6695,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R Z7315 u88 88),(R u65 Z447 65)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5094,Z7835,(R (R u90 Z1337 90) u92 92)⟩,⟨Z2339,Z6125,Z2339,Z2339⟩,⟨Z3108,Z6843,Z3108,Z3108⟩⟩,⟨⟨Z696,Z4230,(R (R Z7489 u88 88) u92 92),Z696⟩,⟨Z1530,Z5291,Z1530,Z1530⟩,⟨(R u113 Z2530 113),Z6328,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3242 63),(R Z6956 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z922,Z4538,Z7592,Z922⟩,⟨(R u36 Z1841 36),Z5649,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R u113 Z2733 113),Z6548,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3458,(R Z7070 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3721,(R (R Z7235 u82 82) u92 92),(R u1 Z201 1)⟩,⟨(R u22 Z1100 22),(R Z4986 u76 76),Z7743,(R u22 Z1100 22)⟩,⟨(R u106 Z2178 106),Z5991,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2992,Z6746,Z2992,Z2992⟩⟩,⟨⟨Z512,(R Z4062 u76 76),(R (R Z7363 u99 99) u104 104),Z512⟩,⟨Z1393,Z5142,Z1393,Z1393⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6170 u82 82),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3151 127),(R Z6884 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4338,(R (R Z7510 u88 88) u92 92),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5441,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6370 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3261 127),(R Z6985 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z967,Z4644,(R Z7647 u92 92),Z967⟩,⟨(R u102 Z1906 102),Z5726,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2791 102),(R (R Z6576 u99 99) u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3517,Z7103,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,Z7172,(R u65 Z24 65)⟩,⟨Z988,Z4716,(R (R Z7672 u92 92) u104 104),Z988⟩,⟨Z1983,Z5823,Z1983,Z1983⟩,⟨Z2859,Z6624,Z2859,Z2859⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3771,(R (R Z7259 u82 82) u99 99),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u22 Z1186 22),(R Z5032 u76 76),(R Z7782 u99 99),(R u22 Z1186 22)⟩,⟨(R Z2237 u99 99),(R Z6056 u92 92),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u63 Z3025 63),(R Z6784 u99 99),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z590,Z4124,(R Z7431 u92 92),Z590⟩,⟨Z1471,Z5191,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6210 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3202,(R Z6907 u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z754 79),Z4454,(R (R Z7536 u88 88) u99 99),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5503,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z6447,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3298 127),(R Z7018 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R Z7198 u82 82),(R u1 Z42 1)⟩,⟨Z1064,(R Z4916 u76 76),Z7693,Z1064⟩,⟨(R Z2104 u42 42),Z5854,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6671,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),Z3849,(R Z7281 u82 82),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨(R u90 Z1268 90),(R Z5055 u76 76),(R Z7818 u104 104),(R u90 Z1268 90)⟩,⟨(R u106 Z2271 106),Z6095,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3086,(R (R Z6822 u92 92) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z659 79),Z4180,(R Z7459 u99 99),(R u79 Z659 79)⟩,⟨(R u22 Z1502 22),Z5256,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2509 49),Z6256,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3226,Z6936,Z3226,Z3226⟩⟩,⟨⟨Z811,Z4502,(R Z7559 u88 88),Z811⟩,⟨(R u36 Z1827 36),Z5606,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2694 u100 100),(R Z6492 u92 92),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3412,(R (R Z7044 u82 82) u99 99),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,(R (R Z7215 u82 82) u92 92),(R u65 Z117 65)⟩,⟨(R u22 Z1085 22),(R Z4953 u76 76),Z7723,(R u22 Z1085 22)⟩,⟨(R u106 Z2166 106),Z5871,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u113 Z2953 113),Z6704,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z455,Z3881,(R Z7333 u92 92),Z455⟩,⟨Z1341,Z5116,Z7852,Z1341⟩,⟨Z2345,Z6139,Z2345,Z2345⟩,⟨Z3118,(R Z6851 u99 99),Z3118,Z3118⟩⟩,⟨⟨Z711,Z4240,(R Z7498 u88 88),Z711⟩,⟨(R u90 Z1538 90),Z5302,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2534 113),Z6340,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3249 127),(R Z6972 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z940,Z4543,Z7630,Z940⟩,⟨Z1871,Z5661,Z1871,Z1871⟩,⟨(R u113 Z2744 113),Z6555,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3488,Z7078,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3739,(R (R Z7239 u82 82) u99 99),(R u65 Z226 65)⟩,⟨Z1141,(R Z4990 u76 76),Z7754,Z1141⟩,⟨(R u106 Z2182 106),(R Z6004 u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u90 Z2998 90),(R (R Z6752 u82 82) u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4076 u76 76),Z7391,(R u15 Z519 15)⟩,⟨Z1402,Z5146,Z1402,Z1402⟩,⟨(R u102 Z2383 102),(R (R Z6180 u82 82) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3162 127),Z6888,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4352,(R (R Z7515 u88 88) u104 104),(R u15 Z735 15)⟩,⟨Z1624,Z5459,Z1624,Z1624⟩,⟨(R u49 Z2550 49),(R Z6378 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3266 63),(R Z6992 u99 99),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z972,Z4680,(R (R (R Z7653 u92 92) u99 99) u104 104),Z972⟩,⟨(R u102 Z1956 102),Z5731,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2806,(R Z6584 u99 99),Z2806,Z2806⟩,⟨Z3540,(R Z7112 u92 92),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3559,(R Z7119 u99 99),(R u1 Z5 1)⟩,⟨Z977,Z4692,(R (R Z7658 u92 92) u99 99),Z977⟩,⟨(R u102 Z1967 102),Z5742,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2826 63),(R Z6595 u99 99),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z244,Z3756,(R Z7245 u82 82),Z244⟩,⟨Z1154,(R Z5000 u76 76),Z7764,Z1154⟩,⟨(R u106 Z2187 106),Z6028,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z3005 106),(R Z6759 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4100 u76 76),(R (R Z7404 u88 88) u104 104),(R u79 Z556 79)⟩,⟨Z1413,Z5171,Z1413,Z1413⟩,⟨(R u102 Z2389 102),(R Z6190 u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3177,(R Z6894 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z743 79),Z4362,(R Z7521 u88 88),(R u79 Z743 79)⟩,⟨Z1631,Z5484,Z1631,Z1631⟩,⟨(R u113 Z2572 113),(R Z6390 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3271 63),(R (R Z7002 u99 99) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R Z7183 u82 82),(R u65 Z29 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4726,(R Z7679 u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5828,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z2880,(R Z6640 u104 104),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z341 79),Z3814,(R (R Z7264 u82 82) u99 99),(R u79 Z341 79)⟩,⟨(R u22 Z1195 22),(R Z5044 u76 76),(R Z7789 u99 99),(R u22 Z1195 22)⟩,⟨(R u36 Z2247 36),(R Z6068 u99 99),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3051 127),(R Z6795 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4144,Z7439,(R u15 Z622 15)⟩,⟨Z1482,Z5219,Z1482,Z1482⟩,⟨Z2469,(R Z6218 u82 82),Z2469,Z2469⟩,⟨Z3213,(R Z6913 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z761 15),Z4464,(R Z7543 u88 88),(R u15 Z761 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5508,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u36 Z2664 36),(R (R Z6460 u92 92) u99 99),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3318,Z7028,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3652,(R (R Z7204 u82 82) u88 88),(R u65 Z63 65)⟩,⟨(R Z1072 u86 86),(R Z4922 u76 76),(R Z7702 u99 99),(R Z1072 u86 86)⟩,⟨(R u106 Z2112 106),Z5859,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2917 49),Z6680,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3861,(R Z7288 u82 82),(R u1 Z415 1)⟩,⟨Z1287,Z5065,(R Z7824 u104 104),Z1287⟩,⟨Z2300,(R Z6104 u82 82),Z2300,Z2300⟩,⟨Z3094,Z6829,Z3094,Z3094⟩⟩,⟨⟨Z688,Z4196,Z7480,Z688⟩,⟨Z1510,Z5264,Z1510,Z1510⟩,⟨(R u49 Z2518 49),(R Z6294 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3233 63),Z6944,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4512,(R Z7564 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1832 36),Z5640,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2699 u100 100),Z6512,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3434,(R Z7049 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3697,(R (R Z7228 u82 82) u92 92),(R u36 Z150 36)⟩,⟨(R u22 Z1090 22),(R Z4962 u76 76),Z7731,(R u22 Z1090 22)⟩,⟨(R u106 Z2171 106),(R Z5964 u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2965,(R Z6717 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3886,(R Z7340 u92 92),(R (R Z484 u26 26) u42 42)⟩,⟨Z1367,Z5126,Z1367,Z1367⟩,⟨Z2358,Z6151,Z2358,Z2358⟩,⟨(R Z3123 u92 92),(R Z6865 u104 104),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z720,Z4252,(R (R (R Z7503 u88 88) u92 92) u99 99),Z720⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5308,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2539 113),(R (R Z6356 u88 88) u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3254 127),(R Z6977 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z951,Z4552,(R Z7638 u92 92),Z951⟩,⟨(R Z1894 u38 38),Z5698,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u22 Z2768 22),Z6563,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3498,(R (R Z7088 u88 88) u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,Z7124,(R u1 Z15 1)⟩,⟨Z981,Z4700,(R Z7663 u92 92),Z981⟩,⟨(R (R u102 Z1971 102) u104 104),Z5746,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2841 127),Z6607,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z3761,(R (R Z7250 u82 82) u104 104),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1174,(R Z5007 u76 76),(R Z7771 u99 99),Z1174⟩,⟨Z2192,(R Z6036 u82 82),Z2192,Z2192⟩,⟨(R u90 Z3009 90),(R Z6767 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z577,(R Z4108 u76 76),(R Z7409 u88 88),Z577⟩,⟨(R Z1418 u26 26),Z5183,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u102 Z2394 102),(R (R Z6198 u82 82) u99 99),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3195,Z6899,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z747 79),Z4424,(R Z7527 u88 88),(R u79 Z747 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5494,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2594,(R Z6399 u88 88),Z2594,Z2594⟩,⟨(R u127 Z3291 127),(R Z7006 u99 99),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R Z7189 u82 82),(R u65 Z34 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4904 u76 76),(R Z7683 u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u36 Z2035 36),Z5832,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2884,Z6655,Z2884,Z2884⟩⟩,⟨⟨(R u72 Z380 72),Z3829,(R (R Z7272 u82 82) u104 104),(R u72 Z380 72)⟩,⟨Z1235,(R Z5048 u76 76),(R Z7798 u104 104),Z1235⟩,⟨(R u36 Z2251 36),Z6080,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 Z3062 127),(R Z6801 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4160,(R Z7446 u104 104),(R u79 Z645 79)⟩,⟨Z1492,Z5239,Z1492,Z1492⟩,⟨Z2478,(R Z6228 u82 82),Z2478,Z2478⟩,⟨Z3219,(R Z6920 u92 92),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z768 15),Z4472,(R (R Z7549 u88 88) u104 104),(R u15 Z768 15)⟩,⟨(R u36 Z1820 36),Z5595,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2678,(R Z6474 u92 92),Z2678,Z2678⟩,⟨Z3326,Z7036,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u65 Z70 65)⟩,⟨(R u22 Z1078 22),(R Z4929 u76 76),Z7708,(R u22 Z1078 22)⟩,⟨(R u106 Z2119 106),Z5864,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u49 Z2930 49),Z6688,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3868,Z7302,(R u65 Z440 65)⟩,⟨(R u90 Z1333 90),Z5071,(R Z7830 u104 104),(R u90 Z1333 90)⟩,⟨Z2319,(R Z6116 u88 88),Z2319,Z2319⟩,⟨Z3099,Z6837,Z3099,Z3099⟩⟩,⟨⟨Z692,Z4210,Z7485,Z692⟩,⟨(R u22 Z1520 22),Z5288,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2527 113),(R Z6314 u99 99),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3238 63),(R (R Z6950 u88 88) u99 99),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u22 Z877 22),Z4532,(R Z7573 u92 92),(R u22 Z877 22)⟩,⟨(R u36 Z1836 36),Z5646,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2727 113),(R Z6536 u99 99),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3452,(R Z7056 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3706,(R (R Z7232 u82 82) u92 92),(R u72 Z179 72)⟩,⟨(R u22 Z1094 22),(R Z4980 u76 76),(R Z7737 u99 99),(R u22 Z1094 22)⟩,⟨(R u106 Z2175 106),Z5980,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6731 u82 82),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4052 u76 76),Z7350,(R u106 Z503 106)⟩,⟨(R Z1389 u92 92),Z5136,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6164,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3127 63),Z6876,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4324,(R (R Z7507 u88 88) u92 92),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5312,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6364 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3258 127),(R Z6981 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z964,Z4636,(R Z7642 u92 92),Z964⟩,⟨(R u102 Z1900 102),Z5703,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2782 102),Z6568,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3505,(R Z7093 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,(R Z7156 u104 104),(R u65 Z21 65)⟩,⟨Z985,Z4710,(R (R Z7669 u92 92) u104 104),Z985⟩,⟨(R u102 Z1975 102),Z5750,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2850 127),Z6615,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3765,(R Z7256 u82 82),(R u102 Z291 102)⟩,⟨(R Z1180 u88 88),(R Z5011 u76 76),(R (R Z7778 u99 99) u104 104),(R Z1180 u88 88)⟩,⟨Z2214,Z6044,Z2214,Z2214⟩,⟨(R u63 Z3019 63),(R Z6779 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z585,(R Z4116 u76 76),(R (R Z7427 u92 92) u104 104),Z585⟩,⟨Z1468,Z5188,Z1468,Z1468⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6204 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3199,(R (R Z6903 u82 82) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z751 79),Z4440,(R (R (R Z7532 u88 88) u99 99) u104 104),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5499,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6416 u99 99),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3295 127),Z7011,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R (R Z7193 u82 82) u99 99),(R u1 Z39 1)⟩,⟨(R u22 Z1027 22),(R Z4910 u76 76),(R Z7687 u92 92),(R u22 Z1027 22)⟩,⟨(R (R Z2054 u8 8) u38 38),Z5836,(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨(R Z2906 u104 104),Z6664,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3842,(R (R Z7276 u82 82) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u90 Z1264 90),(R Z5052 u76 76),(R Z7802 u104 104),(R u90 Z1264 90)⟩,⟨Z2261,Z6088,Z2261,Z2261⟩,⟨Z3075,(R Z6805 u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z656 79),Z4174,(R (R Z7454 u99 99) u104 104),(R u79 Z656 79)⟩,⟨Z1497,Z5246,Z1497,Z1497⟩,⟨Z2503,Z6234,Z2503,Z2503⟩,⟨Z3223,(R Z6932 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u79 (R u72 Z792 72) 79),Z4496,(R Z7554 u88 88),(R u79 (R u72 Z792 72) 79)⟩,⟨(R u36 Z1824 36),Z5603,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2686,(R Z6484 u92 92),Z2686,Z2686⟩,⟨Z3357,(R Z7040 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,(R (R Z7212 u82 82) u88 88),(R u1 Z104 1)⟩,⟨(R u22 Z1082 22),(R Z4934 u76 76),(R Z7716 u104 104),(R u22 Z1082 22)⟩,⟨(R u106 Z2163 106),Z5868,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u113 Z2946 113),Z6696,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3878,(R Z7316 u88 88),(R u65 Z449 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5098,Z7844,(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2342,Z6130,Z2342,Z2342⟩,⟨Z3109,Z6845,Z3109,Z3109⟩⟩,⟨⟨Z697,Z4232,(R (R Z7492 u88 88) u99 99),Z697⟩,⟨(R u90 Z1532 90),Z5299,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2531 113),Z6330,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3244 63),(R Z6957 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z935,Z4540,(R Z7603 u99 99),Z935⟩,⟨(R u36 Z1842 36),Z5650,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u113 Z2738 113),Z6551,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3460,Z7071,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3724,(R (R Z7236 u82 82) u92 92),(R u1 Z213 1)⟩,⟨Z1129,(R Z4987 u76 76),(R Z7749 u104 104),Z1129⟩,⟨(R u106 Z2179 106),Z5992,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z2994 106),(R Z6748 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4064 u76 76),(R Z7378 u104 104),(R u15 Z513 15)⟩,⟨Z1399,Z5143,Z1399,Z1399⟩,⟨(R u106 Z2380 106),(R Z6174 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3152 127),Z6885,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4340,(R (R Z7511 u88 88) u92 92),(R u15 Z731 15)⟩,⟨Z1606,Z5443,Z1606,Z1606⟩,⟨(R u49 Z2547 49),(R (R Z6373 u88 88) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3263 127),Z6987,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z969,Z4648,(R Z7648 u92 92),Z969⟩,⟨(R u102 Z1907 102),Z5728,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2793 102),(R Z6579 u99 99),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3531,(R (R Z7109 u92 92) u99 99),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R (R Z7174 u82 82) u88 88),(R u65 Z25 65)⟩,⟨Z989,Z4718,(R Z7673 u92 92),Z989⟩,⟨Z1989,Z5824,Z1989,Z1989⟩,⟨Z2871,Z6627,Z2871,Z2871⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3773,(R (R Z7260 u82 82) u99 99),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1187,(R Z5033 u76 76),(R Z7783 u99 99),Z1187⟩,⟨Z2238,Z6062,Z2238,Z2238⟩,⟨(R u63 Z3037 63),Z6788,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z591,Z4130,(R Z7432 u92 92),Z591⟩,⟨Z1478,Z5192,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6211 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3203,(R (R Z6908 u82 82) u99 99),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z755 79),Z4456,(R (R Z7537 u88 88) u99 99),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5504,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),Z6448,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3299 127),(R Z7020 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R Z7199 u82 82),(R u1 Z43 1)⟩,⟨Z1065,(R Z4917 u76 76),Z7694,Z1065⟩,⟨(R Z2105 u42 42),Z5855,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6672,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z406,Z3854,(R Z7283 u82 82),Z406⟩,⟨(R u90 Z1271 90),(R Z5056 u76 76),(R Z7819 u104 104),(R u90 Z1271 90)⟩,⟨Z2274,Z6096,Z2274,Z2274⟩,⟨Z3087,(R Z6825 u92 92),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z660 79),Z4184,(R Z7469 u104 104),(R u79 Z660 79)⟩,⟨Z1503,Z5257,Z1503,Z1503⟩,⟨(R u49 Z2510 49),(R Z6260 u99 99),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3227,(R Z6937 u99 99),Z3227,Z3227⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4504,(R Z7560 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1828 36),Z5607,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2695,Z6494,Z2695,Z2695⟩,⟨Z3417,(R Z7045 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R (R Z7218 u82 82) u99 99),(R u65 Z126 65)⟩,⟨(R u22 Z1086 22),(R Z4954 u76 76),Z7724,(R u22 Z1086 22)⟩,⟨(R u106 Z2167 106),Z5872,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2955 113),Z6708,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z459,Z3882,(R (R Z7334 u92 92) u99 99),Z459⟩,⟨Z1343,Z5122,Z1343,Z1343⟩,⟨Z2347,Z6140,Z2347,Z2347⟩,⟨(R Z3119 u92 92),(R Z6852 u99 99),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z716,Z4242,(R Z7499 u88 88),Z716⟩,⟨(R u90 Z1539 90),Z5303,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2535 113),Z6342,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3250 127),(R (R Z6973 u92 92) u99 99),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z941,Z4544,(R Z7633 u92 92),Z941⟩,⟨Z1885,Z5662,Z1885,Z1885⟩,⟨(R u113 Z2745 113),Z6556,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3489,Z7080,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3742,(R Z7240 u82 82),(R u65 Z227 65)⟩,⟨Z1142,(R Z4991 u76 76),Z7755,Z1142⟩,⟨(R u106 Z2183 106),Z6008,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z6753 u82 82),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4078 u76 76),(R (R Z7399 u88 88) u92 92),(R u15 Z531 15)⟩,⟨Z1403,Z5147,Z1403,Z1403⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6182 u82 82),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3163 127),(R Z6889 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4354,(R Z7517 u88 88),(R u15 Z737 15)⟩,⟨Z1627,Z5460,Z1627,Z1627⟩,⟨(R u49 Z2551 49),(R Z6382 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3267 63),Z6996,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z973,Z4682,(R (R Z7654 u92 92) u99 99),Z973⟩,⟨(R u102 Z1957 102),Z5738,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2814 63),(R Z6587 u99 99),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3543,(R Z7113 u92 92),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3560,Z7120,(R u1 Z6 1)⟩,⟨Z978,Z4694,(R (R Z7659 u92 92) u99 99),Z978⟩,⟨(R u102 Z1968 102),Z5743,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2834 127),(R Z6596 u99 99),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z247,Z3758,(R Z7246 u82 82),Z247⟩,⟨Z1167,(R Z5001 u76 76),Z7766,Z1167⟩,⟨(R u106 Z2188 106),Z6031,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u90 Z3006 90),(R Z6761 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4102 u76 76),(R Z7406 u88 88),(R u79 Z557 79)⟩,⟨Z1414,Z5178,Z1414,Z1414⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6194 u82 82),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3182,Z6895,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z744 79),Z4364,(R (R Z7522 u88 88) u99 99),(R u79 Z744 79)⟩,⟨Z1648,Z5485,Z1648,Z1648⟩,⟨(R u113 Z2573 113),(R Z6394 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3272 63),(R Z7003 u99 99),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R Z7185 u82 82),(R u65 Z30 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4728,(R Z7680 u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R (R Z2025 u99 99) u104 104),Z5829,(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨Z2881,(R Z6644 u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u79 Z343 79),Z3823,(R (R Z7265 u82 82) u104 104),(R u79 Z343 79)⟩,⟨(R u22 Z1197 22),(R Z5045 u76 76),(R Z7792 u99 99),(R u22 Z1197 22)⟩,⟨Z2248,Z6071,Z2248,Z2248⟩,⟨(R u127 Z3056 127),(R Z6796 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4146,Z7440,(R u15 Z632 15)⟩,⟨Z1483,Z5220,Z1483,Z1483⟩,⟨Z2475,(R Z6220 u82 82),Z2475,Z2475⟩,⟨Z3214,(R Z6914 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z762 15),Z4466,(R (R Z7546 u88 88) u104 104),(R u15 Z762 15)⟩,⟨(R u36 Z1770 36),Z5587,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2666 36),(R Z6464 u92 92),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3320,Z7029,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R (R Z7205 u82 82) u88 88),(R u65 Z65 65)⟩,⟨(R Z1074 u86 86),(R Z4924 u76 76),(R Z7703 u99 99),(R Z1074 u86 86)⟩,⟨(R u106 Z2113 106),Z5860,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2920 49),Z6682,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3863,(R Z7290 u82 82),(R u1 Z426 1)⟩,⟨(R u90 Z1320 90),Z5067,(R Z7825 u104 104),(R u90 Z1320 90)⟩,⟨Z2303,Z6108,Z2303,Z2303⟩,⟨Z3095,(R Z6830 u99 99),Z3095,Z3095⟩⟩,⟨⟨Z689,Z4202,Z7481,Z689⟩,⟨(R u22 Z1514 22),Z5265,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2524 49),(R Z6304 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3234 63),(R (R Z6947 u88 88) u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4522,(R Z7565 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1833 36),Z5643,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2700,Z6520,Z2700,Z2700⟩,⟨Z3437,(R Z7051 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3701,(R (R (R Z7229 u82 82) u92 92) u99 99),(R u36 Z161 36)⟩,⟨(R u22 Z1091 22),(R Z4963 u76 76),(R (R Z7734 u99 99) u104 104),(R u22 Z1091 22)⟩,⟨(R u106 Z2172 106),Z5972,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2966,(R Z6719 u92 92),Z2966,Z2966⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z3902,(R Z7341 u92 92),(R (R Z485 u26 26) u42 42)⟩,⟨Z1381,Z5127,Z1381,Z1381⟩,⟨Z2364,Z6152,Z2364,Z2364⟩,⟨Z3124,(R Z6866 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z721,Z4318,(R (R Z7504 u88 88) u92 92),Z721⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5309,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6358 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3255 127),(R Z6978 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z952,Z4630,(R Z7639 u92 92),Z952⟩,⟨(R Z1896 u38 38),Z5699,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u22 Z2771 22),Z6564,(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3500,(R Z7089 u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,Z7131,(R u1 Z18 1)⟩,⟨Z982,Z4704,(R Z7665 u92 92),Z982⟩,⟨(R (R u102 Z1972 102) u104 104),Z5747,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2846 127),Z6608,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u72 Z284 72),Z3762,(R Z7252 u82 82),(R u72 Z284 72)⟩,⟨(R Z1176 u88 88),(R Z5008 u76 76),(R Z7774 u99 99),(R Z1176 u88 88)⟩,⟨Z2203,Z6038,Z2203,Z2203⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z6772 u104 104),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨Z579,(R Z4110 u76 76),Z7412,Z579⟩,⟨(R Z1420 u26 26),Z5184,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2401,(R (R Z6199 u82 82) u99 99),Z2401,Z2401⟩,⟨Z3196,Z6900,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z748 79),Z4426,(R Z7528 u88 88),(R u79 Z748 79)⟩,⟨Z1659,Z5495,Z1659,Z1659⟩,⟨(R u49 Z2595 49),Z6408,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3292 127),(R Z7007 u99 99),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z35,Z3617,(R (R Z7190 u82 82) u92 92),Z35⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z4906 u76 76),(R Z7684 u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R u36 Z2036 36),Z5833,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2885,Z6656,Z2885,Z2885⟩⟩,⟨⟨(R u72 Z390 72),Z3830,(R (R Z7273 u82 82) u104 104),(R u72 Z390 72)⟩,⟨(R Z1259 u26 26),(R Z5049 u76 76),(R Z7799 u104 104),(R Z1259 u26 26)⟩,⟨Z2252,Z6082,Z2252,Z2252⟩,⟨(R u127 Z3063 127),(R Z6802 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4168,Z7448,(R u79 Z646 79)⟩,⟨Z1494,Z5243,Z1494,Z1494⟩,⟨Z2479,(R Z6230 u82 82),Z2479,Z2479⟩,⟨Z3220,Z6927,Z3220,Z3220⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z4482,(R (R Z7550 u88 88) u104 104),(R u79 (R u72 Z786 72) 79)⟩,⟨(R u36 Z1821 36),Z5596,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2680,(R Z6475 u92 92),Z2680,Z2680⟩,⟨Z3327,(R Z7037 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3665,(R (R Z7209 u82 82) u88 88),(R u1 Z89 1)⟩,⟨(R u22 Z1079 22),(R Z4931 u76 76),Z7710,(R u22 Z1079 22)⟩,⟨Z2121,Z5865,Z2121,Z2121⟩,⟨(R u49 Z2932 49),Z6691,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3873,(R (R Z7308 u88 88) u92 92),(R u65 Z441 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5072,(R Z7832 u104 104),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2326,Z6120,Z2326,Z2326⟩,⟨Z3100,(R Z6839 u99 99),Z3100,Z3100⟩⟩,⟨⟨Z694,Z4212,Z7486,Z694⟩,⟨(R u90 Z1527 90),Z5289,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2528 113),(R Z6316 u99 99),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3239 63),(R (R Z6952 u88 88) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z888 u26 26),Z4534,Z7583,(R Z888 u26 26)⟩,⟨(R u36 Z1837 36),Z5647,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2731 113),Z6540,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3454,Z7063,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3716,(R (R Z7233 u82 82) u92 92),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1095 22),(R Z4983 u76 76),(R Z7738 u99 99),(R u22 Z1095 22)⟩,⟨(R u106 Z2176 106),(R Z5982 u92 92),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6736 u92 92),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z4054 u76 76),Z7351,(R u106 (R u90 Z504 90) 106)⟩,⟨(R Z1390 u92 92),Z5137,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u106 Z2375 106),Z6167,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3128 63),Z6879,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4326,(R (R Z7508 u88 88) u92 92),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5432,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),(R (R Z6366 u88 88) u99 99),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3259 127),Z6982,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z965,Z4638,(R (R Z7643 u92 92) u99 99),Z965⟩,⟨(R u102 Z1901 102),Z5705,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2787 102),(R Z6571 u99 99),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3506,(R Z7094 u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,Z7159,(R u65 Z22 65)⟩,⟨Z986,Z4712,(R (R Z7670 u92 92) u104 104),Z986⟩,⟨(R (R u102 Z1976 102) u104 104),Z5751,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2852 127),Z6620,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z300,Z3767,(R (R Z7257 u82 82) u99 99),Z300⟩,⟨(R u22 Z1183 22),(R Z5030 u76 76),(R (R Z7779 u99 99) u104 104),(R u22 Z1183 22)⟩,⟨Z2219,(R Z6046 u88 88),Z2219,Z2219⟩,⟨(R u63 Z3023 63),(R Z6781 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z587,(R Z4118 u76 76),(R Z7429 u92 92),Z587⟩,⟨Z1469,Z5189,Z1469,Z1469⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6206 u82 82) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3200,(R (R Z6905 u82 82) u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z752 79),Z4448,(R (R Z7533 u88 88) u99 99),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5500,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z6428,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3296 127),(R Z7016 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R (R Z7195 u82 82) u104 104),(R u1 Z40 1)⟩,⟨Z1049,(R Z4913 u76 76),(R Z7688 u99 99),Z1049⟩,⟨Z2083,Z5837,Z2083,Z2083⟩,⟨(R Z2907 u88 88),Z6667,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),Z3847,(R (R Z7277 u82 82) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨(R u90 Z1265 90),(R Z5053 u76 76),Z7810,(R u90 Z1265 90)⟩,⟨(R u36 Z2262 36),Z6091,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3080,(R Z6819 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z657 79),Z4176,(R Z7456 u99 99),(R u79 Z657 79)⟩,⟨Z1499,Z5247,Z1499,Z1499⟩,⟨(R Z2504 u104 104),(R Z6238 u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3224,(R Z6934 u92 92),Z3224,Z3224⟩⟩,⟨⟨(R u79 (R u72 Z793 72) 79),Z4498,(R Z7557 u88 88),(R u79 (R u72 Z793 72) 79)⟩,⟨(R u36 Z1825 36),Z5604,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2688,(R Z6487 u92 92),Z2688,Z2688⟩,⟨Z3372,(R (R Z7041 u82 82) u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R (R Z7213 u82 82) u88 88),(R u65 Z115 65)⟩,⟨(R u22 Z1083 22),(R Z4935 u76 76),Z7718,(R u22 Z1083 22)⟩,⟨(R u106 Z2164 106),Z5869,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u113 Z2947 113),Z6699,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3879,(R Z7317 u88 88),(R u65 Z450 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5099,Z7846,(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2343,Z6132,Z2343,Z2343⟩,⟨Z3111,Z6846,Z3111,Z3111⟩⟩,⟨⟨Z702,Z4236,(R (R Z7494 u88 88) u104 104),Z702⟩,⟨(R u90 Z1533 90),Z5300,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2532 113),Z6332,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3247 63),Z6966,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z938,Z4541,(R Z7616 u104 104),Z938⟩,⟨(R u36 Z1843 36),Z5659,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u113 Z2739 113),Z6552,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3465,(R Z7075 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3733,(R (R Z7237 u82 82) u92 92),(R u65 Z221 65)⟩,⟨Z1130,(R Z4988 u76 76),(R Z7751 u104 104),Z1130⟩,⟨(R u106 Z2180 106),(R Z5996 u99 99),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u90 Z2995 90),(R Z6749 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4070 u76 76),(R Z7381 u104 104),(R u15 Z517 15)⟩,⟨Z1400,Z5144,Z1400,Z1400⟩,⟨(R u106 Z2381 106),(R Z6176 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3153 127),Z6886,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4346,(R Z7512 u88 88),(R u15 Z732 15)⟩,⟨Z1617,Z5450,Z1617,Z1617⟩,⟨(R u49 Z2548 49),(R (R Z6374 u88 88) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3264,Z6989,Z3264,Z3264⟩⟩,⟨⟨Z970,Z4676,(R Z7649 u92 92),Z970⟩,⟨Z1923,Z5729,Z1923,Z1923⟩,⟨(R u102 Z2796 102),(R Z6580 u99 99),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3536,(R Z7110 u92 92),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R (R Z7176 u82 82) u92 92),(R u65 Z26 65)⟩,⟨Z990,Z4720,(R Z7675 u92 92),Z990⟩,⟨Z1990,Z5825,Z1990,Z1990⟩,⟨Z2872,Z6628,Z2872,Z2872⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3774,(R (R Z7261 u82 82) u99 99),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1189,(R Z5035 u76 76),(R Z7785 u99 99),Z1189⟩,⟨(R Z2240 u99 99),Z6063,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u127 Z3045 127),Z6790,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z618,Z4132,Z7434,Z618⟩,⟨Z1479,Z5211,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6212 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3208,(R Z6909 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z757 79),Z4458,(R (R Z7538 u88 88) u99 99),(R u79 Z757 79)⟩,⟨Z1712,Z5505,Z1712,Z1712⟩,⟨(R u113 Z2635 113),(R Z6454 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3300 127),(R Z7021 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R Z7200 u82 82),(R u1 Z44 1)⟩,⟨Z1069,(R Z4918 u76 76),Z7695,Z1069⟩,⟨(R Z2107 u42 42),Z5856,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6675,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z408 1),Z3858,(R Z7284 u82 82),(R u1 Z408 1)⟩,⟨Z1273,Z5058,(R Z7820 u104 104),Z1273⟩,⟨(R u106 Z2280 106),Z6099,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3091,(R Z6826 u92 92),Z3091,Z3091⟩⟩,⟨⟨Z669,Z4186,(R Z7471 u104 104),Z669⟩,⟨Z1504,Z5260,Z1504,Z1504⟩,⟨(R u49 Z2511 49),Z6272,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3228,(R Z6939 u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4506,(R Z7561 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1829 36),Z5628,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2696 u100 100),Z6496,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3418,(R (R Z7046 u82 82) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R (R Z7220 u82 82) u104 104),(R u65 Z128 65)⟩,⟨(R u22 Z1087 22),(R Z4955 u76 76),Z7725,(R u22 Z1087 22)⟩,⟨(R u106 Z2168 106),Z5942,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2956 113),Z6711,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z460,Z3883,(R (R Z7336 u92 92) u104 104),Z460⟩,⟨Z1356,Z5123,Z1356,Z1356⟩,⟨Z2348,(R Z6144 u104 104),Z2348,Z2348⟩,⟨(R Z3120 u92 92),(R Z6853 u99 99),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z717,Z4244,(R Z7500 u88 88),Z717⟩,⟨Z1542,Z5304,Z1542,Z1542⟩,⟨(R u113 Z2536 113),Z6344,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3251 127),(R Z6974 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z948,Z4546,(R (R Z7634 u92 92) u99 99),Z948⟩,⟨Z1886,Z5681,Z1886,Z1886⟩,⟨Z2750,Z6559,Z2750,Z2750⟩,⟨Z3493,(R (R Z7083 u88 88) u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3743,(R (R Z7241 u82 82) u104 104),(R u65 Z232 65)⟩,⟨Z1148,(R Z4997 u76 76),Z7759,Z1148⟩,⟨(R u106 Z2184 106),Z6011,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3002,(R Z6754 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z550 79),(R Z4080 u76 76),(R Z7400 u88 88),(R u79 Z550 79)⟩,⟨Z1404,Z5167,Z1404,Z1404⟩,⟨(R u106 Z2386 106),(R Z6184 u82 82),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3164 127),Z6890,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4356,(R Z7518 u88 88),(R u15 Z739 15)⟩,⟨Z1628,Z5461,Z1628,Z1628⟩,⟨(R u113 Z2568 113),(R Z6384 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3268 63),Z6998,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z974,Z4684,(R (R Z7655 u92 92) u99 99),Z974⟩,⟨(R u102 Z1958 102),Z5739,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2815 63),(R Z6588 u99 99),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3547,(R Z7114 u92 92),Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35880 ok35880)
