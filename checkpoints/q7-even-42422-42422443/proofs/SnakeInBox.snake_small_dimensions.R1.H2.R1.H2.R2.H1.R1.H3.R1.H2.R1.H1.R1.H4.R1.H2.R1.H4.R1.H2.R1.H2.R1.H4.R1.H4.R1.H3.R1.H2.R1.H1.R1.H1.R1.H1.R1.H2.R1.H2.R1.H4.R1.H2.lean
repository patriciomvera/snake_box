import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s38797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 97866467393556) (lf 57349)) (node (lf 778267) (lf 7379481334988652527632) (lf 7674755365147364638780) (lf 778267)) (node (lf 8657510449) (lf 100063880069172) (lf 8657510449) (lf 8657510449)) (node (lf 12987084341976450596896) (lf 1004410480989077554) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 79791760605869319544422404) (lf 3539325) (lf 7453313358275015016484) (lf 79791760605869319544422404)) (node (lf 127004935774343) (lf 927833887449874456) (lf 127004935774343) (lf 127004935774343)) (node (lf 114362699792520) (lf 8265123239698251857992) (lf 114362699792520) (lf 114362699792520)) (node (lf 16846332147) (lf 1004418179181199434) (lf 16846332147) (lf 16846332147))) (node (node (lf 44533509398537) (lf 92369915904040) (lf 101166478721066) (lf 44533509398537)) (node (lf 855780147877691534) (lf 837755296490618908) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027399313) (lf 1099000913752653832) (lf 14027399313) (lf 14027399313)) (node (lf 14020102025499227619420) (lf 990866690986606600) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 13745439023113) (lf 954873085252239432) (lf 134148204068912) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 9150485872852442087464) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 891802892548751396) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326229) (lf 936825693676109836) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3277139) (lf 882786897804951572) (lf 1335443)) (node (lf 1564815) (lf 819734305340571664) (lf 891820485338775620) (lf 1564815)) (node (lf 97926681115941660810297348) (lf 963883575726948404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 12819300408) (lf 1990887) (lf 1990887))) (node (node (lf 5033271307) (lf 819744752043212816) (lf 108862657576996) (lf 5033271307)) (node (lf 31338833174537) (lf 109955995041816) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436432397) (lf 1008919574550937678) (lf 5436432397) (lf 5436432397)) (node (lf 68727329169461) (lf 1099000918718709842) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 936828446616682632) (lf 900815593925050414) (lf 11945787440) (lf 936828446616682632)) (node (lf 102816619585683) (lf 7896107269240841109532) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211795902611) (lf 891817738975625228) (lf 118211795902611) (lf 118211795902611)) (node (lf 2105583) (lf 103363220307976) (lf 2105583) (lf 2105583))) (node (node (lf 12550643867) (lf 963886881576763476) (lf 11946229810) (lf 12550643867)) (node (lf 66524279119897) (lf 1008898683830009896) (lf 66524279119897) (lf 66524279119897)) (node (lf 8191345281055680184474) (lf 14966636582) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3178789) (lf 103363488743436) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 990873288862040084) (lf 11074084997)) (node (lf 15100813457) (lf 8043708236831480463376) (lf 111063962566726) (lf 15100813457)) (node (lf 118211393167559) (lf 123153624596532) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911047) (lf 990895278490615868) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 1116999919636250640) (lf 801731996492890150) (lf 1155085)) (node (lf 101716168319113) (lf 109959484866584) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912858300615) (lf 12818645087) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712130803) (lf 7231754255613330292744) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013756563) (lf 113262784528436) (lf 990895278289027120) (lf 12013756563)) (node (lf 29140480991253) (lf 981870488995971100) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995624981) (lf 860280997248581652) (lf 51132995624981) (lf 51132995624981)) (node (lf 8658067553) (lf 936823496263729160) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280084) (lf 783705503086870544) (lf 8117450199120411656248) (lf 85837127663781805736280084)) (node (lf 11585104750433446281242) (lf 837765196524503086) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 68725987057749) (lf 14966669354) (lf 68725987057749) (lf 68725987057749)) (node (lf 3244337) (lf 9002956940865608237068) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 909817289648767012) (lf 11208302727)) (node (lf 10773348927598900822020) (lf 9150593946049359642640) (lf 134154378182736) (lf 10773348927598900822020)) (node (lf 57729259987013) (lf 9150539925943575281722) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449731119) (lf 14966882372) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 756694358065217564) (lf 103365233573926) (lf 5301985295)) (node (lf 1400997) (lf 7600815248872875294748) (lf 1400997) (lf 1400997)) (node (lf 53331750412361) (lf 1004406080123928584) (lf 53331750412361) (lf 53331750412361)) (node (lf 140754200477940) (lf 6789140484234552836104) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 117108525670533) (lf 954870335600754742) (lf 936859778536783920) (lf 117108525670533)) (node (lf 31339772796967) (lf 954855485616848936) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330671253) (lf 14966489108) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178761) (lf 6936714439023520940044) (lf 3178761) (lf 3178761))) (node (node (lf 103914386137229) (lf 7895909104260166680592) (lf 120958627840056) (lf 103914386137229)) (node (lf 4094124061) (lf 8265096203806836424750) (lf 4094124061) (lf 4094124061)) (node (lf 123160135155868) (lf 114355585286192) (lf 123160135155868) (lf 123160135155868)) (node (lf 3440961) (lf 6936723450620822208532) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 7231952420594004721684) (lf 1106053)) (node (lf 1319067) (lf 783705508321542160) (lf 114361826410556) (lf 1319067)) (node (lf 1441222253261226016) (lf 981886979388424244) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 1013431976714698912) (lf 1004418177570586674) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 92918464454789) (lf 10939293748) (lf 828752498369429540) (lf 92918464454789)) (node (lf 6715398561535624495238) (lf 1116985074618007576) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7181295691) (lf 1117002667073142856) (lf 7181295691) (lf 7181295691)) (node (lf 16577880243) (lf 990902975072010314) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907429036952849072140) (lf 900827139132686376) (lf 9002857878166480322602) (lf 82209907429036952849072140)) (node (lf 8781505959233624260750) (lf 1008892084880834588) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618231379) (lf 738667311078342668) (lf 50033618231379) (lf 50033618231379)) (node (lf 14020088513050675216444) (lf 9002812823478508863496) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 84626873552489231146975240) (lf 981894683016511560) (lf 9002839868166017318962) (lf 84626873552489231146975240)) (node (lf 3825655861) (lf 8265069178910537269288) (lf 3825655861) (lf 3825655861)) (node (lf 67626072694859) (lf 936838888822538276) (lf 67626072694859) (lf 67626072694859)) (node (lf 3522841) (lf 1098955282677366796) (lf 3522841) (lf 3522841)))) (node (node (node (lf 872488965) (lf 3359063) (lf 111060607123476) (lf 872488965)) (node (lf 2214830105) (lf 8264979093723850162192) (lf 909834883848290372) (lf 2214830105)) (node (lf 109964384813188) (lf 113258019799092) (lf 109964384813188) (lf 109964384813188)) (node (lf 1990819) (lf 1098983324787834936) (lf 1990819) (lf 1990819))) (node (node (lf 5033385995) (lf 900827137522073616) (lf 909817291662245924) (lf 5033385995)) (node (lf 26940786647049) (lf 123151745187864) (lf 26940786647049) (lf 26940786647049)) (node (lf 6241787973) (lf 9150593983432754987092) (lf 6241787973) (lf 6241787973)) (node (lf 112434676543674628493180980) (lf 1564776) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1204243) (lf 1008901984982138926) (lf 891813885987192880) (lf 1204243)) (node (lf 837769598262853778) (lf 900805695703154716) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 133605361377491) (lf 945860934504169484) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056431) (lf 7674728314962298044424) (lf 2056431) (lf 2056431))) (node (node (lf 12550627467) (lf 116561319788628) (lf 7231970454783723536440) (lf 12550627467)) (node (lf 66524279021593) (lf 900815587817979950) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810525) (lf 860290894329774122) (lf 1810525) (lf 1810525)) (node (lf 3309861) (lf 7748515293456293724172) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 6789149506826970382372) (lf 11074183301)) (node (lf 319523) (lf 7896161305839299887120) (lf 120959567364166) (lf 319523)) (node (lf 118210990497927) (lf 900819989354315830) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 891820491177246788) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887580933094851559428) (lf 92369915805720) (lf 91266444820518) (lf 9887580933094851559428)) (node (lf 101166412513416) (lf 113258019799064) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912858267791) (lf 666607518017028104) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880279) (lf 6051198663690790535176) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 117658683621428) (lf 909834881834975280) (lf 1220629)) (node (lf 33538930286613) (lf 783718697629237288) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672045637) (lf 860288693830090772) (lf 64327672045637) (lf 64327672045637)) (node (lf 1056865) (lf 9127657480) (lf 1056865) (lf 1056865))) (node (node (lf 86322065875085) (lf 954842291477086224) (lf 108863999754296) (lf 86322065875085)) (node (lf 138001394393243) (lf 8043681231726390607918) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057693) (lf 105015306240048) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326259) (lf 990868890815528972) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208417415) (lf 3375481) (lf 90166933192740) (lf 11208417415)) (node (lf 30239724216359) (lf 783712100156669976) (lf 134154512400466) (lf 30239724216359)) (node (lf 57729259986953) (lf 7822347338732888768584) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 1099000917779185732) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892722831) (lf 819744752848519196) (lf 107763280150566) (lf 13892722831)) (node (lf 12684927117) (lf 8264898035527627112476) (lf 12684927117) (lf 12684927117)) (node (lf 5436416017) (lf 891817738707189768) (lf 5436416017) (lf 5436416017)) (node (lf 140754200477880) (lf 9002749773083725561864) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 954848892909928580) (lf 1116999922186387510) (lf 1098989367538040880) (lf 954848892909928580)) (node (lf 11437233557518980268054) (lf 1116985074618105896) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 990909030104334484) (lf 1099000914557960212) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3326217) (lf 8117306059743079727116) (lf 3326217) (lf 3326217))) (node (node (lf 6936696433977169445004) (lf 756683905725431824) (lf 9003002001051137835064) (lf 6936696433977169445004)) (node (lf 4094074909) (lf 9150548926545760272430) (lf 4094074909) (lf 4094074909)) (node (lf 778331) (lf 778288) (lf 778331) (lf 778331)) (node (lf 3547567) (lf 828743699055116308) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 9002839851673342902292) (lf 1597573)) (node (lf 1826977) (lf 927820693310439440) (lf 115461338054716) (lf 1826977)) (node (lf 614467) (lf 927851479636181044) (lf 614467) (lf 614467)) (node (lf 843877) (lf 105015306682418) (lf 843877) (lf 843877))) (node (node (lf 756683911430455428) (lf 107212047581200) (lf 7674692301558441803812) (lf 756683911430455428)) (node (lf 1384489) (lf 927837185984806936) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385788735498) (lf 9150539936938691559502) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224480056519836713138) (lf 13959422032) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697059469) (lf 981877088682983464) (lf 120957688315946) (lf 114908697059469)) (node (lf 3288670225) (lf 9150404801462079504412) (lf 3288670225) (lf 3288670225)) (node (lf 63227757748243) (lf 765688908842614796) (lf 63227757748243) (lf 63227757748243)) (node (lf 1056863) (lf 7674674271766769500168) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345582600) (lf 109962102538312) (lf 882803390479368242) (lf 10330428900450345582600)) (node (lf 3825655849) (lf 9150539916047970631720) (lf 3825655849) (lf 3825655849)) (node (lf 138003542139091) (lf 14966620196) (lf 138003542139091) (lf 138003542139091)) (node (lf 3440925) (lf 7231952416195958210572) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 8117504222524730900500) (lf 1409392645)) (node (lf 2214797329) (lf 7822320286348798918672) (lf 115461874925636) (lf 2214797329)) (node (lf 47834058006599) (lf 1117009263874179124) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 909830485197799484) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 954870333050617872) (lf 115459727441956) (lf 11476770955)) (node (lf 57727112224777) (lf 100063880069144) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495245659191197764) (lf 9150593984532266614870) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 16645005554) (lf 16375513183) (lf 16645005554) (lf 16645005554))) (node (node (lf 3422740499) (lf 95668451377198) (lf 990893079265738800) (lf 3422740499)) (node (lf 8929061901273685835922) (lf 8265069172313467502620) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929206034056162730178) (lf 14966423564) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023647) (lf 882780300735184904) (lf 2023647) (lf 2023647))) (node (node (lf 15944730714125) (lf 1008926176385433690) (lf 8117414170323392626744) (lf 15944730714125)) (node (lf 16644513974) (lf 981880382318608430) (lf 16644513974) (lf 16644513974)) (node (lf 53332555816989) (lf 1004410480452206634) (lf 53332555816989) (lf 53332555816989)) (node (lf 3227943) (lf 108861046964236) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 765702099828031524) (lf 2617319431)) (node (lf 1368227) (lf 954842294161932304) (lf 115462277578826) (lf 1368227)) (node (lf 127008023044231) (lf 963870384137617462) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282128667113555558440) (lf 936856487451033668) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 86321394720901) (lf 109962102112280) (lf 6936804525309719674918) (lf 86321394720901)) (node (lf 10994520702000933650442) (lf 1117010363385823256) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8191291231262545068174) (lf 860280996443275272) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577650871) (lf 7453151213295266594824) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 123156241842228) (lf 990899676335603760) (lf 46731190542357)) (node (lf 64325255864341) (lf 7895990182247599030312) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544200348022960848916) (lf 891817739512496148) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3162371) (lf 7231790286609372577804) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230797) (lf 1116971880478343184) (lf 111063023042616) (lf 121506572230797)) (node (lf 138001260044443) (lf 7822347324439237607470) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369885) (lf 122608163455024) (lf 8389369885) (lf 8389369885)) (node (lf 3506487) (lf 6789140490831622602772) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 3539321) (lf 7231925407792333471780) (lf 1122313)) (node (lf 88859811120685952419553314) (lf 1008892084880637976) (lf 16375513192) (lf 88859811120685952419553314)) (node (lf 57729796874249) (lf 9150512912042392404040) (lf 57729796874249) (lf 57729796874249)) (node (lf 2105553) (lf 13289119814) (lf 2105553) (lf 2105553))) (node (node (lf 13892706439) (lf 927831143905607708) (lf 11140923430) (lf 13892706439)) (node (lf 103365502861452) (lf 6862972507520915324956) (lf 103365502861452) (lf 103365502861452)) (node (lf 123709085573321) (lf 945830694914506760) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389615675) (lf 765686706665242632) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838675991) (lf 927843788759089210) (lf 1098992666072973360) (lf 5838675991)) (node (lf 101717107957911) (lf 9150404808059149271080) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653250196) (lf 90166329212964) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3375377) (lf 747674510937079820) (lf 3375377) (lf 3375377))) (node (node (lf 8117414155484147122316) (lf 7600815242275805528080) (lf 107764756545596) (lf 8117414155484147122316)) (node (lf 11658900734477227950108) (lf 9150593962542034059310) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1827035) (lf 12818645040) (lf 1827035) (lf 1827035)) (node (lf 3293509) (lf 936830091722620948) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3244369) (lf 7674728321559367811092) (lf 1597575)) (node (lf 1826971) (lf 1008885487811067920) (lf 990895279094595644) (lf 1826971)) (node (lf 1663171) (lf 1008916274136809524) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 882810542673657912) (lf 942183) (lf 942183))) (node (node (lf 900812294115631238) (lf 79168327147536) (lf 7453367401470543560740) (lf 900812294115631238)) (node (lf 57727112241189) (lf 1116988373152940056) (lf 57727112241189) (lf 57727112241189)) (node (lf 113263322349706) (lf 8265123242996786741326) (lf 113263322349706) (lf 113263322349706)) (node (lf 68727597867093) (lf 14966997074) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114909770817677) (lf 95668450787374) (lf 846774590507466800) (lf 114909770817677)) (node (lf 32439284424723) (lf 8264979100320919928860) (lf 32439284424723) (lf 32439284424723)) (node (lf 102158438020455122562727954) (lf 860290892316508172) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 974943) (lf 9002839845076273135624) (lf 974943) (lf 974943))) (node (node (lf 6107389979) (lf 1008919577168183374) (lf 114361155321906) (lf 6107389979)) (node (lf 3825639465) (lf 8265123222106065813544) (lf 3825639465) (lf 3825639465)) (node (lf 138003542139035) (lf 1098983323445657636) (lf 138003542139035) (lf 138003542139035)) (node (lf 3359007) (lf 8117396131735627300876) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 9002956945263654748180) (lf 4630683653)) (node (lf 6509830161) (lf 9150485859658302554128) (lf 13154189380) (lf 6509830161)) (node (lf 98531217821735768226848834) (lf 1008926169741606964) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892455) (lf 1004418178241675324) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 981891930814890000) (lf 990882084955062308) (lf 11476885643)) (node (lf 57728185999369) (lf 102262903357464) (lf 57728185999369) (lf 57728185999369)) (node (lf 100948774286038799349235726) (lf 1117012562677792858) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2023543) (lf 6051162634893771505672) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 107214866432052) (lf 891816085010481200) (lf 12013707411)) (node (lf 64325255864371) (lf 9150539909450900865052) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929206034056095482002) (lf 1098983321835044876) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1827007) (lf 891787499989942280) (lf 1827007) (lf 1827007))) (node (node (lf 51131384569877) (lf 123156242071648) (lf 7453367412465659838520) (lf 51131384569877)) (node (lf 1531963) (lf 6863008546213539004462) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 936842187357421610) (lf 8389369947) (lf 8389369947)) (node (lf 3244331) (lf 8117477196528920117260) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617434119) (lf 3309929) (lf 801730896981262372) (lf 2617434119)) (node (lf 10773132748219717271556) (lf 963849493416689680) (lf 134153975529546) (lf 10773132748219717271556)) (node (lf 8486466154191170060422) (lf 9150485882748046737466) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960491) (lf 945863680263340100) (lf 7449960491) (lf 7449960491))) (node (node (lf 702640716170477700) (lf 123156241842200) (lf 828753597881057318) (lf 702640716170477700)) (node (lf 11745452171) (lf 123153624596504) (lf 11745452171) (lf 11745452171)) (node (lf 1712209) (lf 122604673695752) (lf 1712209) (lf 1712209)) (node (lf 13872528070710259515448) (lf 9002677715489687502856) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 83417800140907063963435012) (lf 10939760692) (lf 13288128560) (lf 83417800140907063963435012)) (node (lf 64324987297813) (lf 819747494782468136) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 945860935041040404) (lf 134704470319301) (lf 134704470319301)) (node (lf 3227907) (lf 666609717644263436) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682645) (lf 6862891436130552741904) (lf 936849884542795832) (lf 121506840682645)) (node (lf 9224227824150619963546) (lf 9150512897748741242926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890928797) (lf 108858027065392) (lf 123709890928797) (lf 123709890928797)) (node (lf 3277117) (lf 7674584206371291693076) (lf 3277117) (lf 3277117)))) (node (node (node (lf 22541666230281) (lf 3391869) (lf 801730900605157412) (lf 22541666230281)) (node (lf 96218610196615) (lf 92362466721816) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912455598217) (lf 954873080487510088) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852679219) (lf 108864469794886) (lf 7852679219) (lf 7852679219))) (node (node (lf 26939175854089) (lf 1008913529384468508) (lf 6789203553321033809962) (lf 26939175854089)) (node (lf 61026049810471) (lf 8264925057125391384604) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709085573265) (lf 14966390792) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846119099) (lf 846751500763267080) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 102265521143866) (lf 852016) (lf 12282159239)) (node (lf 135802102669463) (lf 837761897989619752) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 846766896274964516) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195157) (lf 828739301008605196) (lf 3195157) (lf 3195157))) (node (node (lf 270351) (lf 8264898028930557345808) (lf 7674737350748855124028) (lf 270351)) (node (lf 1564855) (lf 900819985864507444) (lf 1564855) (lf 1564855)) (node (lf 12987084341976450695248) (lf 860288695843356722) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3227975) (lf 6936777493816350752788) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 801722104512135188) (lf 155653)) (node (lf 188431) (lf 7822203192758487072784) (lf 111063291478076) (lf 188431)) (node (lf 1441184869865881632) (lf 900822184887795764) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 141302345474257) (lf 891817741525762098) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 92918464454791) (lf 3359103) (lf 7674674287159932289060) (lf 92918464454791)) (node (lf 100617059360903) (lf 963862685005709336) (lf 100617059360903) (lf 100617059360903)) (node (lf 114362699776136) (lf 981894678251782216) (lf 114362699776136) (lf 114362699776136)) (node (lf 16443662547) (lf 13557555274) (lf 16443662547) (lf 16443662547))) (node (node (lf 82208726765350394861289480) (lf 819747502097350696) (lf 9002839863767970807850) (lf 82208726765350394861289480)) (node (lf 1071961176664260774) (lf 900805692213329948) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206673) (lf 860268902083624972) (lf 15101206673) (lf 15101206673)) (node (lf 14020102025499227619388) (lf 74773770403848) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 31337759301653) (lf 963880282359513160) (lf 6936804531906789441586) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 900812292772921384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 909832139095752740) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3375385) (lf 9395634188) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597587) (lf 3293523) (lf 9002893894868871446548) (lf 1597587)) (node (lf 1826959) (lf 7379535378184181071888) (lf 7674755369545411149892) (lf 1826959)) (node (lf 117111478853765) (lf 981897974504865844) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 12348809272) (lf 1892547) (lf 1892547))) (node (node (lf 2885804043) (lf 837759150552727568) (lf 9002902910864219226148) (lf 2885804043)) (node (lf 57728185999399) (lf 113254932578328) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241738821) (lf 1117005965608026190) (lf 6241738821) (lf 6241738821)) (node (lf 112434676557187077582389332) (lf 14765514844) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 936836693155233932) (lf 900827139535339566) (lf 1098976173398310960) (lf 936836693155233932)) (node (lf 133603213631667) (lf 8043681221830785957916) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605361361107) (lf 891789698409218060) (lf 133605361361107) (lf 133605361361107)) (node (lf 2105567) (lf 8117414143935113560072) (lf 2105567) (lf 2105567))) (node (node (lf 14698127515) (lf 981901280086278228) (lf 134152364916786) (lf 14698127515)) (node (lf 3825541145) (lf 1116985074887098408) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 1099000915765919782) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195173) (lf 846753702739410956) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 9003001981259928535060) (lf 13221568645)) (node (lf 123156108116112) (lf 8265069165716397735952) (lf 114362497499206) (lf 123156108116112)) (node (lf 127007486189767) (lf 136347764326452) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911015) (lf 105015977771068) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140957195) (lf 89619862355984) (lf 828753594659766310) (lf 1140957195)) (node (lf 828755251310133384) (lf 963883575726948376) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131405666967755) (lf 860264503768612872) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712130791) (lf 76974940848136) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 116559171977268) (lf 103361072824368) (lf 14161240211)) (node (lf 64324987412517) (lf 9150593952646429409308) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158341) (lf 105013292957716) (lf 64327135158341) (lf 64327135158341)) (node (lf 1056893) (lf 115457848393736) (lf 1056893) (lf 1056893))) (node (node (lf 85837127663781805736280076) (lf 79168327057424) (lf 882806689014251576) (lf 85837127663781805736280076)) (node (lf 11585104750433446215706) (lf 7600959373956556062766) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 53332555767837) (lf 105014769811498) (lf 53332555767837) (lf 53332555767837)) (node (lf 3162419) (lf 120955675049996) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355786375) (lf 3309941) (lf 936838887815643172) (lf 13355786375)) (node (lf 11342749829) (lf 1008885489690476560) (lf 9003002014245277368400) (lf 11342749829)) (node (lf 40136939708425) (lf 954865383906115642) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958119) (lf 107764958167108) (lf 1958119) (lf 1958119))) (node (node (lf 9731956875) (lf 783715955829489692) (lf 846767996390572070) (lf 9731956875)) (node (lf 12684976269) (lf 7822176177757792567324) (lf 12684976269) (lf 12684976269)) (node (lf 44535523123217) (lf 882810539452432392) (lf 44535523123217) (lf 44535523123217)) (node (lf 1153058410315284664) (lf 90169080578056) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85771907383428) (lf 981884785264377910) (lf 13556596784) (lf 85771907383428)) (node (lf 31339772796951) (lf 963862685005807656) (lf 31339772796951) (lf 31339772796951)) (node (lf 134705007206549) (lf 990873288258060308) (lf 134705007206549) (lf 134705007206549)) (node (lf 3211529) (lf 7231862344203410636812) (lf 3211529) (lf 3211529))) (node (node (lf 121506572181645) (lf 8264843985735028801552) (lf 12348883000) (lf 121506572181645)) (node (lf 8389107771) (lf 9150539919346505515054) (lf 8389107771) (lf 8389107771)) (node (lf 121510666338460) (lf 115455096930352) (lf 121510666338460) (lf 121510666338460)) (node (lf 3473729) (lf 91269397528596) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 7674674278363839266836) (lf 1138821)) (node (lf 1319063) (lf 819734300642934800) (lf 8117504244514963456060) (lf 1319063)) (node (lf 1597507) (lf 1008908577555300404) (lf 1597507) (lf 1597507)) (node (lf 1153045214564941984) (lf 12819251250) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 110510650499205) (lf 109964249595939) (lf 9002839860469435924516) (lf 110510650499205)) (node (lf 8486285992611741450374) (lf 92367298560024) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302214667) (lf 7896161339924160348238) (lf 5302214667) (lf 5302214667)) (node (lf 16846315731) (lf 1098989372571549770) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849072136) (lf 927833893154439208) (lf 107763548586026) (lf 82209907429036952849072136)) (node (lf 3288719401) (lf 1116978477548339228) (lf 3288719401) (lf 3288719401)) (node (lf 47834460741651) (lf 1004392886252634124) (lf 47834460741651) (lf 47834460741651)) (node (lf 14020102025498824769596) (lf 6936804508817045258248) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10330428900450345598996) (lf 1008916278633300040) (lf 103366038880306) (lf 10330428900450345598996)) (node (lf 31339772813353) (lf 9150512894450206359592) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357961242) (lf 945846088077295652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244315) (lf 97865930522636) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 909808495569223700) (lf 1409359877)) (node (lf 2214830097) (lf 9150422809263519252496) (lf 114362363281476) (lf 2214830097)) (node (lf 954873085387358340) (lf 963886874261880884) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 133056343589026) (lf 882810542942093372) (lf 133056343589026) (lf 133056343589026))) (node (node (lf 5033517067) (lf 927831143100301328) (lf 114360215797796) (lf 5033517067)) (node (lf 57727649128485) (lf 136347495333912) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436383245) (lf 1008922873085821012) (lf 5436383245) (lf 5436383245)) (node (lf 112434676557187076642734132) (lf 852063) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1812111379) (lf 1008913530592428078) (lf 909828284765110320) (lf 1812111379)) (node (lf 1089973376620322978) (lf 7822347314543632957468) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120410953375891) (lf 1004418175020449804) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056415) (lf 7748515291257270468616) (lf 2056415) (lf 2056415))) (node (node (lf 14698111115) (lf 1008923975214694486) (lf 7305757431078695960632) (lf 14698111115)) (node (lf 136901614297257) (lf 927837185984856110) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555817045) (lf 1004406082405629994) (lf 53332555817045) (lf 53332555817045)) (node (lf 3326245) (lf 107761535320076) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 6936723459416915230756) (lf 13221666949)) (node (lf 352291) (lf 8043735258429244735504) (lf 13288407110) (lf 352291)) (node (lf 127007083520135) (lf 8265069186607118663734) (lf 127007083520135) (lf 127007083520135)) (node (lf 1108016365720617126) (lf 891820484734795844) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 86321394720907) (lf 95668450738200) (lf 1098969576328527910) (lf 86321394720907)) (node (lf 101166412497032) (lf 1008922871206674456) (lf 101166412497032) (lf 101166412497032)) (node (lf 131405532717255) (lf 1004384089891045384) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880247) (lf 6272559592575707807752) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944596496403) (lf 117660831105076) (lf 936856480001851440) (lf 15944596496403)) (node (lf 64325524332597) (lf 6715398561528040243240) (lf 64325524332597) (lf 64325524332597)) (node (lf 51132995510293) (lf 860290892853379092) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105593) (lf 134149546344456) (lf 2105593) (lf 2105593))) (node (node (lf 103914386186389) (lf 963849490866044944) (lf 891813888269008952) (lf 103914386186389)) (node (lf 102816351084699) (lf 8265042160611307880494) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369941) (lf 105015708942384) (lf 8389369941) (lf 8389369941)) (node (lf 3424565) (lf 9003001976861882023948) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3424633) (lf 1098968476816900132) (lf 13355901063)) (node (lf 30239724199943) (lf 85765396856856) (lf 9003002015344788996178) (lf 30239724199943)) (node (lf 57729796874309) (lf 7896134315027861192776) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911023) (lf 909835989198389318) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 837759151358033948) (lf 882796793409601574) (lf 11745222795)) (node (lf 1548453) (lf 9150341751067296202780) (lf 1548453) (lf 1548453)) (node (lf 6510223377) (lf 891787499385962504) (lf 6510223377) (lf 6510223377)) (node (lf 140754200461496) (lf 6789149491433807593480) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 116558702747780) (lf 100066497888310) (lf 13959299120) (lf 116558702747780)) (node (lf 11437512781245968695318) (lf 92367298658344) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1098999269653364884) (lf 860280998322323492) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3178765) (lf 738667311682322444) (lf 3178765) (lf 3178765))) (node (node (lf 8117288054694580748428) (lf 6715371526736136437776) (lf 7305793462074738245692) (lf 8117288054694580748428)) (node (lf 8389107765) (lf 963865986091106350) (lf 8389107765) (lf 8389107765)) (node (lf 778327) (lf 1826864) (lf 778327) (lf 778327)) (node (lf 3178821) (lf 846758097833033748) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 7674692292762348781588) (lf 1138823)) (node (lf 1269911) (lf 954842291477315600) (lf 120958896275516) (lf 1269911)) (node (lf 680003) (lf 954873077803057204) (lf 680003) (lf 680003)) (node (lf 876645) (lf 1098983324385181746) (lf 876645) (lf 876645))) (node (node (lf 900799099506311300) (lf 734172510832263184) (lf 103365099356196) (lf 900799099506311300)) (node (lf 26940786663461) (lf 954858784151683096) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416439435) (lf 8043744299713359953998) (lf 120410416439435) (lf 120410416439435)) (node (lf 2007157) (lf 14966980688) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059465) (lf 1008898686447255592) (lf 11409358890) (lf 114908697059465)) (node (lf 1369121227842846736) (lf 7379535384781250838556) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 102158438020456222141603906) (lf 105012756086796) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1007735) (lf 101164197019656) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 109964250021960) (lf 9002893911361545863218) (lf 1269787)) (node (lf 3825655833) (lf 954855488301465640) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439131) (lf 990882084351082532) (lf 121510733439131) (lf 121510733439131)) (node (lf 3473693) (lf 7453313345080875483148) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 9002947938064399990804) (lf 2483134469)) (node (lf 270361) (lf 7896107262643771342864) (lf 8117513256112264724548) (lf 270361)) (node (lf 56630687899719) (lf 116556554731572) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852564549) (lf 1004413780195098684) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 963859940119330832) (lf 120957285662756) (lf 13624254603)) (node (lf 31339370061833) (lf 900822184887795736) (lf 31339370061833) (lf 31339370061833)) (node (lf 1495245659191148556) (lf 1008923972597448790) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 136355885498580) (lf 16376389748) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 5570453523) (lf 107214061666350) (lf 101162049536048) (lf 5570453523)) (node (lf 33538930286643) (lf 9150512887853136592924) (lf 33538930286643) (lf 33538930286643)) (node (lf 8043744303020015894674) (lf 990896930777956364) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023615) (lf 9002893888271801679880) (lf 2023615) (lf 2023615))) (node (node (lf 18143888187405) (lf 119859854671962) (lf 846777891995222072) (lf 18143888187405)) (node (lf 136351858475176) (lf 1008901980485484590) (lf 136351858475176) (lf 136351858475176)) (node (lf 6241869909) (lf 891817740988891178) (lf 6241869909) (lf 6241869909)) (node (lf 3309863) (lf 8117459182130410602508) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3178857) (lf 6789167521225479897124) (lf 4764803079)) (node (lf 1400995) (lf 8043744265628499492880) (lf 945866979402203210) (lf 1400995)) (node (lf 8486466157489772093634) (lf 9150593966940080570422) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108807751456828358694338600) (lf 936856481008582724) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731940485) (lf 109964249595928) (lf 7231952430489609371686) (lf 9731940485)) (node (lf 10994736874783047434250) (lf 117656066375704) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092566125297806) (lf 1004396184519131144) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9150697582724241866934) (lf 7748299118475156291592) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29138736029701) (lf 123158389325876) (lf 107759119401008) (lf 29138736029701)) (node (lf 33538661720085) (lf 8264925063722461151272) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330785989) (lf 891794096455729172) (lf 121510330785989) (lf 121510330785989)) (node (lf 3187075) (lf 7674512144379207122956) (lf 3187075) (lf 3187075))) (node (node (lf 121508719730843) (lf 79173158895632) (lf 8117477220718175928376) (lf 121508719730843)) (node (lf 7010609527555859234970) (lf 7896134300734210031662) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890978005) (lf 107764957872176) (lf 123709890978005) (lf 123709890978005)) (node (lf 3522871) (lf 6936714443421567451156) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13745036271623) (lf 3187075) (lf 7305712384087305895972) (lf 13745036271623)) (node (lf 88859811084653856798556166) (lf 1116978477548142616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614661) (lf 927851482723237960) (lf 114912455614661) (lf 114912455614661)) (node (lf 17181819088) (lf 13288333382) (lf 17181819088) (lf 17181819088))) (node (node (lf 13892968591) (lf 954870333855924252) (lf 134151559610406) (lf 13892968591)) (node (lf 1433647) (lf 7379481341585722294300) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 1004418174752014344) (lf 14027448521) (lf 14027448521)) (node (lf 8255135803) (lf 93467615510536) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 981886984287633466) (lf 14093533232) (lf 5838921751)) (node (lf 135802102669491) (lf 7379535391378320605224) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 122606552743972) (lf 1761367) (lf 1761367)) (node (lf 3408145) (lf 93467883945996) (lf 3408145) (lf 3408145))) (node (node (lf 8117414157133615890572) (lf 7822176171160722800656) (lf 8117450201319434911804) (lf 8117414157133615890572)) (node (lf 12685107357) (lf 1008901982364893230) (lf 12685107357) (lf 12685107357)) (node (lf 1827031) (lf 6980100144) (lf 1827031) (lf 1827031)) (node (lf 3342661) (lf 9932505108) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3162451) (lf 7748515297854340235284) (lf 1204363)) (node (lf 1237135) (lf 1116971880478572560) (lf 9003002003250161090620) (lf 1237135)) (node (lf 1728707) (lf 1117002666804314164) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 882806688410271800) (lf 942187) (lf 942187))) (node (node (lf 900812294115631236) (lf 89619861766160) (lf 107763145932836) (lf 900812294115631236)) (node (lf 31339370061863) (lf 95665833492504) (lf 31339370061863) (lf 31339370061863)) (node (lf 119860392116362) (lf 9150566958536455831630) (lf 119860392116362) (lf 119860392116362)) (node (lf 68727597867061) (lf 1004423677276291154) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114909770817673) (lf 107214061076526) (lf 882803388063301680) (lf 114909770817673)) (node (lf 63225878470707) (lf 837755300919853084) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438020456222074355730) (lf 1004406080392364044) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 14093889000144529899614) (lf 7231970428395444469768) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 85232590957988797898440714) (lf 1008919579315667022) (lf 9002947954557074407474) (lf 85232590957988797898440714)) (node (lf 3825639449) (lf 9150566937645734903848) (lf 3825639449) (lf 3825639449)) (node (lf 138003407855819) (lf 1099000915631702052) (lf 138003407855819) (lf 138003407855819)) (node (lf 3408159) (lf 828739304229896204) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 120956211920916) (lf 4630814725)) (node (lf 794657) (lf 900799098633388048) (lf 134153572876356) (lf 794657)) (node (lf 98530627489893313900199942) (lf 1117012562409111604) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274567) (lf 12819333180) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624369291) (lf 1008895936393117712) (lf 9003001990056021557284) (lf 13624369291)) (node (lf 101716168335525) (lf 927851479636181016) (lf 101716168335525) (lf 101716168335525)) (node (lf 100949364644900102929465358) (lf 1117015861212676192) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147479) (lf 6124949611188743929864) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 109962102112308) (lf 909830483788398640) (lf 14161191059)) (node (lf 33538661834789) (lf 954848891231698972) (lf 33538661834789) (lf 33538661834789)) (node (lf 1744981) (lf 1099000914021089292) (lf 1744981) (lf 1744981)) (node (lf 9445859000902036996286) (lf 111059801817096) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569869) (lf 123158389555296) (lf 7674728341350577111096) (lf 51131384569869)) (node (lf 33539064487979) (lf 7822239238048180518958) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241869853) (lf 945860936517435434) (lf 6241869853) (lf 6241869853)) (node (lf 3309867) (lf 114358605185036) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3342697) (lf 828752495148138532) (lf 4765048839)) (node (lf 10773348927599102173218) (lf 8265123208911926280208) (lf 115462680232016) (lf 10773348927599102173218)) (node (lf 8486466157489704943750) (lf 900822188377571386) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 1004418178778546244) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 136350381572120) (lf 9002839861568947552294) (lf 1171471)) (node (lf 12550758539) (lf 6420223628153316507676) (lf 12550758539) (lf 12550758539)) (node (lf 5436465225) (lf 860285394489851912) (lf 5436465225) (lf 5436465225)) (node (lf 13872528070710259417144) (lf 6125057697579801018376) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 83418980840614172431630340) (lf 13087244340) (lf 990900775847247920) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 837761893560385576) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 945837291984273428) (lf 117112149942421) (lf 117112149942421)) (node (lf 3285391) (lf 9002677717688710758412) (lf 3285391) (lf 3285391))) (node (node (lf 103914654638221) (lf 7379400270195359711248) (lf 9002947957855609290808) (lf 103914654638221)) (node (lf 9224227823600260169882) (lf 927837189072076846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123160135155924) (lf 122608834625584) (lf 123160135155924) (lf 123160135155924)) (node (lf 3350935) (lf 90169885884436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 9002812838871671652388) (lf 40133852274697)) (node (lf 127005338443943) (lf 819747494782369816) (lf 127005338443943) (lf 127005338443943)) (node (lf 114362699792580) (lf 8043744296414825070664) (lf 114362699792580) (lf 114362699792580)) (node (lf 8255332403) (lf 108858631249990) (lf 8255332403) (lf 8255332403))) (node (node (lf 26939175837705) (lf 1116982328255512604) (lf 6936777505910978658346) (lf 26939175837705)) (node (lf 11142049619144025096206) (lf 9150368772665060474908) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 14027448465) (lf 990866691188293640) (lf 14027448465) (lf 14027448465)) (node (lf 138004951417018) (lf 882780298319101960) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 14429642887) (lf 107214866972730) (lf 16375513136) (lf 14429642887)) (node (lf 100617327796375) (lf 7600959370658021179432) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951430) (lf 882810541331480612) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227925) (lf 846753699786522636) (lf 3227925) (lf 3227925))) (node (node (lf 778273) (lf 9150341744470226436112) (lf 108864268189756) (lf 778273)) (node (lf 1564847) (lf 954863182198259764) (lf 1564847) (lf 1564847)) (node (lf 12986944728738600452128) (lf 1004406082942500914) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3260743) (lf 7231925398996240449556) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155655) (lf 3342667) (lf 9002812830075578630164) (lf 155655)) (node (lf 778263) (lf 8264925050528321617936) (lf 909830485801779260) (lf 778263)) (node (lf 1441222253529727008) (lf 927843783054671924) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 123709890896033) (lf 909832140035276850) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 110510650499207) (lf 3383707) (lf 101166076067876) (lf 110510650499207)) (node (lf 127005875364007) (lf 981877083783626776) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 9150593976835685220424) (lf 1663051) (lf 1663051)) (node (lf 16443662515) (lf 13556768842) (lf 16443662515) (lf 16443662515))) (node (node (lf 82209907356971112272592904) (lf 837761900606865448) (lf 7674692304856976687146) (lf 82209907356971112272592904)) (node (lf 1071961176664260750) (lf 927827290380206108) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1008921229322158224) (lf 666609717040283660) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 114852675792889672658288700) (lf 1098953083654111240) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 18143619751945) (lf 963880284506996808) (lf 7231952437086679138354) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 7896134297435675148328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 909817291058266148) (lf 1794139) (lf 1794139)) (node (lf 3424537) (lf 990868890009862156) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3342675) (lf 108861583835156) (lf 7158066364012550996100)) (node (lf 8191210140627507527822) (lf 7600896307069098344464) (lf 111063828348996) (lf 8191210140627507527822)) (node (lf 116561655931074) (lf 1008919572671742004) (lf 116561655931074) (lf 116561655931074)) (node (lf 1892515) (lf 14966784056) (lf 1892515) (lf 1892515))) (node (node (lf 5033287691) (lf 878304191582781456) (lf 111061680865316) (lf 5033287691)) (node (lf 57727112241161) (lf 116553870114840) (lf 57727112241161) (lf 57727112241161)) (node (lf 5033730061) (lf 8265105231896812109908) (lf 5033730061) (lf 5033730061)) (node (lf 112434676557187077582258228) (lf 14764728412) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 936836693155233928) (lf 927848737299611694) (lf 846777889042399280) (lf 936836693155233928)) (node (lf 133602945163411) (lf 8265042150715703230492) (lf 133602945163411) (lf 133602945163411)) (node (lf 120410819158163) (lf 909832137485139980) (lf 120410819158163) (lf 120410819158163)) (node (lf 2105535) (lf 846751503716155400) (lf 2105535) (lf 2105535))) (node (node (lf 12550627475) (lf 1008922877850550356) (lf 990889781536456754) (lf 12550627475)) (node (lf 8120639529) (lf 819750793317351470) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029609626) (lf 93464864096298) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227941) (lf 7453367388276404027404) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 1098959680724336660) (lf 10000375941)) (node (lf 1335331) (lf 9150512881256066826256) (lf 936857581124190278) (lf 1335331)) (node (lf 113812943986823) (lf 8265042165009354391606) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781959) (lf 1098983325056270396) (lf 16577781959) (lf 16577781959))) (node (node (lf 1946263563) (lf 107212048400400) (lf 846767993437683750) (lf 1946263563)) (node (lf 101166412513444) (lf 1008919572671741976) (lf 101166412513444) (lf 101166412513444)) (node (lf 114912858300559) (lf 630578720997998600) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712130775) (lf 8117197971152999383048) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161436819) (lf 116553870237748) (lf 1098981670956531760) (lf 14161436819)) (node (lf 64324987412501) (lf 1008892086760243228) (lf 64324987412501) (lf 64324987412501)) (node (lf 46734814781461) (lf 860285395295158292) (lf 46734814781461) (lf 46734814781461)) (node (lf 8658034785) (lf 9002956938666584981512) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663780156267462668) (lf 900799095143333904) (lf 9002893914660080746552) (lf 85837127663780156267462668)) (node (lf 103916399648923) (lf 7822320302841473335342) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389402717) (lf 1098983323848310826) (lf 8389402717) (lf 8389402717)) (node (lf 3195187) (lf 9396092940) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208351879) (lf 3342709) (lf 11006246948) (lf 11208351879)) (node (lf 92370051022980) (lf 1116971880747565072) (lf 120960372670546) (lf 92370051022980)) (node (lf 57729796874311) (lf 9150593969139103825978) (lf 57729796874311) (lf 57729796874311)) (node (lf 1958095) (lf 107759119622212) (lf 1958095) (lf 1958095))) (node (node (lf 9731956871) (lf 89620667072540) (lf 9002857875967457067046) (lf 9731956871)) (node (lf 1548459) (lf 7895963154052764991516) (lf 1548459) (lf 1548459)) (node (lf 53331750412305) (lf 882780300131205128) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153058410315284664) (lf 8117306057544056471560) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 116558702747794) (lf 1008906383028650038) (lf 990902974870536240) (lf 116558702747794)) (node (lf 30239992635415) (lf 981877083783725096) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470204565) (lf 105013293416468) (lf 134704470204565) (lf 134704470204565)) (node (lf 3260681) (lf 7453223273088327909388) (lf 3260681) (lf 3260681))) (node (node (lf 121508719730837) (lf 9150287701274697891856) (lf 134152767569976) (lf 121508719730837)) (node (lf 68723570860085) (lf 954858786836348974) (lf 68723570860085) (lf 68723570860085)) (node (lf 123160135106716) (lf 122609640030256) (lf 123160135106716) (lf 123160135106716)) (node (lf 3506497) (lf 6936741465019331723284) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 7748461254658811691028) (lf 1204357)) (node (lf 1319055) (lf 837748699420852240) (lf 936852083566051388) (lf 1319055)) (node (lf 565315) (lf 1116994970222805044) (lf 565315) (lf 565315)) (node (lf 9445746397716005126304) (lf 11946156082) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 110512261111941) (lf 123156241842243) (lf 7231970443788607258660) (lf 110512261111941)) (node (lf 8486322021408760414342) (lf 95661001654296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7181393995) (lf 8043735292514105196622) (lf 7181393995) (lf 7181393995)) (node (lf 16846315699) (lf 1099000918181838922) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849055752) (lf 954870334661230632) (lf 882798992432857130) (lf 82209907429036952849055752)) (node (lf 26941189333009) (lf 85770228891676) (lf 26941189333009) (lf 26941189333009)) (node (lf 63228026216531) (lf 747674510333100044) (lf 63228026216531) (lf 63228026216531)) (node (lf 1056891) (lf 7231952413996934955016) (lf 1056891) (lf 1056891))) (node (node (lf 10330428896601853558792) (lf 1008916280780783688) (lf 9002857882564526833714) (lf 10330428896601853558792)) (node (lf 31339772813337) (lf 927833890537193512) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608357357895706) (lf 12819136548) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3375389) (lf 8117369110137863028748) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 9002920916466635718676) (lf 2483101701)) (node (lf 270365) (lf 837748703850086416) (lf 8117504248913009967172) (lf 270365)) (node (lf 116561454579844) (lf 981901273039798324) (lf 116561454579844) (lf 116561454579844)) (node (lf 7852597349) (lf 882808887433527356) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 927848735286345744) (lf 8117504231320823922724) (lf 9597722763)) (node (lf 31338833158153) (lf 900819985864507416) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241787917) (lf 1117009264142909524) (lf 6241787917) (lf 6241787917)) (node (lf 136905641320661) (lf 1826920) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3422724115) (lf 1116988376039227438) (lf 936849882931986480) (lf 3422724115)) (node (lf 1089971177395601554) (lf 7896134290838605381660) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 133605092909203) (lf 12818939916) (lf 133605092909203) (lf 133605092909203)) (node (lf 2056383) (lf 107761266884616) (lf 2056383) (lf 2056383))) (node (node (lf 14698373275) (lf 1008923977362178134) (lf 7674692312553558081592) (lf 14698373275)) (node (lf 12416630952) (lf 954858784151732270) (lf 12416630952) (lf 12416630952)) (node (lf 6510321755) (lf 882810541734133802) (lf 6510321755) (lf 6510321755)) (node (lf 3162407) (lf 8117450174931155845132) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3195235) (lf 91270471270436) (lf 13221798021)) (node (lf 417827) (lf 8265096187314162008080) (lf 114362765934666) (lf 417827)) (node (lf 127008023109831) (lf 9150512902146787754038) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757368004680) (lf 909834889686761540) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9731940491) (lf 107214061027352) (lf 6789203551122010554406) (lf 9731940491)) (node (lf 1400875) (lf 1117009263874179096) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 738665112055087112) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781975) (lf 6567707497755597504520) (lf 16577781975) (lf 16577781975))) (node (node (lf 46730922074131) (lf 119857706909748) (lf 945863679390810160) (lf 46730922074131)) (node (lf 31339638464533) (lf 7379481348182792060968) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327672045589) (lf 882810540257738772) (lf 64327672045589) (lf 64327672045589)) (node (lf 17249018081) (lf 6051198665889813790732) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572230805) (lf 981863889643962384) (lf 9002902921859335503928) (lf 121506572230805)) (node (lf 138001260109995) (lf 9150485876150976970798) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820701) (lf 105015977410608) (lf 6241820701) (lf 6241820701)) (node (lf 3359031) (lf 738671705970737172) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 6789203550022498926628) (lf 13356032135)) (node (lf 56628540203047) (lf 837755296490422296) (lf 14764802140) (lf 56628540203047)) (node (lf 44535120437257) (lf 8043708267617806041160) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040714415) (lf 909835982755938374) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706443) (lf 900809546141335580) (lf 114360350015526) (lf 13892706443)) (node (lf 1351821) (lf 756690507627036700) (lf 1351821) (lf 1351821)) (node (lf 53331750363153) (lf 909832137216704520) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056315) (lf 91268592222216) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 900822190994817082) (lf 990906273405468720) (lf 1237015)) (node (lf 11437512781245968597014) (lf 7379517376979811090472) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1098995421161226388) (lf 765702102982148132) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244301) (lf 6789149493632830849036) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939732) (lf 6862945479326081286160) (lf 7453367414664683094076) (lf 8117414157133615939732)) (node (lf 8389107741) (lf 8265123225404600696878) (lf 8389107741) (lf 8389107741)) (node (lf 778319) (lf 120959097602096) (lf 778319) (lf 778319)) (node (lf 3195205) (lf 882786895388868628) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 103364025614356) (lf 1204359)) (node (lf 1269903) (lf 963849490866274320) (lf 12617318460) (lf 1269903)) (node (lf 1614019) (lf 963880277192015924) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 1099000916571226162) (lf 942181) (lf 942181))) (node (node (lf 7379454313395251101828) (lf 756694357259911184) (lf 8117414159328276348964) (lf 7379454313395251101828)) (node (lf 31338833174565) (lf 981880382318559256) (lf 31338833174565) (lf 31338833174565)) (node (lf 119860593516738) (lf 8265105228598277226574) (lf 119860593516738) (lf 119860593516738)) (node (lf 66528306159669) (lf 14094426194) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 88520417976457) (lf 1116985077504344104) (lf 134151828045866) (lf 88520417976457)) (node (lf 1466419) (lf 7600896313666168111132) (lf 1466419) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 860285394758287372) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1007711) (lf 8117396129536604045320) (lf 1007711) (lf 1007711))) (node (node (lf 3959660571) (lf 954876381639639118) (lf 9002902918560800620594) (lf 3959660571)) (node (lf 8120639543) (lf 8265105207707556298792) (lf 8120639543) (lf 8120639543)) (node (lf 138003542139083) (lf 1004423674189283364) (lf 138003542139083) (lf 138003542139083)) (node (lf 3490077) (lf 7674674273965792755724) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 115458653700116) (lf 4630618117)) (node (lf 6509830169) (lf 8043681215233716191248) (lf 9002956971651933814852) (lf 6509830169)) (node (lf 47833655336967) (lf 1008923970718318644) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852564517) (lf 936852082962071612) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 963877532305375248) (lf 11006705700) (lf 11476787339)) (node (lf 57728186064937) (lf 1008908577555300376) (lf 57728186064937) (lf 57728186064937)) (node (lf 1695823) (lf 9150593986731289870426) (lf 1695823) (lf 1695823)) (node (lf 16443654356) (lf 134153237332072) (lf 16443654356) (lf 16443654356))) (node (node (lf 10134659219) (lf 100066497314868) (lf 1098979471933243440) (lf 10134659219)) (node (lf 31339638579237) (lf 8043735265026314502172) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929188018558074372242) (lf 105012756545548) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1958111) (lf 7674737322161552801800) (lf 1958111) (lf 1958111))) (node (node (lf 33537050976269) (lf 1117015863829921888) (lf 9002857885863061717048) (lf 33537050976269)) (node (lf 136351858475176) (lf 1116988373152989230) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718605909) (lf 909832139498405930) (lf 68725718605909) (lf 68725718605909)) (node (lf 3162411) (lf 7674755338759085572108) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 6936741473815424745508) (lf 2617368583)) (node (lf 1466531) (lf 8265105194513416765456) (lf 120959835799626) (lf 1466531)) (node (lf 7896134315035445444742) (lf 1008906380411404342) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196222757367775272) (lf 1004417079266902084) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10537279629) (lf 113260637044760) (lf 7674674288259443916838) (lf 10537279629)) (node (lf 10994736881380117200906) (lf 1117012562409111576) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125265038) (lf 105012487651336) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2039929) (lf 81372987424776) (lf 2039929) (lf 2039929))) (node (node (lf 46732801155093) (lf 136350381572148) (lf 1098986069003108400) (lf 46732801155093)) (node (lf 64325524299813) (lf 9150368779262130241576) (lf 64325524299813) (lf 64325524299813)) (node (lf 134705007206611) (lf 909832138022010900) (lf 134705007206611) (lf 134705007206611)) (node (lf 3195139) (lf 7748299120674179547148) (lf 3195139) (lf 3195139))) (node (node (lf 88521223348365) (lf 6198808649475800924176) (lf 114361557975096) (lf 88521223348365)) (node (lf 9224227824150620029098) (lf 8043708253324154880046) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890977949) (lf 107758515421232) (lf 123709890977949) (lf 123709890977949)) (node (lf 3359035) (lf 7231862348601457147924) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852209159) (lf 3219847) (lf 7674647265562168016932) (lf 40133852209159)) (node (lf 88859811120682653817520134) (lf 85770228695064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 8265096218100487585864) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990771) (lf 14966898758) (lf 1990771) (lf 1990771))) (node (node (lf 7600842263877932630150) (lf 981874339434151964) (lf 846770192460939306) (lf 7600842263877932630150)) (node (lf 26941189349415) (lf 7600842270470639566876) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858284177) (lf 12818907144) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846315739) (lf 801715503818473480) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 1008908582051905594) (lf 1098993765584617520) (lf 12282159251)) (node (lf 101717107859607) (lf 8264979106917989695528) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248672278) (lf 1004400584444756004) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3457297) (lf 765688909446594572) (lf 3457297) (lf 3457297))) (node (node (lf 270363) (lf 7895963147455695224848) (lf 882808888037507132) (lf 270363)) (node (lf 12685099164) (lf 1116988373421981742) (lf 12685099164) (lf 12685099164)) (node (lf 1827023) (lf 134153237332016) (lf 1827023) (lf 1827023)) (node (lf 3162439) (lf 990873288056373268) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335435) (lf 3195219) (lf 107762072190996) (lf 1335435)) (node (lf 1564823) (lf 79173159125008) (lf 7674737355146901635140) (lf 1564823)) (node (lf 1613893) (lf 109959484866612) (lf 1613893) (lf 1613893)) (node (lf 942115) (lf 1004410481391730744) (lf 942115) (lf 942115))) (node (node (lf 1138699) (lf 107212047810576) (lf 8117450188125295378468) (lf 1138699)) (node (lf 26940786663433) (lf 100059182432280) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436432453) (lf 981897976786665550) (lf 5436432453) (lf 5436432453)) (node (lf 66528306044981) (lf 115461539561554) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 720655664502898824) (lf 837765199141748782) (lf 891810587452260400) (lf 720655664502898824)) (node (lf 92487031301390908245950482) (lf 7600959364060951412764) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410953392339) (lf 882810539720867852) (lf 120410953392339) (lf 120410953392339)) (node (lf 2105595) (lf 7305757404690416893960) (lf 2105595) (lf 2105595))) (node (node (lf 10537361555) (lf 1117005970372755534) (lf 115460666966066) (lf 10537361555)) (node (lf 8120639541) (lf 981877086065737768) (lf 8120639541) (lf 8120639541)) (node (lf 138003407790235) (lf 12819152934) (lf 138003407790235) (lf 138003407790235)) (node (lf 3490079) (lf 7231970430594467725324) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9932963860) (lf 9463472261)) (node (lf 10805813393) (lf 7822347307946563190800) (lf 9003002007648207601732) (lf 10805813393)) (node (lf 98531217785703672605851654) (lf 119855089664052) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 12617244732) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 1008913528579162128) (lf 1098968476817358884) (lf 13624500363)) (node (lf 92919941079177) (lf 1008916274136809496) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929432590) (lf 105012756471820) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147447) (lf 6789032397843495747592) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 109964249595956) (lf 936852081955274800) (lf 12013723795)) (node (lf 33538661834773) (lf 8265105201110486532124) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995625029) (lf 860277698713649172) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105473) (lf 114358336749576) (lf 2105473) (lf 2105473))) (node (node (lf 85835946946058649289785356) (lf 702640708586242064) (lf 7748515317645549535288) (lf 85835946946058649289785356)) (node (lf 32439015923739) (lf 819750798014988334) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605853) (lf 12819185706) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326251) (lf 8117504218126684389388) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 846766893926055972) (lf 9597689991)) (node (lf 10773348921001831055364) (lf 9150566924451595370512) (lf 120960238452816) (lf 10773348921001831055364)) (node (lf 1646665) (lf 7896134307331279798330) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 13154902084) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 10939760664) (lf 7231970444888118886438) (lf 3154255887)) (node (lf 837765199679471754) (lf 756690502795198492) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6510223439) (lf 1004400582565707784) (lf 6510223439) (lf 6510223439)) (node (lf 136905775554745) (lf 738665108900970504) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 83418980840616371454885892) (lf 900819991971561526) (lf 108858631045168) (lf 83418980840616371454885892)) (node (lf 93091568007182266614972436) (lf 900812289283096616) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134704470319253) (lf 12819005460) (lf 134704470319253) (lf 134704470319253)) (node (lf 3293443) (lf 738667307924226060) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682637) (lf 7600761199080276983824) (lf 115461069619256) (lf 121506840682637)) (node (lf 1548349) (lf 7896161322331974303790) (lf 1548349) (lf 1548349)) (node (lf 1008927827197329564) (lf 111057050353712) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3375425) (lf 738671709728833556) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40134926016521) (lf 3441021) (lf 6936804524210208047140) (lf 40134926016521)) (node (lf 100616656707719) (lf 837761893560287256) (lf 100616656707719) (lf 100616656707719)) (node (lf 936859236700815496) (lf 8265105225299742343240) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7718199347) (lf 1098987173548294214) (lf 7718199347) (lf 7718199347))) (node (node (lf 44531361882121) (lf 89620667662364) (lf 6936804527508742930474) (lf 44531361882121)) (node (lf 11142328842871013425166) (lf 783712105391308828) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 15101206729) (lf 105012488110088) (lf 15101206729) (lf 15101206729)) (node (lf 68727732084797) (lf 936823494652854280) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14429905047) (lf 927851487487967304) (lf 120953259130928) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 7896107275837910876200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999917328870719638) (lf 882795693293994020) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3277077) (lf 882782497342357516) (lf 3277077) (lf 3277077))) (node (node (lf 221207) (lf 756683910557270032) (lf 8117459208518689669180) (lf 221207)) (node (lf 4094107697) (lf 1008906378532012084) (lf 4094107697) (lf 4094107697)) (node (lf 12987084341976450695200) (lf 882810542271004722) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293511) (lf 7305712375291212873748) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 6936804515414115024916) (lf 77978150488493595035746308)) (node (lf 10551960966120767406094) (lf 9150368766067990708240) (lf 9002920938456868274236) (lf 10551960966120767406094)) (node (lf 1441222253529661472) (lf 954865381221548084) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 1153045214564942032) (lf 945860937054306354) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110512261111943) (lf 3408255) (lf 8117396144929766834212) (lf 110512261111943)) (node (lf 127005875298439) (lf 1008898681950502936) (lf 127005875298439) (lf 127005875298439)) (node (lf 6107553867) (lf 1008916276016054344) (lf 6107553867) (lf 6107553867)) (node (lf 16577880275) (lf 14966931530) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429028706310520840) (lf 900812295390167080) (lf 103365502009386) (lf 82209907429028706310520840)) (node (lf 1071961176664227982) (lf 954848888547082268) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 860277698176778252) (lf 1728595) (lf 1728595)) (node (lf 14020102025499227422780) (lf 97865662087176) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 31337759285257) (lf 981894680869027912) (lf 101167015591986) (lf 31337759285257)) (node (lf 1515577) (lf 8043708250025619996712) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 1004413778584485924) (lf 51133398278219) (lf 51133398278219)) (node (lf 3490073) (lf 76972793659404) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3424597) (lf 9002902902068126203924) (lf 1089541)) (node (lf 1318945) (lf 7896044212248988041232) (lf 8117477227315245695044) (lf 1318945)) (node (lf 954873085387358340) (lf 1117005965339246644) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1990851) (lf 105015709335608) (lf 1990851) (lf 1990851))) (node (node (lf 2885902347) (lf 900809545336029200) (lf 8117477209723059650596) (lf 2885902347)) (node (lf 31339370061861) (lf 117653515960344) (lf 31339370061861) (lf 31339370061861)) (node (lf 6241738765) (lf 981901275321548884) (lf 6241738765) (lf 6241738765)) (node (lf 112434528969722038816768052) (lf 14967079004) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 936836693155217544) (lf 981880387217866798) (lf 882806686598234160) (lf 936836693155217544)) (node (lf 133603213598867) (lf 9150485866255372320796) (lf 133603213598867) (lf 133603213598867)) (node (lf 133604958691475) (lf 1004417075508805644) (lf 133604958691475) (lf 133604958691475)) (node (lf 2056439) (lf 7305793433487435923464) (lf 2056439) (lf 2056439))) (node (node (lf 14698111123) (lf 1117009268907638868) (lf 1098976173398753330) (lf 14698111123)) (node (lf 8120639513) (lf 837765192095268910) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956382669815962) (lf 122606955397162) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260709) (lf 7674728317161321299980) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 747687701318516772) (lf 13221601413)) (node (lf 303139) (lf 927820696397660176) (lf 115462009143366) (lf 303139)) (node (lf 127008023060679) (lf 9150485880549023481910) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 1099000917242314812) (lf 16577781927) (lf 16577781927))) (node (node (lf 1946296333) (lf 89620666875928) (lf 11140464678) (lf 1946296333)) (node (lf 92919873962120) (lf 1117005965339246616) (lf 92919873962120) (lf 92919873962120)) (node (lf 131405666967751) (lf 860268901815189512) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712130743) (lf 630578721601978376) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 116561319460916) (lf 891820483057057840) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 1116978477817331740) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135158293) (lf 1004400583371014164) (lf 64327135158293) (lf 64327135158293)) (node (lf 1056889) (lf 120955406614536) (lf 1056889) (lf 1056889))) (node (node (lf 85837127663781805736230924) (lf 927820693310210064) (lf 7674737348549831868472) (lf 85837127663781805736230924)) (node (lf 138001394393267) (lf 7896107279136445759534) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510321693) (lf 1099000916034355242) (lf 6510321693) (lf 6510321693)) (node (lf 3227955) (lf 134149814779916) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 990882084149395492) (lf 13355835527)) (node (lf 1368103) (lf 756690501989793816) (lf 14093713490) (lf 1368103)) (node (lf 44535120453641) (lf 1008908579434659898) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958063) (lf 1098986074036666436) (lf 1958063) (lf 1958063))) (node (node (lf 11745239183) (lf 107212853116956) (lf 7674728331454972461094) (lf 11745239183)) (node (lf 1400973) (lf 8043537106642709839900) (lf 1400973) (lf 1400973)) (node (lf 6510223433) (lf 1004410478170505224) (lf 6510223433) (lf 6510223433)) (node (lf 136905708437688) (lf 738665112659066888) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 116558232961156) (lf 1008913531129298998) (lf 111057654333488) (lf 116558232961156)) (node (lf 65424633258007) (lf 1008898681950601256) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098999269653364932) (lf 1098983322371915796) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3293449) (lf 90169349013516) (lf 3293449) (lf 3293449))) (node (node (lf 121508719730829) (lf 702640715028725776) (lf 990893080071340088) (lf 121508719730829)) (node (lf 68723570860061) (lf 8265105211006091182126) (lf 68723570860061) (lf 68723570860061)) (node (lf 794719) (lf 1564720) (lf 794719) (lf 794719)) (node (lf 3522881) (lf 801722100888240148) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 101165002326036) (lf 1335429)) (node (lf 1564833) (lf 900799095143563280) (lf 9002947960054632546364) (lf 1564833)) (node (lf 581699) (lf 102262903357492) (lf 581699) (lf 581699)) (node (lf 1153045214564843680) (lf 14966734898) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 110512261177481) (lf 89619861536784) (lf 7453331372673524531236) (lf 110512261177481)) (node (lf 8486322024707295297670) (lf 900815587817930776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979607051) (lf 8265096221399022469198) (lf 58829979607051) (lf 58829979607051)) (node (lf 16309182643) (lf 13960208464) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724190736521) (lf 963862690173468712) (lf 114360618450986) (lf 79724190736521)) (node (lf 3288719377) (lf 7379517370382741323804) (lf 3288719377) (lf 3288719377)) (node (lf 50033618214931) (lf 860280996711710732) (lf 50033618214931) (lf 50033618214931)) (node (lf 1056879) (lf 7305739390291907379208) (lf 1056879) (lf 1056879))) (node (node (lf 10330428900450345598984) (lf 1117002671837872200) (lf 107764085456946) (lf 10330428900450345598984)) (node (lf 66524279136309) (lf 8265096200508301541416) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439179) (lf 11006631972) (lf 121510733439179) (lf 121510733439179)) (node (lf 3391773) (lf 6936804511016068513804) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3539287) (lf 114359142055956) (lf 4630585349)) (node (lf 6509830173) (lf 7600959357463881646096) (lf 936856481612562500) (lf 6509830173)) (node (lf 1630279) (lf 1008922871206674484) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 891817742196850748) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403029131) (lf 954852740864573456) (lf 9002947946860493013028) (lf 10403029131)) (node (lf 57728185999397) (lf 1116992771199516696) (lf 57728185999397) (lf 57728185999397)) (node (lf 6241689613) (lf 8265123247394833252438) (lf 6241689613) (lf 6241689613)) (node (lf 136355885498580) (lf 16376127604) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 5570207763) (lf 1116999921649516590) (lf 12348489776) (lf 5570207763)) (node (lf 1089973376418857106) (lf 8043708243428550230044) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 133605361344659) (lf 9396019212) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023663) (lf 8117450172732132589576) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 1008926174237950042) (lf 103366441533496) (lf 1286173)) (node (lf 136351858475176) (lf 963865983540690990) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057755) (lf 882798991828877354) (lf 68725987057755) (lf 68725987057755)) (node (lf 3211559) (lf 9002893890470824935436) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 747687705076613156) (lf 7231862348606289805445)) (node (lf 1351843) (lf 9150539902853831098384) (lf 8117504252211544850506) (lf 1351843)) (node (lf 127007486173319) (lf 8265105215404137693238) (lf 127007486173319) (lf 127007486173319)) (node (lf 13282196222757368004648) (lf 1004413780731969604) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10537246859) (lf 10939170840) (lf 6936777503711955402790) (lf 10537246859)) (node (lf 58827831894059) (lf 1008923970718318616) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092566125297862) (lf 1004392885984198664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577781943) (lf 7231790284410349322248) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 119859854393396) (lf 13153894448) (lf 29139004497941)) (node (lf 64325255864357) (lf 7822203205952626606120) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 1004410478975811604) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105569) (lf 666609713886167052) (lf 2105569) (lf 2105569))) (node (node (lf 103914386186381) (lf 1008885487810838544) (lf 7674755362948341383224) (lf 103914386186381)) (node (lf 138001260109979) (lf 900815591307804718) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718556701) (lf 103360468844592) (lf 68725718556701) (lf 68725718556701)) (node (lf 3424567) (lf 6567779561946705330196) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 6936777502612443775012) (lf 7305658333200028598407)) (node (lf 88858040197222780681601030) (lf 900805692213133336) (lf 134155183489116) (lf 88858040197222780681601030)) (node (lf 57729259970569) (lf 8265069196502723313736) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958097) (lf 945864779774967878) (lf 1958097) (lf 1958097))) (node (node (lf 11745222791) (lf 900827138327379996) (lf 120957419880486) (lf 11745222791)) (node (lf 1548429) (lf 783712100559470620) (lf 1548429) (lf 1548429)) (node (lf 12396644407632502259728) (lf 1004413776705437704) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8389615707) (lf 747672311913824264) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691192343) (lf 900827140340645946) (lf 114356189265968) (lf 3691192343)) (node (lf 101717107957927) (lf 8264961092519480180776) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 105014366699556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293453) (lf 91268860657676) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615939724) (lf 7379454313390888255504) (lf 7674728343549600366652) (lf 8117414157133615939724)) (node (lf 68723570810909) (lf 981880384600621102) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843423) (lf 122610311200816) (lf 1843423) (lf 1843423)) (node (lf 3260741) (lf 909808493555744788) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 9002857866071852417044) (lf 1335431)) (node (lf 1564827) (lf 981863889644191760) (lf 134153036005436) (lf 1564827)) (node (lf 1630403) (lf 981894675969933364) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 860290895269298232) (lf 876647) (lf 876647))) (node (node (lf 900812293645844612) (lf 783715955024183312) (lf 9002857874867945439268) (lf 900812293645844612)) (node (lf 22542605918217) (lf 1008901980485435416) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982089117834) (lf 963883578277150798) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727597867109) (lf 14093639762) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 114908697043081) (lf 92369916493864) (lf 828760191729549360) (lf 114908697043081)) (node (lf 32439284441139) (lf 7896044218846057807900) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438002440724053245970) (lf 860288693293219852) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 974959) (lf 828737105206640648) (lf 974959) (lf 974959))) (node (node (lf 6107144219) (lf 963883580894396494) (lf 909824988243640370) (lf 6107144219)) (node (lf 66524279136281) (lf 963862687556223016) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733373595) (lf 105014367158308) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522845) (lf 101164465455116) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 8117513229723985657876) (lf 2483200005)) (node (lf 270353) (lf 8265042144118633463824) (lf 120959433146436) (lf 270353)) (node (lf 47834057990151) (lf 1117010363385823284) (lf 47834057990151) (lf 47834057990151)) (node (lf 6778560549) (lf 945859282216828988) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 981874338628845584) (lf 134151425392676) (lf 13624270987)) (node (lf 57727649128457) (lf 1116994970222805016) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535523139655) (lf 1008926171620704346) (lf 44535523139655) (lf 44535523139655)) (node (lf 16645005524) (lf 5460866824533992112136) (lf 16645005524) (lf 16645005524))) (node (node (lf 10403094675) (lf 102265520603188) (lf 882808885621522480) (lf 10403094675)) (node (lf 31339638579221) (lf 8265096193911231774748) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929206032956583854226) (lf 76972794044428) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1958079) (lf 108860778528776) (lf 1958079) (lf 1958079))) (node (node (lf 51129237020685) (lf 1117015865977405536) (lf 7305793459875714990136) (lf 51129237020685)) (node (lf 16644513960) (lf 95665833541678) (lf 16644513960) (lf 16644513960)) (node (lf 51133398294557) (lf 936853737262678058) (lf 51133398294557) (lf 51133398294557)) (node (lf 3195179) (lf 111060070252556) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764852231) (lf 3260777) (lf 93469494558756) (lf 4764852231)) (node (lf 1351717) (lf 9150548910053085855760) (lf 13556842570) (lf 1351717)) (node (lf 8486430125394151096454) (lf 8265042167208377647162) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757233557544) (lf 945863686705791044) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10537246853) (lf 116561319460888) (lf 101166210285606) (lf 10537246853)) (node (lf 12550791339) (lf 1117015860944044056) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092016033906830) (lf 74773166424072) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306077753) (lf 8117233999950018412552) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46732801187861) (lf 136352529055796) (lf 936857579513495600) (lf 46732801187861)) (node (lf 64325524299797) (lf 783718702461075496) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510330785941) (lf 909808494965243924) (lf 121510330785941) (lf 121510330785941)) (node (lf 3219847) (lf 81373255860236) (lf 3219847) (lf 3219847))) (node (node (lf 103914654638229) (lf 702640710196887568) (lf 8117504242315940200504) (lf 103914654638229)) (node (lf 9224227824150620029082) (lf 8265069182209072152622) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733455517) (lf 122608700391472) (lf 121510733455517) (lf 121510733455517)) (node (lf 3522875) (lf 7305649324896429572116) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13745036271621) (lf 3375485) (lf 97867541135396) (lf 13745036271621)) (node (lf 100617059377319) (lf 783718697226534936) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614601) (lf 9150539933640156676168) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852679251) (lf 990900776048754758) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 1008895937198424092) (lf 11408900138) (lf 1187857)) (node (lf 25841409253391) (lf 7822203199355556839452) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206735) (lf 9127583752) (lf 15101206735) (lf 15101206735)) (node (lf 16846315707) (lf 828737101985349640) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 1008913531397734458) (lf 14764703792) (lf 14429642899)) (node (lf 135802102669479) (lf 9150422822457658785832) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856248573974) (lf 860290893927120932) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3490065) (lf 801717702841729036) (lf 3490065) (lf 3490065))) (node (node (lf 270359) (lf 8043537100045640073232) (lf 9002893916859104002108) (lf 270359)) (node (lf 1564859) (lf 837769590141796404) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 134155384815664) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 1098959680723877908) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597579) (lf 3227987) (lf 8117450179329202356244) (lf 1597579)) (node (lf 1826967) (lf 7379517363785671557136) (lf 108864805060676) (lf 1826967)) (node (lf 5704851525) (lf 954876376337989684) (lf 5704851525) (lf 5704851525)) (node (lf 106994141370981130044981282) (lf 891817741928415288) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2885787659) (lf 819734300642795536) (lf 9002893903664964468772) (lf 2885787659)) (node (lf 57727649128487) (lf 102258474123288) (lf 57727649128487) (lf 57727649128487)) (node (lf 6241787979) (lf 9150593980134220103758) (lf 6241787979) (lf 6241787979)) (node (lf 66528305913909) (lf 1098993770618060882) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7674566190327676371080) (lf 878304193596047406) (lf 936846584397054000) (lf 7674566190327676371080)) (node (lf 92487031319405306755432466) (lf 7822320292945868685340) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605092925651) (lf 1004410478438940684) (lf 133605092925651) (lf 133605092925651)) (node (lf 2105591) (lf 7674692286165279014920) (lf 2105591) (lf 2105591))) (node (node (lf 10537361547) (lf 113260637421646) (lf 120958225186866) (lf 10537361547)) (node (lf 31339638497305) (lf 9150593959243499175976) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956933029675210) (lf 11140849702) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522847) (lf 7674692288364302270476) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 134150351650836) (lf 10000343173)) (node (lf 15100813469) (lf 7896134284241535614992) (lf 1098986069003403332) (lf 15100813469)) (node (lf 98531217821732469624815622) (lf 1117015860944044084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 14966816828) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 1116982327450206224) (lf 765703199339659302) (lf 7453250302387237781643)) (node (lf 101716168335497) (lf 1117002666804314136) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644899552838074382) (lf 1564767) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986667575) (lf 6936606350433440595976) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 113260637044788) (lf 12616958000) (lf 14161207443)) (node (lf 64325524299827) (lf 8265123215508996046876) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045651) (lf 738671709124853780) (lf 64327672045651) (lf 64327672045651)) (node (lf 8658067577) (lf 8117504215927661133832) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127537679366701088780) (lf 756683904919994384) (lf 107764488110136) (lf 85837127537679366701088780)) (node (lf 11585104750433446281258) (lf 8264979110216524578862) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 6510321749) (lf 11409285162) (lf 6510321749) (lf 6510321749)) (node (lf 3359023) (lf 115458116829196) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 882795691481890852) (lf 10134560903)) (node (lf 88255274414891845003001860) (lf 981863891926204432) (lf 13959495760) (lf 88255274414891845003001860)) (node (lf 44535120453701) (lf 8265069188806141919290) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927727) (lf 13154115652) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301739535) (lf 13087244312) (lf 7674692302657953431590) (lf 5301739535)) (node (lf 11476967565) (lf 7379454319987958022172) (lf 11476967565) (lf 11476967565)) (node (lf 5436465169) (lf 860290892048072712) (lf 5436465169) (lf 5436465169)) (node (lf 141303956283577) (lf 6567779555349635563528) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 117108525670547) (lf 900827140072210486) (lf 1098987168514752560) (lf 117108525670547)) (node (lf 1499191) (lf 927833887449972776) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 9932890132) (lf 134705007206597) (lf 134705007206597)) (node (lf 3326211) (lf 6789140486433576091660) (lf 3326211) (lf 3326211))) (node (node (lf 121508719763613) (lf 7822122127965194256400) (lf 9002956965054864048184) (lf 121508719763613)) (node (lf 4094124085) (lf 8043735274921919152174) (lf 4094124085) (lf 4094124085)) (node (lf 1008927827197329564) (lf 122609103093808) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3408193) (lf 9002749779680795328532) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605864921497911300) (lf 3506557) (lf 7231952429390097743908) (lf 79791760605864921497911300)) (node (lf 127005875314855) (lf 900812289282998296) (lf 127005875314855) (lf 127005875314855)) (node (lf 110514207752328) (lf 963880279742267464) (lf 110514207752328) (lf 110514207752328)) (node (lf 16577896691) (lf 936859779543466058) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398541) (lf 783718705078321192) (lf 7674674290458467172394) (lf 44533509398541)) (node (lf 96218744414351) (lf 819740897712701468) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085524113) (lf 74773770788872) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329235005) (lf 9127198728) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 963870385950048390) (lf 954873083104755784) (lf 1098999263142838320) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 8265042157312772997160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951382) (lf 1004410480049553444) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293461) (lf 909804095509233676) (lf 3293461) (lf 3293461))) (node (node (lf 221199) (lf 783705503489703952) (lf 891816087292264508) (lf 221199)) (node (lf 8657543217) (lf 1116992771199516724) (lf 8657543217) (lf 8657543217)) (node (lf 106390194929471084095471648) (lf 882803389875388466) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3342663) (lf 7674647256766074994708) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p38797 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bf296dc3f925b54aa602592a8a77f199c33953bd82a230c29ddc03d01214ee60c593b790821e164368784860b0a24146864306094ed694b847e8f371e6c10353b3807210829d8c6210d6120b63e8884710591f3e43687cea75f0b5c1e953ad834207a2132c28900120992431c6a708421fc443153ab825a2dc29d4c77f10c54e9e030806d08fd4e96036864908b54e8e07780eb004910862068420a743188c00c828aa73f179c3a485fca73b3fd48a081b51f094a1e0d49286a06b40d42a38543203940d681a854f246114d620d8534a7370fec0738164a73308b41f08195038148ce2a39232a72f06ac0718224a72b08bc42481c10f2f1fa43cb537f84764dfa300c5e70c0110ae021842aa727198c3155391908221ae436886aa71f0e941d3839514f54e3606a81f0a7170184935c03f012148f6821923d0a8a49aa5b8c40d0072056c99c84208a6b1a3c29a4aaf96e22aba9c4c41b082a15b29c3c19f019e07a29c2c5f30d9a111c2c053838be64a5c9b886cd0b014e066b48ea10a8a39a28bad1551fee15148ba4535828a14d29bfc5e70e9217f4983840687af0fdc1eb537d8082018404847bd8fb61ef25b8c3a307262dc29bdc04d08592abe557839115114de609d8536a6ef004400c8090a6eb191c9b85373802a02429b8c06105194dbe2f885f30a61191e32386430e750c76126831ca6db106c29a536b8c76014c329808126d321643b3c83b0ecd4d9e1c18179012d4d9606e82fc87b30fdc1ec5363834207ba9b0c73f0d361c129afc23d01aa048a183c3fb060d4d763178652a6b7092c04f82d0a6b30c0c9abc66b0c554d56125809f05a9183e27e874f0c1d4d4e241847f098e116a9a8d351247211a490f535188de118c925534f88de18bc2105227895a12ac2509226a69b2f341878a38a6974d2c77b80fd1ef14d2e07f81011d794d26948934907260e9c5ff5349a5222aac1ca8a9ca68f01240b1534587ee1a0434283daa6870fdc340868507a94d0612580ab05a94cfe35b86830ad11fc641d87f0a67b0134132533b825e00dc1ac854725964b140ad477f90761dfa99cc7f30f031f6c3c053378c421bea94bc649252d4cd60ab81c086131cb43948727050a0e1410d8308a6671d0c202533181aa033c93b806500494cbe3da87a0a65b105c2fa85f308b51f0e05582d2824f21cc3e14121824e0834090532b849e0124132532981d2047a993c1450a714c963b187eca647105c03380f308b54c86012929d064a0e0298fc0b3092d4c760d1819f092d4c6e2f9929f004a067411247bf910a1efa98cc20f0442047a0dfc5e70bfe06fc98bc83f262b21ec3c7428b84a20a2a989c0b309314a5e1289296a623126424a801d261f1bd4315530d832e163295cc5f501e64ae2985c0b30935134e20b830709a601b422d53098bce08ec98285ff260f1f94422c84710894c1611d8408a60717bc2ec860aa60317c41fb86f90e754bfe0258428a5fb1a3c0a2832c83e719fc31586c30d6507c60f8820903e54bee1a2854f025a057297cc63104bd4bde14b92f584ba4bce03f92f18f461d8e43a8762a5df01140b152ed835e16142f146eb808a07840b146e78dd61c7c37352eb905222143c152e985620972973c7530fd54b96155825c84b7091c12d52e3848e00cc13052e1894a474296fc24706aa098296ec63b0ca14b4601e92d08eb71d6c43086a8a5b71b440be8380a5b3475423591e2a5af3c4c07d912ea5ab004c00580929003200443987a0a5a7004c00592d1822e024a967c68d0df20cba966c547025e0572965c63506b20982964c6d102fa15fa963c15d258b1e9c3bec85d0ef94b0e0238428a58305c435d818f0db605ae3c3884710dd05963338306813705ac00681648133026c0048098a57f17bc30752bb88324aea95ed2ad02c54aee05e8498a55b04dc09a82248f5b4ab43d652b98cda134a95bc3fb06094ad62fa866d09ad49de0e481d5019e089409a825101b200940e481d524ed4a3e12a928ea56717d426947fd90761ff23fac87310011d4e3a987f4a563093c13252af8fea4ab643988529013217c40452a9882a4aa23dac8730f6920863ad882090ab18ec21e47578eae21523fbc7570fed1f160148f668f5f1ebc43a87c4a55721d43d752a98aca10b2180c3fb06014a9e20a847308514a963d788750f6d1f1e43987ac8f731f1c43387b8a547210c3bac85f0ee94a8611e80d103d54a7e0bb817b00494a760bc817500494a6e2f880e901ca009429284990b414a6606e830f02154a5e036828ca52b04e41965293810602240125291873a0e241cd8aaea51f04e4342832ca51b082c10981eea3a74a348e084a523a54a3625384af23714a2e0cf81a3093547a6106821503dd421e8f48355210d4a26230846f1e6d4a0e1b783b084bb091c12e527d84a21884191828ea0db41b493e9283212e0cd48c652878e4a1c7416d83d8a0db41b41a58333068e41ea93fd27f06960d1c83552858e4a1c740d083d6a5070ce41a7906ea50341741a19118a4fb41b493e518982720094313832ea0db462419f835520d94626845833b231149fe82d8355226949f683e9183068646d293dc4e709d2136c521527980ca49de0348224a4eb011c2164eb9808a05a275bceb91d6e00a40168f4c9d6f3ae476480331d6d3ae60158031006e3ae2939c23b0809) (ReplayFast.packedGroup 6 0x1e140c5479ba62a1e6aa18c707285f1e5c440542b89b21d3ca158a1b285b137ca0c542b80fa0904177942989b20484091808f01d2309c26d8c1aa80b03a4092407da80a01f461f823b18861d045b483dd0b8a17fc9f9883f109e4f74a13cc0d28431bc43835405a80a01f4a108c3ea84b0c2c1888bb51436508e073935ea843136427584dd1436507e613940f81d24d7aa02c07d187e310c58583f50b920f7403e8c3f16d24f749bf536780c20a2a081d3cb0bfd01f63a78c4300fa506c621874300fa4d9c5b483dd16160fd411693dd080e1f943bb8103183608b45b493ff1436031ca0253ff8e9e4fa29ead40f16d1040e5b483f527ba0f74081407da6ce2da41ee850309fa13dc50d8c1b184e01f406f874327aa08dc9ff536789b21d3c9b3941b847e4afa9b3c4d90e9e2da41ee83f527ba506c081cc430e862c2c11684070fca1e543bb85d116d22aaca0e8a1b018e01e49b38102a83b0904307541b9836136ca0cd321184d505e0d185a4a82b192422c5413842a047aa08c7db10fd503e55583b7074644b2a06c1ad0df21692a05c151038150263978580a80f1e2441c540580fa04329fdd3fb28071f944228600a80303a409153ff880e042c9fec7770fc94fee3a48406a7f3010495853f7a62e070a9fac0e727b14fce3a4840727e34c1c2ff53efa2a212ac7c253ed83864c5c2ff53eb8ea21faa9f4c241257d4f9e3c387e4a7cb08fc30553e3883e121c8a453e1874649ca9efc7e902162ed406d80df05ae4adc3368c26a7bb0c441858a1b176a4f6e07382d727b3199c95b53d78cda4ada9eac3110a06286a17ec66105f945d681a9174a7a71dd43c953d190421fba9e7c82b0ae91c6e427871aa79b4f0c9e5c7072793213c41f53c78fca21149cf53af847e183a9cbc6ef0e0d1ef63de879ca71f13ac50d53838c1e30fa9bac05d00be08929b5c66509a94d9e0ff81c2a6b3004c04848638c66218a9a7c4410b014cee3778860a663037c08553218cca19ca988c5c927854c363338302a5f70514347832ea5f3213c38552f78f0a063a972c0452661134e1fd84d2a537038c94d52df87f24c82182c25106094b2e1fc9366a5330fec9ac518988d24daa557c25126e906fe11781be910f00b497b488584a24e0a441d035247517f63a285fc90f709548c4487987ee4eba43ac5f1272d21ce017934e90db4e3c5574867848e4cea3e1c65b0f8521862f4930c90ab103c42a485f806e4b2a42ec63525bd214612392f8908f1064988483b80724bea41bc63125c90966123825885ab092c16a42d384960b4a248c41109211fa611b92988bff179c2ff4439881e10e221fc40f087d09d6124827484e309241384273849209ca137c24904dd097e123825e85a3092c1684261848e098218fc24d063d145e20985168877103c21d443d881e10f2289c4130a25146e209851a8a2b104c28a458d8bd2163225dc5ed09751e2e3f4878a8fcf1fa43f347d78fd21f5a3e9c7e90fa51e263f48788840f211c1034795908e1e52409c84710251f6e42388368eef211c3bb4787908e1e1a003c7db000d1eae3ed87aa8ed31f6c3b447c98fb61f223aec83b0eb91dbe41d876e904720ec411481190be2042413c86d104d1f2e43687ca905721b4415484f90f621e2418c87b1061201e43d880690972214425475f910a1d7a414c8851051202e442880a8fab22143ea47cd910a1f32426c85d10c11f6642e87d88337219c0cd481990ce2062401c86710051f0643387c08edb219c3b6481790ea205a3cfc8730f3d1d464398750903721cc40d471b910e1c6a425c8830e35187e426861e8f3f212c30f479d90a2187a3ccc84f0c3d081e3ce82068f171e7c103475f8f32081a0cdc78b0335001e3af80068ebb1d7400347598eb2001a3aac755000d1d463a880068f1f08bc2f385ff107e21ec3c78195038221e43788705107a22143ea834507814f1602585610859162e2f4858a8aeb17ac2ba45778bd615da25cc5ed097112fe2f684be897b17b425e4519882614629e1c5e70bf917e62f385f88bf7179c2fd539f84764e7a215c4150855183e2f7860ea6fb0af49be537184a24dc293ac41524e94dee20a937aa6f3106c9bc53058e924c129a0c65b26814c7620c931ca63f106498f53278d1e4c9a985c41926154c0e11f9302a59f0954967531388324c4a97fc41525fd4b0e20a92c282cb0fec0b2430387f60c0a26bc5f509ad4f0620c927488531054214459f8be2167a213c415084d10b620a842c884b105421244978832125a24ac41909294a5612a929489a317d426844cf8bea133a26ac5f509a90dfe1fc837e87070fe41c1438587f20e12298c41b0a610f6e1fb83da87ab0fdc1ea43d387ee0f4a146c25105190a3e128828e86530954194432d84aa0cb229cc41b0a7114ce20d8532851309441444459882e11622c1c5f30b0516062f985808aff17cc2bf437d87f20df21c0c3f907010cc612a833086570954195432f84aa0cba16ec25305b9116e20b845a88af105c22b4453882e114a22ac41708a9126620c84988937106424d4537883614da2bdc5f30af515f62f9857c8c1717bc30545a78be2169a2d1c5f10b4516862f885a08b4b17c42d2528b88324a2a304c5ef0c11181e2f786068c1b17bc30653a5882e4e929b7c41b26dd4cf6127933ca59317cc96452fd84aa)) (q (ReplayFast.packedGroup 6 0x2aaa418c07d26c607bc6068193034630eca4986f3101320c44064363833a057c0f642fb86c6286c17d93e3047e0c441878b69176a1d3c27e84f70cce309c3058c1b176a01f411f895712aa16a42ea85d9187630c435b841f101230340d0887905ae37b418180d703c609dc21392fd110520262438808a7c7310c61f807d06c61d2450d823705f60c445b4830f176a52642ff883f109e255c4aa94a101ae4f8ca528c0d280a0834a4d54a5987e1d2450d8237293217fca51c3e30de24f2a9f1cc3f2932199c03e895712aa07449f18c0d05ae0c0c1ec827b0dee18aaa50cc3f293201f44ab8955293a4f8c606549f81e60592a4ed405041a37b29f1c74909631bc41f1870685f70bec1b1823f0e9e13f427b84b101ae4f8c30554418e860f8ca20549b834221e4a0281ed02724e8a9f1cc27183617542ec8c3b263e30c421393e289630bec27b8c2709fa306c3a78363047e286c258860aa92b3e147be84a31efd12c603e823f046e255c4aa85a90baa30ec621874309622ed46f68c0d07c6522ea3a84068963037c2d485d50bb230ec6189493090e107c4068807096137be40584ba9bdb068443c82d7280a07a409c82f100924e8a17dd495187e0d8c3a48a1b046e255c17d80d7019e525ca4c8ded1bde17fc98488430eea0424086942d01b62ed40b29277291552662e28c42a92f1d244ab89550b5207440ee85ff2612210c3ba8109285a036c06f8bb5184e0fec2fa8225253a4d22a4ac0c105f701f41b18c3f143608dc17d8bb50cce52548f49435181a310c2e283e32281525661f87490b524c249f98c430cce01f44ab895507c630340d082d710f20c0c1ec868d0c560a149a442fb98860bec61f85c522ed0bee17d8c42a89f1b2439d42fb943608dc06e8c3f00fa0d8c3a485a90bfe210c3ba810b00e220f440587bf26120e1c9f983e3181a0684a2786f907b20b3417082fb05960a845b4544f9436037461d9493184e13cca275493890e524633084baa91f1bdc1eb948d8d121ceaa45cff52913061c55554878ca652163ab87a2a8fb4a2c26b540583425012a1cc063012545968b284af094e45228b2d151094a45925ffc17103261d7a3c6c7510f4209821b1cb0b1886174450d8b0b28fa13dc6139485061e2ed4333831116d2037c2f680c704560fb41b1943918190d8e1f681950de2520c3c693150faa1d7c3ef83c107864ccc1b182cd17fe09dc18154859436037c58580c7045604243ba87e32902310aa41c19507c2070aa40c3ed0e86101aa22c3e7288951fe3ba88430bf551f65858c3f0b8e286c063822b0e9217fc4218775285a2ed46219463907e4c54115807d07da51140e18c0d0326065c16b8c3b0df20f62a16c0dd061e0422a15c5c90e8217faa14c2d70e3a1c841ec82152869501616b94350e520f629c7c1950de20f0a03ec07d28564e3c11e942d09b250a40f3947f285a1364a15938f047a01f427384dd280950b6a15938f047a50b4a31947d28ff182461f547da8560f741f98c43181a1714378947d1555518ea16942b271e08f403e83dd0b52079c0908123011e022407180e91556518c61f83f318863034378947ca8c7309c60d85d50bb230ec24b8c31084e518aa3ec7430466040aa16d42d188551ce11d87490c0150b61ee938f0a0630fc3a4823b0b8a17fc41f884f28560fcca13538f943651cc26c938f187e1d3ca1654778e8651ea9c7d38f28e750aca39874f047e51dc95f547ba8e2101aa3cc84f0fbd51dea15823f0e9e182c27b8c2709fa306ca1585a90baa176461d8c31090e107c1f98c0d101306643798835101212c2a3ac6ef28e351c43ef5473a856286c61f8c4307e63034378874904720f742e28102a8e3213c383546f84ee0e0c10d8164a8db20ac2bb546b80f6042aa34c23900f6519e30093b7031d51963d587f2a8c7107c24392228de71bcc243858ca8c302240698120a8bb039c1c3934928ba09dc04482630585517e20293e7031d51761c3934904ee0c0418382d90e5e516e94e8382a8b3023c090545581c212f2a27cc1b00f62aaaa26c6f90b4d501660d8c27011e5012a15d42b187e01f4a2683f527b62ed4a28944f09ce306c047945385de0482a27cc43285630fc585822f0b9251341fa93db176a51443a0807d07ba255c4aa85ff10921f9c999838728aa306ca278c270cca03a4a29820b2692516438f8672a8b34f6c1c1838104fa09fc93e862aa8af034c0668024a8ab023c17582caa8a70bbc091545189b2140427d8c1b184e513e5858c43187e172411787410bfe20f4405866101c212ec25e8485090e10c461d8c370df206b42d385a50a3a1792a26cb0b188650ac61f85c90e8208bc03e83dd14360fd427580c70bfe511c4248bb50fce199c16b9333287e0c0aa25c6bf289305cc2bb5445832a1724117883f262a031c0e1543f84ee4d22a15c74f1616310ca15807d07ba255c4aa83f50e8608b4a1f8a1b018e5114a2393bf1769511e18780dd28815116585895512ae01f4a1f8a1b018e08b43a183dd09ee309c06f9441061e2ed4333943985ae0c0c13b9438a887011406c543995564d24a1c93fd2665510620393fd021150fe3a782410a060b9417781210246020c04480e3004a50eca1ed3930ce550ee37b81a5064e0f6aa1cc4fd09ee306c613807b01be0412a1bc0e7286b0b5c95b54338f22) (q (ReplayFast.packedGroup 6 0x53360be8582a99708d40c754c98d761b620a1c16f297504fe0a1813f0449531e29285e0a98b17142e385ad1681530e28e857aa98317142e38a74a97f11e421554bd8b8a171c2df8b3aa9771d14a33c23528cd52de11994b6a97308fc2ec8608a96f0fac3a1839b080952d6a5a8a6109ba2912a5ac4eb09be327aa3dc7430dde16e4a3d54b387ee0684112460d8baa1832a02c0f10cca5012a58c1a107b152be38e8672a95b19b407984d4a95711d41634c4382e6310a99ac4dd09d6139c51752a3832e16dc99a4109818e08ac275942b25460422141c0ef05060c1aa54c51d0afd520ea4181a70651529e0288274a94b086c1c2549d80f6063aa41d2fd29060caaa4dc1c1293307f40c45497829e08a40e05433a866071a782c3431e09523e2e285d11685522619792cf0d1e168aa41c68d0b45520601f8092a8db20444215469833a057c0f5546382720ca2a18c17d0b0150969e1941fa7921c12a0ec0df01ba2f62081c74102055006183827905060eca9ebd3a3060d4e0e39385a29ba3106c20c85a098871afc1b5438d89da0e3261fc093186f00540b14c318d42055c8214815a8da203a3c4c7891029309e3c588149837069c1124c0da85e070a5dac1950de250c40e14b69a85e1c123c7c5c90f1d2c2e16c92b6955709dc18183010e5e086c1c14a1b8a3a4b22259c0f327ad0e361c6946885f7194c3ab87ec819701c413382c880fb01f461f874f05f6136406593e9143501f62598c430196286c1f6807d161512ce0658a1b15562c2c11e949909652aae621874905f613642e484b3041a2aac26e84e7184e306c9cf866509aa210441f842f088220ac4278c3702e215dc38987068967032c50d823b0e920bec26c84dd09ce309c60d939f01d2212409287e718621012065c0cb05f6136418784b3176a30fc4abc667100d032e17d84d916d2500450d941f16d20bec26c80cb12aa137461f4955847e1822065cb692802286c0658c4300fb01f411e82fb09b2255c4aa83e3181a03549af83f7034204840f4822301c603a49ee8c270272137494292bf187d032ea008a1b00fa2da417d84d912ae255406580e92705032e6e68dd1047a048c09280cb01a207449ba8025044a05d41d8934922494e0ea008a1b16d208f417d8c2709b613749c18c1aa8030bec27584e9187e306c9d78b68a7ff0fdca4753dd807e4dd401253bd807e45069ba80909bdb4f249e14b6980fa2c2c5b48c4307da450261dc215024930c60478dec96d316a4585822d18860fb43a194810fca1e5461880c127be071c0cb8c3b26fe2da461f4c3196160fb461893bd18364dfca0e8c3ea77b0bec26c84e709b630fc6138241280130c650d8b0b00fa310c1f68c31228317448a04c31896630fc585822d29021f943ca83ed0b52031c0e181c7032e30ec5b4caab0ba64ef2259c4eb05f712cc9ee80d505f64ffc9ee942516d212cc11e807d12ae25540908123011e0224041821501c6306c01281e902be30c4216841f245551760d185d503dd4fce11d93f2a8a304e40b35419835a0f5a9ffc2fb22d54f765858c4307da12cc17d93dd27fe30fa9eecb0b18861d0c03e82fb0ba2482ca0c822d0bee17fc2f0883f10924c5442787e7080a4f7406081c32906064c60686f905ce0f629eec74309660bec03e895712aa048438386ed0de230349ee8b6928c2020c9a481ad07b20f5ca13c2db2955506617d807d07da44f2a02c44509a94f863ed858ca7bf101c418c1c30ee71e543f24551a8ca1082259ca1b046e0bec03e855109660c3c5da866718864f7c9f08c0d07c61dcc41853e18cce50a4339477385f6310c3a1949900fa482c0e882e70ee61bb437883d918194f7e17d830f176a310c3a18667046e01f44ab8955293a30341f186f10ee620c661f88078e9e19ca3b9d499020512ce17d807d12ae255489e883101ae4f7c61f823f18860f8c60684b3176a526ca0285d501e630ec613931f090e4582259c2fb047e030411b942d0ee6201c3a7860d0b52078c2ec8ff118621adc8b8854f09654f7e41880cf01ae030411b82fb292e52648b64831906230fc11f82fb27ab1d3c95f483185f601f489e895712aa20c45da949d295120c617d82370e9201f489e8c4307c630342e2916d0bfe4c2441e8843070e202c3ba93df28324f5403881a105f63e0403e883127c1506617d94891fe14f8606e82fb278a452c2529491283120c638e83d905c20b2a2a8ca1b046e0bec5858551061e2ed43338c43106203049f08c3f0e9e0b9c95b820d257d4f86a1585c928c520c617d8c4300fa0fb4413c0c71f3d154658582fb00fa529489e43c3905220f430042fb85f6140c61f823b0e9252642ff88490fce0f0c5da93db181a2aaca53874912ae255493993e128ba2da21e1c2fb0a0630fc03e874904760f0ca4c85ff107a202c420882701aa08f427d8c270a02306c33080e11062524c25d84bd1876121421784310346175c61b81e91862052420f85510a0e169c393857a87870bec2818c3f04761d2458585c70bfe20f43ea9427176a199c07393db256e3034166819507c20f0c3788c42a84f0bec2818c3f0e9208ec58585c70bfe20fc4278b0b294a140c61f8b0b0b8e1d246219451284d52ae1908024a9533034a53c3e3188552961f68c42a94306740cf92929bdb37b45b453e3833a067c0124ded8746) (ReplayFast.packedGroup 6 0xebc73e833b06820cd466a8eaf1c760b94177825d0f521e8c3b787f10eae55ec66380611aca0a3c7138e1f0c4254ac36a86b0998f557c67e8ce9198e1184abb853b084155ee1fb83f5035e55e46818d411a8603ec04f80c8aaf3557cabb853b26a21082abbc3f907f61ad4310828f001200540b34d65857e545266ac2912a2a0a441fc8d6505560ac466a4e7daad6557c7098e7d1c2255dc14882b12a2a336aabbc03b04ba1184abac7a90f461fc43ab84212a5614ec36a86b6875f00ecab5955f0d260d0c1a78df91c06384423083af052209743d487a30fe21d5c210869f2a550ebe1fc83aeaae735ec1a18dfcaae3154412f556f8c7655b6676825eaad70fdc1fc83fb2ad30cac1948621002a0a3a73ec3f707f239f2ab3c3f707f2399caa18dfc9cfb380caa18e7caacb02c416e443f887e1fb2ab1c63b08d233b2ab0c3f707f6556605e82dc9c0f381428b4db5805a0d0c4284d55801210b265ac00d0859215639b87250ce5031639283f90e660314a8c86e910da3882062cd9d1aaa32d40628cf48d470fdc1fc9542818b36d406284290d46381c42a8d5d00a60a4422e83f91d523abc31d95630c5a216caac865290ab381c029845d0a760fdc1fc85590abe55846ae8ea91d463a5409795630ffe209442a84b5092a3a0c2c385190cea19f41958e0aaac700ac14883f90ed202040c383b11c41381e14883f70e4a0fe439986d50dc21ab4374832b0576381c6ae555b90421fea703c45d00563aa47058d8d0c760d04318948710a132d66ce955f1ce1215e56a85ad15ad1a8e6da80c50852117429d955f25524f142ad8e71041e1c9430582170e5a168c39986e105220fe47548eaf1d463a5431d86772ab218b43298857109a1a8c2e285b9196935566aa8db5018a381c21455598762555a703c4791d1d35961d68e269a430fdc1fc832a818b557c1fb83f907f60024005800d004e012c021804d008e0a2414782910c4218e41988d211ce203146b28cc71a7a18c42348d8384ba33b63d1843f8eae1942062ccf5081e0fdc1fc833107f60b7402980c5093633b40508d8d087e11a4754443f848e014c20783f707f20cc46c187530ea210fc097812d0ae614e470340c58a7655847058d8d048e0d0409680c510a2097c31a8eb4818b1e843d487510efe03140ae4d2187ee0fec16e8d351a06348468a8cc31a0e5564234834100a6126442884b526331e843a988549b6b557c1fb83f907f64dec21684250012002c00680270096010c0238289051e0a44310863905ba34b4399821d0b024db41fb83f9066239c42078db51aca331c69e8d411a8a35643188053048e39ae04f81332aaa09726dacdbd081e027c6da8cf49c0b208c3d44db588ba363402983f707f20cc41238d830ea61d4421f812f025a15cc9b68e069b071e84a80825d068218c47084d55aabe0fdc39b822107f20fec26c84d526324dec216800900160034013804b0086011c144828f0522188416e8499066255642508ced9aaa39ac6da8ced1b063814207824b013e014c1a0812d2aaa5402aaccd351a06348468a8d251986341c687840f049a0d04096805301562144aaac75d0f514c6626c82210e6e557c26a8725041e5554021804708464c6495f9335a66a49ec63784df146d555626c955f08525554aad84952ab2558639682170ab2157c2d1555b8852556c751849f1d05557e1fc83fb2abb1924036828eaab71364aaa821d0e66157c2a9857f274a556626c8725041e4afcaaa87330dc21204a8a808f057e52d4aabce211d5e1b5c75455558e6e08841fc83fb09aa110c222828e885711d421555538126554600980d8aa9f154413044398c7610e2aa6c58f2615552e0318458aa93157c93a554787ee0fe40a2868f066155160218428a7530e541c9815b27521a9aaa1c685065555061f08c0eaa7f006c0b3553d8eda1e92a9dc3f9076154e60f18eb8aa6f1a0c35a553583d206d4a99cb0107c62c32a98c6d5076154be234863b00a610fa962c03702b64b1412f552d8e4a1ccc374552b88c218ec9ae55298cfa04cc28b55278aba549609d8166aa472fe41c98aa0aa430984353951f909a1e9aa8bc3f707f20ca400692b0875f545c1d7551d808610b29bcc68326f1546e1c8839314f154661fc83acaa2f1c9439986e0aa2b0fe41fd951380c20a229eac4f727a9544627d936aaa1f0fac999550d8de2212aa85c3eb07c6300aa84c3e302e61afc18b838906d64ccc3e687dca8cb519412e55078c42115ca81550584a6094418155038a5a160aa46c68d2919402e80591db06b2420a585c02527462c2aa80c03704b153fe183827b0c5553f638f8580a9f7090428193d4a9f3084c2d3549181c25242a7bc6bb02e215daa7ac83f109e1c02a79c5af0dde1d04117942b07de507aa78c08125e34bc412f54ef8d7605c43a2823503161e0c3c28829108215dc300842f09b211f2a76c1ad0df2168aa12c741284953ae07180e5004953a62ec94e78e9a4f92a72d3fd0811538e3678384a9c316b424384dd249d0db635f817306d9537e2e481c2a9bb05c435d8574a9b717445da54d98f561e72a6bc2ad20d12ed61f38bb4a9ab5354a6b9089055244caa6bc2b70562416aa6acef71e2e0aac77054d38de2040a3e9c601299e1f4c42454d1a53e16029fbd3f72785050e1cb8142a99f0e5c0b786bd06d9)))) (q (q (ReplayFast.packedGroup 6 0x341c1fb83f90652518c195801b0d0a0bbc1fb83fb05ba35ac6cc8d3d018635dc1ab8cbd05ea35ba65ec3f707f6227e5d383e3176d0cc635180a50662227c206954701860b841768d291a1e150c65e8d172a2e0a441608cc31a6a344c02888730c7a0bd43f58cfd8f8e09ca65ec2eb1a320ff4689489f85da3472198cd9905da34e2052c315014a18dc31a9566814b0cc46688e5d113e33f46e18e5d19a20cc444f8cfd1a06551c6948545025e32f401d83590cee36cc12f80a50f521e9c3bf884d02b60e9c3534db381860a4c6894cfdaa8e030c6ae8e9d1b6633f41498df099fb0d642a2812f198200ec12f80a50f521dfc3f8815b02ba10840c381af08ba356467e4db38d463ad26acc03d2aa53486006801b01b1227e72e803b19a2551c0618db3070e0a546908d590d46359c44f85430cee097c3d3884d1b6d34860618db3052a397401d834d04be1e9c4268d2d1b92030c01d8295069a097c3d287c101860a5469080f701861a146ce8df51b8a0bd41894dc98a9e348433a8db78d4e1b547134db39cba33441988db31b6d370e3518d389b6f3574aa386a300763abc65f8e95014b0d64052825e9b67030c149829107f20eb46e540a58cee151c0978413018609243d087a90f4e206c3bf884d0a2e1464966815b0d4e1aa435d81710dde16f40cb82290e7e1b6c960886f00a21f6c1038751014a1632668c3f707f2518a430c26d059e1e7a198c3f707f2518c198448d8dae1a9a198cd5d1b6600ec20680c30c7a0a64aa382491b9221443d087a90f4e1dfc3f8884d0662153c4398e95103604bc33b92cd02b61e7c28b85190d4e1aa41148171091a1bbc2dd88610dae501c0c7433187ee0fe419895431a710cc601d80c3053221443d487f10efe370c6ce840d2a8e0fdc1fc8dbb1b8a04bc2a2868502ba21cc2108331035e3344235800d0036036408b8db69b8700ec061829910a2551c1fb83f91b86550c74f4dc3818618f41fb83f9025e151419586750d0a370a6e4cdb30076030c31e954707ee0fe41fd835906520cac094801b0cea1a1416e8d391b8a3a7c2a28dc3106e37d26e1c40d018609243d0881b0f3e146432d858526163a2a6d9c31507ee0fe46d994632ace0d646a64db3aa8e395c2098d1d018618f414c831504920fdc1fc83fb0652518c19595670252006c6a68675006e151c16e88511b5a1e8440d879f0a32196c2c2930b1c9936761fb83fb2ac9352623892dc99d318ec6744d25a6d21942674c4650ca1336e66d802f0052347266dcce3006a330a44fc34f06b2352244cc3f707f603123dec6830c55122e0f180d8875f027c0508dad2ac23932199c02f08424c9403f40c585ba0bc2061c0c51b3a0ebc061956d05763882132c65b0f7a4d02061c25107f20fec0618264849b0ae401787f30fda1da43ab8081072e4d72061d55f29e23aa473c8ce92ad6030c66d82e105d633441998cde818755acaaf94f11d5239e467480c31c060b841758db3066638ba061d56b052253c47548e792a36370c110820f07f209346e482ed023a345406180fb113e0e2444c424d9cf2370ca788ea90522546c12682ed018700bcaaf8ce91a4a1084061848a9a4b18ec1fc87ed0eae55d2245c3f90a763844029863b005e1034a95918910a6061c3a98d03087a059c25a812900361d4424584991a49030e31d955f19d20fe406195759c224d72061c053005e103442988590ece1fc4735807f0842061c07d80c30a76350c3a8812902cd39e675494f12abe3924671805308d20ae4ab68e791ba655ac42c8dfd0ece55d468e9573805255caabac2e905be38ac1998dacaadb09441fc83fb04c9546e1fc83fb0012098c1444e79aabe3924a788ce308d218ec1488dc30ca133a6230846f19d1389e1fc93489c231b549a44dc3aa36389c70882e11b85389e12883f907f60aec1324e11aa36398caaf8e7929e233f42318e272ad6384419982eb1c85546ea78955f04a20fe41fd862f0c5a3924671846904ca53c4aaf82bb1c320bac1708e2b1b5a559c199c3332ad953c615e9514875f03141d78d979b2e18c43178d7a9b2f398c31b8d96875f03141d78d9ca75705c4a648e1f82d6062a1d7c3af1b193356a8d8b58875f0ebc66a8e1e9cfb153c9d54e1f8e4a1ccc70f86e12a7539ae02980809c3f1c9439986e32aae01f26a8c6d700f933561d7955f07f20fec6a8803719aa39247318e7d0c76338ca8a806105220a3c12f86210f461d5c70f4cd59aa20ebcaaf8cd51ce1387e35886d50c9d335666a84611d51335670f8cd5006e0fe41fd8cfd2a2a0184148828f04be18843d487f1084214ec35a4d65806e061c15694f09aa30ebc7358d651aa2387e70f8ea8aae703ec03f4e1f8076387a6a8c03b075e557c73c8d510562097c3d487f12af155b61fb83bb08fe300a6b2d55f2ae655b46b28ce8aae7359467e556d9cd63356ab682af19a955b6230803b2aea097a73ec63b07f20ac4016846904be1e8c3ab86530daa4d241d88e189cd7398caaf8e491aca338c0168e1e9acb1c941fc873307f601846b2828f0c421ba43584e1f8c760ac4234956c875f557c1fb956b075e39246bd8dfd2ae6103c123833b06820cd47338e2b19aa353470c8d652aee0fd4671855d03c20b9401680531cae34747358dac875f0ebc6c64cc781f61d443b580c8875f557c1fc83fb0076) (q (ReplayFast.packedGroup 6 0xaf49fc4e8185764cf2717c2b104bd377e0f185dc8ec31f1c3b04d95807655c26c3cd612b0a341c2f88ddf1a164c2c95492ed1b0e35fc2518d949bbf35846ef92ed1d4d377e75686311ac2341c2f895911a624c2c71795951c9e00ec29e84210fe61eac2f8930b106e377a717c5f1261616a47178e811cb5566615582b119b15656ac89594ab2f17cc2fa8e10ab2b128c73055938ed21ffa74dc7ab04b53a0674d84a31d0138be2ae8e2eab234aa46b0558f8e6a1c8c339558d8c620aac328558b88c23982ac4cd071a61561e0c593e7a7ce1012ac2cd0705da34c2ac1c5ad197156062aa8e44aaff18f431d9412aafb006c0b4557b8036058a443c051110d341e7098d06aaf30794abbc13902c555d60198836aadb12dc21e4d079a0e3584a7893c51cc1193632687ec8bbf06bc2ef556b8c7a01441528272a5d318c497455658c620972aa9c1e50bde17c42b185de849b11bc12655438aae38baa8dc6852a2f158c35a53c784761d249e38408a9e3129474354cf8bde17c42af85daa99b3acc36b8e24a92b309c25d548b902612eaa20c2b71bd5505602984610c5e17bc2fa850501ee0ccaa09c5f30bea36849d28e74a80f00fc15f93df80c2025a72ec5f30be239729c7c04b08594dbe7228e98a5c718c4971464d8eae1932683cea7094e3a1a419c139065d1f5e16093f88d4f18dc683467b8016006c0d781628b1717c42fa931e887b016c31f843c814719e43c08633081a0d1441d812d0d521a9c11481970cf60c7c18e85bd0b160f9c0b7883310721f3c3eb878b299e028c9c7532782e208d43a093b927854c962ac8e44a5e34bc473552ed8bde17c42b185daa58311e4aa251898ab638ba8b2c5f10bea02f424b4fef8d0a0cba76fc84f0e053b36a3c87029d9317cc2f88e269d830e141d84eb58a02088c108954525860472754c23b0e921bbc2d783eb2a1e3a7ea3c87049d3b11742f985f51d5a33e423784691cc239d422a8e8b801210a273cc5630d6d397609d85389c5f17cc2f88e2e9caf04e49a34d2b8a76153c2a28d3b1a563916341936e9c5f04ec2994e2788364c9a709c5f10bea1252708c06308a9381e3a0870a9c071aec0b88747074e10243f08785105621ac0c78df58aee11a436d4df1967616bc59a4dcb8df206b41ec4dc98e86522a6e2d165292936ee7a78fef094a3fb233dc67b0de20c7a6ccc5c50db24e449e14d6b84a2093c1624d4b80da5052433c4f309a91f6e2f385c10d3217f49c886d88b1b1d2c37441b3856e19420d8c2092825015e021804d1dc6009c6dd8d4b0c6a35ac29d8d991b660d6412386770826217c43387a10f521e9c40d877f109a146428b92cd0d521a9c2f48171036606c40db873f0dde1aec383887d10fe20ac3ed85770b1a02843ae8057040d370e02d82729b77012c021812f1da936de6db8343068a3b226dbcecd06b23b7a6b5cd6b1b3136d61558cec9b33010c0258ed49ad735ac6a54d7786ae06d49664d6b9b32009c12383591ad635dc02181b71e8d35de123802710be0d642a38677025e35da6d9c353036a4b1c1304d99808601347714d778f421ea440d877f0a324bb49664d6f848e217a6b5d2cd0efa1e9c42f4d67a90a09726a5c0431e9535162ed81a30bc9350e2ed85e51a83068c2d34d3d856219dc0998e071b6934e631d846900a610f2146c36f051934d631e94a69a670adc1588f5c9a5318ec23486529a2f4aac3aa4d1586de0cb2689c6d12999343e229845b00c6120a683c03b04c1340e019802d1d811f6616d81a907a50cc6099833b063e0cc413047b184e60c4c3e087b087e30a4c12e436587ee09ae0f283f4814f363405280a70a76397401d8637153e0d941358d151a0634641a0812d04c21e843d481270efe05740dc83e11a660c7c2aa867d1a5109ae705826b06760d046a5426b9c76382c31b803b081a14ec13087a90efe1fc4210845d04d604b40ae81af1d5221cc2358cf507e23a3a135c0c307ee0fec13543658a761f646878e0b0c6e00ec29d83f706ca359c722812d04c21ea43bf815d07c20fb4607436581860fdc1fd83651a9609ae6ce8d41077609ac5d343658cf218dc01d80c307f204b468383650f421e9c093884d063a1a9c1b086d50762385a683c12d0cf218dc01d8d0704c1343e3ec8637007634546818d191a7204b413086791a0f1e843d487a7024e1dfc426831f10760f9c3544cc190e21b623ecc7d91a8a0d647094bf7835e0fd2198c1270f4109c619887a104be1854308831d0f5e09c2198c7c7024e0cc2053c0a7153f0bbc6964861845a4f7a3ecc3430682359a1f8c1171ab1029e0538e3a8637030c12483f707f20fec5fd8c07175a0c6c43043658186097c1498dcc814f34b46c680a5014e397217bc2f51bcd09ae17a8d42814f0fdc05382f71a8a0cec60383bb04d50bde1fb835304db301c1f18c32814f382c053826b0a8a153c6ce8dc52a6e36ea135cd9d1a81029e19d86370076030c1fb83fb077609845d387a10f4e1e8c17a87d90eae350c1dd83f707f22fdc06183fb174e0d941b082f705ea09ac2068249025a1d440538dcb07ee0fe45fb80c307f62e9c134826d07622a7c36a823302a20fc43a18409083e1f943298cc1040d21c63f388708f931f243ce40a38492028c02a80069987161c28c4cbd846e5102198c2710c320c72052c0a50662) (ReplayFast.packedGroup 6 0x9dc1d882ca82a74d440a9561380a64da496e5611a55a05fab07c74320e558363a49466a7cf08cc0a783e927ce0632b05c1410449582697c87deac0f0c5c7fc5605835a069429b52f3805a4ba4234805325e5580e3a2816b831e05ac36c560182fa0e0a67eccfd0f4157fe00a80929b8718fc6e155fd865a0f5a8e3c20b257d46868dd8f1108c6471a784d03d068246826dbc22d07da4cca0fac197181a4e5a0e2c2571b6e3b641a08f08832307140fa81c6831b06440fb818ca93708ac2e4942b2bee210441f80fb0f0a4c54a4d55fb83fa0702afcc1450ad157de2e4942b262e071aafac69b029e405a3c7c7410f1d57ce9d29323060157c60d2929285370ad414d904eabdf1d1c839545f937e0e844f450a3a1463c5c14f8eeaa1470adc14e90d8a0e708cca2f4fd7a1463f5c1a29072a5132d7453f814f15bd3ba60d683da90df01b414547ad9db60a7c77347878c7a55ac3d686508eb336dc774419b8d3e055481f41539e924a2479640738d361cfc06f85ed04621b6443788690f0e204c103950d1096062c0c784bb025602a4377814f02a601cc0cd8758abdb08d4af6438d82de0e32af6c6bd02de1d1430088410f0a1f3c435836b03160d1436c55eb8e421cbc37455e98e7e1a6c36c55e781fe3d9aaf2c00b0026025a826d0b5053e4132af1c23b09c25712af0c06100be0e12aefc4dd2bad57760b79466a54b4a9413955db80da115aaecc1e527c9575e11995c4abab079404d55d3a7721802ae8c4310aed573e0c581fd0379573611d95c4ab971ed43e155c984360472ae3c7e5029e1e540e35307a73e4c1c93955c58e92500c9395369a6d201faa19c2292865570e09f8538ab831c8439786e0a7234e4430055bf81ce0c02adec69b073a46d2addc209042a04723b0c02f08de0144ab5876100fd56e611e81e8ab6f018c22b55b5847a0472a7fc12d10454b9612892e489a74c8c269529b842a4a6a992c74326490cc633e833084cb10441324b0baa0a2c2a9abd35729fd52be39494aea80303bca0052df8c4e4b7aad2c6c92b491236316848c9b6700cc6d947db8e7e1f6a6b2c34d1ac9537e11794dea88f08dca234c318b9e30c23c7c3e50f1d2abea8a8aaeab430504ad04e2f8c6238baa49c03304b906ce31781b29aef00c46bb46f381c2524a0ccc1990de550b611b942c8bfb179c2fe55b38aaa54da7a0c1791e814ba601692e89a6b0a9469a48678cca219a681c03b1a05540e36495028c1b08fc306545d847e5172a15c22f285521ce20688728f87092c3e152738e9249caad8c1492b094de62ae9378aa2303a4a88540589e65012ad7c209042a048aad6d5ad12f20f8447e55ad87c60fb447553fd89be037c11b933327fa0412ad5c00f00224e4aad4d4d5054e0ad477355a78b1e126aad2c6290c4e4a7c01284490b01568e01f856508ea109aa18c6d1286148be2eb922e86d71af41b5550787e60b5c6e554d78baa2552058c0b1015a4ada922c5ff28da12f2917c51d2443068c2d1521d8e5e1ca43489392a34f01ac22a519b8426082c0f55195802a05dca8350458c82115a813c06704493d0613e83829e730acc15c94d68973037c27284b8897f038433084be9e633cc479acf3501fa04047c14f359d8603fc77f4f31a2d63cf407d8fba9e533ca4800833b1fb53ca61a9833d20ed039611e80e504493c9e7938f291e8211a479c4f299e4e3cd479484651e613c9e7938f41204e3ce2793cf351e4d409e7a0847124393ce679c922e9e8311b47a04fff9ffe0d041ac919a9fff40cc1a18ffe9ffb3ff41a18341204d3ff67fe83592329400e82291a706b2400a822c343068241127a0c46f08c6491279cc47108ce488279acf391e82118479a4f3988d6117c79c55a18432085cacfd48d065d56762fa80e90449566e1168237046626f2acac5c3207556461ef83e11611510618b835aa4c7198c14750ada06242b41ac9262a6131d2498453e18176165c24d4c1b8be2306a9d9c2410a06048a992c5b90dde4e5ca3d887f03ea4f8298fc745299112263a9879f091234e2661ce8d22ca371a411c67906390f0e3a28235078653720d9c461276505360a681b31a62533c75384a70c3b384c74341b3829a011c21681b30c620bb46c841b3829a5524753858b1d0e127c74992c119f24b0c22e861d10b255fc0d98dea8c3b05349928e990aca3584097853b2a923a9c2c58e872826208c661861d263e505624f8e92a63f162c743840f258233e4029802b0eba02ac1738dc0998704bc6614d87a63e3a1a0a6c14d2826562c6c34d498d0614e20a6cd491cc20534a09958b0c5e00e421087ed0eae3684abf865125da36441558dea9a93504c217847f1cc20534ac5862f007210843f68757029a18bca098cf9288250546a48e92a58f1a14358425f806e4b1c12f5571822e14129b7c6310ca137c66f88b369c8b0aec9584d25857a025242fc24710be4cbc3e14cb58a8a3a620a6c14d196a39842a78eb2996b32d429d936e996b05342a28e60829b053429d951c829b14eca0985f30be255c47229275029a32d4299414d829a33cc2a394cf1a0105360a48eb71c2636440298469081e55fc31882b1029a3494735414d856218c41238155029a097c3d087511d0e028469847fd8ffa1ea2722c53b2b223914753854d1d65564675385411d3155c629d937aa5db))) (q (ReplayFast.packedGroup 6 0xb22b8bd1b5200e0d148c153ab8e8e08cc9d5571580da4112161c72f02f61604b49904500da3b041615713a49249b42348f46ab233d0496f54d1ad2e53424cec99d09b6263a58dc3df07d20fac58d41258416049258cd59118ce2c641f78c0aaddb2afcb768ac0ae2315b42ed570f846608b411d8a70ae1b2af46428c19164a31f43a3970b82e2561ab84c3a7073a2a82b29c6852ca55c1e926922b094649729a9d3530c8211fab82c3e92d9e1dce3b981c6ae0713746355701a60e1714b3a56ff9336136c4c655bd87d656f20dec22d07d25b3c3b981bcadfb0fa41f58b46906308b41f488312d9d5bee57783ed176d5be61f483eb15f9314e47783e9127920566428c9f1962205462956f78e6e1cd4b7ac0af015a08924f8c4eb09ba27c2b79c009001603d2b78c06708ad5bbe2a28872addb29bcb5b8aa09877082461d56eb8ad215c434186b0aca75a4c2b6543b80460084a1d939296232ccc5a38b2716222d0c0b784e12ca55ba63318665024256dc3979393232a1604a75820b02455b9e1d882bf1a2605f4b498384adcb11bc7614b05960a136c58154df846a0e84a6f56e38e7e17149e156df874e5b7ab70c3a72c415b7e2e39306ad77082cb5d53978b724e5ab6ec3a71be957ee1d395faad8714a490e567fad862f1aa17c6ef0b7a065ca1754df8d361d14b3f53ed8b8e4fb2801c5c92006537ab6dc5d30a4653b2a33c07128cd5a960b895ee837f171c0df569f8bae5a921e1c2352c66210443587290e5e0f0cb4f94c8a5470fa495156d99a1e11eab6bc72f1e824b6c0be90452d26160ab6ac8130fc951b627084310c0251b4a2a56d381c2138440a56d1827254e2b67c22d07d21012b66c251049e0b0ab65c5290d21139611c84e50c015b2611987472a1e172c1f58cc10fbe1c4c4279360ad8f082c3074df582e21aec119874707da4ccc83987e1105621ac6fa56c58b4e4aec1ed55fb82a208cc1f685cf26661f843f287850f2a57eab61d699272550be0e0942f26c1595e3f39656ad83147cb5fc20b0afd4bae97594dcad7b07040de84ad094e52429ccc5d1273105e61c0837f02f20a2ab55c741029e5aaa092c21b02495aee10d8122ad675acc1c24cc1874e52dc34d8cc0ad3f141cb4f40cb8e8a032ab5cc51f0afd5ade39f822f2d515ad62bd855908fd4ede9db93c2ad67084c1ed4e1f82a2387ab58c1972cd24e5ab55c5c92d555abe128825506fd5aa61f796a8ad5b4bec96456ab84524f0c420883f0f0a4c54afdd5fb03155aa62e4869b2cff59fc9e156a78cd218aab1ec2312c795a860be96a11a255a962919220ad47055c0638f5aab0f08ccac3457590d615d434994c8ad431a3c1c25587829e0fa4ac3569f8d261a42b4ec02f0eb11ebe3d7831ead374e9424056998a3e05ee2bf857b02f6115ab4bc41b082e15eab4ac17d070a4b24b49c25508361f4e347862a81971f4c0658142ad2300f404b45758d7e05cc394872f10561f3c2ba475b86ae42da36dc34520ed01feb19884110d620f42f381710d7601fca6495d30db6212c3b2862d0dfa0d5c3ad568f88b601ac1c255cba3c60aac84255bfab961faa826c25304a256fa21bd68f209901fe11a9633108220ac3c286bb02e215dca5d818b086e00ac03f568f85565a3a2bac5751886141c18a8690ad1f0a4c878568d8a3e15eab45c62b2d13147c96455a9ab520acca6a56838e825a0ab43c0f504494fc62e283eb27e24ccab0bc23b07d2585ab42d4fb173d5a0e2e285f8ad031a7c34d8b92acff210441f886b109e1b643899360acfb0e74546567b873601f2b3ccc8918f21a7c60e5677a1da0bd4887567589ce13746395673a4be48ac2309242ace30664404c8090de559be2d382130b0559b611a816f277159ae070881582e62052b34d42f0381599e350807caccb136c60f56638d361a645b056618d361a645d6480d909e2032b2fc4dd09ce2aeab2ec4dd248937b66f69420acb721ac427962cac931a6cb2456598b961a843855657a96e01f2aebc3a72bad58b634d962c902b10c435f8814acab0aac1498eeeaca71d04a33565182de0fb4af7564f8e7e52dc1f5869b2c11593636b925eac970aa485a4d998e7e171411a94250e263662b24c73f0b8a08d47035647856e0a74154904eabb73c9caed82c6ac8b031c1f693fcac871a6493056418e9208cc2e293f1296d58fe3a2869b0b8a1b643898700ac7b01ec7fe4a2594521374512563b9422137450c563993c613744ee4e1f9c3e1b62b1bc4df175558d627584df17ad4f4e08293d3032158ce3a2860086d31f341b456318036005407a43bf83ca41d21b4c7d506d20bd41df547fa8fe04129dcd3b90bf5564e118814f018e564ab17c17d070957de0638ec2ab270fbcafb4e079bda381a9cac1730ae94c5e9ca85fea0f308d411889f8a0074c5c9e14fdda0063f7483c90bca0eb3ffc8578fd9068a41d23acc0532a5e564c03f41c5838a1d62b16c7030e261b6283cc34506b241e2b15c7410b824f0ab14c7750209589e10485a2902b205425e562582de58327fec1711ffa588e975818eac4317241f69306ac3f0ec4162561d8b5216927fec1711ff9586e10983848ec705bc1b5475580fe1d8c3aa56178b8e585ab0cc7492c2f4fc493956158e8a1f4a7fec4310d7615da3e9c2350fa53f768018fdc9faf3ff47eb5351858e) (q (ReplayFast.packedGroup 6 0x141417382ed25860f0c15f95b72ce659dc50043c3870e19943318291058e576c12892832e2a271445483c30c5552ee2fb8401048608ec1c396d70e8a180442487e705da56ac038803d01b25bdc0b694bb137a5b3c4e15737ac065712ad5c4012b56348497783b104765b5c3a28601107a202c2fb8243070e199432e82c725060dd4b7b80d9008e11fc217970d1e525732b86c9ff28aa2842ad5c4011ab256acb7fc2ed058d56ae1d885f70802090c1c386652dae4a0c1ba97152dee19942fb829101b214140238f272b560f0c4e256298e8a1804a5d8843040658a2b76c2cb058a018493153f18bee2994a5a892f84761d249f848158bee299440a823b0e92543c3f28845296a17fa460c92f11815b5e20096d71ee62742b6bc07d2dae13acb2096a895f70c3c57d56e98eea1fa2b6bc07d0bee100433294b52c822992b54c30f17e9400e3a289d7141a400c50e567f9a424bbab3ed7092cf63dcab37c3a7061e59f2b2fc1450a6d3c6678c846323895946b28839b073a2742b28c07d074e270ab12c30f2c6a575ab0fc03d0125585e34d869f14a1580eb0183eb07da275ab01c9e707d22872ae7c30f046e328c53483ed153524be187892e925b0c3c4965551917622f49c948cd861e2332a65c30f1245519e114814f2b9d2486332872f12462484b3f8bc4a48b0bd442f44e182de13825e5c30f1795490e1878a96a34b0c3c5f84f73861e2a627b7cf6f061e5be45d94f6f94320fa44f14ef38276159a6fac00f003a036263fc72f2b220e04b9b939298cb319407d8ef305ea3bb2632cf6f05ea3dca627cfb108d23f12599c2510e5e01140b1801b004600549c992df24c52c465e5830f146d2c168559677221e4934817885f24c12b460049550902b298453285c913c9100620080d5160a205458894fb15a12c46397825104aa19bcb5d838495a31cbc5828401102a0354332808f011219bc9af80e32a8a12644b48aa327264a4c19297032b212056b9294fb102a023c06a8665011219bc213935f01c612644b483b1269246fc24e91d0902b023c06a8665011219bc9af96bb2b5e038caa28499102a25a4551d6ff09ba139c4be4969a4563eec252924c902b198c9c994eb0a4e057cb298146880353ec20046fd8e521cbcb3744e187da41ca200cb05011e020c33290450cc61bf440a866f12d22a9c9218401157a2b142188ace88032c1404780830cca411440a84010cde55145538aa32e122c1404786650cc6020c82286fd102a1004337896904762a9c3a2954509c22a8a553d65f157a136c5624aa3ace65bb2270c65d073a2a9c551946d1519100640a8b050dfa198c332808f0cba2b5c55f8a7315322b1c270823b2cbe03841c384010b8e491421896d715a1205658286fd102a19bc1d3808f0cca198c041904512d201c4588970d04661d1c6328b3327ce37d461a4b11aa8a01c411a8745162252ecb39817116423054b548c7e9623139cb3a962109ba2c724dbc46125b92056582967b011e020c33290450cde551440a8c85193e136cb3949698e5e5b9cb6b481592d25ce237ed349160a1bf42708665011e205455e8a6f0e8a597cb0b8aa0902b519c58244e18cca2b5c5398ac7011e2afc27087492c2e01f237ed349160a023c337872f01061994822808900e2197440a86fd136e5aec588858104662ccc63283ed1bea57bc0b78c4e98cb2cc47fe8b3c966732847fe8cb2962301c4332865d0dfa55144b449b7960a020c93191a48dfb1bf45928c452ca2321a37ec5e7046a1d144db86bd02de050cb0194cb2cea1e0caf786fd109526de5879621189125a62739672902b55143378665208a01c4588896918ca26dc332865d166626d45f88c9f2dd2038426d881498cb08a43378665208a0b9c6328b332e71319606089b518ca50eca2b4b338cca2ccc2709672ac173f6c0198f56a8cf023c332808324c65514822961f058231c68e491e308c246fa4dbcc47190a31c40b784dd0e92519a4ced1d5237e117c8e44969936e2674b1289688f63016c3d851a585da587a6f6c5c91bd942e639b8735027a582a820d04121720d048d2573d85b602faaf8c1a92be15cee12080e909f2048ab81c2bf07624a741c2570185820af41c1558387020afc1c2548fab06523a4a1c35912855a7601d803720395a6e96483b099471d1c2024b05960a19bc0909461024a033417682c71946094439796970afe4e4c29695a499470b1c332969a98cb32ec6328b43291e1d0c5da4b3396665884651548fa91e32eaac1d48f2b052c1658294098cde04829f4cfa124063cf625291f0960b0bb406a80f705221c84337812527d2199433192c305960b1caed838704a25c54a0492832dda5c34b9c87452e024e4c1e196752e06588435d8cc116090f0e3a28f3d24be48ac92183c32d395c0662997012b995ce66449621164d5cde011832eae6b190422d573386de0b1ab97d72f0b4d5cc6342832c89a303a4268572f8b4a14942f25003832a400ab96c02d25e95cae1d096b69e6f5cacb96847108ca3cdab96cf4908ce492ab95cf3d248611a492f5729983a30642d78c169e133c2485a5727a2220bd48775725876235aab91d21523e211bc79056edadda2af2b90cf3d245611bc92f571f847a035408e571d80360cbab8dc64108a5572610595c8ae33005c009800904fa4a740374ec19d82) (ReplayFast.packedGroup 6 0x100439481c706f6490c20086650e52071c1bd91a50e8e5304a0583a104624ff41878f6f2c3a52dc57c8bd70fc21f94afd814f0f0a204c5f0942f17da147437e80ff020252640de46fd8cba12f425d842f090a1bf240ac05b04e90dee20086650e52071c40a84eb06f5205611d807d1ee62becb5485c90e820fbc0a7839b15ea03fca4d41c7aca2071c53089cf0e8e298c50c89e32b36580c651869b2e16053cafd87e10fca2954a178a4d0f961e5452d835b0a3a0c549cc8a29035a5b120e3d6510476071c4de89c313a6271ca8787e5108a1374a1541c7ac061d2420287e5108a2054aeb80f9038e58e240ac81500f9502e1878bf2a623173ca0541c78e7e4c4203fc721038e2f2c03f5277861e2a6a63fc5d5282d2f2e337941a80ff01fc2008bcb2486273a5e5c40100fe071ca6e95db019e035cae3929d26a6198c394872f2c5a530417782e729624e4c63f8bcb2b560afc03196a12c392f2e0e380d7019e100403f94dd2b8e4a74177872905ce52c463f82ed0cde199433182c7179609f41b780f524ed58b603f840126a61d1c5318a192ca20faca5b96298fc2596c3ef55c7ab8e22eab0ec30f17e6443c5f34737940a290c5318a192ca252dcb6487e5149a204c379873714b5576e1768a24ab8f0c3c49454dd917a0c3c4954bcba586576c5e554c1861e2ecaa5dd4dd2992141c349921ca7fb037c06e8bd6a6a7469453052f9807a03625d8c6f114512bd60a797048ee713f430341c780fe071c2008773018208dc18787472cde4d4c57a95cf14d22a3454d87df2df2174434d92f895eb1994060872115ea13f41778bb115fb2bf45779183a306593a5d8c0c10e422ec48c1c5a90c0d2ec63a3823729822edcb1b95fb07da2eb40fa920b0ba62ec257ad18315fa2bd45778af307d601ec9fe51838e8e52ecb7c91832d9d5306b7c95c72d9d52ee5db8bab175201ecb22535397663dbc54b8af926a62fca3b9c0c115f63dccb54807d04561dca98ad3150fbe52da653c5d10b76173465351838fc21f943c2879528cd0b0e1658375058d071e20096510cca01fc0608729262652eca6082c3137a274c4e187472b36580c65185d10fca20c43ca8193032e071c4e681570b4a174c4e442c38802030403f94bb0e420b0c33786068587100406094c10e52594433293132c3a1cfc119807f297637d4390865d0e5e16a433792bf05de0b9c176820904160f6451282c32c5201c401e80d9003e4e4cb1691830afe5a2429485e2ac5b1cfc2f586bb02e2063c3c187852a1a1f84a5b8a0cac53120c16582c7082a552493a855325064872161c721257e082c39f823315a259443328663018241146ac92c305863c9c8c18a0f2e16276ab0ec23313ce28743a39603029e5b3c0de87e50326065c3ca8a5f2c3a071aa60c9e513a2299403e82290ee7053c1f785d10ee652daa5dcf6f139e278c50c8a632b364d4ea5b814f0ba21dca4ecc3e307da27628c1ca27176a2782887c69b0e7e08dc1ce950f10e25322801c1e727c92cce1a99032944b0ec4b76489fa3aa0ba6b26926081f31374523407f8cca01fc27580f904725b5c3a280c10c02210c3ba82e900e228921bdd66f06f50ba611c810505d2037c06e83a715211cde0d185d70b490dee11c830f2b8a5be45779621176d03e617680f8837f08e418795c5113e543c1ef8bc081f30304b6b866500fe0e1c11c87450c02210c3ba82e900e203e433185f708021ca416393532506141417782e725864824a5895db221e4664a8583bb18b503e617680c12dae199403f838704721d1430088430eea0ba403885f70802090c39b8735058e0ec413e83752dee03d4112819301f208e43a2860110921f9c41e85e7061e573cae2875f2df206040df8aee85d308e4082962901be0374548407f8cca5b5c20087290e5e01fc6b582e905de0b9c17682cb058a5bb401e837b019e52c4ac8892f2726224445683a72bbd0dee332823b0bee0304394824301b25bdc057837b07b224bcb288b332006401c8c1834120f93b0611d860085d3100417496512dae1d14200823b2b8a0f7439488b505ce52c2512c2ed059522d611d940304765714b818a1d07c62832452c2c500c2587a174c4012ca20ba203fc4010cca01fc2fb933505da0b9c17786632dae1ca439788a501ae033ca58892f26a6021c45a8891111e56aa45ac2bf00e20ec41c395ef02da05c41c282552b56105cb7388b4925f17dc26e8a2507c6291a452c23b070e1d142fb80c12c06328c98387e10fca1f7ca60878510d61e54427963b2c5a519c4f343c3a4ea11f2174c23b2e6d01fea5d80cf01ae0e1cb6b84010e520ec41e19677049e0ba416082bb05be52c403f889d1122229411a83df2b8901fe332866308020a44397929d0c563b0433a92fb00fe274c49789c280ff197411a9633107a212440587e700fe10bcb869703ae06571203fc45d0cba1cbc2c1807f0a7610b423f407f846a58cc42487e72b8a01fcb81d50f145b0f7c516407f846a1d14508807f142959de1e194bb019e035c33184010e5e4d4c04396772b5622744489641118959de447889b2c82230aad5c3b12e060094192862aa6a70ec406786650cc61004163928306ea09f407a866f24ee105c20a847ca4ef094406780d70e6e1cd401292770c5606740a385270a5a49d49a943c38cca198cb6b85f70802))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0c1578edc8d5319dc3544f6f9dfe3c46863829720c93bf68ac914f08c63bfa77dd1591dfe11a48bc4edf96f613745bf4cc19dfe45e415290c697ff2ffc77e916f08de452a5ffcbff08d611c477d4bff9e0611b48a94be99dfe2f6683282b122f12f5e842829721ad2f4e8ec90d5054a3c425e5d1bb1e2211bc8ec4bbf977e3c9478d846b1e3d2efe5df847108de47ba5dfd1f508da4832431c0390a9e218a5d5c68f2cbd2bf68ac914f08c245e2525cafd1496454c22f915c95fb452c8ab846122dd2bee11d823315792a5611d823311b12a4681b8543203d29a67c1914f094a458a52ed177229e128c8b14a4b88ca11ac8a34a2da8064c12514d12f144b45e436b917a940f0544aca49cd84761d249fd49c1a42e1b5c90a411f8416086c08f492f882e105423f492d85ae06841f983d881f316e407c49258de2065446649218e52069485c83da919b59a438348c1a952178245ac1a72e5d1ec631f87b0916317842b848ad861e2ea2291c5230bc9225e1f588c12d9d224625291ce901f203c3e5944086d30fac51641fd8fba1f540fe8368904f1d149c8931e8e6f403c8428341230d1006261849486d70dac0fec1fd0781071e11c81c6837b1a642e0942480ff1c840de8bcb00fd06662ea93e481f31d0c1f181992822508203fc1bd0cca198c33780f900fe49dc41380df1ee61cfc46687290cba0c3c11b88cb152e58d431585c50bfe20f440584bb090a121c54a8d410a461a0cb218a92837f169c2ed407f81f210040df935329ba502c3a394c100fe24821bdc84f284106fe07c8665061e58d41bd81bf2c4a01fc49983eb123503e633781bd0cca198c200872901f2274c4e78891138227444e3888f0b8a1cfc11d84dd0c5617fc41e880b29221bcc24289cd1a825a7c3419643139103e60de866508021ca4b28889701f2298c50c95512c9e5b242dc8a4d2d3e296a07cc73708021994b2888970e8e08cc07c88ad00fe22c4497950f0d3633043ef87131dbd01fe0de866300fe1ca40d083f329620f5c4f182e10c560c8c5124737880219940de9651112e08cc03f8729116a06841f994b107ae278c17092bb144a1cdc191963327262124462889d0fce52da456c4dd1159248634d830f296e0fac5df87df0de23b7a0dfc2312c6621243f383a7037d0dee200837a916b594445887290cba22d45318a0514861cdca5b80e1090a522c3f248b58e8e22d2458ca19143a284450683e32bbd225e9a993f100f90dee9a984eb06f6590403e41c7818e4fb20dec1c7037a3dcc18792770e7e225c54683ed11621a6c460c5d12c1122c6b3795ce90e321c4af44897861e29a2413c30f152106f620081c7137a274c1f6959b13a21cfc4478891037a1994331872f13865944a87869b0fc21f7c435884f0c5657a4a64871313964d8441385cf13911bf604982c6838f06f420081c70dfa2bec3378721061e2bf237ec72113ca279c4eb866f230515d67ca80fb1e21071e37e88970e7e071c11481bd0cca198c03f872f074e0c3cafd83ed26661f84415886b0cde15d41fa82e505d6289449088b11182246a490c91911831744b2748b1874e198c394862b06460f6ca5d82090c1e23022bac9e30aea22c2460c3a70cca198c397892100f64f9c5d68827175d22c61d38bab17a22494b85862b104e2f4a44bc1c70dfa0e9c1878747176e5be4b6787e10fca1e143ca93e701f6519a2bac0c709be3e7a0e3c6fd037a01fc20088c12c06594411486650e5257ec99987e50f2a204c0e383f5116215d412982551156225c44d83db029e064cb5e48b18836004420a80230c4e22c40b186b10ad915d611493330fc21f2cafd873f0cca198c39785750c561a6c0a7970b06b650bc18a892d104e1adcb618a4a925b2924b6d8a52838f24b40e389e384a6093c178492d8022008c313889d02c61ac4afa41c78e5e198c332873f2bf624b42f6822926661f743f287950c56278c503869b029e5c2c0e388272732289a503c73f0cca198c32e872f14262834413950d0d7628524f1c6630c5608a499987e10f9657ec39f86650e521cbc2ba869b029e5c2c0e3835b285e209c18a941914a515d6331862b10d620ac332872f1426209c50a857529760c8c505492d942222b451e970b0c56209c51f48c18802580cb2886fd045206f433286630e5e230c4628a1d0e8e328c0a7970b0fc21f9452c87cb0f2a18ac41386b72c2e29441ad92a3062a5b0c52f4827ad325b0430746fd837a199420087210e5e23041bd86fd13c624b4a0e84df140e0e1c03e934907de209c1fa8a2927260c8c8e38380945301f41f7814f045213f4b3e80c70ba201ec9e94a0788020dec3a189e3125a1004460866506f61bf426f807d07de4e4c41383f5283a17b411487290cba0c3c20287e50fba204c25e842f140e0c8ca1882e517d22ffc1ed4a0785d62892413c4010cca1bf426f807f0cde209a4f1c4012ca210041bd83ed0e8622fc4608229037a1c8439784050fca1e544f184d9272601f40a7970b14ae4afc30385a90382082c0cb857f0a5229724f1c40106f60fb41148743080a1f9440987e10f0a199437e8a0701c206f432e872f097a10bc03e89e314ae16040b6958693c7053c217822902e210c40c48a3900e213f424046fd948a0c3c5ec437bad522992039c3a10d7605c403941c781361adc80b41bd8cca) (ReplayFast.packedGroup 6 0x1bac71e44efacb638c44f084f9119a4dec29d8eb10aa63a5cb19881d102e13bc6f449e19d62010caa2842d08ea14ec2568ea50aa6272e739901f1d2d13e671884f9278a23362568ea489f338c475884ad09f214ec67b8ea51b1e357c2a98e371c0a3a5a27cd65b1c62354c25680c1085a109400584a1119a13e407e8cf689f317ac2f389cb0882329427c8a48919b128400584d919ee03f446689cb89323a12466ccf71d4a03042f585e70882233452a9329159e08f459e81511a7e51841588b94919b17a42f584f914a617ac2ea89e114b21c5410081fb0e2217ac1f689cb02a223326a9ceb109b21204214842525fe002c013853b1aa6356c2568d569ab7015cb1988251b1e1eac71b4d578182355a6a9c5eb199234fc6a982b101fa1d626abce6d1b16128421c95d70ffe1eac7378d631ab6569c6ab4e6f9c6e335a6c5cd091b16364c25095a71b0939b673b8d231cde1284ad38e6c9c0b3814b19501f8872556cb194e31acb6397c758862d093a3a1425584a91a5e0bb405993d1203e153c316849d1d0a0bb405993d11d4a553471896391b16378c02281e306aa036407b94a6a03f0bbc176965f1b26407c720565f85da55347188d8b203f0d5480f53d18c5a17b42f3854327a258cc013803b007220746c98d3f102e078cb2f80d889df17b42f380ff09dd59a62f685e90156196c24856678bda17a42f585e7195e110464c565f81ee13bab2dc45d08d611c472f954519ed59563a594e4ac9b1d34a725643887239cab1dc06308ea025aaebc5ed0bce55d407f95d6a94f17b42f382ab09de529c12d4e3786b238ba718c2ef1c62553471b56399aae55346ad56378a923a929e8c54308424f44b19c5e90bd619dc289562d9cbe11ac755562581660092aedc5ed0bd6179c26c84ef01ee03644aa89ab2bb55876aad9600ac330a4404b44398bda17ac21c5609a7a258062f485eb025e1452afac13b0049577e3a786068877014c21d55dba80a0092aebc4ef294f20643d2535b87760bd49ad43f18c6e0fc297ac02d01b203dc97a424d8c7a01443f5824d0f8e529aae7c23b2c31349602080611a4949e61fc86c70e75423e33393d2a0e302f424d4ffb89f6039c0b2879380da423a3c8d279051d080e838835906863fea0c8c07b0462053c06381910f221e4c3c287750312080c0824fb19f563ec42308fc49f1b3da41a18f8ca11f192422b4437886e423aae3c6cd0b0141c67ea834520e131dea46832a982759e4ad58c130d3631daa90c6352a4156ae34c9666ab2b1a2c343873aab0f1b2439d868b0b05555624c92bb01d64adaa0fc55308493cce79984289c4b1a0433f873a98471d042e086a10de2507c2fc42fd81c20bf260fc5f30be217d46108c230a12307a710ce251c4208929d9d3f505ce4ecaaa8c66104d24d92360c6c30d8218aa555c2771556553e17082c4821708dc0855503a3ba47942a191bea9cb1b14370534f88824d3c10d84d48217539408554dd89ee1994403549d84625272a0cc477283152ee3628580a93714bc2d353e787364f9a9d9c0e72765526677f917908de453a8e3d1c700fa1a8464451c78d3e1a6460e4295a38e0a5415782a3208d5256229971b2917191439d542fad0250ba8bfd50b22fd47368bd833f22413c6678c91cca8cf352c183866d2e3551563a6860aa883541401293a300c20c1aa17c07d17221a845d150d985260a9c86c542b801e005c04a4d498ae235242b4541d846e101a8bfc3df18b54546a0e84ce9ee73dcc8a750098c425bc27fad00922a245fc2a78ff4a38f44cc8e3905aa83b116403392b2a833018c04a5417a2a211bc78054118096109a74fc3eb0e863a7ca5b540bad5a4b6aa01c71d0e4e1b829fdc2270c1528b611d8a2ca7e3053475653ed8e9a4afa9e9c74b0ce54b1631b8545025e4b129dcc247052e01449d4d55504b135166a295b90bc94e660db81bb1fd5459e2a785509f0f454c7c384a522cd4e4636496b88ec70e5c3b153538da25a8298fc6c92d194c163309454a32b1b248ca4e2f805a38ba965c6f52d3d4a8e368960090df1924437527782ee540a921c389275125162f694948637251418d50c9a3be21b214ad0c9052a41a25b6cb6d074a0e4462351dfa5960e0c01e96baa39f131c82251c78532430a8ded2371f86129492a51a5822e11ea8c1c4af09523e528b7c00d002a025a8aed22b22af12bc7dd50bd801e005c04b50b980c64112847d06522f20a64863508d88be11ac8ff504f80c2190a81bc2130b453ed62518fb49f53151c7d44ee19dc23d8280fc03b2a9d3dbe7b79142a01b12b4257914aa01340247fb85491fd940262a6854b22a93dbe82e829921893d161d28ad689f3090427c93289e67002c24c4f2b8d4e3dba5b6cb81072a2db2763cef722660a948614ebb9d8e0a8c75d4eefa3aa3c4c23891e29dd708d49dc4ee79d7a11bc7c84e038466380a770d08d094a423a3d6c2f50ec11a9eb2396550f59154635386370076154276dc63321793b6680490110a8640325b8c12f0a8a2dc25ebcbd71db23b9c76d82a31dc13b6676c82af052a3bba76cced91e2d2f5e5eb82b905420ab482746438c860a2a76cc2991dd51d8615287609da73b4c2a7854523bd3b4e8e2854723793b3e7958ecf1da6150c76c4f2b9e56153c2a28f449e573ccc2a38f2a9ee745ec2a78ff29e07)) (q (ReplayFast.packedGroup 6 0x2aee330966a8ca70e4413490c2863b4e647a781b91ef509d631e83610546194c42987c7024e09d4002831c933f0134214499b85ea185a4cbc5ef0bea55c2434c743073a58a499947958e82381a30bc09f071f0e3c3098611254a0b4a1c7c25d071e1e8430b87b505a51c6631882b125d25214694438f99fa09721b5c38f062e1af4378836b10d257a21b5c7cd0faa0daa359c5c9045e5092304c6c50af51116356862a83830fec335873a82f708bc9fb411f823e111426c817b0e320704304860704121d3435982058d06156435741c189b2047c38c94d7088a070438a85ed040207ec38885eb0ba608144cd8b2c840b11140bd811f0e32174c216800b038213643ca92bf040a1c7c38e86830932354a3cac17b088a047c38c85d3085a003c0058425082a0704104820b270a4c3c24c87bd0b4d1c660bd84450e32157c38881fb040217a42f687150382047c21286930f2905ee08f81c1088a1a4c38a85ed0bd208040fd87112c5a05ec63687190f2b3274307823f165e090452085a907da031c606471989b2577c08f417b89b2047ca6b962d0382111438a85ed040207ec38885eb02f61884102871904161e54596938516391e560e084450d261c542f6820103f61c443ca851d270a31a463993c115751e5626c811f0382111434987150bda08040fd87110bd6325c56193c11c6105ee26c811f29ae070422287150bda08040fd87110bd6265c340868302f62cb44cd85d30f29266e64b8c8b0d26266a0bdc4450cfe1a0c08f81c10afe5b1c0bd499789b2047c0e084450d261c542f6820103f61c442f58205047e1c645b48997133e23c446a851d278226525b4c4d90bd61c440fd82010bda1c5422281c1023e1c6420d862a93374f045614719840a08fc10486930d66174c3578acf1916325c56193c116591ace2d1871d0c0d081630493ed0ba61aba08fc1c10bda17a42f38c99133626642f58c950e32047c223930f088a081436286b30a3a1ab4a5482132652169a359c5e70bda070462f8b31088a1a4c38a820103f61c446478ca1184a2da456242058bd6179c2f681c1192a11141028c4b04261acc341867f0afd312e2f685e70382266c4cc85eb192a1c6408f8447088a1ef40e085ed0bd2179c64c85eb192a26644cd8719023e111c987820518be17942d14205838217b42f38205158921f60d58d8a840b17ac2f385ed038232541029391194508162f385ed038217ac64a811f0bd2326428e92c918960e4c4cd89990e32111c9878c5f16621114349871503f6081438884d90426168c2d4855f09063284038870110fa1e140c4814f184906c601e9624823f179c2f681c118de58b421285e7038217b463785eb192a17a464c844509b214742af927b2a8a4b0c08f81b1270652a238cc5ed0bce070438c8d5718dd1c660e08c5f088a13642f685e70bd232642f58c951332266c6ad8c8f2862312c59886930e3207ec1028711158a34f41c98e1f193d34f62f385ed0bd632542f48c990d8a530c9a74c5f98be18847204c5f8bda179c0e085e9193234f465085a90346266c4cc85eb192a111434987150e224c3c31586831a824b2495d8c4b158a4d143808c5f11021f9c0fd871107260f8c2024e418bda179c0e084450bd2326469e85d70d6934f622281c10bda17a42f38c99289a266c4cc84d90d6232c69c993d2981b303438241c19cda07043a58ca38d6211120e0ce6d0e9e07024e5c705038751e465141c18bce07042f484d91cda1c7c39084450d0617ac65789cb088232042748a5b01d24acc985871f09b25aec2bf41c1888a1a0c73687210e3a136469e81c129da168c91082090426070c98847958b46082430441c389b218242f585e7272232cc59e8c350ba20fbc1fa8e408383136473684450d0a16a4a3085d30abe175c35681c1143639bc2f381c32c5a321a0e1c4450d261c442f3962d26922c9444b8c1883831c5410081fb0bd6179c6598b3d186a32c41f7936110fe1e540e181c1095637fc716834105d635f269ec4cf1a7a4acaa30ce6d088a1d2c35b49cb93961352a26c6810d0648829e8c1ad0df20f5a5b4c3ef16d12bd61cd8af4a7830fb45b4534f88f6547424053119d4a12a42568e5f278234ba5b4c5cf16d24c42994c4190c55407e71286830cfe08742bf4e778a5215fa737c7210e3e4d3a736c4d9264138c664585d32bbd381633284ce9b17069c0124d63801655ea6add31f29861b343154d579aae5514739846719ed05ee29486c902f5355e72f845f1ce5354ea7c857e9a7b085426685a6959f4fb436296be949351c42024445888a3aaa4f0d5450241272e10d8582919b06b4a2646998bda17a434c48198cca4aca354c6350a7e1bfc1aa86a8902f02ec24d46eb801655f234ccc9b0d323272277c6991941011e02380b301b11116b2d8e3109de111493a8d2e888b3ac422293c50aa614ec4e58d2f1abe3a5c961963308ea209467b87ab1c6e0bb46c744458a76105475884450086551423a8ea51a5e39cc21c87fb0ff2208440c88032c663a5c37582e71b7e59a4742930b0166149428e95da8dd7127c9898e8489f31d343034445882a3ac42f585e709b23a946978cf7008e4b0c24084f9093e3a1498580b30932149428e8445004a26aca5c86090482036227cc53b0bd615ac74b9633104a1eac1768d8f1a7a38bc70683550272) (q (ReplayFast.packedGroup 6 0x1447388cf52b4610ac2af81ea84df3abc137863504d638ec1728dbd05a2015405280c305ee3a8c9e282ef1aba34b46f38031248a027c62f82f50526185c74180ff05a50bde1358e3b05ca36f402a80a501860bbc6968de70066129c25682f50526185c74182d39d1e016c70f8e7085a309ac71d83f717ed09be1fb83f91cd909ae137826b1aba0f7402a80a507ee083c10b82d12a9234b40f481b504e10b461358d5d07ba0fdc10782171d4607b40dc8271963654ca137c26b1aba3abc1ab82711b1a00dc31a826f04c21ea43bf8055014a49d416886ff1d46154c74a83ed25990b466ce8dbd01860fec17b8bb684e33abc1358d5d06ae0bb4137c26b1aba0f741fb820f042e54d4696426b80aa02949e283f707f2518c705826f1d5e0cfc1358d8d07ba083c10b8ea30dfe303c1dd83e11b7a2c3416f81ee84df015495480a484d7015405292a907ee0fe4a318e0b067601540528725041e3abc1358e950ab609bc3058ea30dfe30cc2df8c4084df01549e280a484d73abc1fb83f928c6382c19d8055014a030c1fd826b278a3a8a135c6350dfe1aa46008bb710ca09a474d405981860b946de899b1bcd01561358d5d00b2030402a841d041e085c1758e3b03d209bc0da8e0b0d46551c757856d206a0d5c583426f80aa0bac71d82e11b7a0eec1358d5d00b203041fb820f042e38ec0f4826e84d701541708dbd01860fdc1fd82eb19a238ec70583bb1bce0bd45d383eb1781016602a82ed1a5901561358a9f04d6363418c8e0b07ee01541a083f51aba079418d40558636363413582e51b7a18dc01d82610f4a1f043d087b5013e0c64705840d018609241b28d5d025a1d4402d805900aa39c425283651aba04b41728dbd013e0f7465f80c31d06379c14982f506260b4c13882d1046e03fc32c8361077a1d7c74789450fba13049998c2884d709ac6c683191c1600ec31b83f707f638ec769831b1f2a0cec13087a1024e1ed404f83bb05aa0cc49a0861b1d2a3a0c18f86830aaa163c09485369da7363418c8e0b1c7609ac01d8637083a34b405382e71b7a0eec1988e950abb1a0c2ae86b4863712bc751426b9d5e363418c8e0b0686030c1fb83fb1db609ac69682e71b7a0bbc71d83bb1da509ae1fb831b0a923a8c799826b1c753cce18c8e0b00760fdc1fd885d0f421ed47998f959b7a55642528e829e67030c9ad8de686370c647058343007618dc7998e3b10ba1e8425284af1d063a8cab08dbd07760c6c19885571d293cce1fb84af04d63a8a76dcd8d0632382c1a18637083a030c1fb8d5d014e153c0968db31c760fd40d78de70526097a18cc3f707f21a8c757831906b2518c6ae4319aa8e3a543518eaf0cee150c20e803b0c6e08741fb8221041e085c1fc9463065235742b6812917f6490c18c8e209db30bd4ab54ed385ee2e9a737c58f26f139b61ac83431aba518c7054e67a7e23892731c5f3289d39462e281029c9b1d3ca0d4e498ae2569c2b64e4182fa1b4496d838504ee0eda718c1a70a4a1682715c55f0859387e26084731e653866005842883f30f5c37b86b4821b00fcafa4107820e07e408648618e86065c2de88609c0f1b2c6fec3b70705071e27581c69ba70d1483543338c5e11bc1994dad8c421ad21b5c3e506d514c62c885309b2f3b4c76c4d8bacc62daa6abd0631aae3d726bdd1551f1212ac8b84d57894212ac84c4d538e5e413c1c146538616194a6a6d1f523de11948f54d3dac22089268ed1371ef612ac89e4d178e4e160a448c8911f223e5424e8f92912322448dd84a123712246255889099fb095c10191930682408a671d09b19b718bc76d4c5f80660984a9e80c8977318bc319927096032b341d18b9095df121c99247b7a5924a5a33dc3fb0e9e199c39d435b873a0fac34d835a8a8f1d2c1d586e8875f1b1c1c0438fa7c607a2139cd1704e50c662a395312a4109be19e81b5160102961c783dd1ba6083c10b83fb014a0b841768dad18be34741378dfd0d4633447338d4d03d20d5c0da8aee84df34741ee80c307ee083c10b83f907f60eec9ad8bb90f6e0d849558e1904de4cac6a681e9036a2bc2137c0c30582338cab58e62814b0e3c6e983f707f635ec0528c5f05ce0b7468e826f06aa0cecab3426f9af600cc061829304b21ea43d1876f0eae09bc33d8d7b00660fec1fb8c5f2ab2393405080c30526032407b80fb19c64b5422e8e631b2e0b3631e865084df0fec1fb8c5f2ab239340508d4d036a0c3c06440a59af60e3c1fb83fb014a36b4aac82e71c9a0b7468e841101423474019801b1ba6030c14983191bfa0cec166825904e21e8400287c704dd0c661fb83f906510b3668e8dd307ee0fec19d8ba701860a4c019833b04b21e843e38dc31c920c649dc8ce3059a03dc07f92d508ee3942166c7a90ede0f8406440a59af60f741fb83fb059a0bc406080a51bfa0eec19d8ba6871f374c0618e2b05ca36b462f838f19c6014414e82ef05d6347466d86171af50e3e6e98e2b05ca317c6d680c31cc60a7c17782eb1a3a35ec1d780332aea0e3c3d087a90f4a016c3da876f0f8239243e18e4d1a3a0ebc6e982e518be0fdc1fa8cfd035e032407f8e5108ee1304694d2d5093133f607b8312871f36b40618c5f05260e3a651c4fb2565317e06182f51b59312e9568b69807e059a597c233046e273a561c3cf2b41) (ReplayFast.packedGroup 6 0x2a7c0fb8a87174213845ca8233074e2f02270c73f29f62a1c23b808b08ea01c420b844117ee048c269823d19ea2dbc2708ae883ef2a7c4fa826b08ee07d40458f3308ea17f454585c5273629dc3a296bb107e2a0c35d939f107a20a421784170aee51240fb8a7b16c2381c54084430c5520fe9cd8a77085e105c2208bf71502048c1138b608bfb2a7c3a289f504d64e6c0fa8f3308ee11d42178235107e2d5c5a885fd16c221045c6882b088253dc5cb4b519a5a45742568faa907f171423b826b1e6627d40fa95af2d76015421782350bfa210441594f716ee20fc427886b0f0a1d149cd807116a2134c436963f031e05bc5ac4bf781c653ac24c91eb197e21b41da91be96a32d445b08b8496ef1104ace823d2dc22b9254fc9f529f609ac7998b9f1746171454f4b6181c21984b2e4a9f973e1d0454482352786595c42449f584d63ccc23b8063213e003c54f8b6100c611dc84f800f08ea09ac79981f5007e01040388a9f13ea2fdc22e8b7697ef2a1c18783a716a6527c0b2930d2032085410682e503d12a7e20b8a9f0c1e1d3c105823f0ce6181ca1e872f133639dc2f149f588ee018c038841713fa26fc4fa89f9153e183c4f9823f2bf627524fac42f046a5b8c420882b29ee27d422084d313e2050c4f54b779c8213ac651863119f92d865cf89fb047213ac5b0930d17461d242e282d70bfe528c5bb437b87c60dea5b0c9fb150b0c3c5aa48ff912a0c3c47f49d9adea5a1a3e9c9e9061e2d220fad24304d63ccc23b810f05ce4d7c3e9968505de0304a7d970f0e8e2e8457483ed29b617440fa8b751b962e623e9c10f08ee4d7c177826b05ce030479987d315122bac11a85c717461d241f694db03ea2ddc6e58b9a8fa7043c23b935f05de09ac17380c11e661d143e98a67045e171c5458bb507da29f40fa8dcb15091f4e1358f33021e11dc9af8c29046a018c038842f082e0e9c5e089d92c42245c3e98b9693b3105c4708ae50fa7379ca2b46598c6e448a269c447081b1b44b4a426b80c6306c048803d27164fe432c8649265a11dc23a87d310de199c339874b076e09ac3248251082e18acb298c011e520b94952426b90de199c339874b076e1d3c3248251082e18ac4ec932309a650d4724840d04d64b2c2d48b6116d62d9c56e8b5b13d251149cf4b6197ee220e73891be8fa711dc43786670ce61d2c1db874f00c6306c048803d27164fe432c8649265a11d435b87d313b24e9426984b3081a0b940f8858f1106402c5b083111425402e35b900b285e27cc5c784eb24c1402e35b8bf720164ca67cb9311895646fa955d03f1fb60d0c8004883910640d47e384ab24c149ee1a78347242d276694b92c910de199c339874b0c922762720d5e7215519660318c1b0cb136f61fa82f0940f4b244ecd6931c811f4e60d938b10de11dc23a87d3096649ec17285e513b236f49558a0704e14aae7d080ff2411281e0da81b91f85276695289d9163229444f38a0713a549ee43787d305ae12ca3e9c86f252e192412884170d464e943e98e40a0332ba45c49645174136f681780ff1ead306e03184170116023c4378c1b0cce2c2a60dc477011e21bc60d96bb082e018c128955f0c924cb494b90191b7a1a8c95c927b26521b2c3428e2507021b7c1db52a59f42482425591f0a4f74efc315871f0e3a0c9434850e78e3a1a426dec08f10de11dc6de92b90036094420b8649093614bc3154dbd84a2105c3248dbd27494066047886f04a21cbc3368de72749306e047929710de0944031841728ae05d40318649265a006c073808f07f611dc08a8c1b027e126c95c86a29b07527c24c4cfda4be33f487390190c7a00dc6c14cfd807609743d1875719f9490e03193baa3d71e940a292c8a3b31d34a0d51b9a13642c42a28fdaa32714848abc1770f81448e01d9465084143b638f857ea1b3527c95d509f80c602427dfcfbf0a863f1a844c6450d8a116a831d58d290a55d2802d6d51b6d328e651925e9f2b1b1c1c24f3385224fe421b4edb86160c445014ed3ab8219ca757c5e50bc2163c2b64ea3a98e179274dc8b50bc13a562b195d49d1f105c223968a9d07137c5c44e71a3aa39b62558f969c7703a407184989c17435c17a91009bcf105c22381770afe36f6296862a9b3b47642558f9a9b2b3d7c25590829b1b3574824829f2111357615590d899a3482424e9202997f334465f4d2d8952455a375c0cf0dd501fe333807e99fb497c16690ec99eb0e545b74cd1893a12947dd4cbfa49a12ac7db4ca381fe3f12614c71f0e5e19ca607c6371b293006437929709664b6c9d24bf7856a0a9c85a4bc182e2588ca7b4a9f8c1e1d3c105943d0ce64e444cdc6652e692516049804105892196074866519451f06362857e8f6f140484742758cf20ce413a47a58da258ba37fd12306823fda354ccfd213d144602984130ea61d44288952e8d471edc9d246598016024218cc5550631185e2ca849a885713043c9440da0e212cc24b4365816e131424b43618b2a1252139c2f504e50c6e25a8d3886331a0c2c7853686270d0c1aa83591ff10bde17b834106a6463217bd01706764012169c277060d0b462de81f484df0ac4979426ba67e1ac202cc55f0d6d01561358e3b00aa0bac6c6405580aa02941358e3b01860fdc107821704de0fd46f382ef052634b4019805900b6)))) (q (q (ReplayFast.packedGroup 6 0x24bc00f84150022105c20c88ef07da424c8fd8f21240618dc02992f510290b8e4af892f07ba0b8c83d892301821a9c477822d13261d0c1684923925e257c171907b0b0a25bc1ee841508322a8c8de83f311de17844c9822d0e86264c16894fb018e22a2171c95f125e0b8c477898f082a10643538aa3237a248c2fe4aa3894612bc7db49238c6e257c49782e311de0acc148912303ca2426313853b0d6a40d2353c415083607840f3856913023cf46ae42e3803e004420c81af0d4e2f6417180d88d4f06bc1598291131e257c284892f0c4e007c008841b05c622a406c80fb1ece18dc891853b0d6a3efa171c19507ba257c497841905c6248ca7d8865131a2a8c4be87490b8e3b0433080e102f620f42528dee85c70b949fa42b3931e257c284892f083224243538311274222a49fa80e727664f6cb8f898d12de23bc11d83e11dfa0b8c09084d92b8a0acc5ec4efda1260aa4790498f92be24bc4c7893d07d6264a5eccf3b094a3b0a4c7c2eb082a106490182ed1029257e20a841702a5234e81a89808a8f1b1c2a34509925e189c011840b082a105c20c841b1dfe453c8b98efd22b2458c029802f11162f64148850920ca234c4af893d065a44840998317131e214c8bc862f25b9263e3da87512682028487b82df1f05234e2849065125e105420b8efd229e10648b1841b22e6008c46986930a8626042b39389268e078c2528f8291a724bc20a84171dfa24f477f8bd922f648140a4898f225e0e6c4695205925e105420b8efd1dfe2f643138ff311a6061c8978d6587561ac2284c92f1dfe105420b8efd17b20a448a7802f22b2014c20d91730c6e48148978d651fe6490c68989850a1245ec1a78543181d142620c9163083645cc3138023127a0cd4890832f077241ec2c3850922ee158c4c0524392be0e4c1c492f0a40b095c4978eff082a105c77e8bd90832458c20d91730c4e24f49028693248644841a08ff3131e257c18b907b0b0e545c8bb498f870e105c20d8d13075626144c793ab11a5490e31380232e660cb2902c93d083645cc20a914f002245ec2a1834306aa0d644c09121227e3fccabc856697b324245ec91df80224ac28edc63704b9473e8e883fd240545767e384a524b13cf620c841b094614f492848159e7a3e8231fc63f102940d620a841b053740d491d903f0a8a49a214ac29b052943262d6967089a3105c20c84f509a1427e0f2856ca113105c20c866509ee133a189c5010ce50bde18982f68f3705bc3cd9496a0f7106420d896f119a26227e5c627082a106c35885669f1b3e347e549a58de220fa47cc8f90b9e17244d248f991e6170447c50198baa33d2805c29126ed19b63368417083203cc26b4fcf8d8e1632799c213041607b2738c4150836363693292370a8649ba6aec4150836499491b854520751dce3a7877299eb068c6e849618b9616cc4d94193882e106c0b78171032507d607992b48327258468989a082d70d5483b409583ea05ac6c6826b2a0a105c04a87930c924a5c0c9817d2bca18ac6ae8cf510c909c61f68270963709c458d954099eb39dc24d40eba3b642bc1a3920e812b07d4acb816b04d63634a4f939b00c6115c67a820d04364c3416b8e71012a010c01e80eb0e9e4e6ca4f86711b064cd44b44e718c8a0fec339873b0a0a4cdc30585910afd36366a5949f1c2135760fa80989a5b34b41aa82f69a5b34b47ef833f1f9d34b619e835720f533f6252920499eb527c822830699471d0c9f34c1b8e76166c5bb48c1918217925fbd1bd1f8a129c92b416b83ea05ac04c4bc1898212625bbd5950a6d2dce1878b4c96971d3c9f249f5861e2d4a3e6c3f32759138627081e88da3064c1c1450389925bca270c1a1018905ae0b581f500c6025c0208043007e5794b4884e110de140c70883b7254621b4368823b2b8a0f7444c80c505e2018c22b8645208a17dcacb8499112219c439d930107a256e42f094c523791b4626c84991121140e0fa816b09c22dcc437826b09f6503c339871f0a061b442738b830ec7588456f46d183ea138427d826b0ce61c7c437850313ea0ed48ea4503870e43220c9c6450da2552a0b5c1f500c6025c02090bd22de5794b4884e110de01c4217841702d62dcc3b18e1108ae0edc31092a30326140c3a7943c832721b45cf8a8717122dbc3a382330bda038433086bd02de063c839878307ba1d7c42580c503261bb4afe4763ae762e7c54384fb074e08cca078bc115d22e845ca83ed076e57bc951816f16dd05ae0fa80632d221384437807116e62d4c5aa8a772e761d1c1d382331c220edc9518b4b0d7a05bc0b5818f20e61e0c3e68763067e2d225b9c1f500c6025c02084e110de0edc14d4b6183525cf25accadf0f1e2dca54fc22f0b624c5a541c0e909f6048a4fac3b723bd20fe2e4822f02050a6e6ae829b1b191ef62c886fa8bfb42942528f6689c3018c0fa84e1239e13ec08b806303ea115c310874b1c2242244379597012e45bc020858d2a3217f439d46a98b8a16fc5c945fd875a1e9419783cd078e0bc2270c1f50e9619cc135c6652171080e10186a8848309049f641f588ee09ac0fa874b0ce6199403195eb2e6a134c1d641f7882e111c3de87c083eb07dc4fa94fb04d607d47998253049e245448988c9122e0bc41ee9649120107de4fa94fb04d607d47998071085e) (q (ReplayFast.packedGroup 6 0x105402d923b073e426c0c9801f0482158c4a34241882a091c22e817b00320044b4e901d04821e84b0c95008483106c20a9231026619f420c9225082e487c205881b0a2e10d43a880ab014209020f3c48b23e1016e20d841524620e7c099909b0832489420b921f003e102c31a83430866407402d91bf091e079c12d448f88361054918867d0f4e2134246923880b7105420c9225082e487c22e817b0032102c0089407012643a402d9239091e11947d581172455123e12384d0873f105484d841b246210649128417243e064c00f840b231e0e7c91d8433203a123c1aa91f103ca1422247c4150816007c20b921f0832489420d92312136463c1cf923b086618d412381930c4e008c196832f1a2623344a5894f086a143c2478fab09a300cc050878c891f1054011901d0022078c0b144338cee18d412380371ade04bc3d087ab1036145c28c8433086a1e742478750873f10540c9951b203a426c00f845d02f6189c01180190022105c20d832d065e344c963839f069a46fc1d58096873f106c20c88cd07721a4c20a9231244a105c90f894f12961434219843112820e7c8f883f3211216221cfc41b082a48c40978419244a0e7c318923889170ff48a7439f848e36cc132824184823eaa0c9c01f08ba05ec00c80110326024a120c2e72215064e0c98023082a004420c841b048248949188587073e122c2b4816301aa222a245c4190836268c6e88cf50b3e26a4104871d0c1623e21cfc41b082a48c401180110a7615040b3901c848305ec20a84191116128c25481172499079e153914e8327007c22e817b082a105c20c92372492117c92e8193022e222a0c9c17b00320044049401f82f6189c011841500221064245801f0326079c120839f246e495424e925d022e0bbc909834706760d4c8f0919f20764ddc196816707563f2a1cfc0d519ea0e7c2e285ad13650e7e67a839f117216e4462439f848233d44b0839f27ca1acc38f874d0ed65a5c4d389a9221e26821cfc9bb0b7226c2120ccf5129e09042dc895a8483189c20a92370aa214ec35a8e7083cf064c060801f02f601c42d481e303ce24f406a889d04820e7c4a985d91212251a1cfc4eb047251fa120c0df09a22504336891a83cf064c00f81e30916189c20a81e706a6239c80e86370d6a14ec311912283cf064c00f81e70b5205ec20a892f23e2045c80588148327007c24584150832222c0c985a909b2090447781e503be1f342fc84fd073e254c4ad89390476534a2fcc5a9132625bc3a1942110fe21149cf898d0bb21acc469439f882a1064445819309b216a427e8501073e22f4462823b0bf10e7e0c984150832222c477850109fa0b9426c85a902f601c420b841b046e0e7c98693d9043615f43ca89bb2b9a0e6c46f47958bf226b44bb950912ce09dc9bb45f9ab9a0d3c3ca439f846e105420c839f0e8617e449594d3123d17e618780dd1b760d34085439f937624cc187937e8483105420c888b0b52064c245817b00e2189c1ee82f1073e0d541ef83eb06a609044bd89930d6a158c16b85011fe624cc18788c4873f136449e895b09fa14041f1874312a6227449c85f905ae210cb74891a8483105420c915d2475007e01184150022106c12087bb003d064e20a841902d332fc4b4922509423eaa00fc241091605ec011801f002205a481a8947130223cc473883f0182036404788d7121a064c0a7839f13521744a1948e786aa0d4c81f483f882a1064445841b07d223bc1fa88cd0bc5090631386b502f6007c20a8011083620fc2b488e71246036408b892f0c4e106420d86b1048217844668270925f105420c8cd123e1248e4778415082e106420d8c5304e2233423d84fd0bc123be20a841927d109c61388b1a91cf106c20a883f0ad2105c47388ef09fa11ea477c17b00320044a7d809291cf106420d88a98bc223341fa488ba37a2a8c91284a71f5520fe011801102c51eee0b1856c8ed7105420d85d90acd1ace31386a78d6253a435a458991ce256c4a789530b121aca311c29106a60d1c00c86231e52403c1468fe3053240f2268c0dd01c2227426889408a131054008918f2aee4072245c41b0832429420a909b02f6128c252849d21663d9c855811705ce122c82b8fdb237200e435393410f761fc428484208d4f10648528415213612947b382e720ae0bbc849862700460ee41dd832f20ed122e00f80110915142631790b485c7495c159c4a51f8905ee20a841702a624bc17188a90a1223bc35380c1056641ec0ca94fb131a1d242e383e102f50ace49782e3115210541598419244a105c3b546a7925e142447782e3115210541598417083248947d595bb09421a9c3b5c4872a2225f2353c419083641ec4c485a70dda264c1f394fb107e2632284c92f05c622a4445841505663cb420b921f00a6106c9188419244a102c0d780d52e3e3eacae480e90052129c050857d12fa48dc0648985090e1dac4c487510bae142c4c042e3882a0acc7968419244a1424497801f002203dc08080fb24563eac06c82e30cda532a171c97d0a0a121c80c898885670b8c1598291131e257c49789930d4e248c83d898907c633d42d488149247257c49789930d4e0b8c1598291131e16e440a83eb1279205620a84190836424c9019211242618dc40a81e32246151480a46a785c60acc148898f12be) (ReplayFast.packedGroup 6 0x4494d495b80224a7a4a9c0112525009600880248c570044315494f87da36dc4a5d4790e11251e0b8960c92871a2c2c885389283374c82c493d849e094421b47018cf21c020bdc21702f524e63a18432926709541288f9491d308bc4744409846e1022171c5b905c512c63a184b0804700fc011493187ba34b2430c3ed10c124be0618e66849b0a84126492b8be6407a1f8c03b07e124a62808ffa924f0c34aa848df8e8e237a469c62911a522e631488b8902b069440a49258076476a298c68b0a610b4e33382d2924700cc42e491f8c6e336a48ec23b165d19ee2f7867a834f069ca4d491b809a109a48cc11f1bc1243608f8e529213047c6dc48fb823e362247cc11f1cfd23d608f8e9091e70044179837b2745028e2f480a291df0f9c49248e98e8237b2471c6212ca5237e1d3970a91af08cc57a48d38d965642463c3ef2d55231627595928eb311a43ac48bd874e57ba132c24b04c922e636592de9103591c78847e3896657ca3bac3a12bd91dc613483dd0ee226e44cc8aef135d1dc613486290042093c007895529721a9c0f2842d0a6e45d46dd8d57128635ea14bc29701223bc2074c0e925651c3e11b87710eea1efc3f193650e1e1026187840890ff0084007816290f321fc2e4887890ff23d42d788f690f316f44d742d1a1aa43fc17a912c84d309a46b58021001e0b444ac887911fa0fa40b188dd029e235a43cc95913c603041bd870d01aa25e446183df061e231443c91450d4e26e2168c2d10e1a22041f5887e9103278c16880d50e1a06bc3a18387018222e443c88bd0de21c0c44087e7118e4cca45ec9e301aa1c340d780c106f6228c1879447228a1a9c45e487990f20dec12a824f04a2094c46f48b986f624dc44d80dd061e08dc65e947b09b213ac4a694d712a10b463a1838713c6030446988b9045a0b44471894d0c4e536c49b48e390f2093c129837b04aa094444b88dfa5020d0c82a82f52095225e3a1889691af0dec12882531fd63f9417a8fe09173234c43c8743070e278c47288b9075623a44638317266623ac3ef8627109e4e5c47a48b991ca0dec314825104a61ac445c88fa91a70fac1f688e491971d3c98148c7846e08cc44780d5118d006612a82510756006245cc69b228a439417a910890f30dec12a825104a643ec88c82f5219d0d9e08f8e3484d309a41bd824f04a20d9c185887913c60354ad68f6e90f322e41b3c26906f60bcc12a825104a6245c48288cb0e86234c47f8895218a373c87a911901ba08dc43c82f9077a1f943ee82072a1a05b41b386b9070a240a469c9e301821d0c06a88e1045a536a45ec8bd12e922e6127825111723caa465c91707c62412462c74906f6035446184eb288d22f647580d509d6228a1c5c7e510265242134c38b122e22f44b5825504a60f4c0d088fd06f609a41858251218a0fa44ac438b84aa094c1e981a1071623141f588e4918b0fb41c5c37b118a0e2c13488ca918b095412983d303420f5437688bd0c4e0dec4b1890311d20c2c11685bd28ed0e2e12888bd119623141c583ad21a1232e12a825307a60684313891111c21d0c11682d0918b095412983d303422394129825507aa1bb41bd85d1061608b4a3b48bd84aa094412983d507a61c9cb0d48b9802e003c048489d9156031c47846a78c521a9a43fc95907c624da43cc3e328390dee1bd882984a2094c986439f803a003c27e84f7085212646e2437b849e094c1bd88e3045a0e7c498874307da0bc416880c1124e189ca6d891c85a3093c12982f101820b421cfc37b1262238c48c83f5073e189c493437b905224a41bd85a9169520a61bd85c512610dee386891d126224643a1882906f61f7a41fc6f128ed0e7e0cb85bd073e232a414d4b711951c3612a825307e6007a313c1ad0c4d1c2e11f85d903d51c26385870d0e1112f6218880b105212f438b95d0902b0c841ed47bb8cde19c471247b9990e2c942de8c808f2b199c6a9478d8c6e18bc834476b8d86192a382d30918311c061a195208b6f16dc2e785c3196d0c7618e939c8d6719949e9466d9f3e482c0db90128c4f095412986f907b5188e31183eb07d22cea311cc3307da2c1a2fcc1871dfd162600886ad26ad161e31984208a3711a48db4517a86a085443c450f8cc25b4a286c74b0dc114263a48a2c89a33c3c2308f16891f118c23791ca89171d2c371445f8d8e0e0a21ad1d31f3110ce25893c9273d106e26e90c8883308d4ae9441784760e74413441587d60e74939440b846a5b8a1ddc66128d904163b88104848319f412043318c620cc21cfc3ed262a525a18fc7430e010b8e243933a83cf1bbc3a1870482f7086439d40238ac6059a00cc6c706fd004600c82eb082a004400c817b00460b040f391be8023004420c82e324060bac00c42e3802200640bd841907ba1f5c8e79162848304cc1dd831f0f724d02008c4a50021008e8ef8018803f06841e94011803200449588019003e0bac1768fa0803f007c00c83fd05da3e0a00fc01902f60b047cb82ed003305ec008801f08ba00640498023082a105c20c824108be1184b39811705c509060118417003e05ec20a84192482492c2359673022e12947d84193ace6117c235924a80b717ac2f4851a8047016c29d8909004600440b3405b882a426c0c9839f00b648ec120833b068247c474a901c8483))) (q (ReplayFast.packedGroup 6 0x7161bd82f30389080e18b942b0e960064332824f04a23cac33984d909ee244c18b824f04a23cac44a826907ba080c4e643178032093c12884170e9610f41cf42fd86f60954127825105fa0c5c17a904921b60d0c8664417ae4a105c00c826907ba095412782510d4210f4163873d0e3e1d3c0389583152a05b429b907311b514de13483dd20e621a446e443d8cca10c62798672882f0e1c6b543bf88b23c9a014c4eb00510c5e12a824f04a643e482983432205047e12a824f04a2047a03bc4b522f601dc03d834306b218d48608fe702c6059c0f0853b1eee03f488f825d0cb21e8488d8753087a4a9c88e418384aa093c0c142fd84aa093c89a905b0686445a171c2e3077e0bf41bd8317061622521dfc2fd05c60c5c10142fd8c520bf435883178032199420b93d309e60efa17ec93d112a1a4c13483dd122e1d0ca0e87df109e1c0c37786f11222189c48242e38c521ac20c1cedd1e0a3bd208fd0c1208e0d0c86540198306047c1bd830f0032136413486290042003c17e94b929ae2554353842d062e14dc0f291748307047c1bd830f05c6060c00c8021001e37d426f889d11aa058c0a78f4e862f137c4ca42e3823e0b8c00c42fd89be13ac4cc4183823e060c00c42e389be23c20fec5bd04d20f746e4418389be24fa08fc8ab0032137445d874f023e1c3445188c31156006426c860d01f222da08fc893045a07f444988c30e860dec45580e10032047c13483dd09ba22ec44782fd115e174c45b82e3032e20d441c88110f2e1f9c3c596bd0306101217ec5a91126230c29d81510bc6189c47788a283fb22ac00c84d909ba577c45d40738a3a15f200ecff71fce0d0c7e6401984d20f741bd801d003201cc0fe82fd12ea23dc313822b135e26e4377830f10f251da17ec2fd04d20f741bd830f0b8e4fca17ec26907ba0dec475862711fa21e418793f283fb01cc00c801d112622ec4518627116e16c40cb826907ba230c44d87492b9e53cc1a88a9e80e70ee400c83f504d100660fe801d04d20f7400c89cd1175006600c83171371006637e801904d20f74014c5c527e5006613483dd06f6093c12889990e86511ca0e87e50fba1ddc40987bf0fd24c1417e80291102094412a89650f4a26ac218837b0cc2223412289130c7e00643d989b50ece39ac03989508dfb09a41ee837b062e26643a1941d0fca1f743bb87bf0fd2249c0388913082f093c12882c6862f09a41ee89cc83fb00741bd830f04d20dec12a825111760c2c1f988951146230c44d86f103fa22843d28019116622fc34d841683fb09a41ee837b07120c5c0fe92728d43005c1278251001e1bf20e2c30b11fd007600e81c484070dec179830d11fd07160e2889b040624ec44d88e5002e003c04988cf00f637d4afb420391ca25643a784fd04061a8403e873f04d20f741bd80c7288d1a8627e874f1da5080e4ac837b0c521ad430385d3018e25341878860838b1d3c31480170c4a071435886b5040613f430385550abe2b3c22d847a840718a40e286b50d261d3c1348255002e1894129800f08ae080c30392bf0b52157c1fa820901263c9c1ed899111a21bb474f439f877e0b1a101c6290d6a080c2e9839e8963031c430439f873e0efe00b800f01250e7e13483dd06f60bcc1278251058e3cac48b88ff11c22444116947a8407003c6fa837b05e6005c127825101261dc41cf41c584aa005c1278625001e21fc83a84fd1bea10a422b82031fae07147ee8461114e264447685d1018e3e320e2c24f04aa21fc00b862520ea13f422b8fd7001e10a41018df5038a3f7423088a712fe264447686a12d45071612a824f0b52005c31284571fae003c214820304d20f741bd8629004215b42e98539077e50c406e8093038a118c4c388ed12ba23442f4819704561e6a1dfc37b112622ac46188b710120b8a00ec269001e1a9c3a7801d11360efc27e8429114e576425847719e560b1c47f44b184aa093c101841f260622ba1dfc26904aa093c1df8954803b0dec3a78269061e12c4801801d093217dc4b894d70ee125c600b8625001e13f4214845715fa2642258c37b061e08dc00e849904d20fcc1ee8743288e507406087e50fbe204c4278973127e25c43a1826907ba596425889950b520e7ca5c497384d20fcc1bd94910e8609a41ee86f3094e5084a3b89730dda31fa292c52502be15a2035c06b204d2c6e13393f10c8d2c2e84b834520dd2bd6078802495df1b0428641bd847206f2551c39b260d123606b80cf12b5096e43792b90f25056e1558631005a014c080936919d1001631a834f055e1234a8f825a80030004002815a8a3304bc28c43c987920fd2466d313119928b612393a8820b037c0b8807b097a041232bc5d30c16082ca544655809604ec2ad81668c23195c30886548c831904a4549e38a4e1a140a34871873a21c4a874011802232c24ddc01127ad0436008810c888b004422241b1802206c24d9c011261d26c60088d5a90fb004443e438f80220e3a4d6c011287926a60089440934f00449f146c180221b024d1c01128b52686008942693270044af8498f802252824c6c0112e31262600896a6930b004490e498180222c2a4bec01129d525ee008935692f300449ee49778022515a4b7c011272525ae008929892cf0044972496380224c6a0f9c01103e52586008929c92bf) (q (ReplayFast.packedGroup 6 0x794977958885f70bec75983591b210bee2188d91073e0ef416a8ea70dfa3ab4abf93f10d0a1a5c32d858b2aa656043eb92c70d6a16c436a853b0d4e339c66c862f053e0bea353cead054a1a9a37ec2f91c1d196e21882d51d4e0be422e865b0abe246c35a86851ae9196e218839f1b2239843eb870d1d5910c675684310dfa196c730870d88de33e232dc65b1cc110c62188e610dfb0b5475382f90abe1ad43428e0e88633ab420e865b08ba562c218465ba7e23ab414c858b05aa3a9cac08e990a8a19622c5c3bd05aa3a9caa98d6085f70bec21043bd8b160ef416a8ea70dfa158c71f865b1b211bf617c82d51d4e1bf43868d071ac2383cb688d308e1b0d4c71f46fd877a364232dc3531ac1189e16a8ea70abe39822c5ceb31c7e0ef41aa8d90877b0be416a8ea7077a162cac08ec91c29162e1de839f05f20b54753858b1c2a38243eb8cdd1d5a4fc431394cf1c01189e152957f2b620be43138d468b171cac10c82e107b238fc1de82d51d4e17c42fa95850e1a196c37e804d092a38ac746858b1a011bf6ac280310cb63ab4ad886fd1d42371c6808e692702104c097824b013e0b8c9f588728e1b1cac10c82e107b20ef437e82ed1a751bf61cf86851fde0cac0068d652561189e3178545087f11bc21f88728c3f533c673458b836a00c40508ea1025e104c1cf82e30b160aec6d18df70492331a2c5d33d094a39a21ded58506ae189c68d82df1b56092c2f885f32b62187c713958506ae189c68d8e39025e19dc2098ead0c5a55fc1de879d0cb6338401582e3000e02ac2c58e328cb71f5c1cf46278be217cc1cf95b10c3e389cac283571c7204bc33b84131d5a18b4abf803105c236ac125809f077a1e643ae82e30fae33821dec5f10bea196c1de461f85f237ec1ab8d4685f30be419f833d0676187c6b495b11b35187e16a8ea70bde17c4ac28d611a0e158c6ef8d0a85f30be471f439f8c3e0e7a17cc627062a0bac17c46a78d4e18bc73046a79cc21a86abf846f087e32d4439469785aa533c753467581f61eb42528cc28c4f38fc3138d608cbf002461b462785aa3a9caa9862706863aca313d5b11b21187e30f958506a20d2431393f105d6391a313c3870e62087c13383830e461ba4948461f8c4e187a329c03f2aed189e329838705aa3a9c31385631ac1194e1a68d908c4f1c8c39886e90d6d187e759834f1b2118761a28e7c8b6316c401c802f199516c66a7802b19cd15de1cc839b14fd14de01f81628a2316bc573448988aa192a218d5971ce910662f985f1025204bc2998ea0882f08ec35d8870877b1254719439f8446087c10882191c410c5e0b88418862708d41d0882685f3383c1a08d9085c70144029941285ab187416a84a3094e127c75685ef0bea0b8c68f8e550a0a0be41768d7e85f3375c08b8ce701ee0be41738db085f300b441b826f0f420be4a0942e38bde17d49618d271d6a141216ac7350e460c4c22e84a3094e104439c87350e561c8c39894151d5a55fc18b862105aa11e423b8d1f1bae192c1768b1b1afe0b9c1718e69048e0aac6d886510cb6214c42d879f0f5619dc6b78e5b1cba358216acead1a620bb416a95991ae60adc66742d59d5a55fc22e87390e6a1cac391873105aa375c66c8d7308e6091c318802d05ce192c6ed86511b4e2c6c1cf885310b602ac6fb85110f5638dc1de8de485ab3ab422e87350e620b54a0982670c9611cc1738ce71afe36c431882f50f0d0b563108ead2afe104439c87350e561c8c398842f0c962c6c171865110a6216c3da87ab082e333c680824705ce334c32d80ab0f3e0b546b78679077235844198cdc882f3ab4abf82e30ca2216c3d58ead25d236421ded1891ac10c5e25383171a610e7e20882470c6219442448852862f5054756957f002e1174251841105da0c5c23c8dd71afe0b9c1238631055636c4328865b0eae187c33a862a862f005c31582e70cea3ab4abf841105da3704125865b1b220c5c67c40198032310218bc63129b24ba217ecba10d362e7a17cc7c71db10b8e31686311b350b3e2e28bee852f204c3e8410584620412101c6bf1886080c2bb867d0f5e370a122c5c52611081e1f683e314d9080e35f939483fb0f8c98341c580164d620c1c03d228104c63a185d1018e235a08fc5c52b9d042e187831116a501e6437943080ef251404c40298b8a16e461c4019961216f461c401780ee256400c837b03060c34148826907ba094411b8743283a1f943ee8029126e005c1af83ad0ca5005e03b895900320dec0c1830d01ba0a4412a801704a2003c49a87a5129217ac085811f05f2543435c838502da081c04888cf077a01e477a411f80320dec0c1830d0522005c1278253001e0a5c828410b84a2095449a87a5129217ac3df895911120dec06e8629048a094c85f90c126ca0b3c1de865f0ebe05b4098893300fa1ac4865867910461a5c3e440298c4e1c344a681fd11c9006603b895900320dec1878182803301dc44d811f003200a4332837b01ba093c1288673058e35ac39e874f00e20e1c085807709d62542014c019030613dc03b826907ba00a44a8418380ee226a08fc90100ef080c18b801905c609a412a8021002e093c128800f012207140c1811f112a232448a807707420edc82d411f823e0a841db82fc838b0c5c0e24203803219943a584310405) (ReplayFast.packedGroup 6 0x398c366862a8eeb3074560877518911cd648b8a0e84eb48ec8df918f247209d487446dba5561cd436d90b6926f111c325493581fe3e5a3edc9050a02090a0dec239037a1c4c3ed4927989e3b0a48dc36b1909245e4ed8a3b138a5cac51c49159866047c617491188fe120c27993a4920b1d3c27e867291ff2ce46549621195923f64d996ca91e315142a78fc091df3d447ad85431ea923b65a385c1168523ae2a7854d246d1b3e30e84568d971b3c365862a91cb072c2ee48e185e60dec33588dd888a570246dc6dd0dbe056246bd0b52136118485048d5803605fa468c92f0d61233e4e18a1529de2862369c15907b60b8c36948c794ca298446389e49193585c50948c3816a03d245fc95312fa02fa45dccdf1b521eb472148b79a9a4234906846123f122ce4ad91a6915f09a44c983d8915700bc317961288cf119c79288af1e3d119e45591ff08ce4832455c8ab115f11942388f1c915711a48fc48a79f8a5b947d548a39dce3e6a450c9c1235d09d636b862d04e922761608482913756ecadc48959f3e03fc07d8f1e9127099c06182e30c55223e9d2847e911b00544d44889842a220610681ec90ff07740e8814290f34c042ed4863888a10b2430c79f1fb120b6416944a907705fc0a14839a36a0d6480347718ee2483a41bc00d0ec920d61b7955c904f0d4484b4823a95e0f62408c74b2bd619ca404c225051d1fce360858c8fdf038c3e8c1390049065e0cb86ef18191bfe37f89408f931564a9b47bf8f7e1f244e1815713791f260a8815513ad1efe4e48a13029e277a3ddc34d06a241aa3d9c87d0b45048e107822102451ebe4d9859e8f3f0d341a890ae8f3b0fd406247998616281237fc3590dfd1e5e1878a328f23280418589ee8ee30d64809476786b2485a3b2c2e306591d7e4d985a48ebb26cc055473ba0ca3fcc1a091208e734beca068e268e6b4aac1ac834123451cc61a0834d230d1cae81790ab06824662391c1a500491c362ac84248dfb3df48a584a122911b9652590b917fd1a9e96189e08d4305d40a344ed89da142234bc5d712bd1a1e00d81ab259e169a17bc2f716163f4a034c6712d7501960348065028519e60a2868f1a2919d623782b1181d196ea7181750a71161e2a7883b2672161a323c5632a7119062bf817702cd18fe01f82188c6718cc31f90390a92406a31fc53d0a7e408a319ca912085189e1ac916680d7050c4d38218809b0134035461f809a45020c1c04d0305187602686408beb01343dd45f3809a31da2f8c04d13b117be0268c1a8bbf01345bb45dd809a34f20e0c04d038116c60268c4a8b170134ac3443f809a567a218c04d2de910660269594877b0134712439f809a525217dc04d0f210be6026927881cb013407242e3809a523216ac04d296504fe026813e854701344bc4273809a4ef2126c04d27fd09260269374844b01343234223809a2aba10fc04d12cd086602692bc842301349564159809a1cea0a1c04d0449049e1c38f392b523c0a055c04d2b2a570a051c04d03924af2040c6210d0e0e14ac19366809b056402684ab015501362fa85f3009a020422e8e1102b2107473a958b1d5902060ac804d05f2088c10f82110432092474984771cea3ab4abf862f01023a640938b710a8a06cc3f587ed0f8e1d5c05193f1049a36443eb8e2105464d741cb863e8147028c759412785aa3a9c6b08d072b0a34c46c881e304e5028e0ac854303661fcc3c082e2810309240268e931d5a11dc73a815900e20be416a8ea70bde17cc2f885072b02550c7648eb31ac2383c01c854f0366020433c87eb0fe61fbc43181270f02213436b80a329fe20ec0a1816f045232bc975818e84933a4c1248d31073e0562171c1590072052420e82f905aa3a9c2f785f10a0e4b342b685de8103056416a8ea72b023b2475980811c1d09ce0ac82f905aa3a9c2f785f10bba14ec2a8424d82b20be414c8c0e8493265c02641599cc2563c960804c829b06d462f40ab829a34c2026ce9d19f201346c880ab1d5905362f885f5093a361a055c2f92afe0ac4717863119d90206319861c809b020402682f90e461cc4372807d299a3ab2040cead009a56140558627009a561405582d51d4e0204a678e1c81030134ac280ab049a092416a8ea72b0202049bd8e5a810305341529585030e0b8c01580810eca1df417c82d51d4e17bc2f8812f0bbe0562126c45d12363982124c04d2b0a02ac16a861f1d4d02ae0a682d51d4e560467c8223043e084410c8e211d320934b77404d877a0aec7568da12afe01343178deb04920b5475380ab2b020ef41489585057636840268deb1d5a088c39a830705f217c41398cf30a8a307c6168bad05ea334c8b2848719dd09ce16a8ea72b0218bc35040ab877a0a44ac282bb1b4201346f58ead0c5e00e4abf827319f20b8c17d854f083219d46958e1305be3a340558dc684e70ef415d8da1009a37ac756862f2afe092629d82fb19f101362188deb009a0b846e0404d99f20ef415d8da1009a3ab4abf958505220b5475385f10bea00ac1718495085a154c7438e99025e02ae2088249015609ca218c2ed1bae339c11182f9042217c42fa811d1a3e03ec24a8a171422121c72743bda67a39841768d31073f17d42f8849529e10be617c82eb07790bee14f843e85f30be470782fb1ac204e41de82d51d4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xafc04189832a8a264427d92bb0cde046c08984d9273601c43a582690d821b843498387018a006c05c8023047620ec495862b0c96015447481430dda1bec0b685790b4216a42fd8d5b10824bdc1034a9584e2573a41dc0551075008e66e80232b712646178874b04d21b0437085f70d6652bcad7801125761ab434185a70bb62ac24c1c50128b116be17785af076125b643a895d8b2602242b8856d1d5e3a8c45f4875a97a4c1a2d7c5af070e21d249dc5c51ab921d643a81208b5f0eb41c385af10eb13641ee95cc8b5f023c2fb93d3185252bcad796bb0d4e09ac17285af04aa2a541ed81930b0225744b6893b130654244c845af85ca023c9e9826b0cc65aecad781230d660224041874b135a1a9ca578c290e960f742fb86e1032611149a283f5047a4d7c43a8e3b0bb65c1c2fb967519521d0493985af28e92bc62d494c51c6252f2219c5f709ce3b7a1ddd6750e8210ccb10823b162e2bc458983bb16292c3e5898b2906d62c3a6b9c0b905b935a60108de68a9f48f42a792330c6535961e682f09ac315a409f8d4894eb29d42b84c5196060fb460e4ad394021e72564c5e50b2215b21f0d219212a1c648fe420795822ae456495e307c2081a558c2f12576222a244c6c10e96056437083bd0d6a18ac37d94a90911063e55882350bf621043c2818f02de05c46284ab195922b045698a9b0a1e2ac26aec74127965a0a6adc74129ea17fa677cd452719331e46e934e939333bc91389c890eb21d46634d5784ee4e6a6a9d1e3239231c423492c11e251ec617a87b09a9f0e9cb3d49178236044c0a148e9922e056237fc1490dfd0f9e1f388e8997f0fac43445dd9986222a0dfc0830112269c0a1874b0d6a1b84b2a8727197e05fc2ee813f037e27026a6c1b904bd351e32894851249088e12887270d96088a69ec0bb092d34ee7a390b3055245da698d13d220a480486f9091241e49148094d2d856e0aac7714d2b878e10fa08ed27f224a1eec7f540d1847a09a4068811123d1034608e814301a2269a3c1c1a30f05349e29485da9a3f16442ed4d1b8a022042685c3b5225d341e43c93628f0705ec0d086fa897b05c40c784bd0f0533b676684068da321bc368417982f21b2c3254299a3c642147cb90d70c624b8c31e829919d934062ca85da844b030c1124453a34e21bca71845299f31114212407980f21e9267ac995287614ca679c7430e0651e4a5b4cefa45a489c7d64ce9a1a60a947864ce786460eb225bc4b7227533865c18b7f0b922b7a66ec26903de07c401f89a699b721f42d04cd9a12a3c8c1589218835318840d48599004a069499b4cd3842602fc4b04cd18b5a171c5734ccf95ba29e403e89412dc22d9a5a4c5c51691302629a829a980b302460594e1180906ae0be91a706ea1daa0d4c1ab03521bea665c3f912c200940a181410709331e0128499034d32fe24c8cbf11ab23540a14cc3a9f6178265fc87d102d32f62e48b1e996b1d049e64cb1895a127c2548fa48b2715c42b681d30b26178241dc249107532a664084dd18d9049e09394d498ef2d745bf8a7f170259245c14c53877a1aba5a4c5d115d111965ad8b5f16ce2d2420d8b64832759cc0c9921f08ca48e22c5c58b2b8e18aa627c0391e990e961cc83a500f93136021963a98971b343254c498c5624de36689369737178484f85da97172e2ca708b9a970b460c8eb84ab1f312a065408b8b2d4a2e1245ec1711179311e333904e988b3de489684ab224d1bf637e8f81229612948b04c3787ee050a2d5c5ab16812f2e5e58c3708e211b48e14c379e1a11ac78b4c1fa7be57944b08dfc82f30fe431586cb05c605e24dac74b0dc21ccc60f43cb87ee0f2c4da4c1f8e961b84b2a8727073d306e3d287932861303653c839d15112ffe5b58a8b07422e8a5f7d1431df20a948624bd992c20b525b6cb6d1706047c5bf449da0ba450c77c82b109392dde82e914305623be253ac9430ad9081e1038a7492535574494908e893b41748a18ef925e644e21cad13d226e127489d439387262afc1ca8aac96e345e4235914e968f28a403e47b9a98a1ee2458c99511610e4e1c983a7188d2cbeae3828e954f3284a488bf28dfb1bf4255849d1efd27ae5538393074e311c26d8c4c92c7093c0248e5702be25f4ada48618112020c4c780bf12c51e7e6148380875321843cf834f20650e5e1d4839713d52c6e36583809617275403d8ade95f327ec03d8b808e6b1cd451b4ac5a94a0592557ca150d36296254fc6cb07092a5ead28de724ed148e29185e0952301540ac4a6d927a0f6a525ca9729222b12519c0b309ad28161de84190ad9061e0c392c48ebb1d740ac4a0187ee24f40ac49e18dee0f6a4ecc6c10dc127368f1846b237d272624e8fb89383263c0f549b5828626ae09e8764932f264c4ad8142932b1be4774495580aa25524c3c5f50d6925fe0ef888a92f30ef435848d5802623524bac41926d9246e62b8c45123630624b9c20f044204724b8d40b2749259ea628af90ba22fca4afc727078e0e1217dc22505f5256608c811102852556365815892a31c9c1e38380911b004c446476397061d8c5bf494d875a57aa4a4c66705e60dec1fd874b0d8205624a2c09508f525065768a8b17465b7c5d0493f8a9618ca2a7c6330a9e48f249ec6f70c552236004888c8eeb321c3ba8c88922f) (ReplayFast.packedGroup 6 0x2d249838869173d26e622e890b110f11d431dcf97239244bc8f190850c76418a144c74b0d822802137c02301ee1b1414480d5152a0bb41fa886d024e26e4138907d23663c2c318826f23564a5c868888708e25732553d1b3224a0adc7854a9585120354362802301ee0bbc17682e727ea544c14a827110da243e87e90d1224a1ec404a91aa85130a2401186c510da2a54175932b1136243a54ac2890046048428084fb09b256ec362886d024e2a041ee827105e256e495d92ff14950a26362886d05112a0643695cd13710a26011828907ea243a538d06d00fa09c44504289847a2a0c01182892a8a579424c8a4b9f2e4b848df4289847a2a0c9fc80710d8a008c280808518525aec9af94230512038c14a80c513720f7448584750b022a0426e91d4949344bc04a8d5285334b0414c4913a1463b1a487c271235d242e23d80951889241e5c291c08533008c436912f0532025463846c59492143e3a580232bd616343f986730d8a0944127837b09f60a5448989071206242c287890e9493008c68d48d991b22c0a4e0c5cd0ba232aa4dccb6f17422d9c5cf836b16e925ce217955d1e562e845c48b5315d24014982492982a62c94116892892cb30ec1ec4929990e315c592874329b5239667383d491b32c3c5934861983a300c60880f9182d203e2e88233846620361f581228f132aa46208c0b04661a5e1f181228b17321c55e8b25194630622bccad9156a1bc4091416f8652465419540e181c229c2091c7431491038656c8aa918622b2a05ccc871832321434d8990804702e41d6816f00460ec43a582690d821b8434980e101aa53ec1c382ed05ce0b1c9fa89290af24b0c0a9899081c30354a7d8387011e045c96193d3132209ac0c9402382de0ec43a583ad04d21b04370802301c25724add897302421e24349898329f602e41c394090bea261c4c888db0c56048c170899f2e462c646e583d30bc24bf472b85688247264426c826905e20b1c3c9827b0b16048c1e681530d2e4bfc79487c1a02a424c1a0918a82470b7470c815281c356ec4b98121047a56e40f78563130d008e1d6816f07621e243a582690d821b84349898329f602e41c382c1057e020c04482f12736551438180231322048c26c811b022619bc3e080550bea18fc2f9862b0ed610bc58c970f0d260ec41c3814311b605b437680e1097e315456c8c67168a053cb0340e181c22c22091d4af02461b3c0c9478989f61aca011c269047a0e3c011815f0272006c0fc80c48e07264c6b94697984a2ff45d98abb186905be17783b1075a1d2c0b7812109f61364ae495bb12e6260c1ee94fb01720e1c17282eb28124fd4163825104ce24a436089d9125e52ec0ac86930d6a1bb40c4970f132212fc62a8ca117e62aec65944bf8e863b34999418987e65c7c37d86970bae0584950416fa9f602e4038818911b225944dc816f11b20f741c3960e831306241d841bf96a23f0c92e84ab246d062602a874b075a1b0437082bf0172020c54a84fb0236044c33787c107ea06fc2ae814905ca1364349939b00e2260c1ee94fb070e056424488e50dda05b4430857b090a10bc0c484bf18aa319c4078aa6897f33cc3a18a4b101a1c0a0c4caa9184a2ecc11981890f1212fa3e0c6c10e96260c9808a01092a1dac3e08e10837f02e41d68083152a046c1f989c100aa19bc089811b09f61d2c36086e129f605642fa86fb0bae06fa54ac74b0d821b84349898307ba53eca5786b3135a048cad786a705ca1b3c9a28193190e2af460c8c570de233ca48dc91b190d278e5b38ba107de2ba24cbcc87164a30646188c749323321c59285d1129d03865548c251766302c11485ed01c24c140ca8c2692571adc4f186b08b3316642f049218c4624523e0c08907ee2d844cb43e187c23c8a08cc5f7023116be0a985f70bc253147a39237249222ac93645798a021204aae82c68777256c2bf4207958207f455941198bc25314088d26d216649241378f4681730ec405c80d3019a03541d6874b0b5e09a436086e10bee0e1c17682e7040e0b1c1338929018653441dd93431b96004435a85e10a02044408c8429043235821ddc0b9075a0bb41c385af040e0b1c4949511262609a436080d3019a534413380c305ce4fd406a874b0dc2063c26c85f50c560a0454a8af112ed063ea8882690bee120435380110d5a1794a5e818e840f0b9c9fa80cd01aa09a42fb808f022e0454087954512a61acc9e994af002224848ca93131d362bc40c7c3bb2e0d02e61d689830e9616bc13486c10dc217dc05c812112e656ecae4940909b213ec2fa88db0d6a1bb41039437260215e42f094c5031e162c3e0879325fa0b1c17083d2831f16bc1d6823b0e9609a436086e10d26356c1c380f7031e49b48bb892b0576267c17090ef246e1eb4888492ba4da03dc16390b3125209bc9244579847a226c2b19362840f02e4a0483ad0e9616bc13486c10dc225cc46d81210bea1ad431584fb09b25724add8983070e1beca5482070af20aec4cf864b152a11542d480131077126444545798e9609a436086e1024225cc2fa862b09f613644c182c704f603140058429152a16a45584207847a175c0f740b9875a260c2d782690d821d2c16082bf01125514178899109f6044c08d866f01720fdc16d8a011326050c459864a817316bc1d682c105e2)) (q (ReplayFast.packedGroup 6 0x81c57e8fb111ae00cc064876f0f5255d44918925247d05be0428269028a008c6ab80e705820bc438189832a8a022404183f906e2268448b92fb018a5564071868710ca4d7c483408593060514aa2808901ce008c1d5838707ba0b9404284fb2a222194a078665295e093cb8783f52aee19cc40a8255258e0c8c39e895312ba18ac2498875089a389c459829b0db223fa042c2e513060514aa2808901ce0b0415f802307560fe4042824f0ce219bc4bc87a51c220f741c3837902de026c43a86db116505be1ee816f2516074c445416f89b201c41c383f9122e05b40ba8b690db605ba1bcc11302360fe41bc83f5043222c21bcc11307f20fcc1bc89170396164a1bcc3f906f20564325884719a6222c31485d70df5093eb5d8c292b050216073814500460fe41b88255010a245ca5783ab258e0b941ee89832a8a02240418071070e093c708819310f655dc4b6858a90f70fcc9af92fb01c638ec43d85a72e22222a127c983028a551401183f901ce0dc412a8085122e2d441d592c706e60b941ee808905820afc1c392c923d64bec45f83f3092a55dc75794a9260e49bc81d90b324ba265c1ac88eb2cc905164c1802301ce0eac1fc8121281213ec3388979049e4a0c1b982c702b2267c175814510d6222c2ed8d4502724b3a435c499092a006c9674145ab9256ec4b185710ada56e40a288c112851eb688a8f4b24e248ec87987ad22f5093e09086710046039c1d583f9281225e427d84d92b92260c1c38d57049e0b1c128827f06ee18ac0ac8a0108321bb437a884710d6109421492ff00161b6c2b580c50b520f7445ad5cd0f1121ae4458b9b0bc20314071971e849f093c15d8a9e8db31b6434d8b4515b2237c65946d9880a1f8443586d929921c4c6598caf0b72272a459c07d161230d46208aa92dba306239fc73f1395039e01180e701a6033417788d304d218ac365827f1345039e01188b30112355c6b588b504fe18ac46980e3057a260caa28083120256bcb5d94af0f3e4d7cb49927d07ea039c43285a7120f17845584901804622cc0448d6b116a09fc31588d301c60af4365898305220fe427d86710cde17d43c9815905c6122c423958319a60b94836807d106e28a41fe88a0916b22cc6b586cb01120fe4162838306fe268c17082130416086c0ba96bb017e2a0c338866f092a056437c843e91675b3409095c928121b2c3388b1b070609fc44948afad5e268a455c14112ed1d7e932926d24de42cc33b800488370e741cd8ab715aa2b5c54c841b158d1b168bb8f83094e458a31fc5a70aa61d7a287c39d07362b321fdc39b157d039eaac8dbc81972e1448384ad1f2102164c7899307e9008e04280231ad6143c06583fb27ea199c9ed80e705b225ec17282e105ce0b2c4c18089135255149a4863f09b219c408d85f50be610641088d970db6281467789208c7f032c9fa82e7010a143c01182e10596260c9a495451105032e04280231ad6143c06580d5019a0bb416282cb2aba023caa2811712a65444a5793131d3622d40c987b92e0e27ac8f040cb810a008c287829101ee260c06582c9059655744cf9349237e478c7898153115647220b7c07d0e8e57348398aa881970214287802326921b14089811b0ce219bc27d84d91202260caa280831ad60a4407b890f05d60b8415e912f2202435c17a87b1239211540b7807d151a2ecc0658ba482df022404195b70c421b34358816f0e5a22bc2b88cdd0c7d22be39681a9028622cc1b080be82df05644578e291c2e05bc19f8df8921f14ec042802305220b14aae8c71210a19648df49039aa642142a891be8d8b02144c195450d89240604289832a8a020c287802300aa1b1427d866f0ce2314c9a491e51f2e46fc60984af094a354c8f091d11a021b3a41bd1e51f2e354c8f19085239218b4019956e8d8b143c0118697a692220a287c023010a35ac3f94327aa460e241cd8aac840f081c6438c5715f61a5a103ceeb040d0a660a0814284df3384ae78b7e829b01541de40858d8a0a64137814d010a035401182ed05ce049c16a866f0ce221b41fb8979064e41b45b58b672c422b72193c3f713561d940d2895885ab52bc4b2429985de0532042c0d527b6008c07b81172a260bbc17682e7295e09a41ea829507b205044bb808500c64b0c14c886d121e267416a429984d230a43a586e3268600420a6c299024256ec13783f7281219c40a682eb05c20c9c1e943cb9e2a44c415b91e6864f20dc958414d829a0c9c436414d864e0a640908671281209bc1fb83cb12f20a6409084fb05e24aec0118501235e42148f2835501ee46bc8f190851f2e474431880a1094a05348df92ff201d0f2e19382990046049c090850109f6136413793db07ba0fcc5b68127024213644a08d531692573c4b9432785320484280850e85ab2b7c1f68b82853309bc14c93f910da008c9ed9513052a1fcc480838912050a669fc86c5004609bc9ed951307ee26e417882d50236044c337867112f20f2c836829885ab09bc4dc82f105b609a401193db2a260a54a5796bb2b5e0f5c1939545139a08f416a8e3b14950c9e61493db2a26008c042808b004a0c9c315896f0c96313448549b98d8a008c13793db2a260a541ee89b909b214045248b6c937309bc1f9802327b6544c14a89b92a8a27363b189cd23a926e601189b890d3) (q (ReplayFast.packedGroup 6 0x1e4c0c782850232264417583f52602330c0b68efb1a760c2c4b3411983565734138930107a60b8408c41ab85d60fd498081188247048c08dc11b07d60fb45844123824612720b6cae9150e2e844078b6682475c3c4cf815302da048c643418f81ca008c04286c7012e5724499859281cb025c01180850d8e01a43a580830d4e52bc3399453277e048461d81250cca0f5c06080d526260ebc1c2825b070e24a437094bb031d025e01180850d8e01a43a5808307f25784b48857709f619bc17c858b0b4a16bc31080970356245a04bd5e1012e0104b4882130f060e141e483d101c916be011808300d2021485e86c72bc25a442bb85938e960fe42c945a58046020c0348085217a1b1caf096910aee1d2c1fc939b050a164e31585f50dc1162e0118fcf010915de01180850d8e1d2c03480830ce65aec6238384893b3bf424e44b7a27212dc89e4085810a033406980690106008c177826912c20edc219452f87025abc4b0437986f2093a0b7c99507e90216011816f2b9201a404284328913592c7a44433963609441be42d58b4e16942a985e482df020c9fc80690106008c0b782d485b3424c7d0921520c644fa16ac2d900d2020c01195e505aa13ec338866f093201e42298079217a1b2caf08097007e55148b783b708650f461e882f088671b2c1fc81591116250c4bc86db0ada0a6c03e8aa5074e240a20dc3cb249e3ef4252922c879732c44e442d980d2020c01182d902df14040b742d98cce4e6c011828527ea413404183f927be00fc02182d509f619c4172862b0bea10642b68cef0bca2ac216ac02300d2020c0b7d6bb076e1e7a0b6cb250ba2321a08ec541127e48d2044c013051501a604484fb0cca4f4c01182550d9601a406680d312c2020c17393f5011254444378dfc82270a1c4bb408980460fe4089874b00d2033412a80d312c21b2c08e8089022701a401180cd04aa034c4b086cb07f2044c338811d8cde256456181588227008c1fc8069019a095406989610d96020c17783b70706044c61d82e701aa4c4c17694af05aa049c97d85a702d9044e12a8115021e0184455814280d301a427d866527a6020c034951109f60484626809500c65aeca07802304aa1b2c1db93f9258e0e0c437864909664f6c16c862b05ca22e401f811d01720e9462240b984e2333a034c25501721fcc03440e7850a0592072d5e527be0104062406980d202e401182550d96020c1fc92c701ca039c28086710cde0b8c0ac862b0dda21ac0b795c907061e4c1428113079a372c17885e1267a106c1d28aa707961ee4a62948f1e32006434d811a88371784b87841b17fe093c6688dc507fa32d220dc76323a6228a0b7d3f922de0bc41e6843e81cf01a405c802304aa1b2c04196bb02420e0c3ca93f900c20bc4073808b134205bc4c08285064a18aa0b7d36705ba1884b8e416d8bc209c40b78941199e093c60696491715039e034808302424fe417892bb0046095436580b92d760e0ca5795af01ca4b1c353916f0f2614dc07393db25f60cbc2d3829b1106238c0c9850f10c1039e3c993670c7205b41d2899d01cd05b60b689e3086625a20b6c8b718ed039612a802307f205b4ad796bb02424d7cadc80e5007e1fba0b6c02304aa1b2c04183f90ce219bc17181590f0656e49958d65106501a605c802304aa1b2c04183f905ca0bac9fa8069024256ecae49409024e1404338838305c60564437895101060f7463b83f502a60624212406985ca4fd405c802304aa1b2c04180690a025aeca57838326ce18e40b6437987463d12127cb9f074e2a1a103cd9520fd05b617583dd02da081c1d28ccf07363032103c45d01cd05beb87894110d2333a0b6d5af08ba0fcc9af92fb1c76169c07383a508361192073d1e31f2e44bc831908480d3020caf284990172008c12a86cb183e00fcaa282e527ea0fe407383f506460f1c4b7815900d219c43688883032605161d2857716b9039e8b783f325f60cbc310868d11c64d9c6a085db23360e0a05cc023010a095436580b90a020044342850c817302e401180850e960dbc9cd808307f2039cadd940905c60be44358113079a372c178933d265656e42ee411b968a0fa46204113a5f61bec1978687001a4ac406240e78e960954041802327f2579417880c5079a0c8c4b782f88173008c042825501721404008812106460c9404583f512fa4d7a05cc023010a1d2c1b8836f04aa0fe405c940905f20f1c6958015091102e6042874b0106008c1fc916f017219bc69582f881730214044c74b04aa004433986852b8102161db80838046039c1d58085011209a405c84fb10ca020c06980cd12c24c2c36583852b0609fc13e8c3b0c5626cc4bb852f0b461a8473c8690810709a404140b98046021406980cd011209a44b080e70172023c2808c2901060e1413f862b09022a5c9d240b98046021406980cd011209a44b080d501ce0eac1c3829101ee4c4c96186cb0106306cac1838504fe09f46a5862b12ee054c05c85af1366069a041c6cb05da033406983ab25060b1c08a810f0106332a044c2ef010b008c07383ab070e0a441fc80f71306051415f82c101125514042826905e21b2c0b787a5049e0e1426c84fb0ce219bc08d811302da469c4b0897902b2192c04e82db0dda26cc3ae82f125764fa455885a90bb617842b681af0292) (ReplayFast.packedGroup 6 0x21b409147b7827614da37fc2f90759007637f801c8f633eec92684a724b91e7e8e98f908e0700ec381479b8b8e2ca23cac74d0dc11e4610684d6836b482c7de81b520611e1e7ae905f094a418237acd830de91dbe9b6829a8ebb170c2e08b288e1f00d46274703806600dc7a846f5a0e24f44aac41778b0215ec0bb83188db314f493446d1a2f6453c2a491768d4f4abca954687a4da48dc23092488c9b3df40188fec8bfb1c9c394864a85070a0c4c045a5a66e08921f2c28507c9138e0069372856715c42b685d30a71088e29d8c08817344fc8bd83571fe5010e0118099002213cc111847908ee11740e280170ce20b94170889900861fcc4ec86c10bea06249c580610122003401380b9075905e692b82b3247102e6011801705c20b9444c867113b217d431586390fe619bc46d86c103121b5495d94310c520a144c382dd0a760ee437c8539017205e479491f086630fac25f41798b1616942528f6b1f460d4c7ac40cd8b16033205cc3310fa602e491c82ab213502e62a8858b0bf9010e11182e1004607141728899002219bc338897904460edc01180110cde19c404c84f3257611e423b8043007e4e2c048888d02f1010e11182e5076e008c04c801108ee13f423c84f3257619c433782e1038a2264271886d08ba010c326829502f20b5c0b285f3042a083483681e901711936436809908ee01849b880910c420034196906d2b9620da271c023002e50c4365815909c60624171837e89c7008c00b86cb09c607140308091001a29d444588790bb60b7414289b289c74e2c271462986de0b8c0c445fd8b4a12947b545898aa217f2198cf87066215442c490608663417c89b911b066245322eed60b00623d9a2d7d0b50aa248e2280d15522d212947c442238446008c00b87f30a020eb22d2d2292152164c2a8458b8c5e162a2c9d0a9232e0d04815458b8c9a10822c4c551094a3d72280c0230022088c04c80170fe61d2c4ec87d705e21b0433781c509e6126423c847707f20be42fa862b03120a14143837501ea14040a1897f0fb514962928589213a129c7b14589894612947b445259eca426425790a68a031e0c1e444378046005c49b95a50c550c16011801704e71b2c4574223a7f2088c986802301320044279847908ee071424c86710cde09cc0bcc023002e05e44368a4a84e7004433786710046026427984fd08ee005c1d983f90d9605643258189136628043468681070a084c10582730db610dc23242238046026400884f308f213f423b845d038a099c9c59515188e01849be8091001a0bc424c8671044605642928305043622141d9886d0a021d9446895cb0b0f1b6c41b4577a1023d7c252907e8a4b19c40ac80230ce250c41db8267002e1404445894311a229d45cd829b13660a14041450191a2010c5128a751ee62c0227dd12b1ef2129489344e3838a00fc1db88ae89a7082c0f4410589c6041224ec8290b110f96414862a871f09a41c743cb89b20f2a111c71f04450f4633188dc878700e42c340818d1e02020adc47102b50ebe2eb852486f30c3c3874289aa0a26ea137c82912d5069e37a81a6811f0234043808f002e0092112c267044908a6114879a83ef07dca5d41f9834207e212dc4d3286108f61f28c2283570a943c3418f84aa2682021cfe9224e416c31391348023008c04c8017008600f40488063031e1d2c00886730c42331a0c1c1dd0305063e0118043007a0244030806300be005c0c783b50d96381c0c4418f8046071404c8043007a0244a0282e700ba4f64030806301b20bb400b8c29269e0a544d194b910da435c8e4910123aa44bc3d889f10215060e0e881828313008c00b862b12de192a021c0230132005c021874b002219cc3108665188e23749a78c4d1a1e134c4a6416d9f0645ac250916280870edc02141259382172c5a24115a97a270459b4043804602640e2811500860244a028061102230a40118017134621b424c8123a3aa04667cb84a123a104560118099038a045424c847b012a1bf208ac02301322044332847b1216241404a83792ca213ac8b541139b3a470a087d2db050a5a4a072c35306aa4042071c0f50285034e067802481a348dc91d854d203903367f6905f0682446a04bd14f1fe64194313917a81073b6c041408b8ada15c42eb8538810b008c04c408393e60c3c5a7406986221e42011d4fb00460214363874b00d2020c04b85010f6e19cc331808b28a604840928269070a237443783c2811702143a580970a0219cc01186c700d2020caf0808b0aee311c06682ef022a043c1348cca812f008c04286c700d2020c1fc80f7012e039426c84fb0cde034406a80d3019a0bb417792c30a5e09a41c38961070a25643c980e304e212740a9826e81c7008c04286c700d2033406982ef04d225841c281a502260a22068c0850e96008c072866f05f2025c36383f92b9256ec499818f0c420464091809702325c7c071823d0046021436380692b920e140c78285050e0394337874b01060fe444d80d12656031468385630dc1048e0c489870dc1046601180850d8e01a404b95c9070a039427d8793075e0e1cadd874b0cde0be437684d9010603dc3708693023205b40918ae91742225c5b3416d810a008c363874b0dc21a4c03480972b920ebc1c380f70106039426c84fb0cde0be437695bb070a)))) (q (q (ReplayFast.packedGroup 6 0x2cfa397c7270e5e23a24c9c5bf0b6630e24c8cbab1b964bea120d0b120ae42941209076835309a41ea83d3035224f20b5c99113260cfc0b54993a3460cec85b4991a42e462c1a190928e671c9c397873311d105060a0832c931f3d9c84d84a5214914fe29f9230876715447b384af21650cae19583b3215e0d5c7ec41f78dc207dc6d696d8930729840638b4292ff17142d683a7197107460ee81d10be125f61878ada8b4f26cc2d348f19b1601f2477c8ef11e23ea47d7497b99be373407d8d188673449478580fb1f1d0cde19b835106723fe219bd017066e46324bbd42f0fa525ce78d80fb1f39225644a80ff02023afa4b6cf7b227a03f477c496793fa56f44fd4951849a18aa489c139087d044e01180170fe60b241d2811291232b341ce8aa489a353b424a41139216044a150cf79095e44c2089c113054213f41648023122627bc2688771a5ae3e5a268c2a11226044c27e82c912162242150c2c90226008c5e582a109a215d441c89ee89a30a845e58966854325443b882a109562f4a247c99b12090e2e1c5848f09a125ae07d8f2e92d31d1ca234113822625960118963802e1fca4aec3eb17411d163a18cec8a0b0f3437d411382260b241d243fbae120fec03e440b815a28ca103cf2d01f63eaa089c90b040e0b24489802313de29fc5bf8b8117061d1420588490fce22440898505293e10245a6489180460bb41738963261a01a2103c45d12d2044c26c84f3040e259422e8969022613cc95d8a4a840f244c1648023224e3de44b182e1261a1294103411392260b2401194af0aea032c44889f90b524f8408982eb05c227f41ec895c92d3244c22e896785da0b9c4b189659e26435c8df91e31c1606aa4b1d127218644cc82d878d0c7a351a4aec1fd13d925164fc89d513fa0f9c4f646f5817a1bd2491c1e32885146eae689f88837106c628438ba386146c786424589d2139c4fc4207924609144fc8b9f16a62e243a3838b0811044e5eb8113040e18c44a28d0304b9254e10d8cd292a30bb45eb49458f461d5c328863d21a643542558f6c927f02dc0a14933888e24f447441ab8c5e06aa491c9fd174213ac284490f92460e6c48749319b961252494c64b1401248e03e83a71551243e1ce8ad68b93057c0e4804d004908be11c822f137914462e485109217478c789846f237d241eae789f89203090c46ec43101b1230646089be80d301a446e42838cce0a0a47fc4c501e923765b989ee91830c3c53b48bf82be260245cc66705110e6628f856c87230e441cc48b193e23a0c4fc48af8ba64cda41cc4fd09050e661cc8cd48fdf19648d445b78b6e14323ddc0230a0917e689785f91fe515d69a5857522590e0e365838288db27bc2758b7e88d75c842368f4908d63cb2236c47108da48e2355c0fd13dd0ae6771846921410a863558ebb05720a847b8477199d2470a36fc6cb06fd1aae7cd8ebd054a3db2352c6ab0c2a1a92363c35523590e8e211802487330e6c458439187320e8c1c88a9c8c67157c212461f8046283a2e0c6e7074916de93d9093069642da2d5c83920f9143684291af06aa479209ec13d065d032e0658b852375138e2db85c10b55134e60583e3188104b6096812f2339117e80e909b0682463a21bd19f20760d0485942998dbe0ef414c441b87d60fa459443cbaa1645fc60e43b386aa2cca195c771212107161e5841b038a1fba17bd0b10cfa41da14cc6fb11b50a561b883c50285076e49882f683a7463c91892250482442a0e7c78303d107162578fb48307084c269408583be074c0a1401180220212048c87d0b4d0046011801080871b1c6654011808600f4048829903b654b431980110086071401e80d90532076ca96818329ce024402f805d039e0ecc031845f2976138c038847b09b24fe437382952e620cac79491af21260d3480a41db875a010c01e82990122018c02f83b30d8e0e140ed86850311076e2868298839f076c0e781428767010c01e806100460242182c7bb168d0a6614c801188f2004214cc2990086045c4a283048533010c0e2803d01b20a641d983a5002213f4021803d0122018445784d909c6071403882ed0ce219bc21b8295065601548d7861f12f21d9449848af85de010a182c3a51a160a660218299012a46941db83048533008c22e829886fb3fac8a2834522310b7e7f8835722e10a66021803d0122018400b81c512c2138c1fc83b7074a381c1be88af224e0cbc393829915a2010c01e809100c2187c0c194b11fd244c416f854b052a196482d429987e62b4209ec13d053118ce568861f807a07240ea861e860b010c01e809100c2071418243c39fd644dc8a283c32231153e331864a8a9b09441ba806a85470154151411d8a9e18cc2a6811c916f0edc1d6874d0d8e1b82459d5cd16cd1e7e3cf8a8691630e2453d479f9162299a21ad1d3086a1e7c2518f92916329e453e878f151522ae142876a914718c4a43825c91370aac32c488d82ce015410847b98a122d9a195ccd50f7105060a0813d186e0caa3ddc7bb20b63fa41ac9134910b17846a4487b86a60d0488c4875a0ba196489b48699f0612ac8a748659fea163c8ba48618b1e14ca326c64d007200d47a7480f8f6e1a423f7cfa7094e488a3ddc7bb1f9a0d3c7fb47db831a08d49db47b996c62d9c4a38a78874b0e946a78c0c8247) (q (ReplayFast.packedGroup 6 0x120a49fc08f058d205e40b893f093525fe4c989bb185d097e316825e843f099c061821e90af2fd454c964117e1209e625807c8b5742541a7921a89c325fc42b4349a70e1382072c0e518ae0d244138fd286930d2c1a48fde81cb16ac072908b06ae3f4265ac3a519632aac9a447338e3e1cca363c90f09d65942075c6c701d60d2c1a79090995311ec241806324d529c62e681148d8f03ac3639082906720cc5384ca38d9618ac4c4827f0886192a3f7c7ef20f931de84391b08ecf24f41ec433fa35e479419f918686a30d443b34c57869a0d1c1a7901698a31f8caae406f850201ba0e2c5a903890cde19b9716989f3ecc7e48f690e323b12626d1e5235e0d5c8074a25944a4b6a250d02d09423d6a1a8c3511fee0d248a2435186960d447f54c4b874e2a32473c3a714d51d9e892913506ae3fa203cc25b286220d403c475b8ece239c3ad8fda988f4b04163422fa0f208ba288c5d10a2130ee223857a986f5bf403e4c319e86015c76149e793ce274c46f8a64942f285c8174b6d9fb640f476a87192049285e92d812f21563eec5b6925e833f110c33484ce817f067c05f4767a02a1d9c8494a11942e283407c8a10985b11d4580488981624adc44480d8984f4b04b7f47fda2d63fcc8ac90c720ca02e48b195010ffa55b2611cfa12406129c909466da50e00920dcc1b90cd903f678080fd1f09307e3d785a1050e21f2606cc0d22f9305e7989603227d30463658abe84f309e44c046c98f264ae457846418d921902606cf0120ce1c648ad4c0993020a3a56cc2670576030c178967f02be087a25bc4b715b10a360068d150c420a32601c1d7039609225ffc65f29012fe600695fe923f247c671485f826a057c5b9424190be2c3cb4e824121350f1617283c507e90c1e181830705ce07a25e9c0ed09a9257e29b83f5026e04d44af83da97970bc437a80bd0272023a37ac6f505e12ee68f8865921252eae1fb8328971721f42d34b7196e245aa541ca8321552e1600b967f019e17221e4c3f507ee0f225bad30b05e12dce1d895772b052db63188db28363005c69081b096c7071483882f096b30afc0084b5180c6587a4fbc9550759279643781528f4b0c04aae43c982860f240ac44538f4a114a077d46701de03cc22a49c39432270c18b8a1492db505c8be48ed98ca2f8a34fc69f11d90ed64aa83b491df23bc8ba48cf85da179444ac0e10c4f48dc31390b28b9307542e445118b7632da0a7c9bf13fa27e44f489d513ee41e40a785110e820fbcb5843e7943228744eb83e714191b664f28a608b87233c03e419b912a25b2070c5e501361adca5e81150db2170c0cd80e0878b24f41e2832307b506ee1918ad4837306e40dd8f52969f3bcc2b84b4d92aa0ec2440c4d5251622025a3c25b07612d0e10a84d695ff4364aac4a2b97062d645bf49a595ba2d9c5b589a516b527964f28a650f1e28aa4f9cb431831274657f8a6b2c2a2c224d1d031166e1efa36cc9a30db123b6464869b18ca2f92463c8c713a108f64f489ed13e627f411e89f88b8723b42e185cf19752d0e550807d2c2a2fe25a0c30110dd2cce95d82f095b7031c56d434596661eb45a08357068a462a5a0d001067e405259bd16d1f7a03ec79f4b33a39a44fa58dca0b1386585450c4b198d36225a58bcfa319fa47d23d6cfc71e9603ec3d64b15a2b245e438c8efe8c4f40ec313926e91df3b3c07d88ee96273dec89b84a522751d363a689d88aa3424c2a891f084832ee401c8b1283a7090432c81d323e10906120909290bf2c3c589909b2476442c42f92249627196421090a52b7e415a587cfdb0cb2407232dc6211c4e196a00cd4c500312a9e553955c96030b1c1d5955c917f058445f4afba29e19648324af586de55a219ec33d10f641624acd67f026a04dc4ac4af19a964b24aae4ad9a0ba450c77c913925d22b5e02993189343557423e40e380ca0dd4071430189661e4c1379009060120b64168c42823b188c13889a102392b563ec89c8956f1b2c55b4acd84ee0b1a16fc2df227912a625493ef22d912a68068f7d09523e0255bce57268e04d41c2497b851e0eac14548bba58e2b2a052cab7018602946e6897b11752b2e54f83b083d3085410681e8958f0b1c1db43c584260f141c248e191c20c0a561cc1322f523ce47992b6958302dc24c4abf93e2059c4b0813907092af66e587d909352aee9a186b095730dc41b989cb02f6050a55bc3f704e12ad61ef83eb15710f561ea827095634a3c97e8568955b4a5c553ce8f27492a7607684d6898f0fe43d29353098e0b8a54ac739070903b60768af4950719649154a7d931229da53dc4d501da126a1d9c3b3246d29e632c852494ef11346254a758e6615fa524d21521263c8438c91fa839b07640e6814294671e94512c991259127c6005953e8f7b1a2c3de49eb817e256a4e6d463252a1a34a5849cb82860f3c09e49c992c20e1248fc91f0c6a18c491f45a58b4a0a2a4e0cf2323e611bc90c49bd99b2425432c91f28b9b17342e58aec8a7f14fc6c645b38b9617342d98b40937716b461649b9894e12bc8f649ab87d60f7c63146d9985e171c583453f8db2152429f46d98db248ea269c4d313530fac1ef8c668e5f1c7c39749a19b962eac4d049a38b7e173458449a187aa0f4c3459604933b00a46204997834616822dacb450b6a) (ReplayFast.packedGroup 6 0x15b448f853b0156022c10d801503a20bcc1204449819e057c10f893e835302e400b81a90306112439983990b021626223862a889313cc05c8cbb03525bac2eb8495030615b43378671002e389c2248087011a0e3c1078a050c56162415f94e3076116260c184332692292a224c9111596223a0d4c4f309fa02e465d845d02be11240438477011e19bc45f867109b20a4429d801703520e1c16083b105e20fe436582db0c52560c9468bb90b52134c0b58345868a09d20d4c01702c2269c45f815f09b214ec2c482e1057a16bc05f8c5723d24d244e685a903520cfc03e827511420d1426945af802e125445585d729121b7c9a48a768b130b141788267017a0b6c061891320da01f448185af0dae162491d4449817205840af866f1976005c23f85c31d1e111c22483b118120b222e1c0b902c2057c0a484f309fa19bc33884d9052214ec65d80171222223c16388b9070e0ec417083f90d9625544678385259e244c4358e27034225442b386390b52170c22e88d314d205e43d68c65040e18b4328885710b21a6c3f88bf315362fac439894691a74fa41f589d314c62964a778a648b87170c5348c6501c22ecc5d793271519233e4a983612519231e2e38ba0843f057c10f48c386221f4a185c30b07d6282241fc9e9061627fa34fc8e700f91a5e18796348d170b0c48045ef81fa066c138811b29da5312293d70f0a1a231c65f89e714b114364eb8a192c4228721aed6030b5217846e583e7118e4c1c1ae43b38ce219bc27989551126211c5fa431386264c1c530835d939e593c531431389a62fec1f5835713a6298c52c831314c907f641f840903fa03821a2c50901c20c3c0fec1fd174d03fe06b80cf134e009429386a081fb2cdc07f80fc84b717142d68a5e831726a455a93c310821e143e5818b06ba05c45578a56842f26a41ff83eb062e296208ec1130ce219bc279847f12224a5c499897081c30c3c5db40b9997604741db811d01c24dec44e84f309fa19bc33882bb05c24c3417687d704c60e1c65d80170762304412d821701720d143d682230d3e23b45274217802e25543768c110d9616fc1d9899110d6085c43c888a876716fc1fc801715aa0e1410b81750bde254a070c11d1976005c286934f01c2021c04682bf08ea4d3ca578c2908ba0ec4608825b13362414339875b07660b9c46780cf29622584461822307090ece3ad83b304461bd40b443b38b7e0ecc46185db06424f42070c017197604742868483085a002c163938f24ea52bc1d89283159a03141eb82090342183c2f280e11e621efc81d450d8ce219bc27e850d011a0afc23b92c107620fe43658c110c522b544aa81890c96076c4d9868b1186176c29f450d858e143493a842d00160ec4163866f0ce209fc5668955127a0312286c267018619bc338847f12221924474862b0d165a6a13ac9311431047608e801104ea0b849bd8113276a28944884275997604741d28011024e479428688f083a7039409389e8823b32ec00b81d304c60b84176937b11a630a4241934f1972021c08e874f120a577c307941b135a266c2f1820b1ced047608e827503060e0c34b427588ba5144608934923aa39b413a48d3a6f60bb417082630cde13f427988d3057a4c346288cc7023b03842f2811d2425331e0f881830bb60e0c6e59349225e31348f28e0b118656ac5db4c51aa4a30449a4912f1c164794a818be32cc22f92469c11308fe223c9d386490e6628946b48c0883a732ec00b82cb058a021c046842d03a630a49a786490c5614a466385b705ce01f460580cf152e234c6284529a95e30a413380c30e9e241433d95df283620244cd85e30a524b22663c5b700fa227c375c6c72651074e165808d085a0b1465d845d002e19c433784fd09e611dc2db8cc72626074c06786eb119d074e17385bf011a10b4148845d002e023c0e986270bb6372c0d388c30c560a6c3de822483a7248ca9294510a7e074a663c5b7058a0a44178883725764d2413f8955111626cc2ed4cc393e254941dd4cbb802e2bba461c5bf118531de345862a8b7f16fc61785cb188116fe2df85c518652fee983836989d60da24bfc8ef184a137c50c48ef89d624c241fd3c7107d085e3c4821711de24c2271cbfb12fe30bcb368aa48203040427189a29187085c61742ff85fe230a245c6c1091530ee8f084ad1f2d285e50b92088dd3126400d97308b571b04374434798ee16ac1a583472175302e450889f2c0613ac08d4b5b96b60f8c5b5466da4da3d1c859871924910c86190866c94ef47847cb84af237d28360f480be92732aec138411d81360472498ca1d1272283241fcc411816134c41f4217986624e460340a3842e028a0d8cad1036114462e3851091574aec498466b8cd622aa472c71d19751b363668c3a8fa319a453b425584aa1f42101c023002d05ce0b982028da70fdc369463f936618fa2dec6f711c914d629a8cf4832f16f40cb46e588ba1b92449c2551125028e10480a284670e6c119410f821e4a8a65dc7291a5516d61f58cf289c737c427185b4911f223c1644c498a3e312265cd37d0905315e4a98382989724f4a5849a193420b1a4f5c213043627aa5fac6cb137525ae4b58fac97e309fc32541ef934e07ba0dcc16102be00920dac3591ec104060dc81b481ff040407f8ec49377254c1c04993857e))) (q (ReplayFast.packedGroup 6 0x30d426988bc83770ec49a4900f23c6479412f9084834f0bb416382cb25060ec413f827d01fe18aa08cc5c50ba22c22086c1590c9626ca065c06f0172029c1488cbb08ba032c086874f2bbe24142e9843d00fe125408c847503160b0415f87fc831728a41a8807c823304340658cbb120a01fc08c8c16821b032ca578c29023201bc05c80a7084632ec22e8017021a021c23a818b031e0b0415f83b1031206ec13882d8831f302c03e80e505c20af40c4868f07aa0cda0c5d4af002e15ac2d485e110fa0b540c582c1057e0ec417886f5031e2bfa0c5c071181601f4072835105c20af403f8dcb261a19cc138873d235e1b1c0e8410d8196046403780b9014e108c65d80170902062c2a9810d070e0ec47478f310a4d04361648c0b021a192403e948f2d2603f4b0183368317032c24094af1852046403780b9014e108c65d80170ad61784086838707623a3c16882c705c2372c138819b06b9043600b82c90596302c03682e100fa21f4411810d034e1b1c8d740cb823201bc05c80a7084632ec00b86710cde13f423c8473031617842b580cb07620fe4365841903fb18ac0f7c27f0311032e27e80ca831713f433786711976005c06583b10d9625545f889b28233029c05c806f03e2154c0c181ef185217642eb85a903d2108c29d8cbb0316021c23a8867092a046416082bf07620bc41c2818f142e06a63ad897e823306a403e889f0d8e04620d4c0e52e024d24626418b814e02e403781f10aa6060c0f78c290afe52bc2ec85a9084632ec00b848103520e1c1d882d1070a0b1c18a825705c252c40fe818b046a066c1899014846b2fec269418b83fa0e1c90482df00fe19cc39e8f3109a62ad411a8313031507f67988274835307c42d4801705920b2c03682e1134e208c0d481a70d8e31320f7c0b900de07c42ec85d7014e16a40f48183084632ec00b84d90ce219bc279847908e6032c1c383b107f21b2c169898d12aa18a41c786ed070a089c740827f03b624f403e82110f121d1c30088490fce07f2065c4d91976005c16482cb04ce0b840759349189a032a075c27f076501be05c80a70846156c2b0806f2bbe03ac176844903dd03ae05380b90ac201bcaef855b084603ac0f74211942228720f7d4af1852005c32f8d6302c655dc12187b30936261434886730c561c940cf821101ea09ec986818905c252aa075c0a70172158403795df295e156c65d845d02be48848f481ef08ea023c4338495017e2d8417080eb057e1ec412082d985b2485431e90e08483134c1b48c0507c613ac50e40eb81d61b1c120849f23a109061a381a881d7227c075807c83df02e4053855b00de30a42b0928d0afe52bc9108149084632ec00b848104820e1c1d882d1058e0e1412b82e1062a52c4aef82f303de1254611891d09a61d2417f41efabbe005ca02843d03de1cf411382ff242612b47d042ff89a60bfc798825a85ff134c07e818b12610bceaef920909a649743a484d305e62ad418b8f310b5a294a179cf3113850b461d89283274a1a446514241abbe005c16482cb00da0b844d38823034e1b1c61d41a7913e01f4086819b2ca246b2086cab507d629941cd857480df02e40538423197613f4279847908e601bcb3f8cbb0172029c21184fd09e611e4239806f09b2005c6b181632aee090c24c8137021a0b8412083d3034d09061d88e81156d069e138801717ea22849a4807d06721b62086cd630cbe311c178889905fe0862037c66f0ce213642b0855b002e04349468a7500dd043610f8c2680df057c2b08017251a47a408688ab034225445b0806f004904362b091e9251a057c2ad8149002e04341c383b107f21b2c141898d0c5206e41c28e8115b209fc05e8b8b02d601f43a386c5138603846118029068a134a086c2c904ce030c489843326920cfc065c07d0ee22c6a053c0b9002e029c23d810d048232ec05c810d2dd615b406580a70906021c23d853b08ba266c48286731d5e3a8c047928704e24bec0b482ed03b61542086c0cb014e120c0468087295e30a423d80b91976005c6b18163021a55dc09b813510be261434883d72b06241431582712692302c22194b52359032e0538483010e11ec05c853b1976117400b94b901965bac2b685a90bae069c120c3990b11069e61482911336389c3399285034e0bb4173930b123e076c57d8275061e09020d3c1832b060ec49a48c4d0351032e0538483010e52bc614847b0172005c0dc80cf0196111c2208e8f245e18ac24a851f27221a4410d8b6128c5032e05c8017014e120c04381b9019e0524a5c8071185211ec65d899b0ce622fc39e9287034e0b843eb82bd05a216a42b3928d25f6560c9a480ca85a306a40e886c7235e134c3ed8ab483a3227c42b82d12ca2243c11c85ff2dd2210a0d4c07d113e28a413a86c71269069e06782f1017a05a2053c0a709fa19bc33880b91976005c0d396eb0ada178475785910a46255431583b12692089416282ed1495069e27984fd002e358c24c81a708fe06a474787331ad20ec49a382ca834f197c6b18017011a11dc29b810d169e3a6c09a85e10e4e1be45c581a70c962dcc9be88328353244444782c7156e0ec2053c4f30cde19c414880b91976117400b81a901820bb417380d7019e4c4c22496eb014e281431581d10e66111ca6841d18182029c50281dd0bae) (q (ReplayFast.packedGroup 6 0xf449e9411b80321ac4341969b002e010c05c94af003230a4358811b0abe1a0c21180d92bbe4b1c0ba818f043e3ccc45d418f884600642af8019258e005c1d888bb15aa3ccc138921282eb1a0c15f82bb090201b41c380170762063c29381bb0bdd046e3588683258e4ec4241847b1326023445d83b112c2082c10d817d02ea06943079387110a124c40c41018202046a0c7c0ff03e1040627585268173010c1c380190d26005c26c86710cde13f427980b9020211142a3876b126e11dc239844b058e0b84176826311c2063c55881f103a60294b87827111b61bb4ae684bf168a2fcc531830f0639063e00b8445089610bc35686dd070e1a4c2d495b3031e12542f096670f06073c0c18a0d044e083c01288db028e1bb418a81a703ba328462a8cb303da2fca0eec80d03b907b698282971885077612b8c25186a2ff43a1831f0cc21afc38d41a79ab64c243a485ff108220f43e7880b034e0c3c5de8c4317d5069e52f8a090de6291a0c7c5a90dba0e1c34985d726020294b87827111b61bb4ae787890af207cc9fe84bf194231546338b450bda06541144101aa7625e205cc4f309fa19bc33884d900860a441c380190d26005c13382bf0576030c49781fd12f218ac36a86dd11b609ec324828108fe1bb42ac855f0846336c14c83b903ba1e0c0f881ed01820b9c1138101015a02e44ce8331034e2fca05cc1a7017100a601485ad187904061f0818f02023b5c1a98ee483e7273c74f8a628203040492441dd843e19b2080d0b30e3249b2021c01900864aa408086b70d6a1d2c34082d31951040600b801900864cac954855d0ac632a4338866f09e607f408086dd088a1b340ee8161132e0eb4008951905320be4488847f15aa2e146b241dd8d9a4aa465484fd0ac614ec22e967f002254644888f2b11b6077437c825e83bb004410f814f1b8a29e44b5410185a21ac2021c019002e010c35b86b52a6e36b40f9874b0d021a144a4810105aa19cc9a78665129a0696964968e820336b49b3886f05aa1202069c95d16cd010e00b801902020edc3a586ad135a13cc36e83d10f061114465845d002254641d688db01a6062449b830708e6112c02181f11e6615a49898a9480871bb41d6874b002e1ab44d684d9088a18e436e86d50a7616a42eb83610df6069410380cf03ba035c07a8042840f0bc40c183cd0709069634982ed25621f340138227034a4fa40088a690fa625740bc8d5b0b16081c4fe41a58022330412d81a506220c2a0d2c257061a20fa069c64906de0a1c23f85590abe108c35080d303e1040600c8017034a1adc35a953703e61a1408084fd120a183c567934f075a199410593a50709040600881a50bca006435a86850d021adc3a5953705aa19cc9a784830cca1a8c99e92751e561bd4458859f02010b5635a86810d6e1d2c169c66f0dfd069600b81a5120a0f441db41a58022069212fc271059e26f20d2c25f076e1d2c00b80190d5a26b427981fd07a2111436e82d308e615642af84230ed65ad41d6866b06de0a1c60f82430b4a1f640d242d3876e1d2c00b83d100321b74a8c815904be1ab44d684f303fa1364222853b070e117423f8649088e3cac1d682d50ad21ce432d86f904e20b4a16ac5a90bc21be41388875134a241c16a8d21259e1f0216acee10cb225ca169c7c113490b4634086710cde0ed212fc7d7267a120c12f92b100164cf417684f310750b3e5a488c715d9097e958800b267a1f5c17082ed0bc2372c241847f178209c49f4425b84b63c9414e90e284b7162c14f90dc84af2ecc6ad8bb68483178caef4235962a41920c5c047031506961fb801701c6244414381a50745087e28894c5168a16e459f41fda6262cca07cca2714a6296407c8a3e83a70f4c3ec8722835313f4482899b0901069e1bc942c831f444481d926d21663d1c92a934100564cbc428418b815a0442092cfc51a663b0a08ecc01022504567909215056e44fa023c04722ed03662d187b30b3e02eca02849881970b746b980b511a902b612d80ad14b502e62d682ce815b16e453140a7822a52f4092406f89ba13ac51e40479e8e03ec7e14019803200440378019017232ec1db83a5008e0bb4173967f01ca01f405380ac815f015450240ad81ca01f40c58127185252bc605867b0fa5029e00b80ad2aae108c08e406f8032004403780d705ce0bb405c80191976005c1db83a5014e039403e80ad024e2284a5794b116b502b607280170cde13cc51481272aae22849898b5f0fa604745ad91d1090e22242a988cd16c9029e06780d71196087c0e481e30372044c5eb930d04e650142ad89cd2626007c83685a108c901be00c8011008f006405c8cbb076e0e94023801700de120c2ba933d03a501be279806f08fe4cf40728127106d011e00c8cbb01724cac1d283b7002e049c023857512ce27a2023c4f3008e01be2398aad0225011e2db8836803302e465d8017014e108c03780cb05da0b9c0d3804701b202bc05681fd258211d4a57881907b209c400c890500fe44fa00cd2c1295e0f641388c2905aa17842b5818f25f60afc0ed8d31003206a20fec423002e0b1c16581bb09fa577c48292830aa626120ddc2c704ce030c165868b0761069e1768423052214ec0d780cf034e4b0423a808f185204a40fe83b101ca06ea0fec9612b060c940fe41d19552) (ReplayFast.packedGroup 6 0x117c32c8e40829f0c4c587412580fa07444778a82823b0ec4021801902220e1c1758017058e09f41b7827f0c565a24240848f00320bbc172811d07e6265429385e1043e03f208ec019185252bc17782eb07ea4b2c24181250aca016408e84371e6202b2092c6910caa154c36d811d805203f413a41118086006417782e5002e13cc338866f07620fe43658111011a0afc23b810d0c5212544a995828223005c338866f003204441d889550dda0fe44bc83f309e613f426c838700860bbc17583dd159a0b1c1b78aa704fe26cc423811d024a062c05686c5029e03ec7a58f0706863b8a0a7cfc71f160d0c7b34125916a00a6014899c823b13641ee85a903ca1b6c45a41118cde19c427e804300320b94175801707620fd41fc86cb12aa1be44bc8a01078e178413f89370cb6311c163895f0add036661486630c9652ac2b88eaf02d102e62f280a70c4d011e023811080f3179c2f585ed1929010e00880b900860064175812700f2005c3f9869300320fcc02182ef07ba005c35886b7074a1a0446580d90aea27f44df89fb1b3227e206cc4d90ce219bc4aa8a808173005c021848b00320bac093807907e60bbc1d280b90aea27f44f689bf13f627a434d86f10b6902e600c80170086122c1d282eb024e0bbc1ee84d909fa1dc428d409d861e2b6a03cc043002e1fcc03c8019017252bc02182eb0022049c17782e5002e1ac435b92c70d06120404e8c0100b2108c36f877301b221b42ba814e80f302e4021801905d6004409382ef07ba005c24583a500f215d43a7860713fa26fc4fd89e90b52593a05cc0190086005c338866f01721fcc35889790cfe083c110821d0791032633786710b56234205cc4fd008600641758011024e0bbc1ee8017091625041d2877103d9027608e847c80f300444a08f3103d9010e05c801905de0bac00b83b70e9601e41f9809d295e19cc4a486650cc60f44216800905164ebc0088f2b11620044021409d803201e41d683f9035e005c05c83b70d821d2c36a838705de0bac1ee84d90cde13f423982f90c522bbc34092a90f92261c22281890f0614ec211866b050e1a84012809d019222cc28d81bb0e7503260088eb7024a2db409681a902ba1dec3b680c9062208d20d4cf091a5a1cea03cc3b70e9602e400c8011002e081ca57867312920f442168009042e06a403c894c842f0bac00894af12921d2c3398663085a00241458f2b271e199417785e5116229c44d14207802e02e41db86c10e96006400882ef05d619bc27e847315de0b542af951902b20fd437c81fd843e062a0f6c9bf13aa27ecb7089f88173004424180b9076e005c16a8aee81730064008838705ca0bac1ee845d002e14ec1db883909062bbc23f84d9088a192405c8f2b15f6074e28d81bbab9a27d20d8c4fd0e9e26b2080c2cb058a021c07fc225051d02e6310826f050a4ed2052d2c10595010e798823c803302940218019002e1fcc35b40a58172005c0528423003215642af80430fe61ac434080d9258e1dcc95480ff08f211d498f81b1043e0404363925c8363021c0dd81f08203087c8d8810123ad03fe35882cb05920b841768267157607c40618271036217d40cd96508173029400c85590abe010c954853b267a005c3f992c700220e940938737210a46bc8ee900f23c64784318812f1a9902960218019002e029405c8087011a1fcc35886830d0203fc2b180d90ee6074c1628267018617d423d8b8516c5074e358867f258e0b8417682bd03a60dfc9a441d38d6206c466e820f0bea220a0d8c21f127246c207fc0190086005c05c87f30d621a0433f92c727620a44052808d010e14ecb7581d3058a099c06185f508f603fc0d8874f0cf610f455340ff88f64b2c07f82f1030607a4838939110325b6207fc2e7019e03fc54b87e3051d06c600c86b10d064b1c9d8804308ba005c2f08b8b27a207f40d8827109261fbc65a80c483a7010c00b80b90032029417682bd002e1fcc358867f258e0dfc9a48883039f1ac40d5c0550be902e600b801900860044052c11304ce030c048862b0bea120a048c64908fd010e00c80170122157495480b90e9610f402193d3090611ec33183d116d2455c687404380320774337801901720244954855d0086005c22286cd014a06940d3c477057e1daa0d2c911058d029600c80b90122157400b84450d9a18e42b1853b09fa13640218547251e1d2c21e86d5255205241c3845d05c21f5c17680490576238423f842f0896074c05281b923d202fc24281a5039e069c88392151e4247c487082f50355073e8a791791dfe00bc2c541a789a6069c6329473107a202c25c85c517b5069e26985c513a6085c50e41a5a2ee49b487792371e8e5c9c0d540a59ac6090c05280f5043102e600c80912552157402180170d6e1ac49d892c70cfe02e4241847b113a264c1d8803f034a0fe442f80ed10322e145e540b98d621a04338866f16990246021801908ba005c05c81cf0dba1d2c2a3843d0d6a54dc6d68681129207749a7955d03da07f41638c2d010e02340fb96d90122082c56783bb0bb64e1c10f81a683db4dec44e41dd80aa261a0e7c0b90d6e00620ddcf33134e033c0a3808e834f45dc9369265246e40ec85985451135063e8bc90c70c7a4dba0bad02f150648ac2a2925a82370afc9318d55134102e600b80b90236))))) (q (q (q (ReplayFast.packedGroup 6 0x30520d4c71f21cd05660ac83771011069e2e885b9164506962dc8ca71669062e171850502b105ee20780530ea905d630e8458824b135c05d812502f50576ae68c74829f09440368024825b09a43b341258b3a126a08ec7330b05046677c90c500a244dc77c8333228503e608c80f88237352c16341118b2e34f2080ca2b16b903f65f48d2d091103e658685c7188103ae1179079150d0326461883e8187175c0f840ab815658c429c40b9802e25840718384815b1e3482f863122a5029600d8521077502463a58028811b30bc55289471855021e19d8fe680df09dca4f406b9fd621ec82e405997561d92021c4990b4100a64cd8672803300640358811005100660218029002e0064175805900d6423c9e98c2d07a24d3a035c029003201641758043014a311c13380c3002e0bbc9608aef25523adc4c3855f0a761f2423984f307561b54148845d00d61ba424a84d10b0a0fd40d7806f16da3c24308885310b6206c3d5956521620bdc28c406f96da04b40ae87790efa1d5c3d3861104b242d2035c01905d6010c02c8c4704ce030c01480a508e64b04177801715de13f433789870f921114211855f0502336c14c83f303f9016601480170fe6006402180290e9610f400b86c100b21a4c14882ef05ca0bac1ee845d00d6423c9e98483135a198c1e8808d0d0607dcb6c8cc304262b3c4f59345092a0fd4a2685a900de21a4148817480df05d434b897f00de137455189c680df07cc5d88a6280d7010c00c82eb002e19bc03581ab0c5501ae0d38091058d016665d802980860064175801700d60b2c162808d00de30a4a5780290d6e4d3c324862b00b25144a92869080b30064021806f00524d3c175806b058a0b2c04380170c9218ac294808d085a1adc17780ad110500a6021801900de52bc61482eb00d60b2c00b802900b206c446595df0ac602e202cc01905d6010c035806f005214ec14882ef08ba03242b280588193005c00c82eb008601ac03780290a7652bc165808d010e0bbc22e80c908ea4f1432a87b30c76243c36382e909c21d7a064c01905d6010c035806f0a760a44177845d00b102e6329880e80b31bac54140298086006403794af185201ac175801700521d3c0d8867b0c1e232c080820b07ea0c8c2194029802e0064175804300d601bca5782cb011a021c177845d01721ac49638683019211d402c87b30c761b1c395802924b9032629d829108ba2a0c58786c7210a46fc3988c0e81730064175804300d601bc16582ef08ba02b44438882815b1b1c1d482e900f901be021801905d601ac162826705960234043829105de0b9422e801709b213f427980a5019203ac03780ad029257544f894512a4a126466d853f269203e427140ad85d60b14165808d05ca0bbc075847704ce03243378671014a13f40618291015a0bac22e80b8815b0fcc9a485f30b0d01be00b804300320bac03582c50596023417282ef01d6099c064866f0ce2029427e808700de02b42b38b4f0f6e23cc60483f302024d2499b859b086902b6165847709fa0b1400b81e50aae2e6c4d880ad07e903e62bb8659238a0d0c8c2406f84ce030cb75856d140a18ac11287bd0b220fcc2f0406b808603f415f8b4700d6010c07e808d085a006407c82ef037e006422e82eb00d6010c07e808d085a03e404382ef0d6e4d3c4cd8905002e0afc61483b1157e02e41f986730e4a0a442ed81df02d2163c14d817500de13342498cca80df5b643108ac1027a1b6c0378c2e81fb006402180f9185201ac35b82eb002e0b1c088934f13261924220938f085a18ac0058499250603f447e874f2836090207ec6b7070e0bbc1758017250623f42ed80fd07e63cc436d821081fb1adc05389a301fa52d428687bf2c2e1282088c04300320bac16380f900d61adc1c382ef05ca005c088934f13263cc432487e3271e20d436d85270b7e0fcc13a4111858e52bc61489050cf6199408d93a506de11f44c2842d0a6a002c00683f5093231fc29940f980d6010c00c845d002e13f4338866f01f2023423c8477057e0bbc02a8111023a0ec43658629157e466cac1411d8d6e0bac04d88948223176c08686cb076103e6337867100d6010c00c82eb002e0b1c13380c301f223a41d8827f18ee4b2207cc2eb058e099c061866f0ce213cc27e86b705de06949d2938f085a002c006849912ea03e402385bf25061b6a07cc5e50bb635044d980d984fe0ec2056c6f9035a0894369406b808600641778017022230a41d8811d057e01ac332866312de01fc1e292cb092a05b2035c01905ca010c08e82bf07620444a578c2905de0bac00b8905015a01ac1f988152d6614dc963832301b218aa056cc49259101ae00c83f50222010c339873d120a0b9408e82bf261a0234043807107620fe4a578c29070e0bbc17583dd002e049423a8189259603e40a788bb01020e142b58315064a05240dc81d700d603b405b87b1296a2474202816d0fc21a5c3e58211015a4c1c1ad8a62829f086c4a984d5092903e61fa92cb07620fe41c383dd002e16a40f281df0aa601643488371064a205c04280ed029e52d448e930702da15e434b88bd01f1053e582916a824b241409292c725f6159c00c83f50bae2e6a092c0190222241417781bf0086047400c82ef02220fd4038853b070e0a44175845d0b520794092814f15f6) (q (ReplayFast.packedGroup 6 0x330414f8eec87ef085426285a6877f11741df43e99a96464c0a743e38a9240fa1f0c99f02a50f56793819e87a308d40a9819e879b015446d43c58dee0d1a1c4c53b0a620a6a1c1c31112f90dce06888eb0a9649ba1b6c9ef09be2dea08ccbef02310dae05b80ed09310cf60f189590c8d0cb61dc92fa86575204051c05501450c9e31789b6814b003405241d38e5a074a17fc6671209090620e824085f31cb447242df88ce12da12bc3730c5105ce0b9836c84770fe42a640e387f2038a105d6af1375081e02285c883ff09a456a41fd84ae2afa0facb010595074e34689ca838f0f7419e41bd85da0b7c165419f804601a20cbc1ff038d01a610381d3037a2c443a7806903fa065c187819f178a2f242e586ef1d3e07d20cbc1bd162201a451885cb03a61d3c0fe83eb03ea252ca5b4069837a2c443a781d307d61d0c98181fd00d20c3c11b819f15e62f24063819683fb005c349869b13b24d32034c1bd16221d3c981806903fa276c51c85d10a8e0c9c4a7419f861e2ea4187820b033e2f32105c30f179e0c3c3a7869b03322bcc1ce889683fb074c34d83eb073a06f4588820b03fa1aec11d8a350ba621c43a793fa8477074c34d83eb073a06f4588874f0dde16e439f822d2606276a105c74f260608bc4ed8a35041608b4377873e837b074c11d82f9269a0e7417f8a3b07d61a6c20a84171d521f940fe8a35108a58ac51881bd29be07d20dec51d269a17dc0e985a929da288c1b581bd143d0bfe1878bcf07d61a6c20a87df109e171438442f983a60be40cfc19f03e90be651d81d305fe1d2c2fb82f90ce6199499a964103e90be61f5874b09b219bc08f82f90712287a17fc23b0dda52bc26c8a3b07d639420e9c8ad141d06f69a68b11047606f4507839d0d36543c20b8ea90fca07f451a88452c56286c51841bd861e22b41ce869b07d6105c75481bd03fa2f2450d8bc4833f0e6c11b830f179e0fac3a1950f0fbe213c0cf93d309b204c408f965915e62c44a748bc4833f08dc1cd830f179e543c3f28813108a1d0c32e87290cca2f0c06f84e5162204c426f8af3097612142438c7f1791063e33287ba830b13ac30f41818cca008c00c933482570ec456683b681b72d64a4f40a985fe2dac1f48aec812349f4315827f065900a62bf857d0c8a115a003c6690122025433484cf0c920b1c04a8669099e192479580950cd24acc01480db099e1134324842f033e23d48b591791fe6458c83290c71dfe11c401b8411048e014453f8b7d170206140c094f7105e1e2c054812b000e216c0c74091899e1134227809082472854a258a0a81d314ec3b74095833e00a404a95450df902560cf8669099e03a4227961e805319a4959821b099e1134227864901d2067c95c8625079a02541e28f2b02460244014874f00d209141c3862101921ac40e9832b25fe11aa0e9c3dd03a5048e1c180950122044c9618122879b19a4267844f01d2067c32483cd058e267c1768168879b5514b0f8168879301dc16443c58cd203a40cf83c500d2267c23543c5a93e1924a5642cd807618c41559565290a26da152c2a5005a55943d187570c6211bc16643bb8b1e569c200801b0ce2177a1dad2471e8611a493343b3876617442e28b2487671e6c643432995360c3c4e941ed83da23a2108c3292a8a2154011819304d608449e983b325aa0ea4724954502d10ece9d885552d36552a194c32908d503860708a1c8653267ca0f86330852003479b82c7185252bc01180170c921b2457887930c56132c2668acd0d2250d419443a9ac3e356402e805f10fd0e8e24a86fc873319cc33286e4870b085410681ea86ff41c45ba4379a5b6224c951411d92b604721bbd55d165d0da626b87ba816702cc5e0435d8aca50421add4e707562dac4f4838716ce1714275835b2b9e03241ee8b5b0cce145c16b836f06050d6e4f48b6709d64c221a9c02301910d460118a1885a7587c03082d2868f157c35a43458b5a16e45d040ef81de52b20a0c2e302810d0e072807c867f11c4355433b81921ee219cc1932b6e11aa19bca3109d631d2198c56725fe15aa192ca7b09290c7e397857a86330f2c89f4317881a0eb2189c2a92e590ab60be87a4830f0ab41a68186852718f41f887a30eae18dc149846f0ca10c3643782e706010c2e31882b12ac64ba2124c99f0225028e32f805d0012028c0ea8248860b3d2c91d846f24e10bfe1f683eb15b905d6474817485f7209c1ce839b15310bde448850f074e01f2179c269091a060a174c0550b610b7e17688a485b3220498942d5876226341db42d3858a0042168c6e706090ace302857082832ae40a042978dce3542147d2fd29da520a143c023003109d63a7860a84bf232c3dd425b82e2527212cc0df0979095e007802102cd0906381870e847b01b422d8d4b003213d4090413f827e0c62117c5d30a3a195c30587272c4d08a626784d50436205a110c019290108767d88179043a088425284612481088691d910b244a491487440f580ba03d210ecf572052129480e4217940a0aca108c0632901083e55e8b4307a5082e0d38207979e0c3c51d41fd8f2e2f1a0fbc1a7165107d6547830f138907ce0fa84d7042a083410d8d1705f507b63e889b283a315c43de856c837f510c49193e483770b6c9e8849a836321bc22941ad9542306460e9729264e) (ReplayFast.packedGroup 6 0x1eac3b481bf19ca014c9748d7d26560a44ab98dd4837f001473281ab04063754aba8d7d25da1ac4360818883674aa400241338872015c67f405b8cfa04cc02d411d88c206fc0d940d980ae590c73d40578bda17ac21d4039805e00e46644035a9861c7c11740059d6203646f4800511ea00d470f811d0852002c24c849b001e109402b92c1004626c427b85eb0bce295407d8cf6823b4b042f685e7003213d427f95c91332047202bc8f51c3e4b041b38057003213d427f95c9023b01e4399858080af4b046628e1f1a4617ac97f899f1a0a34246b787a10ea654bc69b403581b234bc0028eb101b223d408e8e85000a3ac46f488f5084a10a496084a7006a015c678855319f5047696085ed0bd2179c00c84f508e613fcae495bb1332326403c93850c7e52ec64784ef193d00d625392ff133e109429d80351d2e154c7524035814217b42f49633104a207c3c087ab100659a42488613006a34fc1549492806b35dc6b78d7905ca35b2002c8f5000a04747118e3d07fa37a2002c11d1c463aac14b81ed1bd2129425782e505d60f7408e833d1d6217b42f382b50dae0d540028d851b26360426084950dce32442e98c9e800b1b5c25780350e2a0804388834f054e001438087a10f4e186c3da884d0d4a1c1c43b87d507824d546df429783da047419e8de91d62399470d86d7052e0bac1728d7d1b5e00cc15380050e021e8430d86771bfe1ed49aa832d1cb10a5e758811d1c3638b41a582971cc90dee2528e8486cf094c128837b1a220bd4686435588c21a9c21c411d81b204746978e5f03f712bc752411d91ea04740f6c0d91a5d079e22d81ed0b2a26cc2c881e6823b0cf4337867106aa008c1c38e5f094a031c0fd811d1d0907ee2d487150bd207ec2f38367071a203465b438d8046005c75885ed0bd253743a68c9d0d36326a1b3c5ed06ce53742e985d516550d9e2d480230e2a07ec2f38367101a32aa1b3ceb10bd6179c2eb8b45167a1a6ca72898286ab008c00b85ed0bd6179c1aa8367149a2954521851d08b607b42ca89b303cf19240f34367804653742e98a3c86ab008c2f685e90bce296ca6e8a40867b0364758833d1cbd0a9e31a82a729250cf6b1b8d2f0a8623d429d84a51d0a0eec74b41bfa5ce10e208ec0170bda17ac2f3866f0ce2047422d8c3509ee308208ec5e90bce0d842ca94dd187103661738eb100460cf406c8da51be60bb421682ef1ae237546e7803b10ba1e843a987f52cd237740598dd901cb118421c40d985ce0cf414380d90f7612cc96186710cde008c2f585e701ca047452a830f17cd0476011801708b607b44d986490816067c0df80d7023a14ac2cd8a9c837f4be40a940e5804617a42f38a5b061e2fb206cc33d050e4b0c338866f0046005c75885ed0bd217ac27b80d91482324cb26845b061e0c4434c8bd5170e323400d840f037e074206cc2ef05da0cf427b82870ce20b9c0608eb10bda07ec38885eb1b96066406c8b2d18ba536c64b40d98046348456884f70ce219bc00b822f2c9a116c4d983551ab23ae407280d9059503961db95a901ca2d7a1aac66f00460a7418192d1058e25da19ec3550e9e0cf448682e712123ac417682ef11f60d9c01d885d0f421fd4b3488f926424c4a1aac919067a243417389091d62179c17682ef11f60d9c01d835510ba1e843fa966911f24c4c2598350867b008c216426d8f760d84301844a83e72084b0041d38e4e074c1c041e79a2607ca083c9ab04d9010e2d084c50085037e0ee89d88107041c041847d020e008c3a58a03152608c45f2833d17c20064a6e819f17a201ec27480df175a52dc1f5813107361f7c57b84bd109e08fc5ee964d28aa066434985a903ce2f7a19ecbe508fa0dec360858d0e86008c549847d14060eac5d68bbb071a00645e241079526041c1cd8bac820f008c5018a9304620cf420187e50eee120c1438bc500f61214998810717a2031c57b823f27a9121601184e91405120e5f08a930046280c2768bc50e9208c419e84030fca211423e84e517a210f63a5843c890301fc339447d97c6008c5018a9304622f9465f8bac867b2eb41f58be480b3255402c405580aa0cf21ddc055077507b602a81ec875301541d4447b80aa300a0bac05502e911e602a8c52863f015418f422980aa08a20a0c05502810a5602a8294827f015409f421780aa085a0f9c05503e5056602a8158831701540c540ab80aa02aa05cc0550171043602a810c88eb015440b40cb80aa032a238c05511b9081e02a8206839b01540e6446780aa244a232c05510fd0a6602a8298827b015409e408580aa021212bc05504ad117e02a891688b70154474445380aa25e2225c0550d9d019602a8064809b0154026444980aa1872223c0550be5110e02a85f0887f015421f443180aa10c220cc05508310e7e02a839e85c70154171421980aa08620a1c0550285110663484df146110d6a54851d206d10b600c92c287c7152c1f14423869e40fa20bc23128d50f0e0cf83cb07850d46a608350882b359c327427980464cd200dc00b003609e2207c66710520b5ca1a930d042a09ec3158a010d1229b21dec05510521b043a586670dc60ef4315827b2a9e4c32144c2f10032587a13cc279051110061db811287f3008c65d429f88b21894012429d85220044660829f056e0a74878429f9e92))) (q (ReplayFast.packedGroup 6 0xda40c9411d80ba135a039c02300e60f2208bc30f149d013e06b804e82230d3421140e586222a12068c27922d502de9418ac6816729cc1ce8a6a810f089414540038006212a035c06b038e021c7e6407982a611fc0cf407380c60b2202dd4bf058d015602a805780ca0b1a02ad3510586050c05b88fe809b00141db403d81a20dcc1f1903a80770cdc27384e9149900e6a428326806b00d46438b250b9e31d201ac75d197a31e2014c02908a90016002874b004610b400c82e705de4efc9e986b30cc64c4c19c86630046005c01a819f07290016011842d07f2008c4b2866f03ba14ec36e82ef05ce06ac00b862b003200e41768011000a0a74137876b075a00ec05480cf01ae097c10389c912c2113c264802508ca57e201dd723033e21d2002c03900220fe401189650cde0f340ee853b0e960bbc17381ab002e18ac176864902a600440118019075a095c184819f000a2ddc00fc3cb003e106a002cb83000a2d7201cc66f07f206ac01180170a8e10b4176801905ce18ac36087f300720afc02b864a80731b5416387a504f60f4201ac3cb1896106a002c3eb10e9000e0018e7311ea00f401d8055006a001402d80731d56388c6c78e97030e357c0268e9708de14f401c4073800a01e402d8035094602cc742403d80b623d401d8055006a00147558d8f007a3a5c0728d5f00e614f4026407388de00e201ec035000a00f40398d5e807b001401e854b00f356cc752403d90e619d43f583410f8e383497e867906be34d46cf403b80aa016c01d8cf7022223d401a803d022e506415f8d9f1bd2363c03c880107e104460018e728077388c02d8eab0c5e01546c7803b055e01e440287ab04b901e601a88f5000639cc05980791d0903962a2960910e5016e00180351ce623d402d8e5e8147045c02b405b88e64b0a02bc47716a101561768034807318bc01784210fda1d5c3f5881b0bd217ac158889b1bc6144c30c86508007000c74b80050d06028c35a805b00ae00e402a842f02a604cc3a987eb0a7610843178eaa81470014039803480b7016c01a803d0006001474b95271abd016e02b8003006a3a5c75580e5023a1fe42a5880300b601e6b3482e71b7d01ce022952680b700d4752954d1d09015e72f8055800a000c01a92750ab23a5a001c035000a141c001954911ea3a9495492c31abe4b0422e854100ae33da001ce5f006a001400185450a7a23d46af804d80aa3a92001c0030fd61d4c02640038bd217ac039960100b6145428980030c2a108422e8463006a23d46af8cf71c1a011496980a304a901ce40e87f7009b03947554035806a01cc0268e7300f2357c2a2811d1d5501e600288f5034601e40888605027e3a5a026c8f50222068c260804d00f104fe2c78365027d04460db8111036634ba0dbc1eb00f2044447a8d2f0bd6179c0638023040606dc0df8a5483d704442f388f70bda2cc42f58b3d00f223d40dfc6650ce2079a0dbc5ed0bce2cc40638a42822323d403981bf000a07c408882030cca06ac3388035083a18ac1f986b50d621b0c54886fb0ad2166c0db41bf800a04440df85db0aaa179c2f485eb195e26bc00288f5035618ac226831e837f001447a85d703b906de01a8d2f094a12bc744407380e6068e01a837b1a5d05de117871f034501ce0398079806a07ec697407391ea01cc27b8073000a158c47a80350bd6179c03c81b709e631f203cc8f500e6130426180051cde158c0bb86090e3e11e2039c0051cde158c0398079000a05dc304867f0d5d01e603c811191ea0a1c3dd407991ea013608883610c0a180c02684fd089501ce47a80351a5e17b42f485eb192601e464585d5083e01cc63541b78bd6179c20f8ca4806b397c01a8d2f11ea001422e84250abe551467b8ea51d56129c2348e851c3e39ca0d9c5e90bce2cfc063802314b5068e38e843481b31304031826c80e717b42f584ff09e22cb40638a3e806b397c47a81b3000a17b42f485eb0bce00d406c85a900e606fc0db8c8118de31f44c5944d034618ac4c481eb089a1e420dbc5a92336001423981b6837f00d48cd85ed0bd217ac11f81eb034606fc23984f127ca53f464941bf800a17a42f58c7b084a1c34876930280e700d42d4919b000a17a42f58e1f00e608fc0f5931d034613c463d870d0af901ce70f80350b52466c2f485eb0bce06fc2128c8100e631f20dfce1f0b52466c00281b7837e15f4a5d820481b306cc47a8035000a3a942af86331c5611cc005800f01b206dc18f81bf09e2175424b41bf89e601e20dbc0050bda17a42f581bf0d5e1a0418f8d431a8206da0dfc5ed0bd217ac30481bf036e176a0dfc005034636b42d340d98f92001201ac0051a5e4b0401a847301b214ec2ac81bf199233ac678961d026506fe6af8e7300af015c3fd81f31d2d036669780351a5e06fc9bd8d8f08e607b43ff80d883db3aac3d592e8837f4dec23992c119fe333467584390ffe1eacaba8cd6836f13c46494035800a18cc21284290e1a003c01a8d5f036e3a9201ac0050c6617b42f485eb0bce2c745928b21164600d42268e1f0f5d06ce00281bf1a5e0a1c00281b303da0a5c6be82e104010a5e00281b303da06ac1018e650c56375431886391b6a55d2100c301033e37520f6c47306b906ce00281b32552392a0d9c005036606fe954890c836706cc73284390ffe) (q (ReplayFast.packedGroup 6 0x19c40a686b481ef34e4152915f0ce224bc35a40c9824e3bdc82d91332aca1e8462284fb0ea62f0424c831b225100de143803701ee012401f800f001a084c33786710d96072c16381f701920eda0fbca91158a07dc98640c981ee084c0e5829d007e0124163866f001e1b2c3388a910dda012c0118045033e032446086e101be229c34981610b6a02744fe41cb806e03dc01f804b03960eac11089e5033d088607381cb806e012401f812b006e03dc1ba800f0d96084c338866f0096008c024803f008a002c0cf822104fe280406283f50396075c0a1850302a5088601f804b10de01e2109c04b006e03dc024803f001e0024235819f159a52bc1db874b27a6252435989ad0c86198c0cf844b26a60efa0dfc74f295e53744ab844b07a900de01b81bf04170e9400041bf9f9e03de024803f037e0b2c1d881bf009200fc02582c701ce082a06cc8d9123627cc06c80f68417557403c420783d61492102c665208906fe1d683910001036e06281a1127a02441eb4037809200fc16540338d86153a016c02d0f8a00b401b8ee2805b00dc01680331d8500de0118963037e00dc01380db02c6197c09b813508be088206dc03701b60814178802308f60882102cb5904a6008c110801300c60b743a586650d8224a205dc0ed004a02ec95941bf887a009c01181bf28724daa0dfc0f10125025607884cd012a116201bd60b006e1772018c24100623adc0df82050046005c01388632b8106fe75b8241037e00c2102c663037f4b049e940318e063d8c0188fd48113199c33186650112126205dc0bb028505ee26c8e052669056e33386652c61052e9a8819e823b0fac03e4111a692000207bcab318b65cac62c40d98bee1e3c3ba408f8656510c0af808e81ab228437383428183018c08e402f9476276c51b8a0f2d6e28e2000c0011e2600bc028c2872a8900be897802f210a000478991bf00a23e5c53b84a5095647448ea81bf23920b348f14051804601440008f1300323562028c02f00023c4c06a801905a500be0008f1300460a1c17682e12a8a34948978f97261a46fc0cf8a77094a31c496c80d923a100068f1802f23aa000486b8071050e01447cb82ed05ce4214165912f02b62d048e44051805e4754060828700e244bc09082b7067e0b2c4cf9310805f000486b807100a203dc8df802f08de0a1c17082ed225e44047cb8771056e092c04f84a514ee474421591c900a61d640bd83330ae604a4285853b10c2477207bc05101430a1c4cf405180e2014414392c31f2e0b2c0504051a37e421400090d7050e03dc8e8842b00a103de842828700e2000486b84a51f2e0b2c186805186164722000c26700e20b24000826700e244bc1438051210a267c17082ed237e382c3b8876080a301c489780510c620c4c14980f70ee210b48df40a1a3c6000478982870852267c050800b210a47445e0849925d2472425a8ad68143421409384a723c24f1480780010c6604445ae40019216008c1028f9708ba3c4c8f18eef08d2472470f91d10822028410391e50c5a267c97f842501fa1dc4842900f0a7626fc08880010296317a103c90b040a3e5c7778f1323c611a48e48e1f23a2117431984a723c108167898205237e11bc8f1420588ba4b0a101c2ad1a9507ee01384711d6d05de2e9817683ef062c37c843e82230d6408891e48053132401441b3836607dc5178a351476276c24383ed264907de26f8b1d18da12c463941b389d2136c5228a3f138e291cb6e89dc827b0a5409e4075868a06cc5ce402b8d522e842e58b8e8003091c01582610f421ea43a8877f00ea00020d3c1a70b7607da0d3c1a7190507ce310832e83db091423641d383fa0ec20e0c0e7076d06de01f81b681cf199c06f80e70046005c22283f881cf199c9e9874b0046005c36181c10fe6039c14381d30f7622bc20782d7075a0a1498640e7850e1d2c011801713b21fcc33393d303a61eec13a820d093a039c1d641d38c42074a0f5c2ab0c6210520e9d49f07ca09ec1d640df8046005c9e9874b01bd071e724936c837f11dc06c41bdad2610ca0aac153133e2922092c215024905460aa815114dd01fe011801903da06fc0e3838700fe19c4337934902674a8c13f837880ff01fca6e874f03da06fc0e383870046005c0de866f02660b2416582e105d6098c9a4945d0d9609fc24a8893041504ce0f6866f070e071c01181bd00fe537411f874f037e005c96a95452692114c55586cb1e82255407a948103a6084c8cd870b07120bda03fc387038e07ec0df807f0266551457e83fa82673bec1fd407f838e06fc03f838703f607b401180170ce207cc0cf81eb12aa1b2c7a083c904fe224c4d98381043604cc1f082ca83e70e1c0e381bf196107b60df81c7070e0a1c0f681f322d607ec10083931556067a100c1932a8a3cda0fdcd4b00e507ce0f98023037e1b1a0f9c387038e0a1c01181bd037e1d3ca6e94b90c1a120421283a283db0e1c0e38287004652bc00b81ed034224b41f994b107ae0b8416282cb00c249f4a40862b05e609fc1bb41ed837e0e1ca05934883d706fc9a441c7874a06fe1c3896482af174c3b9410b82161e644fc415182a2055c550415582a2055458141b7827226020d9c5c51731068e5ae83eb170500d601a9176830f0aec437413f8c8a114405280248267117496a95450936) (ReplayFast.packedGroup 6 0x471c43a40bda9ba1d3ca5781bf08960b7a05ac0b512ae067c68e40b58cde53749f49555034902c6333802305da00140588453288604ac06a401d9df600743824087816a02f426b404d985201342c68087009a0a1c1008089828a0002043c04d00220a1c011801703424b0c4cf81270fe60324798945f000101360dd82870366199c0448087009906ee14381a10852002410281b3a7a60eda0d6c40d08b1068614394af034221bc94b8d4b0c92252450341a18022044c14394af03421d2c3598449062e0e7a0d0c01108010136008828703424b0c02681128343004414380231e6227bc0cbc28704010226143829d010f0edc43794af000a1d2c9e98087011200242148193033e1bf20bdc71d05f2359421f4171a41a47bc84882cd23f103463a780d082df45ac13c818102f600ec4328228829f0b1c027814e82af0854a3e412d86fa0bac00e410f9f0e450c23a82e502dd04267988f370e69041643792971a96043c96440e596ce2ba44f189f9150e000c0c840e38e8e0e74418408f87ba0f2ca14840e80ab068402a405986460b7202bc2e308320a6c0ed80e48097329c025405587b217f409640459c8a0024146402b87de0112001c0550b52000c5a5802a800716a402a802300ae171402d80750e8627e411b8b6701a6000c38986ed244248bc2838105172a27e4071941d150e1f840b893ce8007016c02b85c501a6008c3a189f9046e0424047815701c650743f287dd0eee204c00186b90e8a065c5a9942d0fd2129ca488058832f1a4c3a5866728062a420abc05700b6008c2e280750212023c069874313f208dc064824f26661f7400186bd0d762dbc50d8b94821317140698b67004627e411b88b103da10f417e824f097d023e38b805b00ae17140698b67004627e411b808f020b21c4064408f8b8a27e404780e381ce042a047c743283a1f943bb808f01ce2d4a047c7e90cc201665c4843d00b22a1a02dc05500b653a4047405ba9d20e9202bc0551196015403a802313fa2e84275805b00ae2a2a02dc2390e92180442487e72b9a10245ab950716f20f7c5b5405787362daa02ac02300b60b3c2d4805515da16e402b8ae680ab016c2e885bb00aa2e7202dc5cd15c617445c94055859e16a402a805794ce016c27c805707362b7202bc9d5046e13642c2805713aa055c27b8adf16160964570405b8b0a015c4ea817701920e9c0ab8adf1616380cb1e80e300b60e0a02ac2cf0b5217444fe80c716d62a2c2c2805513fa237c0648109171a04140ab8b82821313dc27c40ef874e0002071c23101923ff427b8ae0811f0edc000405b81de2b8202bcae502ee2b9a02acb9d02ee2e5a022c741032e042200fc04503aa07240f181e104d2007c026802305da015c15f806500b6539c04782c304ee08ec02a843101c606e427884c9084e05ae03c8a5c811f078c02d94e70761016e0ea81c900ae01940f0826900b601140dc9525111a095402682bf00460bb400f81e302920e1c00283b126a21adc02a92c901c605ac4cb84f3099216fcb8981ac80b7013402b81d5057e0bb421882c30365015e00282ed009a007c047805b011e015c176801f09b207840f181c9008a0ec4a28838703fa549435b816b0e4e14fc1eb80e5820e2452047c0cf00460bb4026808f058d015e0f18b4a803f0134176801f03c209a40e481d501ca015c07281b305da0754161843081cb008c0f081d503c6007c1b18269039203920d9c0050761015e02b81b881cb0a8c14392d4803f078401182ed008a51441439275000a0394173812b08d6007c0d2c19f227d061625f8c1c82c3139c0c240a58c4a29f2010c0210149056e011815a8107008c041409184a2024205cc0b90a5d02ae20c80aa813b0c4404e41318c9208f2090c2690641047e22e8338823b06ec55e411b9c22046a072c0190655037600b8303050a18aa06dc9bf018e299a064c02313f603245758ba3023e2d54072811d004627ec06e80db173e2e8c3a18a89046e101c3f287770242136427e84171701048606d8e4d173d047e06d8b9f01922bac544802300fe004417f8b8115f2232c5c88425083e0edc78640c9835e032454440db80462a245d180db15d627ec462807c81b7036c5d1812100fe047a090c11d1745036e01184eb13f503265d18aeb004627ec098807c80b301ec5bf404b8b66069459d4049abbe174c0d9403f8326067a01bc22d046e275a01ac39b14e5003e09080c900b200dc024803f00960114007800d0016002401a83b707620b1c9a8827f01b607943688160806b0a1c06481210096072c01b803f008a002ca4c803529ba12646098500806b52642f28034839700dc024803f009614ec0b0d49901fa2bea090c0c907f103de2bd92c903ea0eb2064c0c9050e0124022800b01ce03dc74a951b0ac603140fc809a81ef00fc01b804b29321b540248045001637142548bc10932077460694dd02c20eca064c0370096011435886b70356158c2544059809600fc01b94990016009c022804b007e012401b80c9024e0b2c1438b5d006e00fc022805922d604841b694dd08d9016601b80490096011402c8dc50f0e0d3c280856303b901660258037009200fc013800f001a002c5e08499093612d42619065015a0d3c19a825d0f421d4c07b8ef50ce24b3c02c40f781ee451c69c915281ef196429d80f72302)))) (q (q (ReplayFast.packedGroup 6 0x33622a94dd1109032e143801900a2267c16340bd8032008c00b83f9088a19bc3b58005050e0fd414c8271017a1eec12187d10982032c178899f0582040205ec287003253740bb811b1c22267c058404b8032039c01083b10053008c00b86cb04ee2b12010c66f0ce20a1c011801700320b8c3158021081e500413d8165088e4bec10d802904ad00861d88019007a5374338866f08a6006c1438023002e1b2c4aa82570096008405e92c3133e05ea05ec023002e19bc338895505c600f400d8019050e114ca6e8257009605dc37d83cf07721b2c01082f9031618ac228886b06e218e4159814108865bcc04980b1083630dcb0183052932229c07d80b506ae1a5434e8ecb04ca3b4205ac30f2df5012e22a811b002a267c10b403d8ce219bc1438019009601444cf8429058e00240ac828700964b0c4cf866f085200340bd801900a20b1c33884530036008c00b803d0ad6106431586490db603e4023403d850e012c961899f0cde10a4006817b00320144163826700161eec338845309b2008c00b85e10c2e166401e941f0b4e1be4098827f01b21b6c493807d13a2031c1f3404b8ce219bc229801b0046005c2b885e115922d3201ec1e70bc1006e05a801b009607743378671050e109401180170536106431580bd007a178c2c8845b089203a45fc8152817b0544609903e809702d433780de806f001436a8031040d006e05a866f01be02d433884d9050e008c1c380370096006c63c8b1f1826225a025ca5113be293cb0b8896803702d426c8671006e188c0ee866f050e109400c8023017a16a4053804b29ba0334069830f0106103c00d955507ea5c8c80a89b905824be40da40d3802e04b41478955259e21ac6908dc4819b029ca6e8623050e10940668083061e45148aa84af05de3e22066c019081e55541fa9207094647da05ec0b509b219c401b862300320e1c06980cd01ba031c06a80e30106225c05e40dd96761c2411b81c281ab188c063896881a7006459c8cad0456031c3a18bb5288e31842078082819b006434d8b3b0e8e031ca2380e3010602f60ca840f18c500de311802300320e1c03e8c3314262c1c3a380370ba2031ca23894f176a59842078c06816b008c05e80d30d6e0a1c2128019016a1d3ca6e895709020e6406640d380320a1c2128023211e4f4c3598623019a064c85c81f505d62efa066c19f088245aa05ec287084a02f484793d30d66198c08f819f02a23fca05ec287084a006435b80bd0e9e12047b940bd8bca00f205ac0a70bca0a1c01183870076188c490920b05d642b2054c21f0bc2011a052c19b02310276b91815c80b7188413f80a48033016c17580190e9e0a1c0118017070e0b94026866f13ee02a45a083b7075a0dbc1ba80bd0daa02643768727009a19bc17782e507ba1d3c00b959b07ea4c0437b8a0101ba18e404e86050f2a178c3498e95078a14ec0fd815300f2043c0668184813b1b5404c80fd0006303462783531182027407540a980b60b949868023002e013433780190e9e27dca6e8287076e0eb406f80bd116e11141fa8033078e06c202dc05b00320a1c02684f7017a1e4c5ac83b70daa034c05480b102aa4bfc05a40d3809a008c143801909ee016c05e8b59076e039c0028793022a106cb018efb013a249a02dc04d053a008c05e80a9050e006404c88b7016206ac0ee834700b6484a05ec01909ee0a1c12f81dd116d02d6944901480eb19bc8b540458ce245aa00cc04d0ce2008c00c818f016a005c1c3804525864cf497f8429001a0eb41db895502f601d4001801907f2039c3198437067501d60118019008a4cf407240458046013405e92b1001600643dd82e109664cac1758099031e0eb403a8187008a083c0a240758046013405e92b10016035424d8671002e00640c783ad12aa1bb4365891d00121eec17084b326560bac1768099016a0e1c14e8075020616f450080a50676042c06985fb108221243c287e7031a05240d1418d918214220a4c023070e03ac12d950f172d042eae7810b1625040e33887bb0df64cdc08184c708b1035602686710046005c00c818f075a255437686cb017a4ac4006800b26560bac1768099016a0e1c98092cf028a0a7454f818304e203520a2c671002e00640c789550d961eec17084b305d60bb40c38375024a040c2628617028607c4121410389ae07a41388101ae46067c58940bd8046006405e80e5813203f205ec0230032013400180bd013219c43dd818f016a005c1c383ad123a0edc4aa80050dda03941ee80a90346034c0f8835b12da05240e088c10bf621043c2818d00f603ae11989fc81cb006407295cf09662dfc17289c081cb573c5bf810b12d9035607581010f3e26940728003020625140c88aec817b013433880230032063c00b80bd13ee03542f085db07e60794095c0af0df503560118017009a00640c7867113ee16442ca83b7025622a205ec04d004600640c780bd076e0354095c5d701bd035602680230ce202f41db800505e2005c1d686cb003202643dd818f06fe176c0c580d505b604ac02781e903fe0fa426b412b801e07640af80ed17b10356011804d0032063c1db829907f102f6011801901320e1c3b180a92e4502d6011801904f2136433281b281635c8ca6e874f004602d4176800515a24c4c05e866f0162114c0cf914516ee) (q (ReplayFast.packedGroup 6 0x641638af509b2008c1c385a90f7a18cc578801d0db600c61a8893b01c100b60ac842901da009405f84930255004e25983f30cca008c00b92ff001e52040f281d7058e0564009815f037203b405f823b09264cdc6044013911a1324262816a800f1994004801b0046005c00c93d30ce6004c003800f290200b417581e503ae0b1c16180b704fe02ec315946902761adc0d4402d8012008c00c8013000e520497f806f0cca4f4c235819f005a1adc561402d80321994009806f000e4bfc00480232902006c9e9867308d6067c00780170a76057c0dc8bd3250e00f41e582bb0149001e0098c2929ba006c0118017000e18ac016817d007600c40f893911a4e15fa01dc17d27221092018c2eb002600b40118017000e18ac00c806f0cca4f4c0be8c29272215fc35b808108d6067c04b402d8046005c003862b0032004c037866527a65374004801b08b2454426a832504020834965819f0d6e10940b740078032004c037866527a630a4a5794dd0012006c01183870c4209fc02d93b10c9600b41638007012a01c402892d517f2126c72481c701d2488401d8a17215602340ef813d1ffd00b600c94af0036028416082e105d611aca588048802719949e983b0800f001c0d68e04801300b40048429002600c41d88023002e006436083f901ce01e401f81dd035611141408188807f1d2c00d91d90ce606048b5403180260024214801b005a01b4033816507621d2c1fc803108d619cc0cf807523b20602018c01b0046005c0ee825f089e1112009c0230032006c016800908520eac13e801505060b1c17082eb006200fc004842900262f0424d846b1b9601260cf8318807f008c00c801b005a002421483ab04fa005414182c705c20bac01880170026258454f88bb007e01245198223010629a408b819f18ca23241824049802a008c00b88e30c561144045403f80ce0054009800902ce07341988739027e5a4a018c0150012005c16a81e901e20dac0b3825f00f205b2016c0130036008c00b801905820afc02e805f00c60594745802d0d962a7c0c480590d1e1a3417880852442126c445402d9d16017400c82bf02ca017c160801b005a08fc5a58085039a0d22016c05d00320afc0b280630043008c00b83b10e961b041fc8189029a06ac0c0803f00e9006e14380230032006c97f967f001e00845ff80310486197c0b186d50432056c9e987bb099203cc02482bb12f600b431c80790159012600d828700462ffc007802104860864018816302b64f4c3dd80f30992005c00c83ab0d821d2c04d8929017900c6010801b001e008cb3f8287002e006412195771ac6058c1d88219026e04ec3658029139209fc05c82bb00622bc4084403187ee1324054402f8f7609e4240916a8043006400d800f29ba1d3c011967f050e4bfc00b809b187e55dc6b1865f02c6126409b8135027629d422a8153083602c417282eb07ea0b1c20783db14da01e4393827f1b8a0ec42b187948037006c143801900460084a57802f258601440508429058e0024021803122d60ec401e94310092201c08440498046199402481808087423c3a583ab01fd00c614383870062080401ec019058e0a1c01180171a96192431593510a3e2bc2017c02100360a1c00c8387005e00f40188193042209ac9e996ea807b006401782c10042006c29d829116e22bea017c02100360a1c011801708d6106c017874f01624afc4d682e507ea082447189e0805f00842358287070e00c48b5841b004606049e9802f227e0bbc79a40318046106c0cf93bf211e255c39e802f076600c4116803d18320584ae7403d880a1f94422803d09d617fa01ecc8716323212018cb2509d6573a010c01b0a760a1c01180170032012c0188021000a0fe42228639007a010c15d82e105d602ac0cf97232c0602d463296f88157006c29d804b006200841fc8023002e111431c803d00860bac00286d5050e45e432694990b16106c89b40438032001436a829103ea3adc0a9807922f2228c2c5905e807b0084011801707f200641d586c1000a00c4025866f0ce20a1c4cf84290c661f240fa80090016003407b817f007a537409282430286010c10f8046807b00841fc801907560a1c214800d2e62008c00b86c10062267c02587c9001607d4319801b088a18e4337867115221bb4349959b000a1b541c387bb093209d410485a1007a0f740558c0d1df6069a055ceb7033e249c03580ab097e0382055d041094e164a035c1eb057100f601e819f02aa0354b01403d80d63bec18e8b028043012c337867100360a1c011801700320084229803d076253743658c1b01564b0c4cf84290196002c13f8ad281575bac159856d0ba602aa018c04b0cde19c400d82870046005c96080310042114c01e83b12dd62fe42b694dd12aa306c4a140318046005c00d86710cde4b04057862b0c72006415f82c100960a1c14886d5000a1b041d583f917f200c43b580bd25aa5cc403183b926022f040668573015a036417280d2806f00dc5fb40d98a76263c0f58bf70aaa036487592292322408488683412a020bd499787c281b324943d087b5103603648cb952924a5036625293411ee902b600c829122f202b4327885b0f56559483240d380360fe400280310046005c22286390daa012c069960314d2035679480b481a72c4c77081eb162d) (ReplayFast.packedGroup 6 0x2492012c023002e00143f94021803e0a1c1fd401f80a200640028c7115fa007400880050046005c3f9801f0cde19c4162801900a2235c010807c803f0014143802305a600740088005058a1b5400f8287004a50fc01192d500fe1e72012c671081e0c3c17d402180c20d3c1a6833508a640fc8d18467036e04e4048401f8daa008cb28401d80a20a1c00c916b0326006a00cc005050e0064039801d18520a1c002802105c2007a010cd4b0c92080c3d281bd0afd007e00c8005050e008c00b86490c56352c00e8c290fe60b2c088946f02fa0204964401d8032001401180170fe60a1c337867100e6352c0998110803300441438005020a044c1248287003a00640029545059500660028019000100760118017000a00743f981ce803b014400282cb0099006e00e801b0382067a00ec19f01ce022400dc19f000a2aac1de8393000100661c385c0802b054c1fd40138596082a007c153001b0fec00040098d3e02cc1d08034800f0004002c007050e006c01180170032003400780050756039c1fc8009002652bc9e991d90086198c67c80208027097c0ee400f801a001c00d82870046005c00c800f0ce219bc3dd825f08a608fc0cc84250762125436582570052004c57e8ac28027182c011801700d201e416082bf25aa0ea407a82e911ae24a416e821c801f0034003801b050e006400780d10026267c15d82c105c24c3403c4013800e0a1c00c801b001e0344006801300a23cdc0a54013800e0a1c00c801b001e03443a7827900261c84a57800d070e064c0cf9555125a023c0e2817105ca573c98682771235004e00682870032008c176842d05de064c0b8808f033d003ea0d802e801b001c143801b001a00143a589b50012112c34094af04be1ad2006c287000e1e4c00d80230032003417382e505c24aec00482c7290241140288307069208fc3dd8168801b0a1c00387930036008c00c83b1001a0b1c08d806317f20a24adb8c1b07e607ca006c287000e1e4c00d801905da0bac131800908ae115431091eb1466306c465832f024200ba003c01b050e008c00b80190cca003400f800f0012001c338801505760b8400984c1099205d405f87270372037c0e940138032005415d949f05c2008c006800f050e006c00f800901264bfc009815300aa01e418c40158046003400782870036007c0048093000e4bfc00980190cca005c178801502a6021c0dc81dd01be052c56140158032008c006800f050e006c00f800901260b1c00386710cca005c3248d4b0c5606ac20c80270c81003600982870036008c00b8019006200dc260800d05da10b417380d7019e028c2598015004a0b1c57886491a9614b4315400d8062004c01b801b003207c400e8263001a0a1c96084250c66009e1fc803c801b006c01180190062199400e8263050e19c40098037002e00240ba800d02f6009c00587270306130402782bf2b06527c1d880c50daa24f431c80ad131e07ac0bc401d850e00c43328013006e008c00b800900361324260842f09b20064a6e8291070e10a41c789a7044e024c01d83ab01ce037c1fc81f52aba030c22282e105321f441e980bf07720a7c18a8129007e526400e802d2e4500fe0cf8a688077008c14380090036004c0498429006219c43328037002e05d40f884d9003253741c38453076200ec06180af0ada00f431582bb0fa2196a01dc72710f2347c14d81070139004e14382ef002500de01b801b0cca008c0188671002e002c06b81f103d2135c24d86170186255406f83b0806f006c3328023003253741438429006e00240f4809309ae054c01d83ab01ce037c01080c305760dfa01dc0310ce20064332801b050e06bc22983b100de095c08e83c2806f0a1c2148023002e00c4338801b0cca055c26c801929ba0e1c176800508a600dc31583b10d9607ba01bc0af049a015a018d4dd0cca006c1438023002e4f4c003842d05de0b9c06b84b30062064c26784d502ae2f4c0cf930b05b2083410d85d72a9a05bc0a386850d5d00c6143800700462d44143800705de0064a57801b05ce52c425980cf004610b4176866527a606bc163814f08d602dc101819d12560f0a00ac0f1002a1994060814f09ad00b61f583ff065200b452c882d144100b6187807b177a57745f9401d86a203843a086011082212441587cf0fce048c2048baf02e62e92009c007003600740ee84250032002433882e505d6004c25983dd09b2537433283f90046005c1c383b112aa1bb401686db02f62fe405b402d922a00b47b9401d8032006c00480070ce20b94175801307e619940118017003a014401883ab007e2552018c0070ce2199400d8023003a4b540288019057e002417282eb0026005c1d886c1152200c408689b30bae2f0431c80371b8900c633280070ce2008c00b801900360ec43608a9107e60074028800905ca0bac009829903a100b60118030803b199400482e50966001c338801905d60b1c0ac801b07e6004c0118017003a10a4016803b007f114c0e8403b92f60ebc99b401d8cca002417284b3000e19c400c82eb058e056400d83f315ea004c1ee94dd0522013c00e8385007625ec0fa8639266e135c2cd86d5046a3adc0cf806b124e0ed478490b51e9240f4889924b082604bc04f8053145900ee01180170032114c1d8827f06621064315401d8dda))) (q (ReplayFast.packedGroup 4 0x1401180170fe6001c27b86710cca114c5148c891472321403e802b00fe2c9a000c011003a001401180170fe6001c00084f300320b2c4cf80148003004400e84f30046026400280010022007427980190046005c3f9815301110006008801d09e619c433280190046005c00292c3133e10a4093800b000600843f9892709360324000804700fe18cc2c7861701b630c44aa807b072d0076143801d0032065a00ec01b22d500461438011003a007c00d804500ea00141658287024e006c01180170fe603242298a2880430a1c00d800525fe0b2c2fc812714fd007e00e8011050e00640118017000a0b2c00f842d084a1fcc493804d024e032412f80ef01b5007e008801e803b004400e8287133e007e00c8152803b0074143801b05d601fc89f828708350076143899f05da004400c8005003a45ac8d0801a803b001408980190046005c33786710f760e2c00d91270542181427d93e12aaa0d84032895501fd004600c800500a20074008801f18e219bc338828725da00940028023008200849a4401f8cde19c414392ed004a0014011804100420bb41c9801e804b00640118017000a00cc245814d0c55008600b92d504e5007e143801b00a2008c0028d2909f500460288287003200140088291003e006c0128021224e44cc82d91290072) (q (ReplayFast.packedGroup 2 0x1400886650032000426b84f308a6000c007899f0025000e00e8005002213cc07880190046551404c94812c3e01dc15e82d1003631c47d8807f2ca2031c0044001803a19c40028023002e1fcc008866508a6000c27980012a8a001c27b801900fe4b545fc85371d5e392405386868007004400e84f30036) (ReplayFast.packedGroup 1 0x50e000426c80050046005c3f9801904020032000c023002e00143f9801d0ce2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38797 : (runProg 6 (evenMask 217) (s38797,get4 s38797 0) p38797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h44 h76 h86 h88 h90 h96 h102 h108 h116 h118 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u120 (R u118 (R u86 Z2783 86) 118) 120)
  have u114 := (R u120 (R u118 (R u86 Z2792 86) 118) 120)
  have u126 := (R u120 (R u118 (R u86 Z2794 86) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s38797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R (R Z7102 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u15 Z734 15),Z4803,Z7705,(R u15 Z734 15)⟩,⟨(R u32 Z1624 32),(R (R Z5520 u90 90) u126 126),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R Z2479 u44 44),Z6412,(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨Z165,Z3879,Z7230,Z165⟩,⟨Z953,(R Z4929 u76 76),Z953,Z953⟩,⟨(R (R Z1869 u108 108) u116 116),Z5779,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u113 Z2943 113),Z6608,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z372,(R Z4198 u90 90),(R (R Z7429 u44 44) u108 108),Z372⟩,⟨(R Z1176 u88 88),(R Z5103 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u120 Z2075 120),Z6028,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R Z3198 u54 54),(R Z6802 u88 88),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z567,Z4564,(R (R Z7565 u88 88) u116 116),Z567⟩,⟨Z1390,Z5275,Z1390,Z1390⟩,⟨(R Z2240 u108 108),Z6199,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3420,(R Z6952 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,(R Z7134 u116 116),(R u65 Z31 65)⟩,⟨(R u79 Z754 79),(R Z4837 u126 126),(R Z7738 u116 116),(R u79 Z754 79)⟩,⟨Z1736,(R Z5560 u90 90),Z1736,Z1736⟩,⟨(R u113 Z2531 113),(R (R Z6474 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3998,(R (R Z7260 u44 44) u108 108),(R u1 Z201 1)⟩,⟨Z978,(R (R Z4969 u76 76) u90 90),Z978,Z978⟩,⟨(R u38 Z1928 38),(R Z5834 u126 126),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2984,Z6672,Z2984,Z2984⟩⟩,⟨⟨(R Z402 u88 88),Z4330,(R (R (R Z7496 u44 44) u88 88) u108 108),(R Z402 u88 88)⟩,⟨Z1273,Z5151,Z1273,Z1273⟩,⟨Z2113,Z6066,Z2113,Z2113⟩,⟨(R u127 Z3250 127),(R (R Z6834 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4652,(R (R (R Z7624 u44 44) u108 108) u116 116),(R u79 Z647 79)⟩,⟨Z1410,(R Z5309 u126 126),Z1410,Z1410⟩,⟨Z2343,(R (R Z6276 u44 44) u108 108),Z2343,Z2343⟩,⟨Z3488,(R (R Z6987 u44 44) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R Z7167 u116 116),(R u65 Z64 65)⟩,⟨(R u79 Z793 79),Z4878,(R (R Z7771 u44 44) u108 108),(R u79 Z793 79)⟩,⟨Z1796,(R (R Z5583 u90 90) u126 126),Z1796,Z1796⟩,⟨(R u113 Z2632 113),Z6519,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z247,Z4044,(R Z7307 u88 88),Z247⟩,⟨Z1010,(R (R Z5020 u76 76) u126 126),Z1010,Z1010⟩,⟨Z2004,(R Z5943 u116 116),Z2004,Z2004⟩,⟨(R u127 Z3045 127),Z6721,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4392 u90 90),(R Z7518 u88 88),(R u65 Z449 65)⟩,⟨Z1296,(R Z5186 u126 126),Z1296,Z1296⟩,⟨Z2143,Z6110,Z2143,Z2143⟩,⟨(R u63 Z3267 63),(R Z6866 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z694,(R Z4736 u76 76),Z7648,Z694⟩,⟨(R Z1470 u31 31),(R Z5453 u126 126),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2360,(R (R Z6332 u44 44) u108 108),Z2360,Z2360⟩,⟨Z3547,Z7026,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R Z7207 u88 88),(R u65 Z117 65)⟩,⟨(R Z889 u22 22),Z4899,(R (R Z7826 u44 44) u108 108),(R Z889 u22 22)⟩,⟨Z1821,Z5691,Z1821,Z1821⟩,⟨(R u63 Z2826 63),(R (R Z6552 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4122,(R (R Z7348 u44 44) u108 108),(R u15 Z320 15)⟩,⟨(R u118 (R u86 Z1109 86) 118),Z5065,(R u118 (R u86 Z1109 86) 118),(R u118 (R u86 Z1109 86) 118)⟩,⟨Z2035,Z5988,Z2035,Z2035⟩,⟨(R (R Z3118 u108 108) u116 116),Z6752,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z503,Z4444,(R Z7539 u88 88),Z503⟩,⟨Z1343,(R Z5228 u90 90),Z1343,Z1343⟩,⟨Z2180,(R (R Z6152 u44 44) u108 108),Z2180,Z2180⟩,⟨Z3351,Z6906,Z3351,Z3351⟩⟩,⟨⟨Z714,Z4762,(R (R Z7678 u44 44) u108 108),Z714⟩,⟨(R u32 Z1503 32),Z5490,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2398 u102 102) u126 126),(R Z6375 u88 88),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3616,Z7057,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,Z7108,(R u65 Z19 65)⟩,⟨(R u79 Z742 79),(R Z4812 u126 126),(R (R Z7713 u44 44) u108 108),(R u79 Z742 79)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z5527 u90 90),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R Z2502 u108 108),Z6428,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z179,(R Z3919 u90 90),(R Z7235 u116 116),Z179⟩,⟨Z964,(R Z4935 u76 76),Z964,Z964⟩,⟨(R u38 Z1874 38),(R Z5788 u126 126),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2953 113),Z6615,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z377,Z4216,Z7443,Z377⟩,⟨Z1181,(R Z5111 u90 90),Z1181,Z1181⟩,⟨Z2084,Z6035,Z2084,Z2084⟩,⟨(R Z3202 u54 54),Z6817,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z586,Z4572,Z7577,Z586⟩,⟨(R u32 Z1395 32),Z5288,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2312,Z6207,Z2312,Z2312⟩,⟨Z3439,(R Z6958 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R (R Z7147 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u15 Z759 15),Z4845,(R Z7745 u116 116),(R u15 Z759 15)⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z5565 u90 90) u126 126),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u113 Z2538 113),Z6490,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z212 1),Z4012,(R Z7269 u116 116),(R u1 Z212 1)⟩,⟨Z982,(R (R Z4975 u76 76) u90 90),Z982,Z982⟩,⟨(R u38 Z1935 38),Z5848,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2990,(R (R (R Z6678 u44 44) u108 108) u116 116),Z2990,Z2990⟩⟩,⟨⟨Z406,Z4354,(R Z7503 u88 88),Z406⟩,⟨(R Z1282 u90 90),(R Z5156 u126 126),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2121,Z6078,Z2121,Z2121⟩,⟨(R u127 Z3254 127),Z6841,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4672 u126 126),Z7633,(R u79 Z658 79)⟩,⟨Z1414,(R Z5421 u90 90),Z1414,Z1414⟩,⟨Z2348,Z6306,Z2348,Z2348⟩,⟨Z3495,Z6995,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,Z7176,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4883,(R (R Z7787 u44 44) u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1800,(R Z5616 u126 126),Z1800,Z1800⟩,⟨(R u113 Z2636 113),Z6534,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4054 u76 76),(R (R Z7317 u88 88) u116 116),(R Z268 u22 22)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5035 u76 76) u126 126),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2010,Z5959,Z2010,Z2010⟩,⟨(R u127 Z3056 127),Z6731,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,(R Z4398 u90 90),(R Z7523 u88 88),Z459⟩,⟨Z1300,(R Z5208 u90 90),Z1300,Z1300⟩,⟨Z2153,Z6122,Z2153,Z2153⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R (R Z6875 u44 44) u108 108) u116 116),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z702,(R Z4744 u76 76),(R (R Z7655 u44 44) u108 108),Z702⟩,⟨Z1483,Z5468,Z1483,Z1483⟩,⟨Z2364,(R Z6350 u88 88),Z2364,Z2364⟩,⟨Z3561,(R Z7031 u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,(R (R Z7212 u88 88) u116 116),(R u65 Z128 65)⟩,⟨Z922,(R Z4906 u76 76),(R (R Z7836 u44 44) u108 108),Z922⟩,⟨Z1828,Z5761,Z1828,Z1828⟩,⟨(R u127 Z2849 127),Z6568,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4138,(R (R Z7357 u44 44) u108 108),(R u79 Z335 79)⟩,⟨(R u86 Z1119 86),Z5069,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u38 Z2043 38),Z5994,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6763,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R Z510 u90 90),Z4464,(R Z7545 u88 88),(R Z510 u90 90)⟩,⟨(R Z1362 u31 31),(R Z5233 u90 90),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R Z2184 u108 108),Z6168,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3359,Z6913,Z3359,Z3359⟩⟩,⟨⟨Z718,(R Z4770 u90 90),Z7684,Z718⟩,⟨(R u32 Z1512 32),Z5497,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3620,(R Z7083 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,Z7117,(R u65 Z23 65)⟩,⟨(R u79 Z746 79),(R Z4818 u90 90),(R (R Z7718 u44 44) u108 108),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5543 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2509 49),(R Z6438 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R Z188 u76 76),(R Z3976 u76 76),Z7241,(R Z188 u76 76)⟩,⟨Z970,(R Z4958 u76 76),Z970,Z970⟩,⟨Z1897,Z5821,Z1897,Z1897⟩,⟨Z2961,(R (R Z6635 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z383,Z4234,(R (R Z7479 u44 44) u108 108),Z383⟩,⟨(R u32 Z1199 32),Z5125,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2099,Z6043,Z2099,Z2099⟩,⟨(R u63 Z3235 63),Z6822,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4586 u126 126),(R Z7594 u116 116),(R Z591 u44 44)⟩,⟨(R u32 Z1399 32),Z5296,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2327,(R (R Z6216 u44 44) u108 108),Z2327,Z2327⟩,⟨Z3454,Z6972,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,Z7154,(R u1 Z40 1)⟩,⟨(R u15 Z763 15),Z4861,(R (R Z7754 u44 44) u108 108),(R u15 Z763 15)⟩,⟨Z1770,(R Z5570 u90 90),Z1770,Z1770⟩,⟨(R u49 Z2545 49),Z6503,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4024,(R (R Z7278 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z986,(R (R Z4990 u76 76) u126 126),Z986,Z986⟩,⟨(R (R u38 Z1945 38) u54 54),Z5858,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R Z6687 u44 44) u108 108),(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4366 u126 126),(R Z7508 u88 88),(R u1 Z420 1)⟩,⟨Z1287,Z5168,Z1287,Z1287⟩,⟨Z2130,(R (R Z6084 u44 44) u108 108),Z2130,Z2130⟩,⟨(R u127 Z3258 127),(R Z6845 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z676,Z4696,Z7639,Z676⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5426 u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2352,Z6312,Z2352,Z2352⟩,⟨Z3501,(R (R Z7004 u44 44) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R Z7188 u88 88),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4888 u126 126),(R (R Z7803 u44 44) u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1811,(R Z5642 u126 126),Z1811,Z1811⟩,⟨(R Z2670 u56 56),Z6542,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z284,(R Z4082 u76 76),Z7332,Z284⟩,⟨(R Z1044 u22 22),(R Z5045 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2025,Z5970,Z2025,Z2025⟩,⟨(R u127 Z3063 127),Z6740,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z472,(R Z4406 u90 90),(R Z7527 u88 88),Z472⟩,⟨Z1304,Z5216,Z1304,Z1304⟩,⟨(R Z2158 u44 44),Z6134,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3317,Z6891,Z3317,Z3317⟩⟩,⟨⟨Z706,(R Z4749 u76 76),(R (R Z7662 u44 44) u108 108),Z706⟩,⟨Z1493,Z5481,Z1493,Z1493⟩,⟨(R u38 Z2368 38),(R Z6360 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3578,Z7041,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,Z3864,Z7217,Z141⟩,⟨Z939,(R Z4917 u76 76),(R (R (R Z7847 u44 44) u108 108) u116 116),Z939⟩,⟨Z1837,Z5766,Z1837,Z1837⟩,⟨(R u120 (R u118 Z2899 118) 120),(R (R Z6582 u44 44) u108 108),(R u120 (R u118 Z2899 118) 120),(R u120 (R u118 Z2899 118) 120)⟩⟩,⟨⟨(R u79 Z344 79),Z4158,(R (R (R Z7389 u44 44) u108 108) u116 116),(R u79 Z344 79)⟩,⟨(R (R u86 Z1123 86) u88 88),Z5090,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2061,Z6007,Z2061,Z2061⟩,⟨(R u63 Z3128 63),(R Z6779 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4482,(R Z7551 u88 88),(R u15 Z519 15)⟩,⟨Z1370,Z5245,Z1370,Z1370⟩,⟨(R Z2188 u108 108),(R Z6179 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3392,(R Z6929 u116 116),Z3392,Z3392⟩⟩,⟨⟨Z722,Z4776,(R (R Z7692 u44 44) u108 108),Z722⟩,⟨(R Z1525 u22 22),Z5504,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6390 u88 88) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3639,(R Z7088 u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3691,Z7130,(R u65 Z27 65)⟩,⟨(R u79 Z750 79),(R Z4822 u90 90),(R Z7727 u116 116),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5547 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),Z6454,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R Z192 u76 76),(R Z3993 u90 90),Z7249,(R Z192 u76 76)⟩,⟨Z974,(R Z4964 u76 76),Z974,Z974⟩,⟨(R (R Z1920 u102 102) u117 117),Z5828,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z2977,(R (R Z6656 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨Z394,(R Z4314 u90 90),(R Z7490 u88 88),Z394⟩,⟨Z1247,Z5134,Z1247,Z1247⟩,⟨Z2108,Z6058,Z2108,Z2108⟩,⟨(R u63 Z3242 63),Z6828,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4634,(R (R Z7613 u44 44) u108 108),(R u15 Z634 15)⟩,⟨(R u32 Z1405 32),Z5303,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2331,Z6230,Z2331,Z2331⟩,⟨Z3460,Z6978,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,Z7162,(R u1 Z44 1)⟩,⟨(R u15 Z767 15),Z4866,(R (R (R Z7760 u44 44) u108 108) u116 116),(R u15 Z767 15)⟩,⟨Z1786,(R Z5577 u90 90),Z1786,Z1786⟩,⟨Z2594,Z6512,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z237 65),Z4032,(R Z7287 u116 116),(R u65 Z237 65)⟩,⟨Z990,(R (R Z5001 u76 76) u126 126),Z990,Z990⟩,⟨Z1999,(R Z5868 u126 126),Z1999,Z1999⟩,⟨Z3018,Z6714,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),(R Z4376 u90 90),(R Z7513 u88 88),(R u65 Z440 65)⟩,⟨Z1292,Z5176,Z1292,Z1292⟩,⟨Z2135,Z6098,Z2135,Z2135⟩,⟨(R u127 Z3262 127),(R Z6853 u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z690,(R Z4718 u126 126),Z7644,Z690⟩,⟨Z1447,Z5431,Z1447,Z1447⟩,⟨(R u38 Z2356 38),Z6323,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3521,Z7012,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3799,(R Z7202 u88 88),(R u1 Z102 1)⟩,⟨(R Z885 u22 22),(R Z4893 u126 126),(R (R Z7811 u44 44) u108 108),(R Z885 u22 22)⟩,⟨Z1815,Z5670,Z1815,Z1815⟩,⟨(R u49 Z2713 49),Z6547,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4106 u76 76),(R Z7340 u116 116),(R Z295 u102 102)⟩,⟨(R u86 Z1052 86),(R (R Z5053 u76 76) u126 126),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2030,(R Z5976 u88 88),Z2030,Z2030⟩,⟨(R Z3094 u44 44),Z6747,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z480,(R (R Z4418 u90 90) u126 126),(R (R (R Z7534 u44 44) u88 88) u108 108),Z480⟩,⟨Z1308,(R Z5222 u90 90),Z1308,Z1308⟩,⟨Z2170,Z6146,Z2170,Z2170⟩,⟨Z3321,(R Z6898 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z710,Z4756,(R Z7670 u116 116),Z710⟩,⟨Z1497,Z5486,Z1497,Z1497⟩,⟨Z2387,(R Z6367 u88 88),Z2387,Z2387⟩,⟨Z3602,Z7046,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z158,Z3874,(R Z7224 u116 116),Z158⟩,⟨Z949,(R (R Z4923 u76 76) u90 90),Z949,Z949⟩,⟨Z1857,(R Z5773 u126 126),Z1857,Z1857⟩,⟨(R u49 Z2921 49),(R Z6590 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z359,Z4176,Z7411,Z359⟩,⟨Z1142,Z5098,Z1142,Z1142⟩,⟨Z2065,(R (R Z6012 u44 44) u108 108),Z2065,Z2065⟩,⟨(R u127 Z3166 127),(R Z6795 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4510 u126 126),(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),(R u79 Z555 79)⟩,⟨Z1377,(R Z5257 u126 126),Z1377,Z1377⟩,⟨Z2230,Z6191,Z2230,Z2230⟩,⟨Z3413,(R Z6947 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z728 15),Z4780,Z7698,(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5511 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2475 u44 44),Z6402,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3645,Z7096,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R Z7104 u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z735 15),Z4806,(R (R Z7707 u44 44) u108 108),(R u15 Z735 15)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z5522 u90 90),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2494,Z6414,Z2494,Z2494⟩⟩,⟨⟨Z173,Z3880,Z7231,Z173⟩,⟨Z960,(R Z4931 u76 76),Z960,Z960⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5782 u126 126),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u113 Z2946 113),(R (R Z6610 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z374,Z4202,Z7433,Z374⟩,⟨(R Z1177 u88 88),(R Z5105 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u120 Z2076 120),Z6030,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3199 u54 54),(R (R Z6803 u88 88) u116 116),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z568,Z4566,Z7567,Z568⟩,⟨Z1392,(R Z5276 u126 126),Z1392,Z1392⟩,⟨Z2241,Z6202,Z2241,Z2241⟩,⟨Z3432,(R (R (R Z6954 u44 44) u88 88) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3704,Z7136,(R u65 Z32 65)⟩,⟨(R u79 Z755 79),Z4839,Z7741,(R u79 Z755 79)⟩,⟨Z1753,(R Z5561 u90 90),Z1753,Z1753⟩,⟨(R u113 Z2532 113),(R (R Z6475 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4002,Z7264,(R u1 Z206 1)⟩,⟨Z979,(R (R Z4971 u76 76) u90 90),Z979,Z979⟩,⟨(R u38 Z1929 38),(R Z5837 u126 126),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2986,(R (R Z6674 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R Z403 u88 88),Z4332,(R Z7500 u88 88),(R Z403 u88 88)⟩,⟨Z1274,Z5152,Z1274,Z1274⟩,⟨Z2115,Z6067,Z2115,Z2115⟩,⟨(R u127 Z3251 127),Z6835,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4656,(R (R Z7626 u44 44) u108 108),(R u79 Z648 79)⟩,⟨(R u32 Z1411 32),(R Z5312 u126 126),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2344,Z6292,Z2344,Z2344⟩,⟨Z3489,(R Z6989 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,Z7169,(R u65 Z65 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z4879,(R (R Z7777 u44 44) u108 108),(R (R Z810 u76 76) u96 96)⟩,⟨Z1797,(R (R Z5586 u90 90) u126 126),Z1797,Z1797⟩,⟨(R u113 Z2633 113),(R Z6522 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4046 u126 126),(R Z7308 u88 88),(R u38 Z251 38)⟩,⟨(R Z1017 u88 88),(R Z5030 u76 76),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2006,Z5954,Z2006,Z2006⟩,⟨(R u127 Z3049 127),(R (R Z6726 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4394 u90 90),(R (R Z7519 u88 88) u116 116),(R u65 Z450 65)⟩,⟨Z1297,Z5188,Z1297,Z1297⟩,⟨Z2144,(R Z6114 u88 88),Z2144,Z2144⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z6869 u44 44) u108 108),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z695,(R (R Z4737 u76 76) u90 90),(R Z7649 u116 116),Z695⟩,⟨(R Z1471 u31 31),Z5465,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2361,(R Z6338 u116 116),Z2361,Z2361⟩,⟨Z3553,(R (R Z7027 u44 44) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R Z7208 u88 88),(R u65 Z118 65)⟩,⟨(R u86 Z902 86),(R Z4900 u126 126),Z7829,(R u86 Z902 86)⟩,⟨Z1822,(R Z5692 u126 126),Z1822,Z1822⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6558 u116 116),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4130,(R Z7350 u116 116),(R u79 Z328 79)⟩,⟨(R u86 Z1110 86),Z5066,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2037,Z5990,Z2037,Z2037⟩,⟨(R Z3119 u116 116),(R (R Z6759 u44 44) u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4450,(R (R (R Z7541 u44 44) u88 88) u108 108),(R (R Z506 u76 76) u90 90)⟩,⟨Z1344,(R Z5229 u90 90),Z1344,Z1344⟩,⟨Z2181,Z6155,Z2181,Z2181⟩,⟨Z3352,Z6907,Z3352,Z3352⟩⟩,⟨⟨Z715,Z4764,(R (R (R Z7679 u44 44) u108 108) u116 116),Z715⟩,⟨(R u32 Z1504 32),Z5492,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2399 u102 102) u126 126),(R Z6379 u88 88),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3617,(R (R Z7063 u44 44) u108 108),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,Z7111,(R u65 Z20 65)⟩,⟨(R u79 Z743 79),(R Z4813 u90 90),Z7714,(R u79 Z743 79)⟩,⟨Z1659,(R Z5528 u90 90),Z1659,Z1659⟩,⟨(R Z2503 u108 108),(R (R Z6430 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z180,Z3934,Z7237,Z180⟩,⟨Z966,(R (R Z4936 u76 76) u126 126),Z966,Z966⟩,⟨(R u38 Z1875 38),Z5817,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2955 113),Z6626,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z378,Z4222,(R (R Z7448 u44 44) u108 108),Z378⟩,⟨(R u32 Z1187 32),(R Z5113 u90 90),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2087,Z6036,Z2087,Z2087⟩,⟨(R Z3203 u54 54),Z6818,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R Z588 u44 44),Z4574,(R (R Z7583 u44 44) u108 108),(R Z588 u44 44)⟩,⟨Z1396,Z5290,Z1396,Z1396⟩,⟨Z2318,Z6211,Z2318,Z2318⟩,⟨Z3445,(R (R Z6966 u44 44) u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R Z7149 u116 116),(R u1 Z37 1)⟩,⟨(R u15 Z760 15),Z4847,(R (R Z7749 u44 44) u108 108),(R u15 Z760 15)⟩,⟨(R Z1762 u114 114),(R Z5566 u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),Z6494,(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩⟩,⟨⟨(R u1 Z213 1),Z4018,(R (R Z7273 u44 44) u108 108),(R u1 Z213 1)⟩,⟨Z983,(R (R Z4977 u76 76) u90 90),Z983,Z983⟩,⟨(R u38 Z1937 38),(R Z5849 u126 126),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2991,(R (R (R Z6679 u44 44) u108 108) u116 116),Z2991,Z2991⟩⟩,⟨⟨(R u1 Z411 1),Z4356,(R Z7504 u88 88),(R u1 Z411 1)⟩,⟨(R Z1283 u90 90),Z5165,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2122,Z6080,Z2122,Z2122⟩,⟨(R u127 Z3255 127),Z6842,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4678,Z7634,(R u79 Z659 79)⟩,⟨Z1429,(R Z5423 u90 90),Z1429,Z1429⟩,⟨Z2349,Z6308,Z2349,Z2349⟩,⟨Z3496,(R (R Z6996 u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,Z7177,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4884,(R (R (R Z7788 u44 44) u108 108) u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1801,Z5628,Z1801,Z1801⟩,⟨(R Z2645 u116 116),Z6535,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z275,(R Z4062 u76 76),(R Z7319 u88 88),Z275⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5038 u76 76),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2015,Z5960,Z2015,Z2015⟩,⟨(R u127 Z3057 127),Z6733,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z460,(R Z4400 u90 90),(R Z7524 u88 88),Z460⟩,⟨Z1301,Z5209,Z1301,Z1301⟩,⟨Z2154,Z6126,Z2154,Z2154⟩,⟨(R u127 (R u120 Z3295 120) 127),(R (R Z6877 u44 44) u108 108),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨Z703,(R Z4745 u76 76),(R Z7657 u116 116),Z703⟩,⟨Z1490,Z5469,Z1490,Z1490⟩,⟨(R u38 Z2365 38),(R Z6354 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3566,Z7033,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R Z7214 u88 88),(R u65 Z129 65)⟩,⟨Z934,(R (R Z4907 u76 76) u90 90),Z7839,Z934⟩,⟨Z1830,Z5762,Z1830,Z1830⟩,⟨(R u127 Z2850 127),Z6570,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4142,(R Z7359 u116 116),(R u79 Z340 79)⟩,⟨(R u118 (R u86 Z1120 86) 118),Z5071,(R u118 (R u86 Z1120 86) 118),(R u118 (R u86 Z1120 86) 118)⟩,⟨(R u38 Z2045 38),Z5995,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6767,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4466 u126 126),(R (R (R Z7547 u44 44) u88 88) u108 108),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1364 u31 31),(R (R Z5234 u90 90) u126 126),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2185 u108 108),Z6174,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3372,(R Z6914 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z719,Z4771,Z7688,Z719⟩,⟨(R u32 Z1513 32),(R Z5498 u126 126),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3632,(R Z7084 u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,Z7121,(R u65 Z24 65)⟩,⟨(R u79 Z747 79),(R Z4819 u90 90),(R (R Z7723 u44 44) u108 108),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5544 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2510 49),Z6446,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3978,(R (R Z7243 u44 44) u108 108),(R Z189 u76 76)⟩,⟨Z971,(R Z4959 u76 76),Z971,Z971⟩,⟨Z1912,Z5823,Z1912,Z1912⟩,⟨Z2965,(R (R Z6636 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z386,Z4238,(R (R (R Z7480 u44 44) u108 108) u116 116),Z386⟩,⟨(R (R Z1205 u22 22) u56 56),Z5128,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2104,(R Z6046 u88 88),Z2104,Z2104⟩,⟨(R u63 Z3237 63),(R (R Z6824 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z618,(R Z4588 u126 126),Z7596,Z618⟩,⟨(R u32 Z1400 32),(R Z5297 u126 126),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2328,Z6219,Z2328,Z2328⟩,⟨Z3455,Z6974,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,Z7157,(R u1 Z41 1)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4862,Z7755,(R u32 (R u15 Z764 15) 32)⟩,⟨Z1773,(R (R Z5571 u90 90) u126 126),Z1773,Z1773⟩,⟨(R u49 Z2549 49),Z6504,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4026,(R (R Z7283 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z987,(R Z4992 u76 76),Z987,Z987⟩,⟨(R (R u38 Z1950 38) u54 54),(R Z5859 u126 126),(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R (R Z3015 u90 90) u114 114),(R (R Z6688 u44 44) u108 108),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4368 u126 126),(R (R Z7509 u88 88) u116 116),(R u1 Z426 1)⟩,⟨Z1289,Z5170,Z1289,Z1289⟩,⟨Z2131,Z6086,Z2131,Z2131⟩,⟨(R u127 Z3259 127),Z6847,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z682,(R Z4708 u126 126),(R Z7640 u116 116),Z682⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5427 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u38 Z2353 38),Z6314,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3505,Z7005,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,Z7190,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4889,(R Z7805 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1812,Z5648,Z1812,Z1812⟩,⟨Z2671,Z6543,Z2671,Z2671⟩⟩,⟨⟨(R u86 Z285 86),(R Z4084 u76 76),Z7333,(R u86 Z285 86)⟩,⟨(R Z1046 u22 22),(R (R Z5046 u76 76) u126 126),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2027,Z5972,Z2027,Z2027⟩,⟨Z3068,Z6742,Z3068,Z3068⟩⟩,⟨⟨Z473,(R Z4408 u90 90),(R (R Z7528 u88 88) u116 116),Z473⟩,⟨Z1305,Z5218,Z1305,Z1305⟩,⟨Z2167,Z6135,Z2167,Z2167⟩,⟨Z3318,Z6894,Z3318,Z3318⟩⟩,⟨⟨Z707,(R (R Z4750 u76 76) u126 126),Z7663,Z707⟩,⟨Z1494,Z5482,Z1494,Z1494⟩,⟨Z2375,(R Z6362 u88 88),Z2375,Z2375⟩,⟨Z3579,Z7042,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z146,Z3866,Z7218,Z146⟩,⟨Z940,(R Z4919 u76 76),Z940,Z940⟩,⟨Z1845,(R Z5767 u126 126),Z1845,Z1845⟩,⟨(R u120 (R (R Z2910 u88 88) u116 116) 120),(R (R Z6583 u44 44) u108 108),(R u120 (R (R Z2910 u88 88) u116 116) 120),(R u120 (R (R Z2910 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u79 Z346 79),Z4164,(R (R Z7391 u44 44) u108 108),(R u79 Z346 79)⟩,⟨Z1129,Z5092,Z1129,Z1129⟩,⟨(R u120 Z2062 120),Z6008,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u63 Z3140 63),(R (R Z6788 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4494,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u15 Z531 15)⟩,⟨Z1371,Z5248,Z1371,Z1371⟩,⟨Z2189,(R Z6180 u88 88),Z2189,Z2189⟩,⟨Z3393,(R (R Z6941 u44 44) u108 108),Z3393,Z3393⟩⟩,⟨⟨Z723,Z4777,Z7693,Z723⟩,⟨(R u86 Z1534 86),(R Z5505 u126 126),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6391 u88 88) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3641,(R (R (R Z7090 u44 44) u88 88) u108 108),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3697,Z7131,(R u65 Z28 65)⟩,⟨(R u79 Z751 79),(R Z4824 u90 90),Z7729,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5549 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),Z6455,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R Z193 u76 76),(R Z3994 u90 90),(R (R Z7252 u44 44) u108 108),(R Z193 u76 76)⟩,⟨Z975,(R (R Z4965 u76 76) u126 126),Z975,Z975⟩,⟨(R (R Z1922 u102 102) u117 117),Z5830,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2978,Z6660,Z2978,Z2978⟩⟩,⟨⟨Z397,(R Z4316 u90 90),(R Z7491 u88 88),Z397⟩,⟨Z1248,(R Z5137 u126 126),Z1248,Z1248⟩,⟨Z2109,Z6060,Z2109,Z2109⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6829,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z643,Z4636,Z7617,Z643⟩,⟨(R u32 Z1406 32),Z5305,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2338,Z6232,Z2338,Z2338⟩,⟨Z3462,(R Z6979 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R (R Z7163 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4867 u126 126),(R (R Z7762 u44 44) u108 108),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1787,(R Z5579 u90 90),Z1787,Z1787⟩,⟨(R u49 Z2597 49),(R (R Z6514 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4034,Z7289,(R u65 Z238 65)⟩,⟨Z998,(R Z5013 u76 76),Z998,Z998⟩,⟨Z2001,(R Z5871 u126 126),Z2001,Z2001⟩,⟨(R u63 Z3024 63),Z6715,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4382 u90 90),(R Z7514 u88 88),(R u65 Z441 65)⟩,⟨Z1293,(R Z5177 u126 126),Z1293,Z1293⟩,⟨Z2136,Z6100,Z2136,Z2136⟩,⟨(R u127 Z3263 127),(R (R Z6858 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z691,(R Z4720 u126 126),Z7645,Z691⟩,⟨Z1452,Z5436,Z1452,Z1452⟩,⟨(R u38 Z2357 38),Z6326,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3524,(R (R Z7017 u44 44) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,(R Z7203 u88 88),(R u1 Z104 1)⟩,⟨(R Z886 u22 22),Z4894,(R (R Z7818 u44 44) u108 108),(R Z886 u22 22)⟩,⟨Z1817,(R Z5671 u126 126),Z1817,Z1817⟩,⟨(R u49 Z2719 49),Z6548,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z300,(R Z4114 u76 76),Z7342,Z300⟩,⟨(R u86 Z1057 86),Z5058,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u38 Z2031 38),Z5978,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R Z3096 u44 44),Z6748,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z483,(R (R Z4420 u90 90) u126 126),(R Z7535 u88 88),Z483⟩,⟨Z1311,(R Z5223 u90 90),Z1311,Z1311⟩,⟨Z2171,Z6147,Z2171,Z2171⟩,⟨Z3324,Z6900,Z3324,Z3324⟩⟩,⟨⟨Z711,Z4758,Z7672,Z711⟩,⟨Z1499,(R Z5487 u126 126),Z1499,Z1499⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z6368 u88 88),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3613,(R (R Z7048 u44 44) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z159,Z3875,Z7226,Z159⟩,⟨Z950,(R Z4924 u76 76),Z950,Z950⟩,⟨(R (R Z1865 u108 108) u116 116),Z5774,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u49 Z2930 49),(R Z6591 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z365,Z4182,Z7412,Z365⟩,⟨(R Z1150 u31 31),Z5100,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u120 Z2066 120),Z6015,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R (R Z3175 u117 117) u126 126),(R Z6796 u88 88),(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4512 u126 126),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u79 Z556 79)⟩,⟨Z1381,Z5269,Z1381,Z1381⟩,⟨(R Z2236 u108 108),Z6194,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3415,(R Z6948 u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z730 15),Z4782,(R (R Z7700 u44 44) u108 108),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5514 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2476 u44 44),Z6408,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3647,Z7097,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3670,Z7106,(R u1 Z9 1)⟩,⟨(R u15 Z737 15),Z4809,(R Z7709 u116 116),(R u15 Z737 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5524 u90 90),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2495,Z6418,Z2495,Z2495⟩⟩,⟨⟨Z174,Z3881,(R (R Z7233 u44 44) u108 108),Z174⟩,⟨Z961,(R Z4932 u76 76),Z961,Z961⟩,⟨Z1871,Z5784,Z1871,Z1871⟩,⟨(R u113 Z2947 113),(R (R Z6611 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z375,Z4206,Z7437,Z375⟩,⟨(R Z1179 u88 88),(R Z5107 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2078 u102 102),Z6031,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3200,(R Z6805 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z576,Z4568,Z7568,Z576⟩,⟨Z1393,Z5286,Z1393,Z1393⟩,⟨Z2295,Z6203,Z2295,Z2295⟩,⟨Z3434,(R Z6955 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3706,(R (R Z7140 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u79 Z757 79),Z4841,(R (R Z7743 u44 44) u108 108),(R u79 Z757 79)⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5562 u90 90),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u113 Z2533 113),(R (R Z6476 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4004,(R (R Z7267 u44 44) u108 108),(R u1 Z207 1)⟩,⟨Z980,(R (R Z4972 u76 76) u90 90),Z980,Z980⟩,⟨(R u38 Z1931 38),Z5839,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2988,(R (R Z6675 u44 44) u108 108),Z2988,Z2988⟩⟩,⟨⟨(R Z404 u88 88),Z4340,(R Z7501 u88 88),(R Z404 u88 88)⟩,⟨Z1277,Z5153,Z1277,Z1277⟩,⟨Z2116,Z6070,Z2116,Z2116⟩,⟨(R u127 Z3252 127),(R Z6836 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4660,(R Z7627 u116 116),(R u79 Z656 79)⟩,⟨(R u32 Z1412 32),(R Z5418 u90 90),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2345,(R Z6295 u88 88),Z2345,Z2345⟩,⟨Z3491,Z6993,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R Z7171 u116 116),(R u65 Z66 65)⟩,⟨Z811,Z4881,(R Z7779 u116 116),Z811⟩,⟨Z1798,Z5613,Z1798,Z1798⟩,⟨(R u113 Z2634 113),Z6530,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4048 u126 126),(R Z7309 u88 88),(R u38 Z256 38)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5032 u76 76),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2007,Z5955,Z2007,Z2007⟩,⟨(R u127 Z3050 127),Z6727,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4395 u90 90),(R Z7521 u88 88),(R u65 Z452 65)⟩,⟨Z1298,(R Z5189 u126 126),Z1298,Z1298⟩,⟨Z2145,Z6118,Z2145,Z2145⟩,⟨(R u63 Z3270 63),Z6873,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z696,(R Z4741 u76 76),Z7651,Z696⟩,⟨Z1479,Z5466,Z1479,Z1479⟩,⟨(R u38 Z2362 38),Z6346,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3555,(R (R (R Z7028 u44 44) u108 108) u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3849,(R (R (R Z7210 u44 44) u88 88) u108 108),(R u65 Z126 65)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z4903 u126 126),(R (R Z7833 u44 44) u108 108),(R (R Z914 u90 90) u114 114)⟩,⟨Z1824,Z5703,Z1824,Z1824⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z6559 u116 116),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4134 u90 90),Z7352,(R u79 Z331 79)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z5067,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2039,Z5991,Z2039,Z2039⟩,⟨(R Z3120 u108 108),Z6760,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4454,(R Z7542 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨Z1355,(R Z5230 u90 90),Z1355,Z1355⟩,⟨Z2182,(R Z6158 u116 116),Z2182,Z2182⟩,⟨Z3355,Z6909,Z3355,Z3355⟩⟩,⟨⟨Z716,Z4766,(R (R Z7681 u44 44) u108 108),Z716⟩,⟨Z1507,(R Z5493 u126 126),Z1507,Z1507⟩,⟨(R (R Z2400 u102 102) u126 126),(R Z6380 u88 88),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨Z3618,Z7071,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,Z7112,(R u65 Z21 65)⟩,⟨(R u79 Z744 79),(R Z4814 u90 90),(R Z7715 u116 116),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5530 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2504,(R (R Z6431 u44 44) u108 108),Z2504,Z2504⟩⟩,⟨⟨Z183,Z3959,Z7238,Z183⟩,⟨Z967,(R (R Z4952 u76 76) u90 90),Z967,Z967⟩,⟨(R u38 Z1879 38),Z5818,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2956 113),Z6628,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z379,Z4228,(R Z7450 u116 116),Z379⟩,⟨Z1188,(R (R Z5114 u90 90) u126 126),Z1188,Z1188⟩,⟨Z2095,Z6039,Z2095,Z2095⟩,⟨(R u63 Z3232 63),Z6819,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4576,Z7587,(R Z589 u44 44)⟩,⟨Z1397,(R Z5291 u126 126),Z1397,Z1397⟩,⟨Z2319,(R (R Z6214 u44 44) u108 108),Z2319,Z2319⟩,⟨Z3451,Z6967,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,Z7151,(R u1 Z38 1)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4848 u126 126),Z7750,(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5567 u90 90),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u49 Z2543 49),Z6495,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4020,Z7274,(R u65 Z221 65)⟩,⟨Z984,(R Z4981 u76 76),Z984,Z984⟩,⟨(R u38 Z1939 38),(R Z5852 u126 126),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2994,(R (R (R Z6680 u44 44) u108 108) u116 116),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z414 1),Z4362,(R Z7505 u88 88),(R u1 Z414 1)⟩,⟨(R Z1285 u90 90),Z5166,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2125,(R (R Z6082 u44 44) u108 108),Z2125,Z2125⟩,⟨(R u127 Z3256 127),(R (R Z6843 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4680,Z7636,(R u79 Z660 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5424 u90 90),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2350 38),Z6310,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3498,Z6997,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R (R Z7183 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4885,(R (R Z7798 u44 44) u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1808,Z5630,Z1808,Z1808⟩,⟨(R Z2668 u56 56),Z6538,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4064 u76 76),Z7320,(R u86 Z276 86)⟩,⟨Z1023,(R Z5040 u76 76),Z1023,Z1023⟩,⟨Z2016,Z5963,Z2016,Z2016⟩,⟨(R u127 Z3061 127),Z6735,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z463,(R Z4402 u90 90),(R Z7525 u88 88),Z463⟩,⟨Z1302,Z5212,Z1302,Z1302⟩,⟨Z2155,Z6130,Z2155,Z2155⟩,⟨(R u127 Z3296 127),Z6884,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z704,(R Z4746 u76 76),Z7659,Z704⟩,⟨Z1491,Z5471,Z1491,Z1491⟩,⟨(R u38 Z2366 38),(R Z6358 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3572,(R Z7039 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,Z7215,(R u65 Z130 65)⟩,⟨Z935,(R Z4909 u76 76),(R (R (R Z7843 u44 44) u108 108) u116 116),Z935⟩,⟨Z1831,Z5763,Z1831,Z1831⟩,⟨(R u127 Z2852 127),Z6571,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4150,(R (R Z7378 u44 44) u108 108),(R u79 Z341 79)⟩,⟨(R u118 (R u86 Z1121 86) 118),(R Z5072 u126 126),(R u118 (R u86 Z1121 86) 118),(R u118 (R u86 Z1121 86) 118)⟩,⟨Z2048,Z5998,Z2048,Z2048⟩,⟨Z3124,(R (R Z6774 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z512,Z4474,(R Z7548 u88 88),Z512⟩,⟨(R Z1366 u31 31),Z5237,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2186 u108 108),Z6175,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3375,Z6920,Z3375,Z3375⟩⟩,⟨⟨Z720,Z4772,Z7689,Z720⟩,⟨(R u32 Z1516 32),Z5499,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6386 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3633,(R Z7085 u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,(R (R Z7123 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u79 Z748 79),(R Z4820 u90 90),(R (R (R Z7724 u44 44) u108 108) u116 116),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5545 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2511 49),Z6448,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z190,Z3982,Z7244,Z190⟩,⟨Z972,(R Z4961 u76 76),Z972,Z972⟩,⟨(R (R Z1918 u102 102) u117 117),Z5824,(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,⟨Z2969,(R (R Z6654 u44 44) u108 108),Z2969,Z2969⟩⟩,⟨⟨Z390,Z4246,(R (R Z7482 u44 44) u108 108),Z390⟩,⟨Z1235,Z5130,Z1235,Z1235⟩,⟨Z2105,Z6050,Z2105,Z2105⟩,⟨(R u63 Z3239 63),Z6825,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4622,Z7604,(R u15 Z621 15)⟩,⟨(R u32 Z1401 32),Z5299,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2329,Z6220,Z2329,Z2329⟩,⟨Z3456,Z6975,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R (R Z7158 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u15 Z765 15),Z4863,Z7758,(R u15 Z765 15)⟩,⟨Z1774,(R Z5573 u90 90),Z1774,Z1774⟩,⟨(R u49 Z2550 49),Z6507,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4028,(R (R (R Z7284 u44 44) u108 108) u116 116),(R u65 Z232 65)⟩,⟨Z988,(R Z4998 u76 76),Z988,Z988⟩,⟨Z1977,Z5864,Z1977,Z1977⟩,⟨(R (R (R Z3016 u90 90) u114 114) u126 126),(R Z6706 u116 116),(R (R (R Z3016 u90 90) u114 114) u126 126),(R (R (R Z3016 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4370 u90 90),(R Z7511 u88 88),(R u65 Z434 65)⟩,⟨Z1290,Z5173,Z1290,Z1290⟩,⟨Z2133,(R Z6090 u116 116),Z2133,Z2133⟩,⟨(R u127 Z3260 127),Z6849,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z688,Z4714,Z7642,Z688⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5429 u90 90),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2354,Z6318,Z2354,Z2354⟩,⟨Z3517,Z7009,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,Z7191,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4890,(R (R Z7808 u44 44) u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1813,(R Z5649 u126 126),Z1813,Z1813⟩,⟨(R Z2672 u56 56),Z6544,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4090 u76 76),Z7336,(R u86 Z287 86)⟩,⟨(R Z1048 u22 22),(R Z5049 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2028,(R Z5974 u88 88),Z2028,Z2028⟩,⟨Z3071,(R (R Z6743 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z475,(R Z4414 u90 90),(R Z7530 u88 88),Z475⟩,⟨Z1306,Z5220,Z1306,Z1306⟩,⟨Z2168,Z6138,Z2168,Z2168⟩,⟨Z3319,Z6895,Z3319,Z3319⟩⟩,⟨⟨Z708,Z4751,(R (R Z7668 u44 44) u108 108),Z708⟩,⟨Z1495,Z5483,Z1495,Z1495⟩,⟨Z2378,(R Z6363 u88 88),Z2378,Z2378⟩,⟨Z3589,Z7043,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z150,Z3868,Z7220,Z150⟩,⟨Z941,(R (R Z4920 u76 76) u126 126),Z941,Z941⟩,⟨Z1848,Z5770,Z1848,Z1848⟩,⟨Z2912,(R (R Z6584 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨Z349,Z4170,(R Z7400 u88 88),Z349⟩,⟨Z1130,Z5094,Z1130,Z1130⟩,⟨Z2063,(R (R Z6010 u44 44) u108 108),Z2063,Z2063⟩,⟨(R u127 Z3162 127),(R Z6793 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4498,(R Z7556 u88 88),(R u79 Z550 79)⟩,⟨Z1375,Z5254,Z1375,Z1375⟩,⟨(R Z2212 u44 44),Z6184,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3395,(R Z6943 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z726 15),Z4778,(R Z7694 u116 116),(R u15 Z726 15)⟩,⟨(R (R (R Z1549 u90 90) u96 96) u126 126),(R Z5508 u126 126),(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R (R Z1549 u90 90) u96 96) u126 126)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6398 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3642,(R Z7091 u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3699,(R (R Z7132 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u79 Z752 79),(R (R Z4825 u90 90) u126 126),Z7734,(R u79 Z752 79)⟩,⟨Z1712,(R (R Z5550 u90 90) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2522 49),Z6456,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨Z194,(R Z3996 u90 90),Z7253,Z194⟩,⟨Z976,(R (R Z4966 u76 76) u90 90),Z976,Z976⟩,⟨(R u38 Z1925 38),(R Z5831 u126 126),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2980,(R Z6662 u116 116),Z2980,Z2980⟩⟩,⟨⟨(R Z400 u88 88),Z4322,(R Z7492 u88 88),(R Z400 u88 88)⟩,⟨Z1259,Z5149,Z1259,Z1259⟩,⟨Z2110,Z6062,Z2110,Z2110⟩,⟨(R u127 Z3248 127),Z6830,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4644,(R (R Z7618 u44 44) u108 108),(R u79 Z645 79)⟩,⟨(R u32 Z1407 32),(R Z5306 u126 126),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2341,(R (R Z6274 u44 44) u108 108),Z2341,Z2341⟩,⟨Z3465,Z6982,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R (R (R Z7164 u44 44) u108 108) u116 116),(R u65 Z62 65)⟩,⟨(R u79 Z786 79),Z4876,Z7765,(R u79 Z786 79)⟩,⟨Z1788,(R (R Z5580 u90 90) u126 126),Z1788,Z1788⟩,⟨(R u49 Z2598 49),(R (R Z6515 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4036,(R Z7291 u116 116),(R u65 Z239 65)⟩,⟨Z999,(R Z5017 u76 76),Z999,Z999⟩,⟨Z2002,Z5879,Z2002,Z2002⟩,⟨(R u63 Z3025 63),Z6719,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4384 u90 90),(R Z7515 u88 88),(R u65 Z446 65)⟩,⟨Z1294,Z5179,Z1294,Z1294⟩,⟨Z2141,Z6102,Z2141,Z2141⟩,⟨Z3264,(R (R Z6864 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z692,(R Z4733 u76 76),Z7646,Z692⟩,⟨Z1464,(R Z5442 u126 126),Z1464,Z1464⟩,⟨Z2358,(R (R Z6330 u44 44) u108 108),Z2358,Z2358⟩,⟨Z3525,Z7018,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R Z7204 u88 88),(R u65 Z115 65)⟩,⟨(R Z887 u22 22),Z4896,(R (R Z7823 u44 44) u108 108),(R Z887 u22 22)⟩,⟨Z1818,Z5681,Z1818,Z1818⟩,⟨Z2806,(R (R Z6550 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4118 u76 76) u126 126),Z7343,(R u15 Z308 15)⟩,⟨(R Z1075 u117 117),(R Z5059 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u38 Z2032 38),Z5980,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3101,(R Z6750 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z484,Z4430,(R (R Z7536 u88 88) u116 116),Z484⟩,⟨Z1312,(R Z5225 u90 90),Z1312,Z1312⟩,⟨Z2172,(R (R Z6150 u44 44) u108 108),Z2172,Z2172⟩,⟨Z3325,(R Z6903 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z712,Z4760,(R (R Z7673 u44 44) u108 108),Z712⟩,⟨Z1500,Z5488,Z1500,Z1500⟩,⟨(R Z2396 u102 102),(R Z6371 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3614,(R Z7050 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z160,Z3876,Z7227,Z160⟩,⟨Z951,(R Z4925 u76 76),Z951,Z951⟩,⟨(R Z1867 u116 116),Z5775,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u49 Z2932 49),Z6598,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z366,(R Z4186 u126 126),Z7423,Z366⟩,⟨(R Z1154 u31 31),(R Z5101 u126 126),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u120 Z2073 120),(R Z6018 u116 116),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3184,(R Z6799 u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z557 79),Z4560,(R (R Z7561 u88 88) u116 116),(R u79 Z557 79)⟩,⟨Z1388,Z5271,Z1388,Z1388⟩,⟨(R Z2237 u108 108),Z6195,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3417,(R Z6949 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z731 15),(R Z4783 u126 126),Z7701,(R u15 Z731 15)⟩,⟨(R u32 Z1617 32),(R Z5517 u90 90),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2477 u44 44),Z6410,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3649,Z7098,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3672,Z7107,(R u1 Z18 1)⟩,⟨(R (R u15 Z741 15) u31 31),Z4811,Z7711,(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5525 u90 90),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R Z2501 u108 108),Z6426,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z177,Z3882,Z7234,Z177⟩,⟨Z963,(R Z4933 u76 76),Z963,Z963⟩,⟨(R u38 Z1873 38),(R Z5785 u126 126),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2952 113),(R (R Z6612 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z376,Z4214,(R (R Z7439 u44 44) u108 108),Z376⟩,⟨(R Z1180 u88 88),(R Z5108 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2083,Z6034,Z2083,Z2083⟩,⟨(R Z3201 u54 54),(R (R Z6813 u44 44) u108 108),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z579,Z4570,(R (R Z7573 u44 44) u108 108),Z579⟩,⟨Z1394,Z5287,Z1394,Z1394⟩,⟨Z2300,Z6204,Z2300,Z2300⟩,⟨Z3437,(R (R Z6956 u88 88) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3710,Z7144,Z35⟩,⟨Z758,Z4843,Z7744,Z758⟩,⟨(R Z1760 u102 102),(R Z5564 u90 90),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2537 113),(R Z6482 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z211 1),Z4010,Z7268,(R u1 Z211 1)⟩,⟨Z981,(R (R Z4973 u76 76) u90 90),Z981,Z981⟩,⟨(R u38 Z1933 38),(R Z5846 u126 126),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2989,(R (R Z6676 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R Z405 u88 88),Z4350,(R Z7502 u88 88),(R Z405 u88 88)⟩,⟨Z1280,Z5155,Z1280,Z1280⟩,⟨Z2119,Z6076,Z2119,Z2119⟩,⟨(R u127 Z3253 127),Z6839,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4668,(R Z7631 u116 116),(R u79 Z657 79)⟩,⟨(R u32 Z1413 32),(R Z5419 u90 90),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2347,(R Z6296 u88 88),Z2347,Z2347⟩,⟨Z3493,Z6994,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R Z7174 u88 88),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4882 u126 126),(R (R Z7782 u44 44) u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1799,Z5615,Z1799,Z1799⟩,⟨(R u113 Z2635 113),Z6532,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4050 u76 76),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u38 Z262 38)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5034 u76 76),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2009,Z5958,Z2009,Z2009⟩,⟨(R u127 Z3051 127),(R Z6728 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z455,(R Z4396 u90 90),(R Z7522 u88 88),Z455⟩,⟨Z1299,(R Z5192 u126 126),Z1299,Z1299⟩,⟨Z2146,Z6120,Z2146,Z2146⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z6874 u44 44) u108 108),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z697,(R Z4743 u76 76),Z7653,Z697⟩,⟨Z1480,Z5467,Z1480,Z1480⟩,⟨(R u38 Z2363 38),Z6348,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3557,(R (R Z7030 u44 44) u108 108),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R Z7211 u88 88),(R u65 Z127 65)⟩,⟨Z917,(R Z4904 u76 76),(R (R (R Z7834 u44 44) u108 108) u116 116),Z917⟩,⟨Z1825,(R Z5704 u126 126),Z1825,Z1825⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6566,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4136 u90 90),Z7355,(R u79 Z334 79)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z5068,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u38 Z2041 38),Z5992,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6761 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4456,(R (R Z7543 u88 88) u116 116),(R (R Z509 u76 76) u90 90)⟩,⟨Z1357,(R Z5231 u90 90),Z1357,Z1357⟩,⟨(R Z2183 u108 108),Z6166,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3357,(R (R Z6912 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z717,(R Z4767 u126 126),(R Z7682 u116 116),Z717⟩,⟨Z1510,Z5495,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3619,(R Z7082 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R (R Z7113 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u79 Z745 79),(R Z4816 u90 90),Z7717,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5531 u90 90) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2505 u108 108),(R (R Z6432 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z186,(R Z3974 u76 76),Z7240,Z186⟩,⟨Z969,(R Z4956 u76 76),Z969,Z969⟩,⟨Z1891,Z5819,Z1891,Z1891⟩,⟨(R u113 Z2958 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z380,Z4230,(R (R Z7469 u44 44) u108 108),Z380⟩,⟨(R u32 Z1190 32),Z5117,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2096,Z6042,Z2096,Z2096⟩,⟨(R u63 Z3234 63),Z6820,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4584,(R (R Z7592 u44 44) u108 108),(R Z590 u44 44)⟩,⟨Z1398,Z5294,Z1398,Z1398⟩,⟨Z2326,(R (R Z6215 u44 44) u108 108),Z2326,Z2326⟩,⟨Z3452,Z6971,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,(R (R Z7153 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u15 Z762 15),Z4860,(R Z7751 u116 116),(R u15 Z762 15)⟩,⟨Z1765,(R Z5568 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2544 49),Z6498,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4022,Z7277,(R u65 Z225 65)⟩,⟨Z985,(R Z4989 u76 76),Z985,Z985⟩,⟨(R u38 Z1942 38),Z5853,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z3012 u114 114) u126 126),(R (R Z6686 u44 44) u108 108),(R (R Z3012 u114 114) u126 126),(R (R Z3012 u114 114) u126 126)⟩⟩,⟨⟨(R u1 Z415 1),Z4364,(R (R (R Z7507 u44 44) u88 88) u108 108),(R u1 Z415 1)⟩,⟨(R Z1286 u90 90),Z5167,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2128,(R (R Z6083 u44 44) u108 108),Z2128,Z2128⟩,⟨(R u127 Z3257 127),Z6844,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,Z4694,(R (R Z7638 u44 44) u108 108),Z671⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5425 u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2351,Z6311,Z2351,Z2351⟩,⟨Z3500,Z7000,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z87,Z3773,(R Z7185 u116 116),Z87⟩,⟨(R u113 (R u65 Z847 65) 113),Z4887,Z7799,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1810,Z5639,Z1810,Z1810⟩,⟨(R Z2669 u56 56),Z6540,(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4066 u76 76) u90 90),Z7321,(R u86 Z281 86)⟩,⟨Z1038,(R Z5043 u76 76),Z1038,Z1038⟩,⟨Z2024,Z5964,Z2024,Z2024⟩,⟨(R u127 Z3062 127),Z6738,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z471,(R Z4404 u90 90),(R (R (R Z7526 u44 44) u88 88) u108 108),Z471⟩,⟨Z1303,Z5215,Z1303,Z1303⟩,⟨Z2156,Z6132,Z2156,Z2156⟩,⟨(R u127 (R u120 Z3298 120) 127),(R Z6887 u88 88),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨Z705,(R Z4747 u76 76),Z7660,Z705⟩,⟨Z1492,(R Z5472 u126 126),Z1492,Z1492⟩,⟨Z2367,(R Z6359 u88 88),Z2367,Z2367⟩,⟨Z3575,Z7040,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z3863,Z7216,Z139⟩,⟨Z938,(R Z4911 u76 76),(R (R Z7845 u44 44) u108 108),Z938⟩,⟨Z1834,Z5764,Z1834,Z1834⟩,⟨(R u120 (R u118 Z2888 118) 120),Z6579,(R u120 (R u118 Z2888 118) 120),(R u120 (R u118 Z2888 118) 120)⟩⟩,⟨⟨(R u79 Z343 79),Z4152,(R (R Z7388 u44 44) u108 108),(R u79 Z343 79)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R Z5088 u90 90),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R Z2055 u56 56),Z6000,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u63 Z3127 63),(R Z6776 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4476,(R (R Z7549 u88 88) u116 116),(R u15 Z518 15)⟩,⟨Z1369,Z5243,Z1369,Z1369⟩,⟨Z2187,(R Z6178 u88 88),Z2187,Z2187⟩,⟨Z3378,(R (R Z6927 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z721,Z4774,Z7690,Z721⟩,⟨Z1519,(R Z5502 u126 126),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6388 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3637,(R Z7087 u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,Z7127,(R u65 Z26 65)⟩,⟨(R u79 Z749 79),(R Z4821 u90 90),(R (R Z7726 u44 44) u108 108),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5546 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),Z6450,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3990,Z7247,(R Z191 u76 76)⟩,⟨Z973,(R Z4962 u76 76),Z973,Z973⟩,⟨(R Z1919 u102 102),(R Z5827 u126 126),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2976,(R (R Z6655 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨Z392,(R Z4250 u126 126),(R Z7489 u88 88),Z392⟩,⟨Z1236,Z5132,Z1236,Z1236⟩,⟨Z2107,Z6054,Z2107,Z2107⟩,⟨(R u63 Z3241 63),(R Z6826 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4626,(R Z7609 u116 116),(R u15 Z622 15)⟩,⟨Z1404,(R Z5302 u126 126),Z1404,Z1404⟩,⟨Z2330,(R Z6222 u116 116),Z2330,Z2330⟩,⟨Z3458,(R (R Z6977 u44 44) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,Z7159,(R u1 Z43 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4864,(R (R Z7759 u44 44) u108 108),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1783,(R Z5575 u90 90),Z1783,Z1783⟩,⟨(R u49 Z2551 49),Z6511,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4030,(R (R Z7286 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z989,(R Z5000 u76 76),Z989,Z989⟩,⟨Z1978,(R Z5865 u126 126),Z1978,Z1978⟩,⟨(R (R (R Z3017 u90 90) u114 114) u126 126),Z6713,(R (R (R Z3017 u90 90) u114 114) u126 126),(R (R (R Z3017 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4374 u90 90),(R Z7512 u88 88),(R u65 Z437 65)⟩,⟨Z1291,Z5174,Z1291,Z1291⟩,⟨Z2134,(R Z6091 u116 116),Z2134,Z2134⟩,⟨(R u127 Z3261 127),(R (R Z6851 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z689,Z4716,Z7643,Z689⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5430 u90 90) u126 126),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2355,Z6322,Z2355,Z2355⟩,⟨Z3519,(R (R Z7011 u44 44) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3797,(R (R Z7197 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z864,Z4892,(R (R (R Z7809 u44 44) u108 108) u116 116),Z864⟩,⟨Z1814,Z5668,Z1814,Z1814⟩,⟨(R Z2673 u56 56),Z6546,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4096 u76 76),(R (R Z7338 u44 44) u108 108),(R u86 Z290 86)⟩,⟨(R u86 Z1051 86),(R Z5052 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2029,(R Z5975 u88 88),Z2029,Z2029⟩,⟨Z3086,Z6744,Z3086,Z3086⟩⟩,⟨⟨Z478,(R Z4416 u90 90),(R Z7532 u88 88),Z478⟩,⟨Z1307,(R Z5221 u126 126),Z1307,Z1307⟩,⟨Z2169,Z6139,Z2169,Z2169⟩,⟨Z3320,(R (R Z6896 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z709,(R Z4754 u90 90),Z7669,Z709⟩,⟨Z1496,Z5484,Z1496,Z1496⟩,⟨Z2381,(R Z6364 u88 88),Z2381,Z2381⟩,⟨Z3596,Z7044,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z152,Z3873,(R (R Z7222 u44 44) u108 108),Z152⟩,⟨Z948,(R Z4922 u76 76),Z948,Z948⟩,⟨Z1851,Z5772,Z1851,Z1851⟩,⟨(R u49 Z2920 49),Z6587,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,Z4174,(R (R (R Z7406 u44 44) u88 88) u108 108),Z353⟩,⟨Z1141,Z5095,Z1141,Z1141⟩,⟨(R u120 Z2064 120),(R (R Z6011 u44 44) u108 108),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u127 Z3163 127),(R Z6794 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4500,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u79 Z551 79)⟩,⟨Z1376,Z5256,Z1376,Z1376⟩,⟨(R Z2214 u44 44),Z6190,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3397,(R Z6946 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z727 15),Z4779,Z7696,(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5509 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2454,(R Z6400 u88 88),Z2454,Z2454⟩,⟨Z3644,(R Z7094 u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3701,Z7133,(R u65 Z30 65)⟩,⟨(R u79 Z753 79),Z4828,(R (R Z7736 u44 44) u108 108),(R u79 Z753 79)⟩,⟨(R u38 Z1723 38),(R Z5559 u90 90),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2524 49),Z6458,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3997,Z7256,(R u1 Z200 1)⟩,⟨Z977,(R (R Z4967 u76 76) u90 90),Z977,Z977⟩,⟨(R u38 Z1926 38),Z5833,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2981,Z6670,Z2981,Z2981⟩⟩,⟨⟨Z401,Z4324,(R Z7494 u88 88),Z401⟩,⟨Z1260,Z5150,Z1260,Z1260⟩,⟨Z2112,Z6064,Z2112,Z2112⟩,⟨(R u127 Z3249 127),Z6832,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4646 u126 126),(R (R Z7623 u44 44) u108 108),(R u79 Z646 79)⟩,⟨Z1408,Z5308,Z1408,Z1408⟩,⟨Z2342,(R (R Z6275 u44 44) u108 108),Z2342,Z2342⟩,⟨Z3467,Z6985,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R (R Z7166 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u79 Z788 79),Z4877,(R Z7767 u116 116),(R u79 Z788 79)⟩,⟨Z1789,(R Z5582 u90 90),Z1789,Z1789⟩,⟨(R u49 Z2610 49),(R (R Z6516 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z244,Z4042,(R Z7293 u88 88),Z244⟩,⟨Z1004,(R Z5019 u76 76),Z1004,Z1004⟩,⟨Z2003,(R (R Z5935 u44 44) u108 108),Z2003,Z2003⟩,⟨(R u63 Z3037 63),Z6720,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4390 u90 90),(R (R (R Z7517 u44 44) u88 88) u108 108),(R u65 Z447 65)⟩,⟨Z1295,Z5183,Z1295,Z1295⟩,⟨Z2142,Z6103,Z2142,Z2142⟩,⟨(R u63 Z3265 63),Z6865,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z693,(R Z4734 u76 76),(R (R Z7647 u44 44) u108 108),Z693⟩,⟨(R Z1469 u31 31),Z5450,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u38 Z2359 38),(R (R Z6331 u44 44) u108 108),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3536,(R (R Z7022 u44 44) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R Z7205 u88 88),(R u65 Z116 65)⟩,⟨Z888,(R Z4897 u126 126),(R (R (R Z7824 u44 44) u108 108) u116 116),Z888⟩,⟨Z1819,Z5683,Z1819,Z1819⟩,⟨(R u63 Z2824 63),(R (R Z6551 u44 44) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4120 u76 76) u126 126),Z7346,(R u15 Z309 15)⟩,⟨(R u86 Z1108 86),Z5063,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u38 Z2034 38),Z5986,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3110,Z6751,Z3110,Z3110⟩⟩,⟨⟨Z492,Z4432,(R Z7538 u88 88),Z492⟩,⟨Z1341,(R Z5227 u90 90),Z1341,Z1341⟩,⟨Z2179,(R (R Z6151 u44 44) u108 108),Z2179,Z2179⟩,⟨Z3327,Z6905,Z3327,Z3327⟩⟩,⟨⟨Z713,Z4761,Z7677,Z713⟩,⟨(R u32 Z1501 32),Z5489,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2397 u126 126),(R Z6372 u88 88),(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨Z3615,Z7052,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z164,Z3878,Z7228,Z164⟩,⟨Z952,(R Z4927 u76 76),Z952,Z952⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5778 u126 126),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u113 Z2940 113),Z6603,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z369,Z4194,Z7427,Z369⟩,⟨Z1167,(R Z5102 u90 90),Z1167,Z1167⟩,⟨Z2074,(R Z6019 u116 116),Z2074,Z2074⟩,⟨Z3196,(R (R (R Z6801 u44 44) u88 88) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R Z562 u76 76),Z4562,(R Z7563 u88 88),(R Z562 u76 76)⟩,⟨Z1389,Z5273,Z1389,Z1389⟩,⟨(R Z2238 u108 108),Z6196,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3418,(R Z6951 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z732 15),(R Z4799 u90 90),(R Z7702 u116 116),(R u15 Z732 15)⟩,⟨(R u32 Z1621 32),(R Z5519 u90 90),(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨Z2478,Z6411,Z2478,Z2478⟩,⟨Z3651,Z7100,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38797 ok38797)
