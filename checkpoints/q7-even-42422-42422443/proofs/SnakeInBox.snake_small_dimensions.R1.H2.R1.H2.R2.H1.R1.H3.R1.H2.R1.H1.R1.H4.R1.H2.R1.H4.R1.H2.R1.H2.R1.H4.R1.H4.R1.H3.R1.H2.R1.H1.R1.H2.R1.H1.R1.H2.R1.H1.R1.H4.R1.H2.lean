import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s38120 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16980484285) (lf 8560280123490093989908) (lf 90117)) (node (lf 1826967) (lf 136352529055788) (lf 1826967) (lf 1826967)) (node (lf 68723570745373) (lf 837769590141796396) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218709) (lf 1004418177033715754) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 5033385995) (lf 3490077) (lf 7748542329347709157414) (lf 5033385995)) (node (lf 2751782921) (lf 7895909104260166680592) (lf 2751782921) (lf 2751782921)) (node (lf 12101424440460528091144) (lf 7822257256844736544822) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906709733) (lf 13557555274) (lf 15906709733) (lf 15906709733))) (node (node (lf 12013707411) (lf 3244363) (lf 107764756545596) (lf 12013707411)) (node (lf 131403384971431) (lf 6715398552731947221016) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092016033906830) (lf 8265123246295321624660) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 11408850952) (lf 1941613) (lf 1941613))) (node (node (lf 1946378251) (lf 3539325) (lf 129757942218856) (lf 1946378251)) (node (lf 11437512781245968695334) (lf 8265042150715703230492) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14295916741) (lf 909832137485139980) (lf 14295916741) (lf 14295916741)) (node (lf 8121147479) (lf 8707628891700623392780) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597579) (lf 2056439) (lf 8560054952304818077732) (lf 1597579)) (node (lf 10805813393) (lf 1008916278633300040) (lf 10805813393) (lf 10805813393)) (node (lf 680003) (lf 1135009369000722476) (lf 680003) (lf 680003)) (node (lf 1827035) (lf 891817741928415288) (lf 1827035) (lf 1827035))) (node (node (lf 1946296333) (lf 3260711) (lf 7674728333653995716650) (lf 1946296333)) (node (lf 128105521160359) (lf 7895990169053459496976) (lf 128105521160359) (lf 128105521160359)) (node (lf 99740291233317385788735498) (lf 1116992771199991862) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577798375) (lf 990907373118521426) (lf 16577798375) (lf 16577798375))) (node (node (lf 10182981046451145187332) (lf 3424597) (lf 108864805060676) (lf 10182981046451145187332)) (node (lf 368681) (lf 8265069170114444247064) (lf 368681) (lf 368681)) (node (lf 6510223377) (lf 1117015860944175200) (lf 6510223377) (lf 6510223377)) (node (lf 7584210991) (lf 12616957960) (lf 7584210991) (lf 7584210991))) (node (node (lf 33537050976269) (lf 1135014318145765392) (lf 33537050976269) (lf 33537050976269)) (node (lf 9076653868811560468630) (lf 1008892085954936860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951430) (lf 882810540257738772) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1693423836756623416) (lf 8707709956493916209164) (lf 1693423836756623416) (lf 1693423836756623416)))) (node (node (node (lf 11074117765) (lf 8657969249) (lf 7674728330355460833316) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 1008923970718318659) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 1008922871206674476) (lf 1630279) (lf 1630279)) (node (lf 1153045214564843680) (lf 1044940129527726140) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 5301723143) (lf 3309875) (lf 129754318340146) (lf 5301723143)) (node (lf 129205167055019) (lf 963849492611383312) (lf 129205167055019) (lf 129205167055019)) (node (lf 6241738765) (lf 8043744296414825070664) (lf 6241738765) (lf 6241738765)) (node (lf 66527500509225) (lf 1062977068226936936) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1677910035) (lf 3490145) (lf 129755526299716) (lf 1677910035)) (node (lf 12282388627) (lf 1116976278525575192) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 105014769303560) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 13959299080) (lf 8255332435) (lf 8255332435))) (node (node (lf 121506840682637) (lf 92363473387560) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416524441) (lf 1134999473395957800) (lf 12416524441) (lf 12416524441)) (node (lf 138003407855819) (lf 1062954525352886292) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 8707800028486463782924) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13356032135) (lf 3178761) (lf 8117513238520078680100) (lf 13356032135)) (node (lf 127005338443943) (lf 136352529055856) (lf 127005338443943) (lf 127005338443943)) (node (lf 7896134315035445444742) (lf 138546787516460) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990887) (lf 1044942872669577284) (lf 1990887) (lf 1990887))) (node (node (lf 5435957257) (lf 3522881) (lf 7674755362948341383224) (lf 5435957257)) (node (lf 59927477723179) (lf 756688303235072024) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523139655) (lf 963883577471844430) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117020815994978472) (lf 765702099425329160) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1253401) (lf 3482023) (lf 8560226109981379395658) (lf 1253401)) (node (lf 1466533) (lf 1116978477548273692) (lf 1466533) (lf 1466533)) (node (lf 8929206034056162730178) (lf 120952655151112) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2072819) (lf 7231862344203410636812) (lf 2072819) (lf 2072819))) (node (node (lf 221199) (lf 113262784528428) (lf 221199) (lf 221199)) (node (lf 102816351084699) (lf 9150566937645734903848) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321749) (lf 14966620196) (lf 6510321749) (lf 6510321749)) (node (lf 14020102025499227553852) (lf 8117396136133673811988) (lf 14020102025499227553852) (lf 14020102025499227553852))))) (node (node (node (node (lf 548875) (lf 1056887) (lf 7231871364596804927524) (lf 548875)) (node (lf 1318945) (lf 95668451278894) (lf 1318945) (lf 1318945)) (node (lf 139100906021021) (lf 963870381587218476) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135030266232520916) (lf 1044940128319766570) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 11476770955) (lf 3440927) (lf 129753513033766) (lf 11476770955)) (node (lf 3825541157) (lf 756683909751963664) (lf 3825541157) (lf 3825541157)) (node (lf 128107132035269) (lf 7896134305132256542774) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941733) (lf 1004423676739420234) (lf 1941733) (lf 1941733))) (node (node (lf 12013756563) (lf 3408207) (lf 8707755018878469062716) (lf 12013756563)) (node (lf 1071961176664260774) (lf 7822239225953552613400) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583965263) (lf 981902374027870294) (lf 7583965263) (lf 7583965263)) (node (lf 8389533805) (lf 11945787400) (lf 8389533805) (lf 8389533805))) (node (node (lf 85232590957988797898440714) (lf 3473791) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 101717107957927) (lf 8043708243428550230044) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 12818939916) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 7453313345080875483148) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1089541) (lf 2023647) (lf 7305739405685070168100) (lf 1089541)) (node (lf 15100813457) (lf 1008919577168183374) (lf 15100813457) (lf 15100813457)) (node (lf 1728707) (lf 981894675969933356) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450695248) (lf 14966784056) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 80999653353768227677749252) (lf 3195179) (lf 7674737340853250474026) (lf 80999653353768227677749252)) (node (lf 127554691580068) (lf 7822320286348798918672) (lf 127554691580068) (lf 127554691580068)) (node (lf 1053962173398212802) (lf 8043744288718243676218) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911015) (lf 1062964968028889170) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670547) (lf 3424599) (lf 111063828348996) (lf 117108525670547)) (node (lf 7583670289) (lf 9150539907251877609496) (lf 7583670289) (lf 7583670289)) (node (lf 62127843385361) (lf 105015709261880) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040911055) (lf 891820483057057800) (lf 16040911055) (lf 16040911055))) (node (node (lf 85837127537679366701088780) (lf 963859940656201752) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8120639543) (lf 9298275991627431346204) (lf 8120639543) (lf 8120639543)) (node (lf 9076798001593970114710) (lf 1004411578487455764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130793) (lf 8117450174931155845132) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 13221798021) (lf 17249050849) (lf 8707745998485074772004) (lf 13221798021)) (node (lf 15369314469) (lf 117655261069379) (lf 15369314469) (lf 15369314469)) (node (lf 47834057990151) (lf 981902372551442476) (lf 47834057990151) (lf 47834057990151)) (node (lf 827427) (lf 909834883244310596) (lf 827427) (lf 827427))) (node (node (lf 11745239183) (lf 3506487) (lf 7305793459875714990136) (lf 11745239183)) (node (lf 1053944579064422562) (lf 1008885488885170192) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5436383245) (lf 8265123239698251857992) (lf 5436383245) (lf 5436383245)) (node (lf 136904835915977) (lf 765688905285599240) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5838659603) (lf 3195235) (lf 8707773038774536716358) (lf 5838659603)) (node (lf 102816619585683) (lf 7822176177757792567324) (lf 102816619585683) (lf 102816619585683)) (node (lf 102157552558725185994768402) (lf 107764957872136) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056435) (lf 990907372917112840) (lf 2056435) (lf 2056435))) (node (node (lf 121508719730829) (lf 92369916395560) (lf 121508719730829) (lf 121508719730829)) (node (lf 1116994424628641944) (lf 819747498674798632) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 9224371956933029675162) (lf 860285396368900132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 8707854071681992327180) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 22541666230281) (lf 3326217) (lf 129753378816036) (lf 22541666230281)) (node (lf 127005875364007) (lf 1135043458626453624) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 9150404811357684154414) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 909835989198389318) (lf 1925315) (lf 1925315))) (node (node (lf 936836693155233932) (lf 3260741) (lf 114361557975096) (lf 936836693155233932)) (node (lf 7315234853) (lf 783709901133545496) (lf 7315234853) (lf 7315234853)) (node (lf 114912858300615) (lf 981897975981359182) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255266891) (lf 936838887815544840) (lf 8255266891) (lf 8255266891))) (node (node (lf 10330428900450345598984) (lf 3408249) (lf 127556905664586) (lf 10330428900450345598984)) (node (lf 1548473) (lf 819740901605031964) (lf 1548473) (lf 1548473)) (node (lf 8929206034056095482002) (lf 860268902083624972) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2072825) (lf 90169349013516) (lf 2072825) (lf 2072825))) (node (node (lf 10551960966120767406094) (lf 119857706909740) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 9224227824150620029082) (lf 1134999473396514856) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321693) (lf 1044940127917113380) (lf 6510321693) (lf 6510321693)) (node (lf 16980599021) (lf 8707709960891962720276) (lf 16980599021) (lf 16980599021))))) (node (node (node (node (lf 1204357) (lf 1007711) (lf 8707610890496253411364) (lf 1204357)) (node (lf 6509830173) (lf 954863187500105782) (lf 6509830173) (lf 6509830173)) (node (lf 1564855) (lf 1116992771199516716) (lf 1564855) (lf 1564855)) (node (lf 1135028616763703452) (lf 945860937054306354) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 11476885643) (lf 3195173) (lf 8560118005998136262698) (lf 11476885643)) (node (lf 57728185999397) (lf 927820693310373904) (lf 57728185999397) (lf 57728185999397)) (node (lf 127556839325892) (lf 9150539923744552026166) (lf 127556839325892) (lf 127556839325892)) (node (lf 1876133) (lf 13960208464) (lf 1876133) (lf 1876133))) (node (node (lf 1220629) (lf 3539279) (lf 8707800054874742849596) (lf 1220629)) (node (lf 3154485289) (lf 837753101091291160) (lf 3154485289) (lf 3154485289)) (node (lf 44535523123217) (lf 9150593984532266614870) (lf 44535523123217) (lf 44535523123217)) (node (lf 138554371817700) (lf 936849882931986440) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14698127515) (lf 107212047745040) (lf 14698127515) (lf 14698127515)) (node (lf 135802102669479) (lf 8043735265026314502172) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 1044940126306500620) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 8560117989505461846028) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630585349) (lf 9445859000902036996286) (lf 8707691955289546227748) (lf 4630585349)) (node (lf 417827) (lf 1117005970372755534) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 1135017065582231596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12987084341976450596896) (lf 1062950674377728056) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 702640716170477700) (lf 3457325) (lf 8560226092389193351210) (lf 702640716170477700)) (node (lf 1400875) (lf 8043708236831480463376) (lf 1400875) (lf 1400875)) (node (lf 5436432453) (lf 7822347338732888768584) (lf 5436432453) (lf 5436432453)) (node (lf 9076870068535266164902) (lf 15570821224) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108257235077) (lf 3359067) (lf 114362363281476) (lf 117108257235077)) (node (lf 11216124825265393434640) (lf 9150548914451132366872) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 123709085573265) (lf 127556167467103) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584211049) (lf 1062957271447273480) (lf 7584211049) (lf 7584211049))) (node (node (lf 85837127663781805736230924) (lf 89620667007004) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8120639513) (lf 900812289283031080) (lf 8120639513) (lf 8120639513)) (node (lf 67626072629275) (lf 1004417076045676564) (lf 67626072629275) (lf 67626072629275)) (node (lf 17249018041) (lf 7674755338759085572108) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 7748542328248197529636) (lf 2617319431)) (node (lf 30239724216359) (lf 119857707090010) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821732469624815622) (lf 1008926169741606956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942115) (lf 945863680263340100) (lf 942115) (lf 942115))) (node (node (lf 11745222791) (lf 3506491) (lf 107764488110136) (lf 11745222791)) (node (lf 3020251173) (lf 6715317487938654404632) (lf 3020251173) (lf 3020251173)) (node (lf 7315628101) (lf 1008916275210747976) (lf 7315628101) (lf 7315628101)) (node (lf 136904835899561) (lf 891789696731021320) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12282175639) (lf 3211625) (lf 115462009143366) (lf 12282175639)) (node (lf 12685090995) (lf 819740897712635932) (lf 12685090995) (lf 12685090995)) (node (lf 120410953392339) (lf 108858027065352) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 1062970465587003400) (lf 16577880243) (lf 16577880243))) (node (node (lf 8117414157133615939724) (lf 107214061027372) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 32439015923739) (lf 900812291967615016) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555817045) (lf 1004410480049553444) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250203) (lf 90169885884436) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 79791760605864921497911300) (lf 3293461) (lf 8707628905994274553894) (lf 79791760605864921497911300)) (node (lf 8486322021408760414342) (lf 6715299469142098378768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874311) (lf 954858786031042606) (lf 57729796874311) (lf 57729796874311)) (node (lf 8929278100447367282850) (lf 14966898758) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114359947894924) (lf 3211591) (lf 8117513249515194957880) (lf 114359947894924)) (node (lf 33538124849165) (lf 927825091356885016) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532717255) (lf 9150593980134220103758) (lf 131405532717255) (lf 131405532717255)) (node (lf 15906726091) (lf 846767993437601800) (lf 15906726091) (lf 15906726091))) (node (node (lf 828750302635278484) (lf 3539321) (lf 127557308317776) (lf 828750302635278484)) (node (lf 12684927125) (lf 7822257242551085383708) (lf 12684927125) (lf 12684927125)) (node (lf 46734814781461) (lf 860280996711710732) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980418773) (lf 8117315066942334484492) (lf 16980418773) (lf 16980418773))) (node (node (lf 1564833) (lf 123158389325868) (lf 1564833) (lf 1564833)) (node (lf 4094124077) (lf 927837185984806956) (lf 4094124077) (lf 4094124077)) (node (lf 68725718556701) (lf 14966636582) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180221) (lf 8707745989688981749780) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 1204359) (lf 2105595) (lf 7305676355290286866468) (lf 1204359)) (node (lf 270353) (lf 963872585778118714) (lf 270353) (lf 270353)) (node (lf 1597507) (lf 954865381221548076) (lf 1597507) (lf 1597507)) (node (lf 778331) (lf 1044940128856637490) (lf 778331) (lf 778331))) (node (node (lf 1155085) (lf 3326245) (lf 103365502009386) (lf 1155085)) (node (lf 7046766601) (lf 1008885487811002384) (lf 7046766601) (lf 7046766601)) (node (lf 6107553867) (lf 8265123229802647207990) (lf 6107553867) (lf 6107553867)) (node (lf 7047274567) (lf 1062972121565462608) (lf 7047274567) (lf 7047274567))) (node (node (lf 46730922074117) (lf 3277139) (lf 8707854098070271393852) (lf 46730922074117)) (node (lf 385065) (lf 8043681219631762702360) (lf 385065) (lf 385065)) (node (lf 6510223433) (lf 9298276023513268551766) (lf 6510223433) (lf 6510223433)) (node (lf 138554371817700) (lf 882808885621522440) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14698111115) (lf 954870333050617872) (lf 14698111115) (lf 14698111115)) (node (lf 7010591510958326464662) (lf 963856089681149980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 860280997248581652) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 7453331359479384997900) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 2483200005) (lf 1056893) (lf 103365099356196) (lf 2483200005)) (node (lf 1466531) (lf 116555749425187) (lf 1466531) (lf 1466531)) (node (lf 954873085387358340) (lf 113257214492716) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1153045214564942032) (lf 12819333180) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 85771571798148) (lf 3162419) (lf 8707908131370195288106) (lf 85771571798148)) (node (lf 90068884532267570048622626) (lf 8043735258429244735504) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 6241738821) (lf 9298086864632337252424) (lf 6241738821) (lf 6241738821)) (node (lf 66528037642341) (lf 15838576735) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14295474325) (lf 3375457) (lf 8117513256112264724548) (lf 14295474325)) (node (lf 11289920815357227327522) (lf 9150566928849641881624) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 114912791167120) (lf 81370235961352) (lf 114912791167120) (lf 114912791167120)) (node (lf 7584161873) (lf 1062958370958917640) (lf 7584161873) (lf 7584161873))) (node (node (lf 121506572230797) (lf 963859940924637212) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622839) (lf 981877083783659560) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139091) (lf 14966489108) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 8560199054298754662412) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 114360215797796) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 123158389456992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023060679) (lf 123152819290156) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990885) (lf 14966882372) (lf 1990885) (lf 1990885))) (node (node (lf 1187857) (lf 3408193) (lf 7674737348549831868472) (lf 1187857)) (node (lf 33538124898341) (lf 8264843990133075312664) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249124504285802479684) (lf 8265096221399022469198) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1117020816129425576) (lf 1062926485121237000) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12282159239) (lf 3244397) (lf 8707854103567829532742) (lf 12282159239)) (node (lf 12685041829) (lf 954848888547016732) (lf 12685041829) (lf 12685041829)) (node (lf 120410819158163) (lf 1564680) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980582643) (lf 8707529812508821061644) (lf 16980582643) (lf 16980582643))) (node (node (lf 270359) (lf 107214597963820) (lf 270359) (lf 270359)) (node (lf 103916399648939) (lf 8265105207707556298792) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869909) (lf 1004413778584485924) (lf 6241869909) (lf 6241869909)) (node (lf 2072701) (lf 6936741465019331723284) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2885787659) (lf 3490073) (lf 8117414160427787976742) (lf 2885787659)) (node (lf 31338833174565) (lf 9150269686876188377104) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 9150566940944269787182) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 1044943972181205062) (lf 7047258149) (lf 7047258149))) (node (node (lf 5570207763) (lf 3342663) (lf 8707854095871248138296) (lf 5570207763)) (node (lf 90673421238057828838834188) (lf 1008889885857513496) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092566125297862) (lf 8265105231896812109908) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250187) (lf 846770192460890120) (lf 16846250187) (lf 16846250187))) (node (node (lf 101165808427158) (lf 3391869) (lf 120960372670546) (lf 101165808427158)) (node (lf 846777896962130068) (lf 9297996768450533867548) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1531274456545656852) (lf 846753702135431180) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 1135043461781422292) (lf 7674611223571009454092) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 1564827) (lf 13087146028) (lf 1564827) (lf 1564827)) (node (lf 68723570860061) (lf 1008901980485435436) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890977949) (lf 882798991828877354) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224653533) (lf 115458653700116) (lf 141304224653533) (lf 141304224653533)))))) (node (node (node (node (node (lf 155653) (lf 16980353213) (lf 8707854076080038838292) (lf 155653)) (node (lf 1564815) (lf 138551552344108) (lf 1564815) (lf 1564815)) (node (lf 11658900734477227884572) (lf 900819985864507436) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 123709890928797) (lf 12819185706) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 5033517067) (lf 3522845) (lf 8560199068592405823526) (lf 5033517067)) (node (lf 7046766631) (lf 702640714223419408) (lf 7046766631) (lf 7046766631)) (node (lf 114912455614661) (lf 837769593765707830) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908965) (lf 13556768842) (lf 1908965) (lf 1908965))) (node (node (lf 14161191059) (lf 3391821) (lf 8560172059089269456956) (lf 14161191059)) (node (lf 131403384971407) (lf 783709905562746904) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 1117009263874408532) (lf 1712209) (lf 1712209)) (node (lf 7584194667) (lf 990885382684229640) (lf 7584194667) (lf 7584194667))) (node (node (lf 3959660571) (lf 3359103) (lf 3959660571) (lf 3959660571)) (node (lf 11437512781245968695318) (lf 900805694897848348) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 117112149942421) (lf 1004417075508805644) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 6936804511016068513804) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335443) (lf 2056431) (lf 8707628904894762926116) (lf 1335443)) (node (lf 15100813469) (lf 109964249923656) (lf 15100813469) (lf 15100813469)) (node (lf 1614019) (lf 927851479636181036) (lf 1614019) (lf 1614019)) (node (lf 1827031) (lf 909832140437930040) (lf 1827031) (lf 1827031))) (node (node (lf 3020038157) (lf 3309863) (lf 107763548586026) (lf 3020038157)) (node (lf 128105521160357) (lf 783705507516235792) (lf 128105521160357) (lf 128105521160357)) (node (lf 129207314800843) (lf 1135007169977909302) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638257863) (lf 1004423677276291154) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268876947) (lf 3490133) (lf 8560181070686570725444) (lf 10268876947)) (node (lf 7583670313) (lf 927825093638864920) (lf 7583670313) (lf 7583670313)) (node (lf 7583965201) (lf 1135030259722092640) (lf 7583965201) (lf 7583965201)) (node (lf 7449731119) (lf 990895278289027080) (lf 7449731119) (lf 7449731119))) (node (node (lf 51129237020685) (lf 89620398571544) (lf 51129237020685) (lf 51129237020685)) (node (lf 1515577) (lf 9150593952646429409308) (lf 1515577) (lf 1515577)) (node (lf 999917328870719638) (lf 882786897200971796) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1693419988264484920) (lf 7453367388276404027404) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 13221601413) (lf 1056881) (lf 7748515306650433257508) (lf 13221601413)) (node (lf 10773348921001831055364) (lf 1008923977362178134) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 47834058006599) (lf 116555749425196) (lf 47834058006599) (lf 47834058006599)) (node (lf 843877) (lf 1062954528037240892) (lf 843877) (lf 843877))) (node (node (lf 5301985295) (lf 3326259) (lf 7305757431078695960632) (lf 5301985295)) (node (lf 129204361715851) (lf 9298122862643030704144) (lf 129204361715851) (lf 129204361715851)) (node (lf 7315480589) (lf 8265105225299742343240) (lf 7315480589) (lf 7315480589)) (node (lf 108807456308923179341512744) (lf 1062977062656868447) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1677910023) (lf 3514795) (lf 8707854102468317904964) (lf 1677910023)) (node (lf 16308953267) (lf 1134990677303492632) (lf 16308953267) (lf 16308953267)) (node (lf 50033618231379) (lf 105015306240008) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255332403) (lf 1044949469739221000) (lf 8255332403) (lf 8255332403))) (node (node (lf 103914386137229) (lf 107213658357800) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711622825) (lf 7379481348182792060968) (lf 16711622825) (lf 16711622825)) (node (lf 120410684874907) (lf 1062930883168428052) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 120955675049996) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 891803995751956615) (lf 3211529) (lf 8707809048879858073636) (lf 891803995751956615)) (node (lf 100616656707719) (lf 138546787516451) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486430125394151096454) (lf 1135043453861691436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 1062957277017636932) (lf 1892547) (lf 1892547))) (node (node (lf 114908697059469) (lf 3547567) (lf 111063023042616) (lf 114908697059469)) (node (lf 59926403964941) (lf 6715371531134182948888) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465414) (lf 9150548944137946316878) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1925227) (lf 828752495148040200) (lf 1925227) (lf 1925227))) (node (node (lf 31337759301653) (lf 3506545) (lf 8707800062571324244042) (lf 31337759301653)) (node (lf 1466517) (lf 1134992876326191132) (lf 1466517) (lf 1466517)) (node (lf 8043744303020015894674) (lf 127556167467016) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1990869) (lf 7305649320498383061004) (lf 1990869) (lf 1990869))) (node (node (lf 778267) (lf 116559171977260) (lf 778267) (lf 778267)) (node (lf 138001260044443) (lf 1008898683024703528) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057749) (lf 990896932388569124) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020102025499227422780) (lf 8707691946493453205524) (lf 14020102025499227422780) (lf 14020102025499227422780))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1056863) (lf 7453232293481722200100) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 107214061568046) (lf 2214830105) (lf 2214830105)) (node (lf 16980091037) (lf 981884780365135916) (lf 16980091037) (lf 16980091037)) (node (lf 1008927827197329564) (lf 882810542271004722) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 13624254603) (lf 3490079) (lf 6936804527508742930474) (lf 13624254603)) (node (lf 2751766537) (lf 783705503087034384) (lf 2751766537) (lf 2751766537)) (node (lf 1044949476249747652) (lf 8265069186607118663734) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906676933) (lf 1044946171204460618) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161240211) (lf 3440975) (lf 111063291478076) (lf 14161240211)) (node (lf 1071961176664260750) (lf 8043600154838469885976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436465169) (lf 9150566962934502342742) (lf 5436465169) (lf 5436465169)) (node (lf 7584194605) (lf 882806686598234120) (lf 7584194605) (lf 7584194605))) (node (node (lf 10537361555) (lf 3506559) (lf 10537361555) (lf 10537361555)) (node (lf 101717107957911) (lf 8265069172313467502620) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832803989) (lf 9396019212) (lf 14832803989) (lf 14832803989)) (node (lf 16712130775) (lf 7674674273965792755724) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 872488965) (lf 2023615) (lf 7674674287159932289060) (lf 872488965)) (node (lf 303139) (lf 1008919579315667022) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 1008916274136809516) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600452128) (lf 990896933730746424) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 86321394720907) (lf 3244331) (lf 8707755008982864412714) (lf 86321394720907)) (node (lf 1044936279962468516) (lf 8043681215233716191248) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 981897982089117834) (lf 8265105217603160948794) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781959) (lf 14765514844) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537345173) (lf 3473751) (lf 8117477227315245695044) (lf 10537345173)) (node (lf 335889) (lf 8043744270026546003992) (lf 335889) (lf 335889)) (node (lf 62128917192721) (lf 105015977697340) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911023) (lf 936856480001851400) (lf 16040911023) (lf 16040911023))) (node (node (lf 85837127663781805736280084) (lf 963877532842246168) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524279136281) (lf 783718697226567720) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398278219) (lf 909832138022010900) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130745) (lf 8560172032700990390284) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 882795696851353733) (lf 17249018081) (lf 7674737337554715590692) (lf 882795696851353733)) (node (lf 15369281669) (lf 117660831318102) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821735768226848834) (lf 1008923970718318636) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 876647) (lf 1004413780731969604) (lf 876647) (lf 876647))) (node (node (lf 13892722831) (lf 3522871) (lf 7453367412465659838520) (lf 13892722831)) (node (lf 1053937981793255562) (lf 1116971880479064080) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7315628113) (lf 981894677446475848) (lf 7315628113) (lf 7315628113)) (node (lf 136904835915945) (lf 828739301008310280) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5838921751) (lf 3309923) (lf 114362497499206) (lf 5838921751)) (node (lf 133603213631667) (lf 8264898035527627112476) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438002440724053245970) (lf 107758515421192) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990867) (lf 14764703752) (lf 1990867) (lf 1990867))) (node (node (lf 6936696433977169445004) (lf 92366493474856) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1531963) (lf 9150404808059149271080) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 860290893927120932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598971) (lf 8707908114877520871436) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 40133852274697) (lf 3293453) (lf 8707854084876131860516) (lf 40133852274697)) (node (lf 6715398561535624495238) (lf 5756068777307456864272) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453701) (lf 837765195719196718) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925283) (lf 945864786217418822) (lf 1925283) (lf 1925283))) (node (node (lf 114358941237388) (lf 3293509) (lf 8117504242315940200504) (lf 114358941237388)) (node (lf 4094009357) (lf 819738698689380376) (lf 4094009357) (lf 4094009357)) (node (lf 131405666967755) (lf 9150566958536455831630) (lf 131405666967755) (lf 131405666967755)) (node (lf 7181262891) (lf 11006148616) (lf 7181262891) (lf 7181262891))) (node (node (lf 10330428900450345582600) (lf 3424633) (lf 129755928952906) (lf 10330428900450345582600)) (node (lf 12416491669) (lf 9150404801462079504412) (lf 12416491669) (lf 12416491669)) (node (lf 1744981) (lf 666609717040283660) (lf 1744981) (lf 1744981)) (node (lf 16711983317) (lf 8560027917512914272268) (lf 16711983317) (lf 16711983317))) (node (node (lf 1319067) (lf 123151745122339) (lf 1319067) (lf 1319067)) (node (lf 9224227824150619963546) (lf 819750793317302316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057693) (lf 1062954526426628132) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599005) (lf 7305793440084505690132) (lf 16980599005) (lf 16980599005))))) (node (node (node (node (lf 1335429) (lf 974959) (lf 6789167521225479897124) (lf 1335429)) (node (lf 2214797329) (lf 100066497790006) (lf 2214797329) (lf 2214797329)) (node (lf 1564847) (lf 1135007169977434156) (lf 1564847) (lf 1564847)) (node (lf 1135030266232471708) (lf 12819251250) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 13624369291) (lf 3227941) (lf 8707691958588081111082) (lf 13624369291)) (node (lf 57727112224777) (lf 954842291477250064) (lf 57727112224777) (lf 57727112224777)) (node (lf 127557309112518) (lf 8043744286519220420662) (lf 127557309112518) (lf 127557309112518)) (node (lf 15369543845) (lf 13959422032) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944596496403) (lf 3162451) (lf 120958896275516) (lf 15944596496403)) (node (lf 385069) (lf 7600959361861928157208) (lf 385069) (lf 385069)) (node (lf 62128917192783) (lf 9298167937122211463254) (lf 62128917192783) (lf 62128917192783)) (node (lf 138554371817700) (lf 12348489736) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 12550627475) (lf 900809545336029200) (lf 12550627475) (lf 12550627475)) (node (lf 100617327796375) (lf 8265096193911231774748) (lf 100617327796375) (lf 100617327796375)) (node (lf 12617996332616565440534) (lf 1062926485121916940) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577781975) (lf 8707691942095406694412) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1409392645) (lf 8658067577) (lf 7231970443788607258660) (lf 1409392645)) (node (lf 1351843) (lf 1135020366734786638) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 954876376337989676) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345474257) (lf 882810542942093372) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 79174300680324) (lf 3178801) (lf 8707800044979138199594) (lf 79174300680324)) (node (lf 32438747504683) (lf 8265069165716397735952) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241787979) (lf 8043708267617806041160) (lf 6241787979) (lf 6241787979)) (node (lf 1908841) (lf 15570108511) (lf 1908841) (lf 1908841))) (node (node (lf 14295441557) (lf 3391835) (lf 8117504248913009967172) (lf 14295441557)) (node (lf 1466419) (lf 9298122867041077215256) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 129755190755423) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129722695761) (lf 936857579513495560) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86322065875085) (lf 107212853051420) (lf 86322065875085) (lf 86322065875085)) (node (lf 11511308765289750265880) (lf 927833887449907240) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584825608357357961242) (lf 945860935041040404) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712016057) (lf 7748542315054057996300) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 4764803079) (lf 3195139) (lf 111061680865316) (lf 4764803079)) (node (lf 30239724199943) (lf 119859854573658) (lf 30239724199943) (lf 30239724199943)) (node (lf 118211393167559) (lf 119854284357676) (lf 118211393167559) (lf 118211393167559)) (node (lf 106994141370981130044981282) (lf 1004418178778546244) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13892706439) (lf 3277117) (lf 8117450199120411656248) (lf 13892706439)) (node (lf 4094009387) (lf 6862891440528599253016) (lf 4094009387) (lf 4094009387)) (node (lf 6241689613) (lf 1117002666804641864) (lf 6241689613) (lf 6241689613)) (node (lf 128108474212521) (lf 936825693675814920) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14429659287) (lf 3228009) (lf 120959567364166) (lf 14429659287)) (node (lf 12416606373) (lf 837755296490553372) (lf 12416606373) (lf 12416606373)) (node (lf 133605092925651) (lf 111063492804616) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315731) (lf 1062977062656868360) (lf 16846315731) (lf 16846315731))) (node (node (lf 8117414155484147122316) (lf 100059182366755) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 67623924949035) (lf 8265069178910537269288) (lf 67623924949035) (lf 67623924949035)) (node (lf 6510321755) (lf 891817740586237988) (lf 6510321755) (lf 6510321755)) (node (lf 16846250171) (lf 8117306064141126238228) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 79791760605869319544422404) (lf 3326229) (lf 101166210285606) (lf 79791760605869319544422404)) (node (lf 8486322024707295297670) (lf 7895891089861657165840) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 8265105211006091182126) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 990900782491205702) (lf 1876069) (lf 1876069))) (node (node (lf 1204243) (lf 3227975) (lf 120958627840056) (lf 1204243)) (node (lf 59927477723173) (lf 954846689523761176) (lf 59927477723173) (lf 59927477723173)) (node (lf 113813078204559) (lf 9298167932724164952142) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906726059) (lf 11140382728) (lf 15906726059) (lf 15906726059))) (node (node (lf 87971199107220) (lf 3187075) (lf 129756331606096) (lf 87971199107220)) (node (lf 1548453) (lf 8264979100320919928860) (lf 1548453) (lf 1548453)) (node (lf 51132995510293) (lf 860285394758287372) (lf 51132995510293) (lf 51132995510293)) (node (lf 2072805) (lf 6789167508031340363788) (lf 2072805) (lf 2072805))) (node (node (lf 1826977) (lf 7516553251) (lf 1826977) (lf 1826977)) (node (lf 4094124061) (lf 954858784151683116) (lf 4094124061) (lf 4094124061)) (node (lf 8389369885) (lf 860285396771553322) (lf 8389369885) (lf 8389369885)) (node (lf 139105067049149) (lf 108861583835156) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 1597575) (lf 2105591) (lf 7453250307880231714852) (lf 1597575)) (node (lf 6509830161) (lf 102265521045562) (lf 6509830161) (lf 6509830161)) (node (lf 565315) (lf 1008908577555300396) (lf 565315) (lf 565315)) (node (lf 778327) (lf 1062954527366152242) (lf 778327) (lf 778327))) (node (node (lf 1140957195) (lf 3162407) (lf 8560136020396645777450) (lf 1140957195)) (node (lf 57728185999369) (lf 79172353753104) (lf 57728185999369) (lf 57728185999369)) (node (lf 7181295691) (lf 981884781841825846) (lf 7181295691) (lf 7181295691)) (node (lf 7047274535) (lf 14094426194) (lf 7047274535) (lf 7047274535))) (node (node (lf 10182728842672787832836) (lf 3293523) (lf 8707908141265799938108) (lf 10182728842672787832836)) (node (lf 385041) (lf 8265042148516679974936) (lf 385041) (lf 385041)) (node (lf 7583965257) (lf 1008926170815397978) (lf 7583965257) (lf 7583965257)) (node (lf 16913375460) (lf 891816085010481160) (lf 16913375460) (lf 16913375460))) (node (node (lf 14698373275) (lf 1008895936393117712) (lf 14698373275) (lf 14698373275)) (node (lf 9076653869361651925158) (lf 9150548916650155622428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 860285395295158292) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 103363488743436) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630683653) (lf 8658034801) (lf 8560136017098110894116) (lf 4630683653)) (node (lf 1351717) (lf 116555749425219) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 1117005965339246636) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1013431976714698912) (lf 12617244732) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1171471) (lf 3195187) (lf 7305757427780161077298) (lf 1171471)) (node (lf 90068884478223274941366282) (lf 954842293356625936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315480645) (lf 7896161336625625464904) (lf 7315480645) (lf 7315480645)) (node (lf 66527500738633) (lf 15839518828) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14295408773) (lf 3408225) (lf 8707809066472044118084) (lf 14295408773)) (node (lf 11289920813158002606098) (lf 9298140881439586730008) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123159329751184) (lf 122605478772744) (lf 123159329751184) (lf 123159329751184)) (node (lf 111225898279995991999184976) (lf 13556596744) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 88521223348365) (lf 89620667564060) (lf 88521223348365) (lf 88521223348365)) (node (lf 101717107875993) (lf 1008898681950535720) (lf 101717107875993) (lf 101717107875993)) (node (lf 121510733439131) (lf 990896931314827284) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615731) (lf 8707773006888699510796) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 13355835527) (lf 3293443) (lf 8560226089090658467876) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 1117015865977405536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118210990497927) (lf 1117015860944044076) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876163) (lf 990899676537126980) (lf 1876163) (lf 1876163))) (node (node (lf 1140957193) (lf 3440961) (lf 108863999754296) (lf 1140957193)) (node (lf 24741897609229) (lf 702645112269930520) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124504285802479628) (lf 954876378217087054) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1049465172316979368) (lf 738671705165299720) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14429642887) (lf 3285391) (lf 8707908146763358076998) (lf 14429642887)) (node (lf 12685041813) (lf 963856087935975452) (lf 12685041813) (lf 12685041813)) (node (lf 133605361377491) (lf 778248) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712098005) (lf 6272631652368769122316) (lf 16712098005) (lf 16712098005))) (node (node (lf 270351) (lf 109962102112300) (lf 270351) (lf 270351)) (node (lf 138001394393267) (lf 963862686750916648) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369947) (lf 945860936114782244) (lf 8389369947) (lf 8389369947)) (node (lf 68727732019261) (lf 8707628896098669903892) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 5033271307) (lf 3244315) (lf 8560136018197622521894) (lf 5033271307)) (node (lf 22542605918217) (lf 702640709660016656) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 1008901981559586862) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 1004417079669555274) (lf 7315693637) (lf 7315693637))) (node (node (lf 5570453523) (lf 3375433) (lf 8707908139066776682552) (lf 5570453523)) (node (lf 1433647) (lf 83570400264216) (lf 1433647) (lf 1433647)) (node (lf 8191291231262545068174) (lf 963886876006727764) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250155) (lf 882798990016725000) (lf 16846250155) (lf 16846250155))) (node (node (lf 101165808427156) (lf 3416479) (lf 129756465823826) (lf 101165808427156)) (node (lf 1499191) (lf 7600959364060951412764) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 882810539720867852) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 93467883945996) (lf 2023543) (lf 2023543))) (node (node (lf 1826971) (lf 136347495268387) (lf 1826971) (lf 1826971)) (node (lf 4094009373) (lf 95665028186156) (lf 4094009373) (lf 4094009373)) (node (lf 139103053766869) (lf 891817740988891178) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224653501) (lf 120956211920916) (lf 141304224653501) (lf 141304224653501)))))) (node (node (node (node (node (lf 90119) (lf 139104127525053) (lf 8707908119275567382548) (lf 90119)) (node (lf 1826959) (lf 900815593925050414) (lf 1826959) (lf 1826959)) (node (lf 12685107357) (lf 927841584031383596) (lf 12685107357) (lf 12685107357)) (node (lf 139103322218653) (lf 11409285162) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 9597722763) (lf 3359007) (lf 114360350015526) (lf 9597722763)) (node (lf 31338833174537) (lf 9150287701274697891856) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147973) (lf 8043681236124437119030) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 14966931530) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013723795) (lf 3457357) (lf 8707746011679214305340) (lf 12013723795)) (node (lf 131403384938639) (lf 9150368770466037219352) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465225) (lf 1135023662652325972) (lf 5436465225) (lf 5436465225)) (node (lf 7315742765) (lf 1044928579017981960) (lf 7315742765) (lf 7315742765))) (node (node (lf 6107144219) (lf 3383707) (lf 6107144219) (lf 6107144219)) (node (lf 11437512781245968597014) (lf 9298059818845317169180) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 14295916693) (lf 945860934504169484) (lf 14295916693) (lf 14295916693)) (node (lf 7986667575) (lf 7231952416195958210572) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597587) (lf 2056383) (lf 6936804524210208047140) (lf 1597587)) (node (lf 10805780625) (lf 954876381639639118) (lf 10805780625) (lf 10805780625)) (node (lf 1630403) (lf 954873077803057196) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 12819300408) (lf 1827023) (lf 1827023))) (node (node (lf 1946263557) (lf 3326247) (lf 8560172049193664806954) (lf 1946263557)) (node (lf 101166412513444) (lf 819734304535265296) (lf 101166412513444) (lf 101166412513444)) (node (lf 120410416439435) (lf 9298059835337991585850) (lf 120410416439435) (lf 120410416439435)) (node (lf 15638257831) (lf 1044950575089516626) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108257235091) (lf 3359063) (lf 8707755023276515573828) (lf 117108257235091)) (node (lf 368657) (lf 7896161310237346398232) (lf 368657) (lf 368657)) (node (lf 62128917192777) (lf 1135043453861691504) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943823) (lf 1044938474622779400) (lf 16040943823) (lf 16040943823))) (node (node (lf 51131384569877) (lf 107212584615960) (lf 51131384569877) (lf 51131384569877)) (node (lf 3825655849) (lf 9298167905236374257692) (lf 3825655849) (lf 3825655849)) (node (lf 1108007568553951382) (lf 1004410478975811604) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259417144) (lf 7674728317161321299980) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 11074183301) (lf 1056865) (lf 107763145932836) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 117655261069347) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 43435608825863) (lf 1117009263874179116) (lf 43435608825863) (lf 43435608825863)) (node (lf 876645) (lf 1062952873400983612) (lf 876645) (lf 876645))) (node (node (lf 9731956875) (lf 3359031) (lf 103366441533496) (lf 9731956875)) (node (lf 129205167022219) (lf 8265123208911926280208) (lf 129205167022219) (lf 129205167022219)) (node (lf 6241787973) (lf 963880278936961096) (lf 6241787973) (lf 6241787973)) (node (lf 108807751456828358694338600) (lf 666609712007053320) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3691192343) (lf 3539297) (lf 7748542346939895201862) (lf 3691192343)) (node (lf 12550824083) (lf 756690502258327580) (lf 12550824083) (lf 12550824083)) (node (lf 63227757764691) (lf 105015708942344) (lf 63227757764691) (lf 63227757764691)) (node (lf 7718199347) (lf 1062963868517138440) (lf 7718199347) (lf 7718199347))) (node (node (lf 121506572181645) (lf 927848736896958504) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711622809) (lf 783718701655769128) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675210) (lf 1062972117538930708) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 127552744914956) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13745036271623) (lf 3260681) (lf 120957285662756) (lf 13745036271623)) (node (lf 127005875314855) (lf 138546787516483) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466154191170060422) (lf 7822239238048180518958) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892515) (lf 1062957271447494724) (lf 1892515) (lf 1892515))) (node (node (lf 114909770817677) (lf 3178821) (lf 8117477220718175928376) (lf 114909770817677)) (node (lf 4094009381) (lf 756688307798474776) (lf 4094009381) (lf 4094009381)) (node (lf 100949364644900102929465358) (lf 9298122896727891165262) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255283307) (lf 846766893925957640) (lf 8255283307) (lf 8255283307))) (node (node (lf 31337759285257) (lf 3252619) (lf 115462277578826) (lf 31337759285257)) (node (lf 12685090981) (lf 6862972507520915324956) (lf 12685090981) (lf 12685090981)) (node (lf 8929188018558074372242) (lf 127550328922120) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980582629) (lf 7453223273088327909388) (lf 16980582629) (lf 16980582629))) (node (node (lf 188431) (lf 116561319460908) (lf 188431) (lf 188431)) (node (lf 7010609527555859234970) (lf 9150593959243499175976) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555767837) (lf 990882084351082532) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672121417788) (lf 7305757411287486660628) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1106053) (lf 1007735) (lf 7674593222366639472676) (lf 1106053)) (node (lf 2214830097) (lf 1116999921649516590) (lf 2214830097) (lf 2214830097)) (node (lf 138551150198940) (lf 1008906378532012076) (lf 138551150198940) (lf 138551150198940)) (node (lf 9298167940976811344028) (lf 891817741525762098) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 11476787339) (lf 3522847) (lf 7231952432688632627242) (lf 11476787339)) (node (lf 7046766629) (lf 819734300642869264) (lf 7046766629) (lf 7046766629)) (node (lf 114362699792580) (lf 927841586313281590) (lf 114362699792580) (lf 114362699792580)) (node (lf 15906676901) (lf 1062960569982378058) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161436819) (lf 3457359) (lf 114361826410556) (lf 14161436819)) (node (lf 1071961176664227982) (lf 819738702581776408) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412361) (lf 9298140915524447191126) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389500973) (lf 891813885987192840) (lf 8389500973) (lf 8389500973))) (node (node (lf 10537361547) (lf 79167790276624) (lf 10537361547) (lf 10537361547)) (node (lf 135802102669491) (lf 927827292662120476) (lf 135802102669491) (lf 135802102669491)) (node (lf 14295802005) (lf 14966423564) (lf 14295802005) (lf 14295802005)) (node (lf 16712130743) (lf 101164465455116) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1409359877) (lf 1958111) (lf 101166076067876) (lf 1409359877)) (node (lf 319523) (lf 113260637323342) (lf 319523) (lf 319523)) (node (lf 5704851525) (lf 109958679560236) (lf 5704851525) (lf 5704851525)) (node (lf 12987084341976450695200) (lf 1044940129259290680) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 86321394720901) (lf 3260715) (lf 7748542331546732412970) (lf 86321394720901)) (node (lf 127555698237606) (lf 8265042144118633463824) (lf 127555698237606) (lf 127555698237606)) (node (lf 1053955576127045770) (lf 9298167921729048674362) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781927) (lf 14764728412) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525703317) (lf 3490135) (lf 8560199085085080240196) (lf 117108525703317)) (node (lf 925737) (lf 8265105198911463276568) (lf 925737) (lf 925737)) (node (lf 123709085573321) (lf 107764958093380) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040714415) (lf 13153894408) (lf 16040714415) (lf 16040714415))) (node (node (lf 85837127663781805736280076) (lf 89620399128600) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 3825541145) (lf 819747494782402600) (lf 3825541145) (lf 3825541145)) (node (lf 67626206978123) (lf 909808494965243924) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775456441) (lf 8707745985290935238668) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1105927) (lf 141304157634784) (lf 108862657576996) (lf 1105927)) (node (lf 1026913085091496068) (lf 1008926174237950042) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98530627489893313900199942) (lf 117655261069356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 942183) (lf 936856481008582724) (lf 942183) (lf 942183))) (node (node (lf 11745222795) (lf 3277113) (lf 7674728341350577111096) (lf 11745222795)) (node (lf 1053944578863022218) (lf 1134986279256981520) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241787917) (lf 9150566955237920948296) (lf 6241787917) (lf 6241787917)) (node (lf 128108608430249) (lf 846753699786227720) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10268893331) (lf 3342691) (lf 8560226107782356140102) (lf 10268893331)) (node (lf 133603213598867) (lf 756690506821730332) (lf 133603213598867) (lf 133603213598867)) (node (lf 102158438020455122562727954) (lf 122608700391432) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990835) (lf 15570108424) (lf 1990835) (lf 1990835))) (node (node (lf 8117288054694580748428) (lf 107213658914856) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 33539064487979) (lf 837761897184313384) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 882810541331480612) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 7231862348601457147924) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 40134926082057) (lf 3178773) (lf 8707908128071660404772) (lf 40134926082057)) (node (lf 8486322024707362447522) (lf 684626311150501904) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259987013) (lf 900815590502498350) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 13289119814) (lf 1990851) (lf 1990851))) (node (node (lf 936836693155233932) (lf 3342661) (lf 8707800052675719594040) (lf 936836693155233932)) (node (lf 7315365933) (lf 837753097467297816) (lf 7315365933) (lf 7315365933)) (node (lf 114912858300559) (lf 9298140911126400680014) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040960235) (lf 1044925280483049480) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715094462613) (lf 3449251) (lf 8707908148962381332554) (lf 101715094462613)) (node (lf 1515685) (lf 7379535384781250838556) (lf 1515685) (lf 1515685)) (node (lf 51132995625029) (lf 860277698176778252) (lf 51132995625029) (lf 51132995625029)) (node (lf 2040037) (lf 8707601870102859120652) (lf 2040037) (lf 2040037))) (node (node (lf 1319063) (lf 123156241842220) (lf 1319063) (lf 1319063)) (node (lf 9224227823600260169882) (lf 837765192095219756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369941) (lf 882796792805621798) (lf 8389369941) (lf 8389369941)) (node (lf 16980598973) (lf 107762072190996) (lf 16980598973) (lf 16980598973))))) (node (node (node (node (lf 1597573) (lf 974943) (lf 6936741473815424745508) (lf 1597573)) (node (lf 270361) (lf 107214598438966) (lf 270361) (lf 270361)) (node (lf 499769) (lf 900822184887795756) (lf 499769) (lf 499769)) (node (lf 1826911) (lf 11946156082) (lf 1826911) (lf 1826911))) (node (node (lf 13624500363) (lf 3260709) (lf 7231970447087142141994) (lf 13624500363)) (node (lf 3825541129) (lf 963849490866208784) (lf 3825541129) (lf 3825541129)) (node (lf 127557309112516) (lf 8265105215404137693238) (lf 127557309112516) (lf 127557309112516)) (node (lf 1892455) (lf 14966980688) (lf 1892455) (lf 1892455))) (node (node (lf 46730922074131) (lf 3195219) (lf 127555966140476) (lf 46730922074131)) (node (lf 3154485265) (lf 7822320290746845429784) (lf 3154485265) (lf 3154485265)) (node (lf 53331750412305) (lf 1117010363386036310) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906717924) (lf 1044936275599491080) (lf 15906717924) (lf 15906717924))) (node (node (lf 14698111123) (lf 927831143100301328) (lf 14698111123) (lf 14698111123)) (node (lf 135801968418983) (lf 8043744272225569259548) (lf 135801968418983) (lf 135801968418983)) (node (lf 12618104422856248672278) (lf 860277698713649172) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781943) (lf 7231970430594467725324) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483134469) (lf 8658067569) (lf 7453331372673524531236) (lf 2483134469)) (node (lf 1368227) (lf 963886881576763476) (lf 1368227) (lf 1368227)) (node (lf 125907571875973) (lf 963883575726948396) (lf 125907571875973) (lf 125907571875973)) (node (lf 123709890896033) (lf 891817742196850748) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 85771571798154) (lf 3211569) (lf 127554758180906) (lf 85771571798154)) (node (lf 32438747488267) (lf 927820695592353808) (lf 32438747488267) (lf 32438747488267)) (node (lf 7315529803) (lf 8265069196502723313736) (lf 7315529803) (lf 7315529803)) (node (lf 66528037642343) (lf 15571083368) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10537312389) (lf 3490139) (lf 8560226106682844512324) (lf 10537312389)) (node (lf 32439284424723) (lf 8265123213309972791320) (lf 32439284424723) (lf 32439284424723)) (node (lf 123159329751240) (lf 105012755791880) (lf 123159329751240) (lf 123159329751240)) (node (lf 7584194665) (lf 13288128520) (lf 7584194665) (lf 7584194665))) (node (node (lf 121506572230805) (lf 927831143905607708) (lf 121506572230805) (lf 121506572230805)) (node (lf 12416639145) (lf 954855485616783400) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357895706) (lf 12819005460) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956185273) (lf 111060070252556) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 8117477209723059650596) (lf 4765048839)) (node (lf 88858040197222780681601030) (lf 1117012567442522202) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127007486189767) (lf 1117012562409111596) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892581) (lf 13154902084) (lf 1892581) (lf 1892581))) (node (node (lf 13892968591) (lf 3350935) (lf 8560172056890246201400) (lf 13892968591)) (node (lf 3020251149) (lf 7895909108658213191704) (lf 3020251149) (lf 3020251149)) (node (lf 7315431437) (lf 1135017065582559304) (lf 7315431437) (lf 7315431437)) (node (lf 136904835670185) (lf 9395339272) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12282159251) (lf 3309929) (lf 127556637229126) (lf 12282159251)) (node (lf 12416606357) (lf 900805692213264412) (lf 12416606357) (lf 12416606357)) (node (lf 118211795902611) (lf 115461539381256) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315699) (lf 6051198665889813790732) (lf 16846315699) (lf 16846315699))) (node (node (lf 8117414157133615890572) (lf 100066497314860) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11585104750433446281242) (lf 927833889731887144) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 68725987057755) (lf 909832139095752740) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 8707601874500905631764) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 79791760605869320014209028) (lf 3375385) (lf 8707691956389057855526) (lf 79791760605869320014209028)) (node (lf 1384489) (lf 8264825971336519286800) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 963865985285799982) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 1004423676470984774) (lf 7315726437) (lf 7315726437))) (node (node (lf 1812111379) (lf 3260743) (lf 127555697705016) (lf 1812111379)) (node (lf 59926403915789) (lf 963853888912719896) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532717199) (lf 1117005965339525198) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943819) (lf 1062940778772611080) (lf 16040943819) (lf 16040943819))) (node (node (lf 828750302635278484) (lf 3219847) (lf 8707854109065387671632) (lf 828750302635278484)) (node (lf 1548437) (lf 837755300114546716) (lf 1548437) (lf 1548437)) (node (lf 1531274456545771588) (lf 1004400582834143244) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2072789) (lf 6936741460621285212172) (lf 2072789) (lf 2072789))) (node (node (lf 1269911) (lf 10939662380) (lf 1269911) (lf 1269911)) (node (lf 8389107771) (lf 963865983540641836) (lf 8389107771) (lf 8389107771)) (node (lf 123709890978005) (lf 860288695306485802) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249050861) (lf 111060607123476) (lf 17249050861) (lf 17249050861))))) (node (node (node (node (lf 1204363) (lf 2105583) (lf 7674611236765148987428) (lf 1204363)) (node (lf 794657) (lf 107214866874426) (lf 794657) (lf 794657)) (node (lf 581699) (lf 102262098051116) (lf 581699) (lf 581699)) (node (lf 778319) (lf 882810542673657912) (lf 778319) (lf 778319))) (node (node (lf 1946263563) (lf 3211559) (lf 8707709972986590625834) (lf 1946263563)) (node (lf 101716168335525) (lf 1116971880478507024) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302214667) (lf 9150566945342316298294) (lf 5302214667) (lf 5302214667)) (node (lf 6912794663) (lf 14093639762) (lf 6912794663) (lf 6912794663))) (node (node (lf 10182981044251920580612) (lf 3342675) (lf 7453376426261984362564) (lf 10182981044251920580612)) (node (lf 925743) (lf 900803495874592792) (lf 925743) (lf 925743)) (node (lf 5436416017) (lf 9150593986731289870426) (lf 5436416017) (lf 5436416017)) (node (lf 1957999) (lf 909830483788398600) (lf 1957999) (lf 1957999))) (node (node (lf 8043618171440365453450) (lf 89619862257680) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076653869361651925142) (lf 9298122869240100470812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 828743701672427540) (lf 135804116164759) (lf 135804116164759)) (node (lf 1693423836756623464) (lf 8117414146134136815628) (lf 1693423836756623464) (lf 1693423836756623464)))) (node (node (node (lf 4630814725) (lf 8658034785) (lf 8707709969688055742500) (lf 4630814725)) (node (lf 10773096719422698307588) (lf 116561319690324) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8412670170696942895236) (lf 1135020364117164076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564941984) (lf 990896933999181884) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5301739535) (lf 3227955) (lf 108863597101106) (lf 5301739535)) (node (lf 90068884532266470469812234) (lf 8043744265628499492880) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5033730061) (lf 8265096218100487585864) (lf 5033730061) (lf 5033730061)) (node (lf 66528037642313) (lf 1062970465587028060) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7822122132367603810436) (lf 3440993) (lf 120959433146436) (lf 7822122132367603810436)) (node (lf 11289920815357025861650) (lf 1008889886931681304) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1008921229322158224) (lf 105014366601224) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1990771) (lf 1044946171204288520) (lf 1990771) (lf 1990771))) (node (node (lf 121506840682645) (lf 107212853608476) (lf 121506840682645) (lf 121506840682645)) (node (lf 136901614297257) (lf 92366493286440) (lf 136901614297257) (lf 136901614297257)) (node (lf 138003542139083) (lf 990873288258060308) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615723) (lf 114358605185036) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 8707800041680603316260) (lf 11208417415)) (node (lf 100617059377319) (lf 1135030264486920288) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023109831) (lf 1135030259721961516) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876131) (lf 1004423676336767044) (lf 1876131) (lf 1876131))) (node (node (lf 44531361882121) (lf 3473729) (lf 8560181064089500958776) (lf 44531361882121)) (node (lf 59926403964965) (lf 9150287705672744402968) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124504285802430476) (lf 8043744299713359953998) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 9150634525732254580904) (lf 9932275720) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14429905047) (lf 3441009) (lf 114362765934666) (lf 14429905047)) (node (lf 1548467) (lf 1008892084880769052) (lf 1548467) (lf 1548467)) (node (lf 120410953375891) (lf 1826824) (lf 120410953375891) (lf 120410953375891)) (node (lf 2040051) (lf 6789140486433576091660) (lf 2040051) (lf 2040051))) (node (node (lf 778273) (lf 109964249595948) (lf 778273) (lf 778273)) (node (lf 103916399583387) (lf 8265123222106065813544) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869853) (lf 12819136548) (lf 6241869853) (lf 6241869853)) (node (lf 68726792364093) (lf 6936804515414115024916) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2885804043) (lf 3391773) (lf 8707709970787567370278) (lf 2885804043)) (node (lf 57727112241189) (lf 7600761199080276983824) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 1116988373153480750) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 945866978798223434) (lf 7315693605) (lf 7315693605))) (node (node (lf 10134659219) (lf 3424585) (lf 7305793462074738245692) (lf 10134659219)) (node (lf 3154468903) (lf 1116976278525018136) (lf 3154468903) (lf 3154468903)) (node (lf 8781650092566125297806) (lf 9150548947436481200212) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15772246187) (lf 891806189405683720) (lf 15772246187) (lf 15772246187))) (node (node (lf 1269787) (lf 3473789) (lf 127558113624156) (lf 1269787)) (node (lf 31339772796967) (lf 7896107269240841109532) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832804051) (lf 882782499154460684) (lf 14832804051) (lf 14832804051)) (node (lf 8121147507) (lf 8117333081340843999244) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237135) (lf 136350381572140) (lf 1237135) (lf 1237135)) (node (lf 8389107757) (lf 1116988373152940076) (lf 8389107757) (lf 8389107757)) (node (lf 121510733455517) (lf 909832139498405930) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224522429) (lf 127553281785876) (lf 141304224522429) (lf 141304224522429)))))) (node (node (node (node (node (lf 155659) (lf 9445872513899808129212) (lf 6936723459416915230756) (lf 155659)) (node (lf 8191210140627507527822) (lf 1008901984982138926) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16980091067) (lf 954863182198259756) (lf 16980091067) (lf 16980091067)) (node (lf 139103053717661) (lf 990885382885965866) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 10403029131) (lf 3408159) (lf 127554489745446) (lf 10403029131)) (node (lf 57727112241161) (lf 756683905188560912) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 900819988549009462) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241445) (lf 990902975072010314) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161207443) (lf 3359055) (lf 108864268189756) (lf 14161207443)) (node (lf 855780147877691534) (lf 6863008534118911098904) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223439) (lf 8265123247394833252438) (lf 6510223439) (lf 6510223439)) (node (lf 7584194661) (lf 1062942977795899400) (lf 7584194661) (lf 7584194661))) (node (node (lf 6107389979) (lf 3441023) (lf 6107389979) (lf 6107389979)) (node (lf 11437512780695877238806) (lf 7896134290838605381660) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832804037) (lf 1004418175020449804) (lf 14832804037) (lf 14832804037)) (node (lf 16712130803) (lf 7305739392490930634764) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 7158066364012550996100) (lf 2023663) (lf 7231952429390097743908) (lf 7158066364012550996100)) (node (lf 15100813465) (lf 963883580894396494) (lf 15100813465) (lf 15100813465)) (node (lf 1663171) (lf 963880277192015916) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 12348809272) (lf 1843297) (lf 1843297))) (node (node (lf 3020136461) (lf 3162411) (lf 8707746001783609655338) (lf 3020136461)) (node (lf 1044936279962468516) (lf 9150404794865009737744) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 129207314768011) (lf 8265069188806141919290) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911047) (lf 1062964973599031378) (lf 16040911047) (lf 16040911047))) (node (node (lf 10537312403) (lf 3408215) (lf 7674755369545411149892) (lf 10537312403)) (node (lf 925741) (lf 954846691403137048) (lf 925741) (lf 925741)) (node (lf 53331750363153) (lf 105015306608690) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040943791) (lf 1062952873400696840) (lf 16040943791) (lf 16040943791))) (node (node (lf 51131384569869) (lf 927831143637172248) (lf 51131384569869) (lf 51131384569869)) (node (lf 3825655833) (lf 1116978477548830748) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568553853078) (lf 891817739512496148) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1693423836756508728) (lf 107761535320076) (lf 1693423836756508728) (lf 1693423836756508728)))) (node (node (node (lf 13221666949) (lf 17249050873) (lf 8117450188125295378468) (lf 13221666949)) (node (lf 11342749829) (lf 117658683834454) (lf 11342749829) (lf 11342749829)) (node (lf 56630687948871) (lf 1135023662652096556) (lf 56630687948871) (lf 56630687948871)) (node (lf 942181) (lf 891820484734795844) (lf 942181) (lf 942181))) (node (node (lf 9731956871) (lf 3424567) (lf 8707709980683172020280) (lf 9731956871)) (node (lf 837765199679471754) (lf 981863891120898064) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7315529797) (lf 9298122893429356281928) (lf 7315529797) (lf 7315529797)) (node (lf 108807751488355205353373736) (lf 738667307118723080) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5838675991) (lf 3162467) (lf 111063962566726) (lf 5838675991)) (node (lf 16308986035) (lf 7379454319987958022172) (lf 16308986035) (lf 16308986035)) (node (lf 50033618214931) (lf 105015977410568) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023667) (lf 14093533192) (lf 2023667) (lf 2023667))) (node (node (lf 121508719730837) (lf 963877533915988008) (lf 121508719730837) (lf 121508719730837)) (node (lf 136901614182553) (lf 7896026211044618059816) (lf 136901614182553) (lf 136901614182553)) (node (lf 8191345281055680184474) (lf 860280998322323492) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 129751768203276) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 40133852209157) (lf 3293449) (lf 127554355527716) (lf 40133852209157)) (node (lf 100617059360903) (lf 138551552344176) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466157489704943750) (lf 819750797209681966) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990891) (lf 1062972120760156228) (lf 1990891) (lf 1990891))) (node (node (lf 87970662170764) (lf 3195205) (lf 8707773031077955321912) (lf 87970662170764)) (node (lf 3020201997) (lf 9150341748868272947224) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644900102929432590) (lf 8265123242996786741326) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742763) (lf 882795691481792520) (lf 7315742763) (lf 7315742763))) (node (node (lf 10330428900450345598996) (lf 3375481) (lf 120959835799626) (lf 10330428900450345598996)) (node (lf 12685090965) (lf 783712104586002460) (lf 12685090965) (lf 12685090965)) (node (lf 8929206032956583854226) (lf 129749620613128) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980582613) (lf 7674584201973245181964) (lf 16980582613) (lf 16980582613))) (node (node (lf 778263) (lf 117660831105068) (lf 778263) (lf 778263)) (node (lf 9224227824150620029098) (lf 1116985074618597416) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389402717) (lf 1004423674189283364) (lf 8389402717) (lf 8389402717)) (node (lf 14020102025498287898684) (lf 103364025614356) (lf 14020102025498287898684) (lf 14020102025498287898684))))) (node (node (node (node (lf 1138821) (lf 1007727) (lf 91270471270436) (lf 1138821)) (node (lf 270365) (lf 927841589735833654) (lf 270365) (lf 270365)) (node (lf 1564859) (lf 100063074762796) (lf 1564859) (lf 1564859)) (node (lf 1135030266232520860) (lf 909832140035276850) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 13624270987) (lf 3178789) (lf 101166478721066) (lf 13624270987)) (node (lf 31338833158153) (lf 900799095143497744) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044949476249747652) (lf 954863184077553718) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1876165) (lf 1062972121162809418) (lf 1876165) (lf 1876165))) (node (node (lf 7748434236364146507923) (lf 3490127) (lf 8560226102284798001212) (lf 7748434236364146507923)) (node (lf 8781505959233624260750) (lf 9150404799263056248856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434569) (lf 1008923971792142422) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016824881924623630630956) (lf 909828284765110280) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12550643867) (lf 89619861700624) (lf 12550643867) (lf 12550643867)) (node (lf 101717107859607) (lf 7896161312436369653788) (lf 101717107859607) (lf 101717107859607)) (node (lf 990909030104334484) (lf 990868890211549196) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880279) (lf 8117396131735627300876) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2483101701) (lf 1958079) (lf 8560118002699601379364) (lf 2483101701)) (node (lf 352291) (lf 113262784806990) (lf 352291) (lf 352291)) (node (lf 6778691653) (lf 1117002666804314156) (lf 6778691653) (lf 6778691653)) (node (lf 106390194929471084095471648) (lf 1062954527768805432) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 702640716170477700) (lf 3326251) (lf 8560199070791429079082) (lf 702640716170477700)) (node (lf 127555698237604) (lf 900799097828081680) (lf 127555698237604) (lf 127555698237604)) (node (lf 1053962173196812426) (lf 1116994970223247418) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15503777959) (lf 14967079004) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268876933) (lf 3539287) (lf 8707773037675025088580) (lf 10268876933)) (node (lf 925713) (lf 963853890657894424) (lf 925713) (lf 925713)) (node (lf 114912858284177) (lf 115461539487826) (lf 114912858284177) (lf 114912858284177)) (node (lf 1076488969238724782) (lf 1044942872669356040) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 85837127663780156267462668) (lf 107212585173016) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8120639529) (lf 837761893560320040) (lf 8120639529) (lf 8120639529)) (node (lf 51133398212635) (lf 936853735786283028) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018089) (lf 108861046964236) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1006706695) (lf 3162371) (lf 8707755005684329529380) (lf 1006706695)) (node (lf 1368103) (lf 1008926176385433690) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 1117010363385823276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942187) (lf 1004417079266902084) (lf 942187) (lf 942187))) (node (node (lf 13892706443) (lf 3359035) (lf 7748515317645549535288) (lf 13892706443)) (node (lf 8633913991695749628042) (lf 702645107706527768) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7315529741) (lf 9298140907827865796680) (lf 7315529741) (lf 7315529741)) (node (lf 136904835899593) (lf 882782497342062600) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10268893319) (lf 3178857) (lf 8707800060372300988486) (lf 10268893319)) (node (lf 8929061901273685835922) (lf 783712100156801052) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438020456222074355730) (lf 108864469516296) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880275) (lf 15838576648) (lf 16577880275) (lf 16577880275))) (node (node (lf 8117414157133615939732) (lf 95668450738220) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 67624059232307) (lf 8265042157312772997160) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810525) (lf 882795693293994020) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 7748371182666264117268) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 79790579942186610048679940) (lf 3277077) (lf 6936741474914936373286) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 6420151563962208682000) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 927837188266770478) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 13288333382) (lf 1990819) (lf 1990819))) (node (node (lf 114359947894926) (lf 3162439) (lf 115461069619256) (lf 114359947894926)) (node (lf 7315234829) (lf 900803493190008856) (lf 7315234829) (lf 7315234829)) (node (lf 131405666967751) (lf 1008919573745631310) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846266603) (lf 1062939679260966920) (lf 16846266603) (lf 16846266603))) (node (node (lf 101715631349909) (lf 3506553) (lf 120960238452816) (lf 101715631349909)) (node (lf 1515669) (lf 7600896313666168111132) (lf 1515669) (lf 1515669)) (node (lf 51132995624981) (lf 1004392886252634124) (lf 51132995624981) (lf 51132995624981)) (node (lf 2040021) (lf 6936723446222775697420) (lf 2040021) (lf 2040021))) (node (node (lf 1319055) (lf 123151745310764) (lf 1319055) (lf 1319055)) (node (lf 1548349) (lf 900815587817930796) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 12819152934) (lf 6241820701) (lf 6241820701)) (node (lf 139105067180253) (lf 8117450179329202356244) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 1138823) (lf 14093889000144529899614) (lf 7231889378995314442276) (lf 1138823)) (node (lf 6509830169) (lf 927843788759089210) (lf 6509830169) (lf 6509830169)) (node (lf 1441222253529727008) (lf 927843783054671916) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 794719) (lf 14966734898) (lf 794719) (lf 794719))) (node (node (lf 7453250302387237781643) (lf 3309861) (lf 7674692304856976687146) (lf 7453250302387237781643)) (node (lf 7046897705) (lf 981863889644126224) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 963870383332311094) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 1062963868517261392) (lf 7986815079) (lf 7986815079))) (node (node (lf 46731190542357) (lf 3227987) (lf 129754989428796) (lf 46731190542357)) (node (lf 7583686701) (lf 7896107267041817853976) (lf 7583686701) (lf 7583686701)) (node (lf 62127843434513) (lf 1135024762163953750) (lf 62127843434513) (lf 62127843434513)) (node (lf 16913375466) (lf 1062950674377408520) (lf 16913375466) (lf 16913375466))) (node (node (lf 12550627467) (lf 954852740864573456) (lf 12550627467) (lf 12550627467)) (node (lf 135801968320663) (lf 8265105201110486532124) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248573974) (lf 1004393986301149204) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577650871) (lf 7305757406889440149516) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630618117) (lf 8658067553) (lf 7674692301558441803812) (lf 4630618117)) (node (lf 1400995) (lf 1008922875703066708) (lf 1400995) (lf 1400995)) (node (lf 1026937276696404162) (lf 1008919572671741996) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 141302345474209) (lf 909830485197799484) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 85771370446980) (lf 3244337) (lf 129753781469226) (lf 85771370446980)) (node (lf 90067113590792198824411146) (lf 7896161305839299887120) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436432397) (lf 927851481917931592) (lf 5436432397) (lf 5436432397)) (node (lf 66527500755017) (lf 15839256684) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117108525670533) (lf 3318163) (lf 8707800059272789360708) (lf 117108525670533)) (node (lf 11289668611578869858322) (lf 981868289167409176) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1008921229322158224) (lf 105013292728328) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7584194641) (lf 1044943972181000200) (lf 7584194641) (lf 7584194641))) (node (node (lf 103914386186381) (lf 954852741669879836) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416639129) (lf 963862685005742120) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439179) (lf 9932890132) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315186360) (lf 8117477196528920117260) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 79187223900077411688054791) (lf 3227907) (lf 8707773020082839044132) (lf 79187223900077411688054791)) (node (lf 88859811120685952419553314) (lf 123156241973344) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 113812943986823) (lf 1135026961187029036) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925349) (lf 13154115652) (lf 1925349) (lf 1925349))) (node (node (lf 7600842263877932630150) (lf 3375425) (lf 8707746009480191049784) (lf 7600842263877932630150)) (node (lf 7315234859) (lf 8043483061248158040088) (lf 7315234859) (lf 7315234859)) (node (lf 7315628045) (lf 7896161339924160348238) (lf 7315628045) (lf 7315628045)) (node (lf 1117020816129425608) (lf 1044912086343319560) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14429642899) (lf 3342697) (lf 129755660517446) (lf 14429642899)) (node (lf 1515699) (lf 927827290380140572) (lf 1515699) (lf 1515699)) (node (lf 133605361361107) (lf 115455096930312) (lf 133605361361107) (lf 133605361361107)) (node (lf 16309182643) (lf 81373255860236) (lf 16309182643) (lf 16309182643))) (node (node (lf 270363) (lf 100060054863916) (lf 270363) (lf 270363)) (node (lf 11585104750433446215706) (lf 954855487496159272) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 53332555816989) (lf 909817291058266148) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 8117315071340380995604) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1138699) (lf 3424537) (lf 103365233573926) (lf 1138699)) (node (lf 2751782949) (lf 684626315713904656) (lf 2751782949) (lf 2751782949)) (node (lf 57729796874309) (lf 981880383795314734) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 1044943978019749958) (lf 7047258181) (lf 7047258181))) (node (node (lf 3422724115) (lf 3293511) (lf 129754720993336) (lf 3422724115)) (node (lf 59927477723149) (lf 981868287690637336) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405532684431) (lf 1135020364117442638) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943787) (lf 828755793682972680) (lf 16040943787) (lf 16040943787))) (node (node (lf 101165338640532) (lf 3375485) (lf 8707908152260916215888) (lf 101165338640532)) (node (lf 1351829) (lf 9150422815860589019164) (lf 1351829) (lf 1351829)) (node (lf 1531274456545771540) (lf 860288693293219852) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1876181) (lf 7305676342096147333132) (lf 1876181) (lf 1876181))) (node (node (lf 1269903) (lf 7516741676) (lf 1269903) (lf 1269903)) (node (lf 33539064438813) (lf 981880382318559276) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218715) (lf 882810541734133802) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050845) (lf 114359142055956) (lf 17249050845) (lf 17249050845))))) (node (node (node (node (lf 1335435) (lf 2105535) (lf 93469494558756) (lf 1335435)) (node (lf 10805813401) (lf 981894680869027912) (lf 10805813401) (lf 10805813401)) (node (lf 614467) (lf 1116994970222805036) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 1004410481391730744) (lf 1843423) (lf 1843423))) (node (node (lf 24740957921293) (lf 3227943) (lf 7305793452179133595690) (lf 24740957921293)) (node (lf 128104447402149) (lf 1134986279256424464) (lf 128104447402149) (lf 128104447402149)) (node (lf 50033081278475) (lf 1008906379606097974) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040927463) (lf 14966997074) (lf 16040927463) (lf 16040927463))) (node (node (lf 10182981046450943836164) (lf 3391829) (lf 7674737355146901635140) (lf 10182981046450943836164)) (node (lf 7583686673) (lf 7896134288639582126104) (lf 7583686673) (lf 7583686673)) (node (lf 7584096337) (lf 1117012562409291866) (lf 7584096337) (lf 7584096337)) (node (lf 7584211023) (lf 936852081955274760) (lf 7584211023) (lf 7584211023))) (node (node (lf 1286173) (lf 107212048302096) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651826838) (lf 8265123215508996046876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 860290892853379092) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259417144) (lf 8560136003903971360780) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 10000375941) (lf 1056889) (lf 7453367401470543560740) (lf 10000375941)) (node (lf 10773348923201055662114) (lf 1008923975214694486) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1026937276495052932) (lf 963886874261880876) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9445746397716005126304) (lf 990895278490615868) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 5301723147) (lf 3277107) (lf 120958225186866) (lf 5301723147)) (node (lf 102816082649227) (lf 8265105194513416765456) (lf 102816082649227) (lf 102816082649227)) (node (lf 7315628107) (lf 954873079682203720) (lf 7315628107) (lf 7315628107)) (node (lf 66528037642281) (lf 1062972122370768988) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1237015) (lf 3473761) (lf 127556503011396) (lf 1237015)) (node (lf 12550856883) (lf 9298167903037351002136) (lf 12550856883) (lf 12550856883)) (node (lf 123159329702032) (lf 90166329114632) (lf 123159329702032) (lf 123159329702032)) (node (lf 7986896979) (lf 1062960569982205960) (lf 7986896979) (lf 7986896979))) (node (node (lf 103914654638221) (lf 92369915838504) (lf 103914654638221) (lf 103914654638221)) (node (lf 136901614297241) (lf 1116985074618040360) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733373595) (lf 1044940126843371540) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 8560226075896518934540) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13355901063) (lf 3358983) (lf 115459727441956) (lf 13355901063)) (node (lf 96218610196615) (lf 136350381572208) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466157489772093634) (lf 136347495825452) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925351) (lf 1044942878508122180) (lf 1925351) (lf 1925351))) (node (node (lf 5435957261) (lf 3506497) (lf 8707755016679445807160) (lf 5435957261)) (node (lf 33538124898317) (lf 9297861658262689251352) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695823) (lf 8265105228598277226574) (lf 1695823) (lf 1695823)) (node (lf 1117020816129196200) (lf 1044916484389896200) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7896026202252887867526) (lf 3457393) (lf 8117504252211544850506) (lf 7896026202252887867526)) (node (lf 12013838485) (lf 85769423519772) (lf 12013838485) (lf 12013838485)) (node (lf 133605092909203) (lf 120959097602056) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980533461) (lf 6936714439023520940044) (lf 16980533461) (lf 16980533461))) (node (node (lf 221207) (lf 113260637044780) (lf 221207) (lf 221207)) (node (lf 138001394393259) (lf 981877085260431400) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605853) (lf 11006631972) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227553884) (lf 101165002326036) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 2885902347) (lf 3440925) (lf 108862791794726) (lf 2885902347)) (node (lf 3825541159) (lf 7822122127965194256400) (lf 3825541159) (lf 3825541159)) (node (lf 12101532530700077023300) (lf 1135002771931398190) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 6778560549) (lf 1004418179181199434) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403094675) (lf 3162443) (lf 7674728343549600366652) (lf 10403094675)) (node (lf 96218744414351) (lf 1134990677302935576) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125265038) (lf 9298122900026426048596) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224444023324234301610) (lf 936842186350477320) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1946378259) (lf 3506557) (lf 129757136912476) (lf 1946378259)) (node (lf 11437233557518980268054) (lf 8043681221830785957916) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 121510330785941) (lf 891817738975625228) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147495) (lf 8560054939110678544396) (lf 8121147495) (lf 8121147495))) (node (node (lf 1564823) (lf 136347495456812) (lf 1564823) (lf 1564823)) (node (lf 8389107741) (lf 1135002771930857516) (lf 8389107741) (lf 8389107741)) (node (lf 139103053766813) (lf 945849386612178986) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980484317) (lf 129752305074196) (lf 16980484317) (lf 16980484317)))))))
set_option maxRecDepth 524288 in
private def p38120 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a9436e52a784221794952c617107a18b4951c79d254324f44b5c96d12d5496630b82110bca18b2571c3af07620ea45714fd78d4a1b625e5c69324b121ce20d803b023a21cc21845658eae1592573cbcb15cd2dde7eb8b7707e22d8294fc6230f2611642d34565821a15925d1c5ef0bc22e8a94ec491092a13a42335079884e1bf43384fd787f60fcc60f4f719fae3dc40d09078a537187c11388490c790fa620783e8a53307ac0fa8170a52f089c31e48af91aa22ba5e5c3ad074e2f2a587c049087d2b9e58783a515cd4a56943821f03ea073a949c1030acd4a461a78027057e065c1f5528f903a1bb4403528d8c42188c2b0528b8d5a1aa4418433b84620cea944c5711e594a1e10f8170a0c31f2c1f44fd39e9615bc7a34fcfa0c23f3c2b68fd2a0c315cc2b89060a50b10a42b2528392aa219e49b8866a50308d4352826c87d7103c1f5527f881e1f2c1f5527d831e074293dc6fd012a0b32186c413061949e693c8f7505ae3e8293cc2ed05a63e028d0c2eb234149de33b86c4a4eb08bc03c82b6a4e70c24938c72b0e4e19c2937c495092213bc233526ba4d644fc23a9120a4d711ec23791549f6f3e340b28f569f533edc9358fa909763f22935cfb724d612e47d6526d88f619dc218526b897e3ede7dd8fb709a23e8a934c0df01c23b2a933c82110321eda932c1530b49498e20787490e9a0fb2930c4c1097a450a92fc1eb03ea05ca92ec22f01060af2475c93711d5496e0f581f502f121c649b887090e723b446a8872a4b3012405c47d78cbe19843eb4fb18d5e3ec227ec61f0a62032c27e52579072105a8f7c67d0dce08bc03c91ef05764956453888ea4a71a1c3409048a4a348bc4238830a45b1094312862308cd1ed6114922c8f5b1eb43da8830a49f020c15d48b992e622e2078c70b0e123172075c0f103de03aa0bdc225019603a20bbc17703da05ea926c86311cd492e34380b8a493109402d80d508cd491e89884d122dd491689884d51f79490e3439241808202e291fc08b095548f60c8818d095548ee311871b004e062c103523983e2080c07452378c2e18bc0d49235927648ce4bd887ca463054c0bc522f8f8e1f14338522d819203ba126c6f50e5d02e6119824c816b02d400780b884df08d413751a7811612b27d8c235234d3e967d891371f4a449a7d8cfb1097a12ec7e04fb1a2c613547d8522b8d061ecc36c52298f9217fc4035227830a16d27d2c4c309763e928dfc62501aa46fa912c08b095d488e3e685570b913b4e7958f4509aa3b4a910c681243f1bc438a521d91be25064a18940a43700fc8e08026a433187c301863ca42f188420787d510610756023843a83a7074c0f581d4848719e412152158d3a01542285213844a05e2908c241241f01c48f5c89110c725d4431485190a247aa906c7350e1d482e2998640a41308ac4478242a40f072405b52058456090a901c0d901654806492898510e947fe1498240a3fb201438b51fb851a0b4412051ef845600d48f751f9897a438a8fbc73521ed47d605781b30376081a8f9c3dd040d25664b2895891df0bf484748518d1243dc47788510d2240b434790d1007a19cc8f88691205a1a2417490f691df1a3c868868911de43da8f8c28d048123be25d84d521c6022c7c64851911e2144477868f21a2106c34190f50cb6195c8f884bb098e438c8748f13095a137c27490db0d32014c22751f18d1e434434190f508f63c4a8f7c2f5048947b63cb815d073947ae34190f4a3d3036c78951e78f2e05742d251e5842207a43168885130a24e28f1c11f23c32254437c95b10dd221e0f4893312f6221a8efc7a90f5e20c28eec0430875476e0a3878123b305a43d291d790f2250c4b751d583de07b41868827073d474e0a28783070a47463d291cf918a26144b351cd8f9217228e5d1cb05d20b9c76c51cb9d8e0bbc77751c9811202ba320c61f0c81471621391c4a38f1a94150838f00ba09c28e2c6fd012a12b28e1c7d307cd470607f80fd040d46c62cf8798913746c444d51bf8e5a13f28dec413061546ee312872d0a0146e60a883b702e1229631284fc90bb217445248f7926e23da47fc97311fd46de42888eea36b054410351b192e6253a482c961120946be21191ae914f25cc453491982a6081a42cc8591231254634c844e90ab21544a848f18d0a46c245fc859117d22ee42a88f0913b22744ba88baa36725d444e51b18846122421d51af8d1e163421f430788260c1a454c89d12ea22a27b0d1af1ec21a147b548bd92e6226a455c8bd12ca22aa8d7c6870d263eaa8d6c221015a073238dc15702b6009a38bc71b0cae1c5a8d5c15902aa009a0a6c14f029a009a8d4c7c9032217228d3c06104e1469617482e705a23e028d1d06905de3da28d0c2ef05aa42728cfc7390e6e43ea8cec1ed03ea07428cdd19b21a612f4872519b8982134c8655199831a06442575197a32e439c26a90caa32f130c25e90d6a32b07bc0fb81d0a32711b423d8f34848308ac1205191846a19841a58272a31f207c40c818f07d1463639b87392235462e7aa9187231333442908aaea30f146428e850515653d5628d851f0a1232d276dc05900ba081a762c043087d00ce0198ec5005600bc7aa4ec580663b6c01a8ec4806700b401980391d8d46168c28fc709a645fa8c2c4d509a23f0a8c1c21d082d) (ReplayFast.packedGroup 6 0x5a2994d1ab073d4c9e06184e6a64b140c31c53238faa1732990c5510c254c7e221931d8f0a052c2cb531b8f8217ac41b93199276252c3f15317844a039a98ac15107394c4e01f80b0869b1f3c1a65311818e03ba1a6c193069a0fb2979c709106a17cc0c287bf09321f9497985b490ff21fc43b8166a61f1f94441c88313014c3657181aca6170d241cc530983de07f40b9530788aa19c291bd2370c5d4c163458436a607051c0b453018446181431f52ff8446190297ec1910b954bee38f84e4a5f31abc23252f783ee03a297ac7bf0b694bce46a897ea5e3066c3ea85caa5df045c0d552ed88a613fc41385a6a5d7084431752e9819246f2973c605253922c645888dca5cb48d40d652e3a43a18ba948c84525214b8604580b6a5bf1f242e552dd8e3e110c27352db844e482a967c2290c794ade29992ad84521902954c87911bd4a76111863ca5230eb48c152739282258a936c72d23794986342843691d32164474524f83fa05e291bc7e5244f252c49d51fb8b9e18f28fac6810db107a60f48948a3df1a047eb51d588a6169a8e9c7bf12852b9e8e480af019a0c1a571c09901d521f6108887c931708e4948430588260c124c4c03f23e9261e213929c861708d41854985846a4b3a4c1c781255925ee209927292f3084491b462d907a18b24bac3ab23a525ce30f92b692db18649544965898649824b0c03124d9257e5718ae692b70bd48f749518dd6493a4a1c619244d24de0f891d4926b10744a842438456090a471c67923f50cde1188336847b08ac11e42b9845e0ae215ec22f05790aee11782ba8943107c250462f8c2e18ba225c41d0895114620e845084b708b412d4257845a095a12cc22d04b109561168254847f08ac11f42b7845e0ada122c22b04890cf6118833c867308c419c454b8842152a226c41d0899113e20e844e8a9f10842a74549884215222dac6190b69139630e84e490f7238c43d48e191c62382465c8e3119507a64a181e89247250c491488192862202487c943121d23564a1893490f3250c43c489991aa2262434c8d510d1230e46a88c2801724dc005486b926e21aa48dc937123525364b0895e921b258448648b192c222c2490c96d124124a64b6892891fb25b447e494b92f625e2499c97b1265247e4bd891e920725ec481488d930a223242dc98510b5015e4c28056926326144984925930a2492483c985120d233e4c288ce918b261446248d392b6234a466c95b119906264b281889203259448048b792ca22da45ac9751169222e4b9888a909f25cc427491392e6244a40bc989102d25264c58816928f261c40b488d9306205a329c9490ca5222e4a386529113253432948859296194a0f4c88b03d121ee44681e890bf22240f4485b910a07a20c4c87b0311015e42f80568017216c005485790ae002a429c8530015213e427800aa5b3011c2c4843e8b6718642d945958c3616522c9c61b0b25165e30d859689c7187427144e78c3a139a2a6c4210a994b5e30b862c8c53185c314462b8c2e18aa964c42325914b1e31092c6a573087495c52b1853e4ac27e7c40f1f9d473631091cca52f187c94b528f90464a3a762c4231d892c3e2118b0ea4cb188c9325079846e41e2830c40f20c14a4e2149292a4a71a14929525d8dd6497291ec427247948fe213923ea44b109c9125219844648628d3c427234d485620e921483ab108c0ea51dd88464772911c6212445470e20791c2a35317fc8d4430988260c22187c413061d14063128500858f08dc16342cb846e0b2a164c23705914b562138ec4887b108c21e443b884610ea2e2c6210b8910e62118438887f108c21f4437884610da255c427095512a621384a889f7189427d44f98c4a13e227fc62509fd0e6e208839a873f10441cf43a188220e822b0c4290ac10fb620783ec87cf103c1f343e5881e0f92138c23504e109b611a826c84e708d413942cd846e0b322b4c4290ad1158e214856284d708d41354465884a11922d4c6230b51169e31185a68b4b188c2d2439988220e621cec41107390d3e11c834e859f08dc1674467884a119a231c42508c5117e212845e88c3109423044ad884e12b2257c427095d159e21485668b43188c2d045a38c46168a31ec61f0c79173631085cc8b9318842e445c78c42171a2e5c6210b95466621391988c77187c31d46398c3e18e231fc61f0c7d4b0e21292c2a5770efc95d528d8d1a490293dc429251947b611b927aa3cf188c8f351e5882247b2478c04311e1471e11a91c6a35f011c8d7487d8c2e18b449d897b10fa060c8f281ad0176026407352d382ce4b4649e887792da21da185c26b04e21aa418552cf9f6209c43528490925b250c49648c792da231a966c059040d4b2e11280eea5931a2c21f52c783324732962c06109210c164188305040d4b0e03086af08cd4b0606880cd004d10c620d8430a57f005432d80b8a57b198c00d826ea57710443c6815107394ae630b88450c594ade300863ca56b21142f2811724b248d4957456588521592959c65501714ac611986a52496003413852af841e0fcc0c181aaa55b20f430d92a90a8624c4499898512f624e4493862d03b21652955c83d0bca496410889450356220e4718882a553061c3e185430b65410e11281709f9f1f2c1f34fcd9f9e410c7e6856f208d18c630b86308dbb)) (q (ReplayFast.packedGroup 6 0x35c4736840f08260b3c6b98dbf1b5e34dc6ca8d990cf211d402982db0482223c44b91b710ce113c03884df01b214e26b9cd59081e10441a78413059e20942578d7300f637746c084751d6136061158053083a103c208834f1b0246dc427845101f203dc2c885691c2135c62078413059e36446bf8d351ada35c423a8053095a090c26f888f236e24d26cdd457081e10442098b0f087e10dc006800f002200a4023804304d609cc13a865f0cc21a5436682cf1b1220ac0ff85a7250a103c208834f1cda10746fe8dbf1a6e36546cc8d9b1b6619e4029822b05b601e407d9239048137f6701841d00f237f46ac4e0f9236225a6fec4691bba014c2078411069e08ac6c091b7109e114407c80f70b224a147084d8190c2223c03880a32849115ea2b840f105e080c20884130a0613fc22b8b0f087e10dc006800f002200a4023804304d609cc13a865f0cc21b3416784ad069e35c425b8d739b5639a46fe8d531baa383c20e822f05b601e402980f7247250926b8cd911ad235fc6b98d811a6a35b46b8841d046203dc0298083048648e6005889688af140c101882f28ae13fc40f81f108ae010c21992390c82462a22bc5030876115ca2c9453104b20940fc85810b0e1722a2cc5871d5612cc74054578822104ca2ac6af00c209caa29c4110826514625484ab289f197c00b827288af20bc1018411082613fc22a845704e55136378922488971a64225544b8b6e4892a22c68f28895126464887902cd511e3a58778a88b161c7625443881e10440868757069d5106378871091571a14762400392b21c3a000c00100060af4455833ca87f103c2099434a87b0e9c608543b81ce0bac06d8a7aa873103c209933aa86f0f1c909543581120b1aa19c1ff03e205e28f0c039023a47849025431903e20ac3db542f88da1a6493b542d8d4611922a5c74501f6152aa15c74b252550a63e0888ca84f231446b532fa65e09023aac237046a0c223a8c7550ea11f963e087e4a84b00e411e5423814208340d654218d1e4772a0fc75f0ee249c2a0ec81b0b4d506e40e8640a8334b5c95087a6a82f1bcc388541583ea17329a6c0c326994c1e45284ff09464c1aa09c4d51fd950460a98172a81f20f43d0540d8f02051c2cb536ba6d61f7aa05c07323d64812a04c19b0faa1722a03c0c5018e009aa02c6032807212c94e5401813a06040d653ff83061f041ea4527908a086c2938630a7fb1e140a58384a7f717ac0d653f9828e1e042ca53f7a07a0a2c793530f8be64c3a913d2270fcd4c3e1fc930e9e2b3c5414c828b205d3c5678a828d1dc54fd649e893f12d625343d288130e75232e31893e9119625129f9d1ab004e0d041ce53f1868a0fa29f7c00d016d486e044823724354fb604480b69f531e0c1d5879e81e33ea40788c58a7d708440c285d725cb4b9496b53cf87564f3a9f4c3ab028a1e0c1c253e785de0ba47b553e585de0ba47ae53e39f260b9c8185185a0da0b9c7e54fa981e21c3469149659f5225948c29128a7c330ac57c8c59181a1af44ba53df918e0dfa0d3c1a5034e3d5a9eed1ed046e17340488195059a19a401351a3a3460ba41738fc6a7b705742d453d98baa2b7a9ebc7bf246d4f5610b8168a7a71e043d053d1828a051c60453cf828a4ee29e6c18b0395042e0858107040d4f2e8b58fc7097a45029e4c70b0e12318a9e3caff0e122bea9e2c70d0e162d0a9e1c5510b414f062808534a77f1c248c053bd8e12445a9ddd18522794ee641e9335842e4cd29dbc00d002e02da9dac2230c0618ea9d9c40f031e081a9d8c5f90c7d4ebe0c783eaa6af01ac9ab53ad825a05ca370c6e11a414eae39680d509fd4e160a59384a75302249d3c6f3059549fe204927ea74b147c370c50719e91b7e36f86550dc104c60688267061904960928131004d4e8e2a885a4a743014412d53898e5a4e229cfc30703fa0e829cec6fb05994e6e108851f267d4e663df87e4a72f05a443c88c890ff21fc0d848d191a206aa9cac307057e46aa9c9c34925814e46486893ea633178c10b9318a71f05742d35319a6324b5a91bc837246d4e36960830ca71720842e4538981aa0c329c3c18f039d4e163c28382a70746fc8f6926ca70321ec488537f903220749bec5cb26f707dc4525379910606b2468c88111a14c3e0c187c1261e06b29bbc8830fc54dd60fb85caa6e309741848307104e4dc29b9c25d061a4dc60fe839ea4db0354936536f849e4db635982aca593010c964536ba44e4b5a9b4c1f701dd482e1148849241505ae108811702d649629b3c42d22614d960cd83e8a6c708a44248640a6c34cbc218530190924c029afc1ef0c814b9e42492e6a6bb02b491d43d783060f5a0c6c18b031a009a9adc24f05594d660a985a687af0fe41eb5357828a05a2484c933121149fe0c7927e8253062c09481cea6ab18c40b5d2d102d54d4e40d8821100d4d463c78830a69f12649a6c72309c91d463a88830a6971b1442a8890a6932074186534791be250431853458fa60faa9a1c21f02f14d060c183f303594c6e1fc931aa67f17ac41b862ea67b208c1f543d78f820f5a99dc6f305914ce61738f789233188c48c5337929623624a4c90f12914cd631892d102d14cce0218438a6630c1c186872705994cbe44c88eca65b089498b932b83fa05c22dac7c3093216d2954c4172552) (q (ReplayFast.packedGroup 6 0x24d60188431249a01c2167c07300de11bc06d8d7e848710442099281054238920a4c4571bde090c0a4426d853600c447688e710d2215403983ab24ed090e75882cf04da090c136829d04ea515c20884131baa24d456980311a6e35147108b0700a601c406c80b3002e022c1398e230caa197c25d87151c5d3516a2b8dd5126a09b414e8ad3006209d46a48ddb02ca0ddc1b984151b3d34de123826c960f38846bb80531b9109b6208841304d600341364ad39a8a0dcc20a8d4684db104420992b304d924d649a803100760ddc69b493590d2255c476945708622b4c49a8275053a353c58387170e2a1ffc3788e2b0972388a6a7c93504ea21a44ab8d4f0d321b0c1b983770e6a105472187170ffe367c2b98e3c9a9f515c6a4c373082a38d2569c41108262b4a583ce2f1c421a646a74ad38caa092413649358822104c135800d0171137e207841108260b24a2782c6859f0b3c72f867b1d820db426f94391c11137e1678e5f28ae39dc6b1846f0062191c7168d6303fe103c0f8841106c20dcc1bb8e191c8236fc0b883cd02ca03dc583833d074a23044338dda859f07fc20781f103f2104420986750cee398c6a4824304d609b41bb8935251a005c32f836d06e636840b88e0b1af6072c1678e1d1c6605940d08df7079a2b4a121c29d1c3a0dcc6aa414988ae052412186790cee3732121ce5f0cfe37a20a4ceb11bde115c12184df0291354e32f871089bf1da438b41499bde115c0a48d531ca905266f7845704860524148c7750e2d05266f784571bba090c148814912ae2264902823f007a00e46d0943906ea37dc16c8e3285231044209827505220a4c13689351a8a19543308d491a860dbc1e487791a6e05843ff80f71abe15cc43941498292137a6b6c6890ef2199c38844df88ae39520a4cdef08ae37741219457007a481444b889511d6234c2188149287237ec26f8da706c60dd47528e0d1c6a39cc1e682d90bde17b420144df8d1215c42b98e6b1ce61d2c6f141499bde115c6ee803d0486481444b88eb0862223c8db841b0456104420986991ada1b0c26f85710ae639a41d18149009a014c1398d5f0caa197c3ff8710829320ec22784510e3e14243c093d312de24b4487859503ca0524272849d001539a66f784570486104420994671cd1137e6f78457048637746b68699007a481444b8867111e46dca2e8db506de137aa33c65528cb197c38a44df9d4a357c25c82af09bd517641d80531bb601c4228821328b30ec4a17c14727a6502e8eb81669d4f1bc48d34ea58d121044209836f0ffe1de43308e69855e09b270dc6891bc71ffc3bc4d6d807a35b49024ddb80a601ca6e9c03902ca0a3ca054dc981b601c26c0c74b020616149424d718ad610c26b6c89110aa50ba6a0d361240924d62078411082609ac13680191ae1090e2078411126a35046b68d81048600646e3c74d069d090e6c08411082609ac13982750d2a090c6e68e631bc6517411f4d9580a605940394243881e104420982730cc20d3c080826b04ea510ca2b8dc71b2a374c73582431b4d371e6f58ea71b82090e01e82430ae24d826cac40f0822104c1398661069e040434a826b04ea510c6e38ddb1b2a15c401d843128b2239a6e3c03d048651946e34d81a8ae10442098e0b1c1a372470d803d1b0209ac13a824304ea1a64a2e4d819b02197c01e840f0826005c1678d431be60a4ca3282dd0481360601e840f0822104c136827304ea005c6a1946504820b746c04de39b9a398c70582f306ba38ca6b6cd531c160d5c1ae8e1d1aab10547194d53a8ae37526a0c40f0822397c6f48ec11c3200f4a21874d069e0d8c752835706ba03cc6df8e2d1c8215c41798245112e21c408e81651ac524d649a8eb09a7b022416749359ada34f472a8eb70976354ca3189350dce350249ac4bb1aa624d43a284110826371c13a826b04da005c32f8d55095e16dc2688d5e9b8f00f46e3945705d2090444888550e6a1b0c6eac46d1cd9353e710846d28a524d625d803d0836371c1188653111222ec44c84df04ea090a26fd4570822104c135826d009a005c32f8d4f1aa612b423684df1269371ea2b86991a9d34f669e8d6d8462515c20784110826378c13a829304d609b46e68dd31bd6013400b865f0cc21a5420d847b059e371c37384bb1baa12b426f89351176194c3a28d6d1bb5378e73494671bb935b6208841309a213546f18d6d0afa16dc0458567095e006432f8272a8cf00bc75b824328cb1a6423a945ca8c7103c20994618dfa0254167545d9122516642a94538e6a1b0a22bc68f08ad4826447823e9bfb213c9044d9b8cbe12b26b9c92d0b2d35c6330834e88af37bc40f84111056115c6cd8d7108763a442448dfd28a635cc3db895f1c49514e6f794591ab2115c6cd8d71087646bc748848900a611a42b585810b0e20946da8eb11d563a6c07c945d11f2247449a84df28a63a042d5854d0e8a384c1b0945f86ae0abaa2ec02d04ea21a444c807302ca389414e82431bb9516e42c88f4a69719e49a58242a8b337bc734d4571cd9384601782429bfb07fc0f8813302e536ce8f580729b5f47ac1204d73882235ca6c8c07310ca21bc08e4a71875229c26c0c2c71be535ce3b783c89ae3515c20784110826003400780110052011c0248043086609ac13982750cbe198434a86a5069e) (ReplayFast.packedGroup 6 0x2241654e2f9c5e36e48d78e589c5f39a475a86791b7238bc2a38621007a3634902944d112e23ac2188e731cd615b47574e6b9d4612e473f4e2f8b0a38ba734c28d1d69399e34591dc9cbb11b472c4e4b86ee36e2719c0fb0e8a36fa2a3c5471b7137162be8e348a8f151c1bb8de09b631a6c34c8df08b5f0bf412945479c6638b475a8ec11122215414686791c66187c31285470b5e371439a84cf0d8636c423485348a8f3ad472585471cd2397475f84d31ccd397626a84d71cb9151e760888f05ce00d411586230c42189473584ab095201dc00b865f245a483439a8c4d18a630e44fb84d71d46151c73a520d9d7e134c2c68e669c973ad472585890132081430f81f30c42189425584a9002e197c91692b30132081430f81f30c4a03b4245918b1d3213547274e4b9d82224c4ac889710d60b9c01a86790c3e188431284ab0c1618242548077033e1f6437180a901b2037c29d920d1d3138ce7258db91ce6162c9c08e8f25f238cc93d52f98c3e188497c538189863a128f8c8991d8300d433c82e723e12c3e3498b0e89c31384760433991720ce297cc1c70c1547fe34d8051050e09628f1c67923fd09b623d826c9b531bcc1664d978c3e18842c391e31c6516be31186250d361a646cb92c31b5116b69c084e48a8f151c224884e83d316bc2d681e8a5ef014c23686770c3e189429b80d9126937c631186251be24b0c7384e4b9b7246bc7258eaea567039c29d4e4b8982392a744ce351d3d392e74484d31c954a061e6925ca4f712f473352778d122004a0b524d8c42189491f51eb92d6251a719d4450c3e07cc0fd8621235e38ca8f1c8030c113b0602a869d089d3ac607385369d4b4a843d24e778b0238d26a9c6551aa539ce3ff861f0c42162c3044e6b8c46188431284ab0952007433385689cd3188431284ab0952003c32b843e9cc7147c5914e5f92d61e923f0d3370fc12cfe1ce839f06862cee132867095af2b5c59f8b350bd62cea59fc5d70bbe2cfa721d3370fc539066d780749c7b11ec23a8e591ce2118422f800d0caa10ea6c3c2fd04b135d6311862101e603e407b8d871aea1d5c2b44e2f8c4618847174e358e9649ea719c1cb0c1538be08185629c5b18843128e2b8de212a2711c7d503360faa3a1c7430f820cf2710c7a125424b5a70ec23504660a9a70cc06125f1384630b85e30c5a383695087a09c17101c8304ad795ae4f6456c4e0987760e7a6fec29928a537ee0f592f69bef015412c4df58d46118a6edc2f11bb537ce08f854d122621b2460c91b118137be3e485c49bd3101c1664de38de61c526edc1a123c609126eac6f10959372637e84ae9b8318240c886129b7718243098dab832217326aac2931c21352634c847500a6113a640c47522ad319634d93a0916f14c4231489fa366214a44ec093012a0faa438c79727b5193632b865509d2118c19ac01709590ad601a802f1d9d001e07d833d056a0912000c0010c8e08fc44788a71172001a000c339000222fc44a823c84a7096419888b7113d001e19c83370c9e001c15e42519bba01bc1288e5504a638e401e867f1aaa225c438888f1c2636d42b580f7023e069475588b90afa3a6c3a283f30679094e72a8ddd00de0da46c4864d04a636ec19a84b91b9236aa326d43f1c2600f40908e2506fa09e407b812104ae048417e8e02866b36ec2688dc084a3094472a42b59172223a12bc2b5111e481432386430676227412b42b5917a22e432642519a92377403782511b110ace42d88d684a3094415985731b690ace75582538392103c401840c84a30944a1f8df304a60da46fa425382421044209837d18ca0c4c60342519c260b441598121081e104c60c8bf3066a0ad433f803d083608b412882531bf90ace20784110826320463282b3180d37264008dd49b3319fc01e82449a9338e46c48ddd00de3954709803d0cfe355444788b9114e37246a482d9287e36626a4cddb1b32518c6a48dab097637026edc3cd1bb60ae415b864f000e0cf26edc2fd0241375634494409b9300f433f8d55111e22e4453812101ee372416c83cd067a193c6e6c2fd05713726a1f8e029b7f0cf4461888898430ffc6104da78cae199c3bc4d858b561532326c2570c9a0cea6bbc84f10d935a624386d69a6f22f412c406f80de34d61b08ddc80df01bc33f8e5480df510c09083631caa00f40378d371b0a35a407c857106ae35dc13c9205112e21c408e81651a6935566aa92049a6f34dc6d0c01d002202ca6cfc0170165358e008801d016101be1b18db51ac63954090803d01b209e4902889710ce01bc6ac4d7f81e634da6bdc01d016d358e1ab8e249abf1a0436b4d5584ee0482037c05102ca01ba580c3a907622c026a7c357054d352620784130de634f26a3c2f50481351623e869900a61b0c0388517089d350e03892830d852c1e4a786c288af1a6436142cfa3d650920a4c3a717d504866f784570292090c0908375082a38e2090c2431caa1044209928105421a941398019002e01340068275053e515c5838db5007a19fc902889710e2219c1678d47023a048407b819f1a6e35146a142cf9a6e0b3c6a3c1651ab134de20784111b8d0b3e01e867f240a225c43385731a6e35641678d4503920de26a2c2cf00de03640584d379ce6357c2378dda960f10442099281053e3772569c6810e29)))) (q (q (ReplayFast.packedGroup 6 0x2f02812c83b204947ae8f587a4a04b1e0c4aec73b0f4a25ac4ae501181920c1a44ec93f129a1cea153c6570d662274a4c8735293a0bb416b869128fa409480a8089052e0b2c18082a72021527639a86b30d220abc348949d0d663c545de549d8d221acc14b82af1779526e1898c7c97cf0c9c5f354998d2241a2a40c3010e5d3b9e5e083f5175d22763598657113a3b9ca4082ed05ae5264a3e901501120b2c18082a8a933092444e4f999f3212ec7ca548d8192521e11080eea9031cd432b82490d1e52043b99482a90340cc26a84bb098e3d7c81a948f206d51de04480b2a01b4fa43c1900b918a51da773cee71139402618e8b4e9aef35dc08f4ee7849241a2583c1eb03ee039a44ec691160e1cd480882830532227417682d7200e4fec80a489da0721a3c44e84c71dcd227634786570ee65204a2b9009201a12ec44e900aa023195c5de947d05da0b5c3479033202a12ec26386e9206a227481b4b078d22521c348903d0cae19cca46947d05a6408c9fd808920220b2c34d82fb0d1e4124777847b23fe525c45e8329160d525e018847b1ba301448ff8dd100e152363b9948c913b208c275889d09595236348903d10462f04a4683f5175e0d5c1f454958442072aa49cbbd29231c345f4548f89d6469aa46cbc107ea2ebc0c79478a9170f0c62f548991720cf2a43c2991ddd52161fe8be8a907208ca2b8c6106ae0fa41ff818f16bd5206a2b835727cd51fe17d830112a2408aa3ed47d05da0bac7b6547d9ebe0bbc81e53fb8cae19549fd547b8442039aa3ccbc107fe2d12a3bc9670f41515e63083f518394fee180826f002e0b2a9f3c82307ce0fa418080910595425e84b82ed05a642ca84bd11105ae425a719c4211c65001e3a28006a6ab085c9aa53d78f1e515a6edc0351bb538464198e109bfb19d46fe45d58baa4f5a8c2d3e723094d5e10893faa63320dc98c522d84264d5a2ebc69f245916ae2eb85aa9a8f00d46a35475807248129a7c0c3269d16d60c385b4a5bb143c96e462d8c2e18b2a39c83d12e951a61719468a23f056488f51e3805e478a632c28718c938260a88e08856b00f415a417b8a5e05ea9ffc3f927fd4ec611193b0a67f084499f5231844e48c2a38c84912e5258620d896092a308bc4a85183908a460aa15c585285546a631091a8a8df0b941689096a8db0c4c18c89bea8d7010c9704eed9e2a0a2414b8eeca8d301e437382baa8bb16dc25754578cde19b438d802708b6169aa29c5d125714e3e3cb938ea89f1a7c3508830a89b1a148ee53818bfa4e029edc78307054f66152868705594eb6044808523794e6e317939109cd4e062a892f8a44f2104384922727354d0600e801101ca070405852f98322172297bc2230c754b3610f93aca567198c32d86d6a4f749ec23c8473224149ee79a846b1e5949360fa81ed039948b637686810ce148363538462a40720bc413862302b6169c8d6c05b040d448e28c851d0a362b2288fc263073d3cce3488f2b852a3c52794cf2901c2037c76a4f299e82036c7de4ebf8442031c1034e5d9e52397479984751d7d39767948e5d1e5611c47974f299e523ccc88f8ebe9e533974794511f9e6611f488f4ebf9d7e44d2799c4791e653cde34d82589e6711ec237914c9d7f11f423991229cbb39747a1846d1e65397623b846b1e6d0d561aa8351039d38d69458271029e4b326cac6250196081a48dc1f5123526ae10a8166935326a44d586709a23185c30d8d109b0b1bf404a85ff095d2b5e392867092ab208c452491b844207348d680ab0299239e3b9876124e220c437f86710d5a0c3a442c0bd0a2e1c7c27347418e9a1de239fc0930b7e12ba374c0890599194610f932d015a02ac0a681708b57061410881ac8a8f083c9a04231864e0cbc54c400b8a8e002c6c68d971d5e13047428e2d09ae3aea005c54700861a3c21f8547288a3abc9268e851cee3a7c2d58df10ad616346dc80f9284211a46ae802d0016191c33a86790a9a3aec6f0891d251a0db443482751b2a38a2005c5471be249347428e771d3e002c20e8db10ca21d043748885045608c46f083611c2d19462a3858d1b7237c4a228eaf249a3a1473b8e9f0b5635740168053284211a40058955112e03e42b58db10c2a19442a6891d122a0a6443488bb0d8a1b0c6ca84510f0220ec3d0873123d5194673b8e9f0e821cfc323858d1b7251147578db1040207cc30a942108d205cc6ae802d05321b14361883b0e62251c4b587a1240a059456b8de08017151c73b8e9f0b1a36e407c856b288a3abc9268e851be2246c4738651284211a44338043083a3574029802d0532002c03880772405239e07c8d848a8f37c431086250d66397472c88e70a8e35bc6c68ebb0976351691f8e848ad31d2c2b448ed8c3e189429d48e79be2110435984911cb238d472e8677007610c4473885511da21a447291b7007638d433b8df11aba0a6497b8d451d293a8e9e98e89924a259a73fc83d27d538d671a856b1d1138d671a85711cb138d66cb856b1c6a3abc2b78e9e9ceb00b46ca4ad78c3e07cc0fd862106e61dd40e78ad69ce700bc33c8dfd05d2255c44c91e29cd71a3c76245378c3e189429b4e2f83864c4a6f3cbe30a1a2f526ecc2591ba322f44304d41807a35026b7cdb91c96151c3108e2f1ade51348d78e731bb2374425c8de69cd3) (q (ReplayFast.packedGroup 6 0x40aa21acee329de0c8c54494e5054e1954411882d103a209c848843501ca53a4aa48e3502a205c4182803f2a115526064865b0caa20bc41688571232081ca66814f008649baa74ca890a06545ca6e955f2a4e1db45f34f33a9d2557c799902ea9d353a43b6895e886b0a9ca7794e51dc642445448323019210d2aa2cbd50a0e2f8a848c35900821a4c54483230192196c32b8655105e20b424a80e52a12081c848901100ba4e4c8f2926eaa4f0c841d88ae4a72701741384ee38d063b8a827c2252a4d40be57283a7179140a6aa2925308de413a771d4ef2aaa2a2419180c9054e196c32a882f105a1a44771822501de552c42b9203040e533402194f69dc70a9ca7794e50d223b8c54483232a46555432d86572a92010c4af956b01ca552c9c94ee3aaaa0c8c3968a890caa53a4771902f2aa611f423a902b205203949015549aaaa209caa4895f2ad6552c1ae839aaad72a2419180c90e5a53f40779553126d55268138ee308f640ba848c6e90112423620280b697cf0c845f34ef7a1f60b5c8488ef708f6423287dd0fb1e2e11ec86b5543aa8655227b0c2ef1ec14e4e42b901127261ba2ab4cb2f08862c8a929d2532091413e80c82d7209d559e94e853aaa6f0c9ca9b5563811602caa48c325159517565728be929222f8c5ef82170ba954ee7b182ef209d2a261938a8897871a1432b80eb1cd25514a9d8c6d178611e4929c2d7202d31b61939562978b3bac82c847920892f0e9298eef08f24172191c32717890c461918bd1062231b2191c31706462f0aaaac3272aa9559623a8f62aac70c4c636556183360fb2aafc3ef2abb0c84aadcbe32306211410e88df128218bc2f085e717ae1dc45f4443581d612540778435044202dc044954caab31c3466a5047a08e415c82484b920d52f1619083131789555e030826eaaa7554caa5955586422f42aa9c657297a55046f3c3211bce2f42a87c05d2a1d532639694c9240555467758281201d553e180954da0d20b5c80f554b8caa4feca859501aa8a540416b902108ea4062aa4d02305aa3db2aa3c0b329970334a65489b8d3647fc44d86c2aa8b3bbc16b8ee0aa870bbc16b8f5aaa834174a9d82ef060239a47b35427907e0854a13553f864a54f655a8507159154ee82e82d7203954e619285051569538610a8e5ea0973ba48259040a99337d400694c8a72b051c0a28c96a3273d348c98f2c90af07dca7083068313062442b5393a72607f49ca5393905e20b4413820727260e82a9bc325155d54d61898c7a95470c941898aa2aa674d1c5f14a89864a0c845444dd1805a37428f9c72d105e20b42339249002e47ca6eccdd900e154c63968534aa5f45c439a9172a4071cb4901552d8a6252f2a95c0c90e5a54a611095278a6a03baa92c5391cb953e61148534a9df0a9c34894f929ca53ba72fc4171cbe236aa91c81d104e1edaa77c655104e548c15782a50da21b4c3428c5f185a53bc1d883a915f6303c98a815104ba0d6c5fd81710636089454d54ef9dc6409ca7784792a1640aaa91cbbd0d063cce7998eecaa430ed46074283a0ce0a0c807551f907a547610b8630aa37032c29780eeaa330e8c1e183b50782317c6078afb107e1e0c10a841711b6231c4b593e9049e0aa435987a4aa2f14cca5e55158a0e5362a89c177242600fc0a794cd02a209c2a77d02729de3b8aa88c0e10a122a42a3fd47f20ad38d64178823105a207471a951104e147ce02f933123e60c1aa88c00d2a11480e906845f002e0344901933107ba0c1a454c8a904b1485645188f72429543e1c78270aa1b1c2461854fdaa1a1cdca7e550da0da1ce482e550b89de01842315509810e06dc05b5507865a2ec2a82d1a720ad540e1138640aa0341b4a6d8eeea9ff0cbc54754fd8e6a416aa7dc31d15d153e6348868329b953de775904508de4132825c46f209553cea799048a9eb30bc18e83a917de097460154f3854a3bbc2378479209e417427780611be953c61d88c2ea84f4fa4a138416a9df11bc81454ed87522baaa75c31d17f953a68188735205d539e19694df9766537c5d854e586d20a9aa5ec2290cae19543da94bca9c714cc3da52a9842a4aa2a6ed4dd20cd53861ee80912661537e2218bb6a9bb1cd483454db88ea413aa6cc215268d535e4178823105a20740b892991c6a5332a6ac32d15c1534e4708416a9a30cb45d654cf8a5a1902a66c1fd029a532e0448306a99307bc0df91c9060d531e110822916b9531696986309bfb110c2cb4953865e29b24a7c31d065a2eaa372c83f0e6a27cc4fb871d063608645fd84170e5a097446f88d71872303c487861d0f061b9444647bb843a4d1a372c6e5017a1cd407084e70d3211d46fe894f12a6222c4ac87bb0e1d530e4538950a9830cbc54954a7a94e52fe0fe80e6a97b03bc065872ea9774ae490ed21d23054d1e422934723054a0e9418070a973037c0708ed8a96f469c8b154b5863a2fbaa59c32d177d52c61978a9ca95f180c29d54ad9f82036c7a2487f841621fa545c31d065e2a2aa55c1c9016952961978a9e854f0a9ca524ea59d4a18c2a54c15d04ba0e7a704c25d1c11529e32b8655105e2c1c0738d9501921cbaa52c6910d06419a82ac7830f49411e82a9047097e40fa82ac4bb09a24152a51c32d1781528628a8c38a93f0cbc1968a86a93b063c1f454998e12) (ReplayFast.packedGroup 6 0x5fc114805706461cb415382d105d20b9432b8655222e11148d381b111ba14cc0eb8bd08363032432d882f104620b405580ad2052239c0d881b70392070c5f482070b96246c5ef902f0bb643e2222c32700ad075e0eb90112406022405b804306ff3d3c8a0846f22ad075e32a824f27f60dfca8581d70d0a0e2e8558475217105fe02b82a705a20ba40bf830584ee0a2c0ebcf0727f63bd20bfc2a71dc6015c19181d7060a0c9c39682e905ca026411586570ce6208c38e8bd513962f8c5a6821d108a469c2f485070c5e24ec91989030b5650042a381af035a13745ef8bcd007251d40f0817d02fe172c44788972736101c42788eb0c2611146b8437f8caa4feca858f07214e11bc85543058646032439682d105d20b94339909d27f6022483e8277060a0c9c5ea8be3016e00fc28380ef1e4e3fa4aad853500a211a46e9430581ca4444193954483af3b8c02b832301921cb415382d105d20b9432d86570caa20bc411882d044202ac0569029234e075c47381b1036e07240e182070b96246c9c98327060a0a2413b9074860b2f545f185070ba9075e056822101920bec06c865b0cb2195c411882d213a4fec374907d2766063c13b83e9020a262c026805f221254ac793869d08d200bc6ec41818a621cba02bc2a703020a2c144823b0cae015c799831917f61cb48d38f171e2a3c3c34284bb1e1506c6064865b0caa20bc4168221015602b40db8409040e40a40d84057854e0604145827705123b8c0eb8f3306322fec18288e70ee62d7c10783ef0e5a30e44fb8099045619cc630925711be235c44085f3280206bc0d6803903c2077c0bf8245111e213c02b9517088a30b2182c7731dc63ccc0c0831917f603240eb8229054e09dc1448099105e208c4168c61060a2d7c10783ff24ae236c46f88c7110217cc2a381ad183a077c0be83e9040e0ccc1c5837f181d0c16799818106322fec3968c391dc6075c11482a7051609dc146823b0cae19548d38f230bf206e4629830509321a0c8414f238452208c7919457031e0d541f44f23a7ee3c7425f8f229e670cb40c048dd8452506a0ebc2a703020a341448ee303ae0cb462c8319043a21145fd872d187227041f788e7082e2d7c46f894111ba17943b88c429383208c40e88070eca173ca0c8c5e83af0a9c0c0827705123b8c19681d718b1239e32a88e683af0c645fd872d1872211410e8c610cb6075c5af83ff0bd6105c46f894111bb141c31741d786322fec3968c390192211410e8c61105a088405580ad2052303c28385e70c5e24f44a288c711c24ff48c18c4d28ae1c6c9d941818ee63b8c1538bbd11ba0604114894f0e5a2ecc064865b0cb2195c32a882f104620b45e081d7168a51e44e0840d234e1c249798bb9033617342e58207021617d45da92851232056c0ae94d504e2534408b9011074e486c7f149c1a77a2ef20ebcbc1045220744a7872d1766032432d8655105e20b405580ad2052534438485091382075c0db81c9040e18fc9c994cd0e3614cca6a91f329ce0e9c86f49c18452253c064865b0caa105477390ed276614cc38d845f29ce437a0ebc94f019202b4055902929a2431c1d394d50256535a0c0c773030106c69c993308303253c3968bb31776144c10e884313820264115867310461c745e081b1168a51e42f5933f1e6624e449d8039120e48cc12085ab26ae223c5dc81e102fa05fc0c0939b09ca213c24b84490b9a172c9908bb68363253c3968bb30a26087406488430132196c32c8657105e208c4168221015602b48d387090bce18bc49d890309b612645dc81910b9a081c2e581070afa1c6c94241af835e075c0d848dd86d22372473c0c9044202ac0db8405060a4cc246ec8e717763b8c5de87732946210c1d19091168a51e4107841711ba25343b694b3243a494c114881d293f140c320525390861c74384873aa43b1cd439c86bd222214cca8350919dc608a440e8bbd0ee6528c4a780c90cb620b405580ad0e1240a43b694b30792053496d93b32a0e1b7c77386bd223540a6417882d23564ecc10393310316099c01348e7977a1dcc4a7872d17660e8c28988e7204f2d14a519479243a4cfa473cbbd129e1cb477180c90cb6195c417882d044202ac05691a711ce04ac0a6925f040d239e4a7872d17660e8c32d8657105e208c416881d29aa1db41e4951523564ecc37488e71dcd3d860ef81aa860b208c416881d104e543c1824f338bd64cfc91a81b09dc72a24a4f8bbd06562a6a71ac46301a20c1a348d55700c21cb4906443587522f22153d4e529de0a9c21a869097871a1c8d146918caa2f0c34893d91c6a1acc34286870da6472caa1950b060254ec636846f1ec253ca348cbc315120c8ca53822504521a44343954327f624dc7998ee312bd3cce9f290309dc70c8c39686cf0a691a4654494a7045208941918bc30a061a44aa193fb126e3cca5e1c0eb15122a8c9ec83010492550a21ad4e529de195c32a843527b238d434286870da62f0ca858ee318da39a48144ee38d0e553a5e1c6d30d0e1a1432b95411dc62f0c5514ee38cae1cb41809253098e12c4a824e3584920aba551c327154510d6a7294ef054e0fbc32d865515120c8c7719517086a1a1434386cf17ce38d428183272aba544ca934e3597ce2a2419180c901de089471a83272a4d38d68189027098e))) (q (ReplayFast.packedGroup 6 0x195c339872d04be0c049068f3322ee3d148a78009805e478c23a8053241d001602b82a7037e0024002823b0da646941548301154501fe0b48075a3ae1e82002c2a700ae06fc0028a9b00ea1cb44354075854e015c0df8005153630e403a850b057101d633982a700ae09d40df8005001211a43698a9b04760aa412782af0746195c32a872f18720c0412e8c0f00ea0bec03f8d4701b6223c44888a710aa51a478284571dfa120c26a8efa80ff0a9c02b81bf000a19cc11d80090da60abc154824f0cae195439782fb04ba09d42348a9b074630e41808c0f00ea01fc7648f7f23c639cc44988910c96256442a870f0d8e1f647f486e4857319cc1538057037e001411d80090da60abc154824f0cae195439782fb04ba09d42348a9b074630e41808c0f00ea1dfc03f8f7880eb02f417d871d00ea09044478891114e2154a5c82b901b63d4c29486c300f2192c15d42b98c3a3e047e589510d861b1c272864b0d2e20fc485890d0572231c40b83d3070100261538057037e00243968aa30e5a001447dca9b10d70c6c5fd4511a7d205149cb4009854e06fc11d91a30a720022182c15d073d0ad6273890711f500261538057037e001443586d118be1a1461c86570caa1cbc1538057037e001454d8c2d0a220bec13a822b0ce61c74a5682b50482223c4498959107e00241828dd927b1002637380090e1d21ae29c886a91173b247bb84751efd21ae1538057037e001454d8c2d0cae19543978057054e08ec6ec82ae8eff351c06d888f1dfe229ca34477da7d2301215bc83b12e902a601e920480fb34dc44740058476468c00287090ee65292002c68f000901d601780351db10016545872d11c609d417d807d0da608ec15483010a120974222824f055e0e8c234861d0cae19cc38e82b50482223c44b88a710ce21ac19790b712a2001476c8ed31e623cfc03c92750a76134c25480a907963d442fc85f707e610347934005800a01d203eca8b0e5a0bec13a86570ce653fc15b90270d0a0ad4120888f114e258c29c87031f4a47142568077019a0aec18283068013229c30e895105760ae4004807d0f82139448688170efa1dfc4454963a04e1b44a58883b0d0a1acc545872d056e53fc471871d0e76258c48785391f823d1489b84bd08de138a813ca8b0e5a0adca7f82fb04ea08ec33982a90602409c39a85391f7e42c46a3925528d1409e396823b0552097c90685391deb3d148bb8475229d238e1978a9082ff11f423c817e8a533c1c1808ef4860b1cb4180825f241a262a15bc5291846145c54741bf91c60adc551872d054e0b4417482e500ae0c14369823b103a0aa4180909d016a52ac0df9567216618fca9f48e3864e0ade02b8305054e08ec15b8a9b06362fec39688e3016a14ec36992e7055e54647f4c3ef2905238e34783d08007000c44943d18da6125203fc6e717f61cb461c80bd04761b4c154825d181e086415782750ce61c7428583c115f605147f4861d12a20aec03f85ac856f08ec36982a90cae2a2c396830107a21cd415b91a7215e12ec34790a4856f0f4439a82750da62a2c17d872d04760aa418088e304ba093c1578657234e0f04281844515161cb417d83a308d219cc38e8953056e3a2e8138f3c856f2a2c17d802f0482223c44b88a710ce254474582b687a31b4c545823b05520c0485b82750da62a2c17d872d04760aa418088e304ba093c1578657234e0f04281844515161cb417d83a308d219cc38e8953210600bc1e8824122da530c44750838ce640be79f902792a23fa6453920887a32a2c17d802f23c6223c44b88a710ce254474682b7865e00164a88145152201c410a8005009e0adc2d684e507a24f7c48548e39fd2409c47190b2a04f1ce4a888f529fd3195c33987371e671cd47a190b1005e090444788a712a2469c8b048e38cae3d148bb802f11c6223c4538951296d0c161538057060a3fa416882e905ca08ec551872d0a722a8c39695372a723cca7f4c32706093f8e85c8f0708f6429a799c6551e8a4444859830105521a14a64913708de453a6fbc69d1bed3c8ea588f158d7a45c2182c057054e08ec1828a9b185a0c6c10c8bfb0e5a30e42888f15055e0a9435986d1049e097462f8c0f107e1e0c1d489751d4a2bec62c9231189a47449fe4f15953630b439685391bb13c3e48784e69bb31cb461c8dd91e170f0457d4dd98a2201ac7a04d7183da1902182ca8b0e5a14e402b82a704760c145e6c683055d0c1602b82a7060a08ec4e5c68305512706199841712370fbc1f44305a9fe08ec18294b10d7a2a2c396891b0a5314a42878a9093174284854846f1dfd246e1509170888b0cbc546430595161cb4a7f86d10552097c906868f1cb9015e02b82a70476468c02b8ee3054e0c145de831905120a345fd872d01922374075891b088a2bea48dc53318b2140c48d8b5f0442529a48dc845043a17a4317894511c24a441f783ff13823182475c20f07fe495a182c32d0609239e0f2859691bb039ca7c80ea860b3b8c02b8305177608a4a5345d5885a4502182c30529aa111611294a6860b529c10e894f0e5a2ecc284884303da08845a285e90c5e24e44678b45060a1dcc8134305904e0e8c1d394d1073a1dcc199833f17824ffc5d741d78646253c5de41b18a262eea0bfd0b90d0a429a02bc2a700ae0b4417483051dc6) (q (ReplayFast.packedGroup 6 0x49d61fe83b124ad49561d894d8a4a7540490ec2d105d242da90aceeb051a3d32900d2010a32141461b520987d2306a901c3ff16b948066158507184547ce145906692b320cc4ac41af814e100408b81aea3b30fbca6951a5a34a550a8ebc5ed23a310b426e51b591b6105a8cbc2171c22203498c51938bfe4bf28bbd40b0f4106be38685f3035e220c3f3516d907a18c28a7d2d30c5545260a58594a257532c998511d981e42cc9e78c5ea223051443b896b02d20a6482a4dd19ba25312858c52b216142cea508a9aa163144c54845118a2225743c08c4aa027404c7ae82d11ee5404e17382d52025409635e9024a15f48546fb50ab828a20ec9e793d50e7221e44b79054a15320dc2f192d6a14b0c9453b50a183d61722848c5d9093244aa841c2290c7a180438b505b87620e9c650504185ca0bac7b4502f88863a2c813892b03b62434273502984423652813c1471d1648040b44fef98c22d7c7e0c5eb07fe52ea7bfc81d256d3de62898511842e14427bbc3a920a92a2e5518a8a9e7f10b424c912892bb20ec4ae4f3d82ae159a799cfed1fe611b47fe4f3187a62fe4615872d0a1e30da1e9c52507a5001634480049d17051c7454435908a0874417882d07f617a4317893b128a48cc47081ad230605f48da84349e5f1a0424a4efd83be25e2774cefd05320a347744f0f828a4f6a089c1131e1701c443188529e0b172c2e2819525093bfe05680ab20513bf682d828b1e853bee1928aa49dbf211497191829da7323464f85071ce53b2641e8e409d4b5494a9b4e8b88861e042cb4e73961a327c5b483fb29b1390610b88ca990321043184ae9908218a24a7c42d0bde045c7f748fb8bee172a339c3c115f114a69359192856f1af415b431995462a2c47d41d783ae0c8c4a7831917f5115e774904108f6416a153d4b5185906fe574831d15f505fe1938b1c80af0c9c1898b02800b197415381bf05d208ec02b80050da60aa41688e41060242da002ce410cba0a9c02b8005037e0ba41688c810e5a036413a823b0ce61a0c154824f04be0c04294920d217205fc01790ab00a64a0c22b417f8caa3c1c85c847502fe42aca8590b29c83197415381bf05ce0b441748fc70cae39a485b4dd9a382057a69bc3e1040d320619381be979b14c49564b4f8d660aba288c841113a18c20dfc65d00ae0a9c11d81bf0da60abc2888f0b037e197402b82a704761b4c15783c3037e197400280572a2e144462c8217054e08ec36982a9049e0abc62f83b5181e4fa43bb88c9188625043b9862d0bc63182288c65d000a015c0df86d30ce60a9c13a80d908d22d3c32e82a70476015c0df86d3055e0f0c28849598bda1f9a288c215063a1974153823b000a015c0df86d3055e0e8c154824f2a2e2f344ac8c8118b62fe412e85111819320611d86d305520abc10a88430746093c23482750ce61c749aa9335076a18c401c81e5028a051c0a1893d048230445f587770ee625ac447872d180e304c8db877d1c22114434b87a6979b1974153802f000a036402b8275037e11a43398241112e219c0388053009e210c18e823b0da60aa412795170e3a2f3462d8bf90e5a097461b8c0d27d225d446487391e1d2f3632e82a7005e001406c805704ea06fc23486730482225c433807100a6013c0268215108608ec36982a9049e0abc32a871d076a09cc396851f0efb18c449e8939118e241c273877d18752d3e4b189cb9e9a1cd47a74963805e39024acc7370e723d4a449c44322ad21563c1814523b11b1e8eb8168871714c43204381a32e3e4c7c284bb1f1106fe32e805710aa0f0c42a81bf185a1974153805718be0e2c1c08c58871706fc32e800501b2015c13a82a70cae19cc32a952d0e5e0bec19888b5112208fa1c0c23b107a146410e8631127a231c1c086b30552093c1da83c1181e4fa457d4381907a0e8c75287832a4106fe32e80050d8e140c42a81bf0716529c0f7831d12b22fba0dfc8550d8e140c32e80051126215432e805707861b1c32b86550e5e13ac0df838129d61af43418f531e7a130c76b43818d8e197400288550a06015c1c082a6837f215436385030cba00140df88938e5a03241c588dc837f197415380570476272c32e805710aa0a841e186c70cba001432b86550e5e0a9c02b88550a0606fc27584ef29d61af4449868f227d256639688dc92a30cfc1ce489388de3ebc26a84bd2291215632e82a704762f3402b4817a23a254484f46c78cba001402b82a701d652f4363838104762f323bfc3b115d11c3e8a5846f22611b1e363850f0a4a30dc39686e5863a2fe2363cc2b07a7144c611872d29690e2e1538057000a0e0634181bf87460c740df42b99e9e32048c041bf84760aa406c82750cae19cc32a81bf01ca542ca4782b91cd22fbc1c0873507163a2c782438b8ce60f4a15cc657291e1954a85824f0ce62074396830105721cd41c583d3805e090444788a7216a25448b4438b9e0a3cf44a888a7111e0904014803d00723cbc76f84390a6a162431e42b98cae523c339838b057240bc294438b8cae523c1c0c6731e9e00bc120888f114e0e044a8838a870345b423a9148857300bc120888f112e229c433807100a642ac4a89148837f036432b8655104652f40df872f1cd22fe406580ef03d608845a7821d268e0fbc1f983eb17d906fe11d82a904ea) (ReplayFast.packedGroup 6 0x1441391e326e20e6c11b830325770d0c19f927100424cc28f1c3b500d945560ae83a123ce08e421487570ce105a641d93e912ea2324359873510f20aa4a3f91e302d11df610b93d1266a53140168071009e014c028877c926f097449b49fd903a209c4f2c6d50f6d278e41d851315e225d460249a59c824dbc82a49a39346269433849e193fa280433849df93be278433849d593da27c433846918d2249c44ea8e4113451a464d28e4113b117464f189e50ce101b6395872d000a3b8c14685d108d201b434889f9187249c48aa8c592966117c62684432576317c3ad8437188610b489052bb8ba21cb43488c391dc611a4036800522aa3164a598c4d08861cac22f86db29c9455614689f924e21cb461c871d0a1a211410e9155189a110c318893d127224a4483931f09ce303c0f28dfd0f024aec62f5155851a27e49b292708d230cb439585d108d21cb4771806d0d2252cc22f80050db6537c8aa54b3844a0324395872d105e2074413891926b218f423180e7001a005c9efc1b9016d1a46196869090ab0d0c1ce469185f617442348f3110aa01b43968bbb176608743489365176e320449e8929263e534495dc74d25754d964138baf82a6239e3a585a48d232eec10e88430e5a2ecc17d85d108d23cc442a806d000a1cac36d8ee3051a1c74a5986c1190224f449c892912d6241c4988f7729a205443488baf29ae537c5db84e70f02239a5d7cbbb043a11a43968bb5175e539a42ac005065a530a036c0050ba23b8c14693df13f249c43ae8afb177a0eb410a806d0e5a30e462f86c1107e409c626936510aa303a9b2c469051a27e49b29270a7bf0cb400294c30eba4f7a8aac727000a455439a871522ad4f7e42180052986535439585d108d21b6c39694b30d820ec4a7493df0aa643d48f383c8a9d35354a5983b10ba21b0439680050e5611a436d8bb52a0e0f24a74845f29cd541e2348437085a4352a74c5d1000a530c771846926cb209c0ae86910b4d2ebe393815d0d2221c4a74875707de47941d193468d231c9c395872d104e1a4423190110742005c1a582cc8ba33b8c40e85d1175e4b6c5dcd50718592ebe77185d1044a0a340648005175e27e46168bbd18b249c496580e70a064f5c6268bb90eba317a5dcc21d108a0ebca874baf865a1744a838baf000a2eeca61875b1dc603242e8822501ce001410e884324824b2c39387150a06058406c872b0e3a1b64a598c811396537449f8963129a1ae4383873a975f0cb477180c925960014393822501ce523c28188230e3a2eeca618bb51086087430b85e10c5e24f449c8929118e25ac9eb8bb72a322efc1df94d102961e142ca888d0a82150c5dc8baf0b9a0e8c92d4bafa9760fbc1c18333079e4d945d743bf82a20efc90955199086209c9e983a307525344a79c34326294f5e417882724ca2464a08855f010e00fc9eb45d19dc620742e894f3256e30b2a79cee30ba2207495b95068ba31744a799518aa431d6c62f5519800a3b8c14689f90ec649c2a79c5d1000a5354a8c832d29e5444610b916d222224f2a79c72d17762ecca6188430a261d6ca795501a972154c24395010b4953ce10a8bbf22da24f44b594f2aa330cb4a6a85d10e5a00145dd8bb32986210c2898f2b176e54643ae8bbeaa330854a88c3b12a1f45b449e94f992d64f4a2e8cee3051a00142e8950f28a727e448d52d3842e045c969925892371d7493845d1a9f2543c57d8c4318be316441f83b1042e17446079111127a178495c45d195f6317c1d880051dc60a344fc927118b2310c39580c90e5a208c4139511123617441a192c308ce017c1d045d18e4e20bc416882702ba081c0be91e70a821d5c2ad83a118a6514c2e88939297624c41f785b327ce1f0c60e491b83d608845af92b50bca3074a5d834b1235544657d8c59042e317c1d880051dc60a344fc92711886544462687812a2f3844a89c76118c154463a58870aa1f0cb4a7c5505927a25ac3d154f9800a530c3ae94f8aa0307b407754f9977a2eec3968bb30a262ed45708215190224e44988907127a25ac421800529861c9c38e882729660ec492a83ef29e64f4c5db938f23ce057422085410eae156c27383a1177207849f385d10b661f0c5d754f395c20ec45d694ef8f061e82a74c82702ba21c42a087570ab60e845dc93e70ba22ebc3e181870b65539e2348bbf29be53963609154a9b316844f353df976e4f7c492c781124a259c3d2526b886e49aaa6bc8710852154c93846c18d7a1b045de54d398624bcc61451f3a3e64852a64c46709210a3611b823520210a0e141828d04ee421aa09c55324c920267ff94131ead1e9e2e68c528f471e9c40487a2932326444c78670a98726fc4e19270a97b1e043d254b98aa61682a5bc0050e293cae2a991e69ddb3cac77654ad8886529e9358f34a94710b42219120a90700341395469906e51a2a3cc2ed05d61372a3ac3f50f821f8a0edc0d7040d076641e87830f4225bc4b38941121e231431881db03b2139c6fb83849ae725bc221814b1ae551a62f38628a837179c2f08c46a8330844315893b014e48cc2d554018a8217329fdc4d71f4d3cf62d38f3d0b414fde04682caa7bf2ecc5df8e8b176d4f562e681f50b51487690e954ca77b0ba482c5321842e05148a748838fc6220c0d552e387fa1eea948c221016d))))) (q (q (q (ReplayFast.packedGroup 6 0x19c474586bd1eee10a421289e710e227620b4c0050e561c9c4c8875d0e5a02fc002872b08d214f417d8f310dae3c8a05fc7270e56001405f89d50eba05a2288c3c1055905a605f823100da03240b48af925960014393871518b6209c7048c0d07521e0c2819317065e27c44f682750e3a111c2888f13242605dc87b8963007e1cd481694cd053e43d2288c0bf00da05a433944478d721c1c4ae4169817e1cb461b8509000a01b405f88430462157c625814718b60ec410a80c90e561c9c4ea873d065e27ac4f7872d186e09d438e88270a2203bc07581ed0696303438a91a702d2111a288c00500da02fc42182310abe316c625814707620854064872b0e4e275439e832f0e5a30dc4f589ef04ea1c7438a84470d6637446068169291e039c3b1851082d31cd487b86b313961ad435c82fb22d6126c3298889236622bc44c91ff02d20a7484445119882531c08b942e888f1e040a3851123b61e94381870712de24b443c859702ce111c224802d0ca6218c038434b84ba0e84808834b0dd1374612e91e28abf02fc3968c370a12157a4e0c783028a0ec410a89751eee093c4b389712662231447089c10705157e0b080bf04620324002872b0e4e27544138dd101de03ac0f68221298e16942a9855f1882045c7fb9155807e04f26e8c0bf104e0014395872700da30ac4ea83cf181a164462d83b110861cb461b861d04ea0bec38a8dd121ee1cd44ba90f5215e121c86d4dd198b630343c183b11086208c38e882706d21d2c3a687610f42169462e896703ea50a490443cf84ba455205fc06d0e5a001405f83cf1ba203249dc822501de27fc29a53b98e4e1cac3ae89a2a70b09741de82aca157054ca1b4dd1a9fe254c4ffc3c713f90f3e05f89ff1ba242ac1e7535b826605da855c0c90e5a140c28992cb15e10f3e41380050e5a1cac393806d1ba242ac9ad821d190224ec4a5893d1272210430b806d04ea0bec38e93b9189e1e1444683cf082a1d8c3b0941b18c64f243f343cf8f0a24a40a585970b2a231c39e87bb27fa4e146fb80fb079e228445f833ca77325ac9b8c78307521e829adc827000a1cb4395872700da3744855821d190224f44b5884100da4d6c6088c090f021e8420a94c3190224ec4a588410e12179c3f3535b904e382412e8afd15ea1e049ad83a326df0d0c1cd535b904e382457e825d0f4a1acc8f1c3b5055942ae146884113be27844d186710a2638244f389d9043a0ea43c293709ba301b439688272962238c4a98e09088a1e0c2898841043a0ea49b849ff817e1c9c395872d05f6001441389ff01920a346058dd11e62144c60f8af09ba302fc4ff80c900da1cb40028dd1209e2bba6e8c8270e561c9c1468c0b0192210460f8afd043a320449e896b1ba20e8c1d494a915d5374606488270e561c9c1468c0b183e2bf46e894ef15d53746413825d23c5307e11293d7262d302e4d1867102a610a421285a893ff1c9c3958005104e254c5d78991865e26424f1c553060716942d0815b08c502fe03680bf000a278c18149fb874e300a4f1c28d0e4e1cac06089dd11cf1d74338477d885210942d0430380da53fc060c3c313f902fe10b88410e5a0c0c34880bf27a2030428187390a26238c61d8c0501924154077896f12e208844a0887911c22d5c95c8167034a460a060c0bf06064f4434882171082185c03682750e4e1cac39680050e3a3204a62893d1272231c0608c4f1822278419787bb0f0a4e1439e877d111a03dc1e7948910c1030605f8217190224f44b5830327a22104348933500da09d439682fb0e3a27ec06c877d10c222f40608e4123fe4152060c2172a1e302205fc303017e0304420806d0e56001460183d30dae30bc9ad8e4081831cb4036830313f6032405f869102c22104393872b000a209c06085030e72144c0778c3b180a277c11089e3028a2d5c12792d3055a54046194691876250f2060c72d00da0c0c4fd828d019202fc393872b000a209c0608a0113c21eec3489011054a42ac12382bf0e36239a348c3ef183d030610b8c81127a25ac46389390e5a01b413a830313f60a3406480bf10821c9c395800513fe276460286710d22030480849ff9c824dbc7bb49fba96211141d5947e817f147c17d872d00da09d418183a328fe036410b8841190224f44b580bf1876302c60240bf8e5a01b413a8303074651fc00293e72022085c64089390192036442086170e4e1cac4118dd113fe27ec60889e1268e05141f794c5266a00b4855834707d205f40c7885b017e2d82855cb770dd251ea6e8c2fb0e5a01b413a8303074651fc00293e72022085c640893d12d6231c49c828d0192036442087270e56534433880c1181705148558e410227374482a40c1842e4d1c1f7890701b2185c41189d313ae302ca6293b9005a53541a383e902fa063c42d8b51017f030405f8112a9ab300437483f301ce08845a84c0b8e3a209c0f2813f09ce139422085a90ab6126460554d1842e208c4138429084a00844ec85a926624d1c0a281f507de4f6c19983e8a7cf085c640893d118e0e8c42087270e564d1c1f7869113c2307e9f38c1f07ea1d846314691842e4d1c1f7824f02c21c9c34893e927ce30041fa94c38ec2304a9f3c34727cd51fe10b88412962238c22287830a264dc67068c80a6cb25ac3d051e3876a0c12181c06d04ba) (ReplayFast.packedGroup 6 0x3d203ac0bf0762084c3968c39017a00144fa89f924e201b413a872b05f61c7441385910462303c03a850b0ba11b1e5af83ff18c101d61188c0f028a084c61c80bd0c3a11a403a922d0606318443a855b25ce216c629818516bd17460a287830d8e22bc63092e716be045c0b38875118a241c2e848af90661e82363c96f12ce243c46285d189ce42bc1c240f581ea318441f850b03131e0430e88230e3a53e4485885f128e13940be85b1092e23ec62940f5828e084c00280bf13ea27e4938806d106603d49e980e10d8d03d64198781028e084c3968c39017a18744fb89f30e3a111460783ab29f250bc485885f128e03d408b811909ce139404087bf0f8211240c44445904e1c0a03ac8330e06303c1d5878300ea48b20b4c0bf18b2310c002806d02d22a6c10d872d216627d44fc9271088a30b429e89e0888b27f41d187591fd24d1a0b4ca9b18b2086c39690b3187202f44fa89f924e21c744138c5f107a18c449e8939120e139c220816915f638249ac8c0f189a0ea4a7c41698e5a30e48598a9b017a1c7462f821b107a18c449c890709ce24f44b5882702d231349e983ab0e06303a0b4cc5f107a42cc54d827505f616441188c0f223a390403590ae817f001405f84450ba226443969405103a08a431e86010bea1c9c14684a92106246c00a84230042280c05b81688ba3111405f87270e561cb4002899101920a34a7185d10e2a10dc457845f13be27bc973875d134619c498b8015004202da4efc0bf1322001422294e3051a30ca457c28d0e4e1cac45745d1817e2644a718229051a032422287270e561cb4002881d0c7a10dc4ef92e70bee12a461d845f186630d43ae85d0987b3fb47f9846f1db930d661f8c351e7e312261dc28d104e1df448d49dfa9c610dc3938715051a1cac39689df08be30cc4f7c75d0ce2279c4f78a029867277448d49dfa9c60a34395872d104e1df493889b38e960c0a2e8c1610e4e1cac39689df0ba219c42218015136627ac08b842d1fd52a5e1d38c1293df277c2e88443085a1c2489249eb905e20b48e0813c93231114393872b000a1d744c849e1886e4d9a3f3cfff0e6a3ff2222c72b000a02fc22294e30dae08a414687270e5a20743f3871513c227ac35e8a9693d71c9c38a872d103a27744b989eb24e1278639387150e561cb440e8c3b14022784a0f93c92432318c5b083ff25e617cc4f78c5498174aec1cd4a978c7a460430085f50e1212a462b8c3d093245a24f5d21918621c245aa83ff0be627ac4f7c5f5244644640cd840c8fcf02fc22294e30fce30bc62280050e561c9c36b8715086e10b44f889638e6a45023f3c72b000a01b405f844529c61b5c3f3843713de1af44f8883b29c61cb44138af318663824a598c07187e1e0c6b9896293df001403680bf088a1f9c41d872b29c61b5c4138aef1c1252cc2888c03184e093ca7a87830296402c1c247e78e56001403680bf088a538c36b87271046207438e8715086e1f9c4f786bd13e2146c41d821507623744603902512c61c244b88c4711c2181420b83ef100d27bea71828d29e2277493889ef25ce30c24f7c72d1846187441d88230e3a209c3818c030f0605143d08967118a50a49ed8c150666063c20283e88fcf001403680bf088a538c21b87270e561b5c38e87e70d7a27bc4f8c42d227d27be28d85d10762374460390250e121d8462347e7800a02fc22294e3051a53c44ee9271184a2d5410a87e70ec230c23f3c5ef10761c241ff87e713db4cdc20b49eb9846534c5aa48e391c62bfa492c18f1c15111e4928e8a888b02fc0368727000a207441384472962254c7049297088a1c541e0817725b204ac05a83a913b343dc4c6d0d112bb13547c648e3a5e62bda223c32f296227ac54a83b10e5a238c30e832f131a001439587271322210c036871d104e1c0c222850913b21e0422381470e121e844ae896f12ce1ad449688c5111a50a49fc93db0f7a38ca4f5d4b1000a1cac393899113d6209c03680050e561c9c4c880bf0462111439688e3065e207438a89ed14f64b9c94e94a50bf21c242548a97093245aa4f6c783028a0ec4421811700ea26aa4f5c763298127663b094a48e070ed44f5423184ba05748f38757074105a638493ca817f01b400280bf02d21c0c11849d581921cb482747038e061cac393875d13a91c0e23480c90e5a1c0c8278af88e07316c39584690dae37440b0884308d24f84127855f855a0db4154416982d20bec05f84691e6201b4002855f13b21cb4381821d190224f4494828d0e4e1cac457875d13be19c498f89e6915f209c3ae8c0a8e071cac234872d104e1c9c146870301920f0c45789eb84ba4dba4ecc827000a1cb43958727017e0bec2348f3102d20a342af8217190224f4494806d13b21d744ef8671263e10a421294d893b3032441389d9051a246a4ecc02113b209741de9331067e0e6a2afc1690192210417d80bf08d23cc4036872b0e5a001410e8c81127a25ac2af89eb12c6413c57e49eb88d21b5c0648dd1115f413c5754703934619c470489d88abf0bec05f84691e620874640893d12d624a40b4828d01922104393872b0e5a00142af88af0d221c0c0a289632a522d8496987631889258e35e8f76915f001439580bf08d21b5c6e8806c8e070874640893d12d61a4460886738d7a1e8a2afc9df13c2)) (q (ReplayFast.packedGroup 6 0x5f408881a887a701b40eb80c129f60f0405f8225104e054498a836302e10cc603681d90dca02fc06094fb03ae209c3a185e306620f1c85589ff0ba252d41e98ae9127a24e449d8929119e240c2d8900910be264498f891b01964c5c04c870923a116c637285e3296a2ba449d89031272241c4a4891b2a5202ec96e433180da07643a185e31082185c05f80c129f6089438e94eb11ce0cc4804851f02562ba494392991272054c4d185d10b621e04a14433180da0304a7d88e71082209c92c893d127224ec4b588cf12960cc442f83a91321217e0a8885e91cf178c0eb83a3077626443c188af12de250428f8ae890b7045c2168fec830308a44f5803f11b9030647380c08103241c0619327269a216c02980811e1503060c0876900da07640028743128e0304a5a84370e121752060c06d03ae03040c049a3904610149d788750395252611080cb01ce026438491d691cf1dbc0c048b38e4a239a42fc85f0739060605f806d103a060433086670e5e2f3403694eb076201b4a7586e51346264410b88b30a3e45b449e896b017e088441d81810cc2199c39780cb104e4f4c2e8815d01de13bc2d348b380da22cc1d894ea916701b480494eb1076075c0c08827134626441da834311660e740ec813f25a50606036818129d61a444c889a30dca2524973806d103a53ac0c086911322268c3728949243200143bc49e1863a2fda4a4c06d29d6060434889910f06051480489490e861dd4036820b1076277c0ec494980da268c37280bf103a1c7495b89492969277e08b91769347085c3c1883b0a3e38348b64991863a2faa4a4c7090a3640924a3c6ed0e2524ae3e0931892370c745f848fb831e101419f83e8830301b40eb8181076a23ec03694eb000a05a438483b121ed243635482ac916701b445988fb8eea1d0a45ac23504720e6a459c06d03ae0ed430b820b107602fc411871d104e17ac96b8939119e217c8f2839d0ba207d40f681fd0f0250a42d880e707da21d637b8e6890bf0ccc19f93ff0b61205e7b08166830301b40028823103a0604a7585d1102e1de4205885f0dca18140b4880690bf20ec10b851f2a21205e03681810ba253ac41d81d92012082c08b94588ba30c745fa42318d3e1b620c0c0bf00da00144178823105a2074413823103ae1b941da830523ca4a2c2e8877906ba1814980928f03011d0e18e8bfe8ba301b40eb83b523ca0764a759009022e0d8c1d88fde8b630c745f6459191be2204957449b8d3e1b5a118c06d03ae53ac11891e50762147c10b88410c6224f44b58361169e1e8a198c8410bc622bc3d1880d0e6a1f7a118c06d076a075a0ecc31d17e505a63768714817f01b454540758e522b5a036c00505f601b413a80bf13ea27e4938807501b20cc445988b5117a05a43ad80c913ea27e4938873d0e5a30e4395871d104e317c0ec8c5929c630b436b941f18c220cc4f18c4d08be110c1188afb262e4774a534231888614144fb89f307623a2c223892b0d761adc48686530936138a0eccc5f019227d44fc9271104e076457d8e092826303c9658c4d0a0606220eccc5f107a1cb461c821703b231342c88c0f075653e449e850722d9076662f80c913ea27e4938872d18720bec7958c0f0756154c13a871d104e16940f680ef0a0607620b4c0bf000a27d44fc92710eba02fc621806d04ea0bec03a80d9066222cc45c88a7019200143968c390e4e1cac4138c5f02d231341188afb262e382460792cb0a06523c0c48c5929c630b436b845f086e110c288842d0602205a0c4c21d031108c662f8c43189a1cb461c872b103a1c741188c59076208a4a718c2d0dae117c320850324d640ba118c72d187218744fa89f924e21c7410b883d0b22303c1d582308b2327d44fc82b3888a49c20b4c0750192001405f89f513f249c4396816915f6307c96594b30a6905a605f8c5f188601b403a800513ea27e493887270e56209c0b48c5929c61b5c6e88c0f0b2208541594591907e317a159c0bf00da01d41d88c4304ea0bec06c8331116622e43968c390c3a00144fa89f924e21c74118d513028a1e0c457896f12ce21e4462888d02ce4f6c08a874282d3317c10b83cf181e0eac3c1951680eb1cb405f8c390c3a00144fa89f924e201b440e8827153602f403a816915f638246078219282631340a5875b18be0ea41188c59044e18f44b992190bea31845af8c5307fe495c0c282b284632a6c10c90b3031321141d4950e82d327d44fc92712a4205a462c8a9b04261cb461c80bd0c3a27d44fc9271103a1c741d88189189a051c3c0921916be02d4a0f850b0142318441985f31f8653e42fa890b10be251c62985b109c906263968c390c3a207438e88270462154c2d28c0f0b4207b43c184410c7a1904a3885f50a06318462984e710661efc4a4416993ea27e4938875b0e5a42cc54d821313ea27e4938882718be20f48b6893d02d231343818c0f075653e20b4c72d187242cc54d80bd0e3a084c62f916d1272241c273844113ea27e49388827297101d605f8a9b188605a405f8075000a27d4a2940758e5a02fc61c80bd0c3a00144fa89f924e201b4411881d104e317c03a8afb1c12089c60786410752086441f8503175e31340a594f90312236c42f841702fa0fbca2b80f5868e0fa203ac0bf18be1cb461c80bd04260ec403a8c4d028e) (q (ReplayFast.packedGroup 6 0x2fac11080e7248227bc776953297d7085c8b6893b120624f44b59527107a189c739814511964f3c8889055298a525ca998b4d034a51e21a1c06d1222549c00282310e8609343968beb068527de17682e505a6408a1a1c343107a01b44fb8bf523ca0c845ed4bf5800a05a41a1806d17ea49043b0925505da0b94a428eef053241b25fac0c9104e039c0f683a1060246941b28bf3a34249e25f8c06d000a03bc075822124823ba4a9983fb16992fae190850717a92ebe9f293e292f317a44bc49ff880a27fa1a8c35106b20aba56bc3471c1522ce96981df116527fe1a3949c8f7b03dc3de8dbe93ef085ca87434b819203bc07581ed069527be036800505da0b940b490309167045c955474380da2444a48891100da4294459891113de189c396806d15123bec1d5953f0e8527be48883a3049a189c396806d064a54fc4e6d2e30ec22b32488c32700d922ce4138ee30e0609360368005049a1e9c146927111662734488832707522852488c24d0f4e24444e6c0050f4e0a34938885f00d924464598005051a49c40108015019201b41938a15043a1e0c48889cd01de4a4407549cd80da140c9718775010124462118425147a124435985e1254922ce00287a710f70a34064882704ba0ed4605486b8d660aa242fc32714c11e9e0368005077e49c41c5806c877f0c9c192899c87170c9c192899e849b01b40028ee3051a49c4060c3270642273205fc237046a08e49cf4081864e299a036c0c1017e01b440e88270102075c43583c7077e2a6a040c0c10ede02020d4c75b0ce1020605f8afb00da03040028c4310be075c04081a9181e0e9c1e18c2d188610dc21690d0835302fc57d8c4310be020403681d70182001440e81a918b208a41c580bf0182310c040806d03ae0ef411488b3189a30b461c844317f6030c413911f241a051c10a88230e3a27bc34f824d0f4e141499347a78c36242c488892910f6164c0be85410a861e9a4f7c0bf1886020403681d7000a0abc1bb89ef082a0dcc78d81651fc927be6168f0d21ba11ec21b90c891672074413938f060a1904353950a83530ef457d8c2d042a27e44fa8bfb103a1c74413884513de31343db869f035222cc61c41a98a1a110c0d4863093df0ef44fc89f5105e208c416881d104e0574182928b13de1c9442a867093df209c1de911f241a4e3a040c0bf042a01b40eb827517f6207438e8469256e316442289ef181e05141d392d301022d7c61c89f38442546a4f7c0c100da075c1de806d03ae27f4060408181b227dc4f985070c2e18c4a6293351272045408c80808b631a7c36d41a9a7224c9a060c1a9018201b42d843bb82a20eec98a817106be0aba4f6c1510776484a4f5d1cf20a926968f98299242906a60d480c1017e01b4002881d1886075c4358a9b25b630b424d83c124620abc1568c4d048e386421e8e5d0a62528c61c49a3824605c24c8c23504660a924a8c3b729e517461458ef28353030405f806d13ea27e462f8c591886075c4358a9b03522d7c2c8c3c1025619420d4c225043a20f441392590bca24f449d896b24660f042c88c0f03524db47bb459182a24c540b8833f02224abc60e40c18ba202fc62f80c1103a164490c83b10182164411180bf00da0014411881d188605a44a88c6113071814205880692a3085441f88230bda254460788fb183a0fd44f6947492a3085441f87830b6a1e8408889691346252ca3a8c1c8b2303042c883b1017e01b440e8bfb10d62d7c10a8a9b04521dd463083ff24ae237c487863d0c8217d4281853118a64d3c61c48178416205c20b4591817e01b40eb8b5f0762310c41f8215022e239c63085ef12a2303c1da898307de101c20b85911839260e10a883f285e31348f2833f06c630741f98fdc92a3085441f85b491cf045c10a83ff0be2495c40bc8db11be21dc44088168b6b05143c19176818302fc57d80bf0182317a0c3c1ed0b49030605f8c5910be239c0608217017e00141d88775107a310c0c38c0f0f06178471041879886102c110883d105e208c40e882711f630740b485e1100e48a496b8c531272260c3e18187126231342d985b502ba150461c8d950b5213bc0dc8dfa8183239c4a88691107a02fc5af8775018125461d8882700da20f405f81d716be0ed44a887751885254695a92d3183a04fc4a848e7817e31641d888e710be02fc0368991044204e44d289a3831e268a4d2cc61183a0fd42f394ba932302fc7f748e7817e239a4a4c1970595239e10b882318c2310c1d88fc1232e38445af94570f0623ec607488383fa03ba076c1fd01d91d0e10b916d25421d0a42fc0bf153601b405f886a8e8720f44d245538aa616922e8c0bf15f50cc62f888828183310c607814525a502fe036881d104e02fc06081d729f60cc41e383bf82ee484c1df87b706ee053c34f85d0866301b440e80bf06620304a7d92db296a089400294eb0d7a126c42f89730e86251c9df485f800a207405f833100da0304a7d92db093652d4a7586bd03b210dc4f845d184e60a92198c06d06620304a7d85b183ae0f4e1e0935a86630cc43b4806d018253ec0eb83c107a64024095817687a701b4a7586e507a626443c181d7018253ec1e081d9108202fc10885e524b224ec91981a9055a1acc95341a9844a20bc411882d103a4a2c1398059029e4c5c10381710132) (ReplayFast.packedGroup 6 0x207463e81af16ce05a42ea817d130654d20bec3b114162824411881d02fa31c43af860700ea201c63783ef2a2905f61d882210bc252ec1f88c6b24fe1bdc0be45d5810224440d78b6718fa01b440e8c7f0e1a08541fe927511be23644a0894b12b231c42ea92192a69175641985e725ad06be488808118fa0d2c03681af18fe175440e83fb0d6e54d411489728d6f0ec42f494ba8bab24440408c7d00da31c42a3c83f07621d0a0d7c911010231f41a5806d103a151c114870d0be606bc63884011066082c93a88d912964e6431e85f518ed06be41981ae8a8f24440408c7d18f60e2e1d88fc081db07b407643838762239a1a5c081154601b20c0c5e5229d05f61658089018a039a089c377055d020603680050226020448889af135a2d0459e9271064a0c8453b8ae529c60604a0f8b2706962c341d4817d25ce2b6a0bec83f07f6083c2f780a7082e237c44081ad0a8e05f456b8b108303538c58e89ad135e49c4396872b104e251c5a1818113c655a422f870d22ad0606a718b1d07062c9a040c72d000a208c40e8827122202041c5828d0baa05a435b8181283e18045308705100e085441f83b123b224ba0c0c6b7000a0e2c04085d5051a2444393872d00da10dc3d3885f1a06334c938842d030218143a591a919ea347c254909083031cb46698d0301922e9c0c0885a8f4f2444002838b010217540b4828d00da20fc1d88761104620749388a3d0e86260c4de474387f6045c2f788168d6f0e2c7bf85d5871602044888113000a0a3452c85d487170e2c0404557802e034499843bf822e155a1c5c06d000a0efc1c585d58ec249c22dac1170bde21fa1e7c32515910206488872b0e5a01b40028827128e16d43a1828d0102217c67a8d2524e2538c66983cf13c6345422f870d11250f3ea718cd31a060e0e21b85d4810300140368911128e16d43a18215051a0324395872d103a209c41f83b1256e0f3c35b8383010233dc66a927113c6117c68b8e8b0886409c223892f08f6238446e841723ba0bb4892438387620854395872d104e0ff492b88db12521c1493889e307620ff410a925711b625ac494883f0e5a1c7441387a707061e040a385970f4a11d495443838e7a0ec41fe821524ae236c4b588c710ee235c41f8a4519c2292430e8703192e4e543c183828f4f53e46624705944628bc74586bb8efa292a35bc3b1042a0c84395872d104e03045f48bd5290a5554938925713c6236c5ed89291d150f3e002881d00da24442da8743128e0c8495b849b051a209c3d38437079e02046828cd524e210b44f886bb0e7a1adc382870319451c165318a65076220fc17d814522820bb438294272552222442e91fe879f0ec441f821507fa495c46d88d912d6252c1e788af101a1ef62f687e2879f0ec41fe821524ae236c4b588c7125221dc46b883f051a1c9c395872d0e3a209c65f8a3d1476336c51c8e8b24e2187467d873d079e323c3c1814507073ddc1c1888d285226ac35b86bb0f791e9e1d8821517d22f5ca42925711b2252ca4989588bab1c342ea47438b6a00144a3891100da2074a4883b1064a2b3410a927511b2252c46f888111b625ac1fe87431576486405a8a830be6029c0d6870d030a3f242fa8ac68e8720fc47388af1506203411191fb0fc516d648881130e4e1cac0368005104e3484691883307fa0c841d8821517c6105c46d896b106622bc9e987831a1e0f3c64f455784160eac2da450d800a05a2222c781028e0d0ea0587a485671d2c97c411380da0d0c08983271681044e1a1800502261cb4036883d12222c74591850d064208745728631127a25ac159937116190ace4d689af05650d0e00281130e561cb40368827042e0d0c9d2891114be29846698cf524e22f9c4228631127a24a42228ca1263e26cc68a434b893637421a1c11300da0d0c488834b0aae146439685ab8a0e32da2abc3b101921cb4313855686970d2c1a1800510f50d2e1a589110686032410b80050226126c313872d00da549c5f886271bcd155e2ab95291ce5155e10b916d127a25ac41e94ee8697044c31395308687085c00281130936189c396806d104e462c29e916d127a21dc54495370f4e3c543818efb075648b44e6424d80824722089c72700da209c1268743019224440898b41107a0c845728343069603bc0758b0d03d6088404c83a915b60fec9f594bb166e173c2f29223164d0d0e41385030e062c341d492e30ec22d0a089c9110e86032412687270e5a01b4411882702262f9c42287031942416c0a2834301de03ac0f5822101322e9c1fd92d32306340c46f88810b56347c2ab91a70b990d0e4228343128a23848c183fd0ec234921a1c2170a0618c2089c911049a209c1a1870320b6209c12683430e0609d441e89110e860324313872d05f601b40028823022603bc07581eb044205a476989c1049e0c044f788cb284d2706a6580b71382091c43549ef849e0c0414e89f7284d22ce45988cb85da0b4c84948b3a1160b5c863411381b211a4313850302263234769951513fe0fc46414113842e45b449e896b107a05144658113279d0d0e41e89110e860324126806d000a08c4a938343079227bc07780eb03d6088404c92411dda2d341fd88b31cfe52ec5eb8bdf0b9e488a4f7c343079201b44889527000a08c410b87430192036431382fb0a06)))) (q (q (ReplayFast.packedGroup 6 0x329a681c33f1f9d2276420889d0c5d205e42188168d531aa4a404cf78cf211d40298c0a99eb2b841d88bbe99b705140c0c211022e0602171c2e305ee40520d8c1b11765335626784b51f6916d626785b499a743a4789847d21e9331642f9212996f0d5c1b7925f1c1532be112885f02e52d1e5d883fb168d32b6765847b1f0930667678ed108da3b5a5accb5907e63062651d2c71ba9327e345816899370bf463f4c978ed20202647cd990cfe00f49b04c8d851624ba643c0f90ae221ca641c39306f131fe1439496986b09ec61a4103807e15fc0814c7b802235ea13ecc7b1e4a3b9413e8ef098f731ec81d8287200d31ee13d829320f5307e13d8c1e98ef021c05b4c75905a1e9c0778d9500b531ae789902d04f641ca62bc5190a36295a62ac725244a2702624d07321ea0a1c7894c3f8c0218fa61dcc3b1e4a3c6423b8f1e987730ec23e847b21fd30ee8818479221d30d60288c0a983f014460f4c33860221ea60fc67d1815306e7e881652059302e017920f240929de0b280568eaf1d5c53b4bf782ca3f6a5fac80306f12fc68d2806c97d7146c2828c3897d31dcc3b08074877721041dd4be78a12308a5b6cb6d07f60fcc60a4b6d96aa0fc45b64bdf8466091c0134bd78eea182a5eac69129da2bf256ec40707d528be5178adc97473e8484e82db20792dd65d18b5f07e22dd2517c3b1145d2f267aa8cd096e70d941564b6b96d62dcc1f88b5c97470fec1f98c1c96d70fec1f98c1a967f0ed445a8b3e96770ed445a815d060a215459d49499f9e25248304b69884a108c2484b4d884a108c2464ad9843a08541078ad896872d0c1fa83ff16e52d0e65683f3174916ce3df81850bbe16ca56ecb6b074e2b722acc1950ab12cde5878490964f089ca674b2388de3e9a588c6f509d612a2586cf8b01b63c4212dc05504b52c0e070939695cb0fd48624ad78be24bba568c1ed0c792b262fc92fc95834774465450b8a1633ba553c32f063631c2550c21d0c612a0e4a587de94f305340bc4a77821a159a3a1c33f0e860fa2538c783075226ba537ca6f076229c2537ca79074e2a9a532ca6f14ca2a82537c31b065e31d2532c31d1581298e6d7807294bf297c197831d14dd297e53b831b1605292e775847320992926898917309764572522c013003e02c2201c7dd080528f67d784751f8922367a0888d21d128ee39c94729473208c41393d4945f0ea45684a15a1b643d423690d094171ffc96749f78d121c424f8c843082d27be41f84168207040c09e49e38d4e119a2acc5590b9927563849236939b273439c87351e8927367a187371ea5270606584fa936714245c549af907e397a2acc5cb0ab2184a4d5d0f70e6a43d24d1c053130700bc908497387522c324acc83f29c124be017920f04792446a9787390e6e4602486c7810f06325a473d11f27e5236689e8f4b08de454a465d115220211ec790470fa4f61c3c7a048939e8244c423d9170911b05947fb4883a59e14d243bc6a708bd217e0f694be8a231954288482fa2a645f423a8f4a905b07b4441472fa4de1a9c24845118cae1cba21ac82f104620b440e8510835f1bd42564189810e02141034081810206bc544806c815f010c057405b80b6118a040c06d064e0c840408225035e001440e887701920a341188be701824b2c07392710a06026442f92db27ae2f8c5ed8189086a2f2477f8b4c90bf089406480e7000a01b419083270e5a2f543958bd110be52cc22f8bdb23ba52b243ec08727bd21ee37b82ca90ef06bc0eb485f8192413a2cac0e70192075a2c8c091040d06be04083c100da06bc551800502ee05a41bb887a87771c2c2f0873b24e62ba20d7c81d010201b40028827044a06bc96d849b07760c9c18983c107a648c443b82ad055e3864123843d0b2a1cb439383010e2a217c2c88cf519a6340c221842d224a0b5c84f4591878248c41568e19049e0abc70e83d3064e20fc43e8c8714460ea49fe8591116623145c183ef11ae083c20b487d864e3bdc1d48415191a323c221842d06e643f242fc327198a345464b83a91ded16561e082af048e0ab470e8a0b04e6164400b80c7016e4c5a288d28b04e506be040806d000a209c193888d1c12032414689d5035e29646908c9f24e220fc1d48c1f1a1e16445d0820f07f653e48da41af8102223406492cb000a01b419389d50a061c9c98b8715051a209c7048225104621141e083d30a22217c6508d0324e216445d18c1f174e34541fd814b283221ec43e8d1f048e32bc05b82bf035d14461e0821d108a03249658503000a1c9c38a88271c1201b41938631127a25ac2ca8a1507523ddc44986b3060214422cac21d108a032496585030c6224f4494806d000a1c9c98b8715078221ec123948f01320a344138e09064e08944178823105a49c42c88c1f016e021c0448207027e224c1d4841516d2325c9f587810b2a500464d489391961eea446c06d064e0204a9a89ed00da0c9c1898c7d141628240408c67075216441e98b6718e20fec2f294ba911315c44b0487f829a268c013487b854a0c0490e48778d3e243242ec12b07824a520bec1b3016d0206036808100ae01b4189817c8f4f07ac9b4474383ea0e72386d3b704e51c1601f80b70d6f007409e45d5a8de40dc169901c869707dc1f641af868e55820bec9110696020403680051046) (q (ReplayFast.packedGroup 6 0x444421b8d1b1d7244bc3389079046a0c3c18d8df91bda264c17e8a06932718e42db81871c350c6e30b8503085a28849568a050636264a897ce290e9644ba68dc9990a0644442638d1aa25f1d1c0ff85a49a3713fc229856b1a3544463478fa59cae1a2488849998c2e140c7d289990d1e1a2434192f30b6e13c431c846b09163344991912f1cc94c8e26387331cc126662818fa50e96209c3be87250e52266433852f38d121a3c977d2db25c73a342588e649f4b209c94385a509e225524ccc8270ad6140c009843f133218e495692ff0c8217dc52281ed128e169c2788e209333185c2818c5708a612323c7c999132e4aec3c7882700ea156c2d2478fa42a20c4452878f094619c2553ccbf1f4a2a9a96ec485086d4b6e25a84c71c914b662fa93a3258f07b431d4fe9903a206c7f452bb8cc2199422e92949587186c56185231a2d4ad6023843e832b065401352af878a05da955d2ab07821b62955c61d0c2e3b5e9098ab30a4633ba253c5511dae4f0c2d188210f2607d438d8671094e1732954ce6f08e6356a953caad0a46334294ac07509f213fc25181fd20f619c2235ce5708d639ba4aac1f503fa25542e65293a82a1692948d1111cad4a3e0fb84f30b994a1e2d185a103fa209c27f449b89363aca93cc61b0c3249ec68485030a36148c6608abd045249e431d527b8a0646820c3ceff0f16061a93cc61b0c32342430e8cdd0c6e148ca8d8abca343186c30c92ad157a0cbc6844fef90923fba674cab1065e33a262acc550a0618649568ac7958e49e46654ac78a3a146c5634cb38c3a18648d0851b1966032c93cc5231555468630e861919d2332c065851d158d346e21b8e5698ab185c30c91fb0c2e186430e8ce70a06468430d8d071a36148c56280cb09fe209c62a80ed0b4d49d6452927381961474562526f89f213ec413926b83fa16a292cc4f909f6208c9ba45c78b8a171c411937aa4ab066c99152399f52473c774522d944214744cd52299c9213147435223896212cc72d4a39947213e290ac7cd0fa219c2908c7091d79483e663851b1a2d0d0e1d8881503ba079c40583429cf339e42358e60a41b032c27f5209808e10f28ffc61b0c2e330c28d8d0e9a63185435186ab1a6220c28fdccc923e7146c68d51e1904e13c42d446b7801e1ada62bcc571441363e26584cf087e010c6c751d9892610da8ebc61d0c36185c6718cdf23a3212c31c51c98de219c28dac4cd1b251bae30e861901061bac25051a18c3a186430d86171a0e114c6735193909218e28b8c8991aa945b62678d8aa29f17e497b512f898a3af2892c1c5262515fe2bf9292a23b395c23b8eb2a233395c23c8d5aa223131c75c510fa8b6152287fc693087543f6042808b1149112e30e861b089523a647485498c32186c07c8548a1bb1e2c93250c980a61132859c1c525c142ae3a2833a84db1a6c02888e504da22f49d0462f90964a5a19cc8410c5d000613c837d047a0004447864f06713b7e10e8edea13f10443c68830a13b1dec4138385049e0c326e4c0951b91420e0309082a123089c31d401f8026007c0594edb9db609ca843c6690cb61c62236cfa71f5e11b47e250838d5e118a83dc7930b4d15562148555258141b61ef939ca04f409c18448d1830623441eb502fa38a40bc25650558ea61d3c418504f8d1610ea817c0cd2379409e06682cc9ae71a2c6b9843aa04b1a941384e298e921d1c41846dd85421b72712c127026a4b023c4ce291c4a081a3c3c7890f0e19c2803c3c507821b7a7f7c6010c713fae3c58fe988a647540fe84fe9c131e347044fe588a6124a7ddc6c91f753f763e487c510421d9c3b28f3d08b248ba7bfc8411efd3f6e25285009f771b3c9174fa58a5a3e2e22993aa9eff086c29586309eef166c02f84649eeb1e2c2d3487788be21dc7b0c6ab10613d56a2786d69e573cac36f4f458d2610f27a1ce19061a1cb443b4f3f909618f2798c235061d15a62b4858e9e570a94792c6a50dad2b2e33086d693bb2774197832518852a3ea9b8a8f065e30b255dcacb064a317a4eecabb064e2a4a3d2c6bd0f49276e4ed89dd004d3c8e330805a9b8f371c1bc4f1f808e10e278dc6f909513c3e0058eb49e1b089c77fc84b0c813bee33f857101f2478213dc22b04f6014477bd2390479351e1458d469de3014c39a867505321a6423a8d4283c307842724dc19b8252543094eef8d161c42739c4251ce51aa637b86a8820707140814c3f909230fa56ec7cb15b9154e3c7855290ab1e4442a47038f221c0a774c3ab1e1d3b5e3c794b89da71c8c9934d478cfa351a768c84b256d25463c8895093ff1f3c4ff4ecf8f92464a182c79706093a2e357955696d31bd4a4741e98c3207a22d6c61d0b591cbe5b4872e9cff20041bc4e738d4e19c2710cfa51c42131c26784b51f45397e72f8e73098e133c7c24e739f1613548664e5fa1da435c2648f929c231cb42138e11035d390625a90ca9c6744f47e184bd22cd18fe114863e974712f4868429784fe0a5c84342f797460b8e17b82e29c43388425b84c9225d38867d684b11f75384600f927085ef0bdc17082f31eb50b8e1718f5f05ba3dd2171c2f505c5383628d85190a0a33ba6f3c823104e16a46dfc1f50b9136be2ee85e91a0106c60d88bbc9af703240734d73801e3752690d0f505323c4a682cb8b07e6) (ReplayFast.packedGroup 6 0x2afc06587090fb218646838503138213fc251882313ee346c75e85810be64be45cb43838c2e186c28187290a36148c6618abf08aa48321a1d2150ce2128c2e5433b82f6186c30b806919f2186468385fd172e17ec68985cf1022202c2818d0f0e12148c3ef8abf12fe22040f181dd07fe4c320bdd32502f60cec2fa9278867705ec034861b19f6146c2918cbb256e2ada0bdc17b01b24c9430c85030c8207b40f792ed067617d4563433b867605ec0348523154d0cee28e817ba64a1864281817b0afa161c2fa9287255a114c88c8aaa82f74c9403486190c2a140c32092ad03da07bc0f88ab90f1e1a3c34192f3223a16dc5548453250d037e30c861b07622caa034c50302f618e406f817b00d2186430d85f71a12148c28d8abd198208a4a8d40df8c360cec034817b0a06186468693b1173a037c40a81dd03ce202c9078b271666045c1d89176867705ec034861b0a0615949d8833b1732148c28d8a81256e2df219dc56b01be1e6c1c187790e8e1d2c3a4873d0e82186430a861b068620c40908d2f1a4e03ec2a7891d11860cec19e837d07f234a41b48d2a868705ec2b2856b01be1e6c1c187790e961d24034861b0a06190495681eb044e1734278880709261acc4c0811706852606597852314e5201e2b58b168acb05ec034927a870705ec03486190c36140c32b868f0d120e0c9d88d0d1a121c249798e65244a364a1c1c6890d0601a430d8383173a2e6438487391d850e0e347817b00d215941c18b2715ad0e0e2b289810d121a0c34780df00d2186c1c18d170f7b4c8c75c43838d121a3c97985b7070620440f181dd1016186c59783ff0e121ef419845658a06037c0bd80690c32186c68686410c32186c1138383165505ee06f879b00d215ac30c861b0c2e341c0bd8565100e2e5c159877913031a3c4bbc6891a350ace3a482b2900f186c30b8d130ad617c430d86171a26343c6b692108acb05ec06f879b0ad6159470d866713ed159630b861b00d205ec6898d0f07ab1c2475c417b8c32185c30d80691a0e15ac30a85030f9225dc1ea85ff0ffe05ec9798565114a13e410180cb251e38a494280111ac610fc71045658c36185c51f8a4317d105ee3b980690a0615ac4bb83d50ffe05ec2b291af0c32185c30d8d07094628fc521876117d2201c338417b8c32185c30d80691a0e128c281856b12ee0f542ff8b970ffe28fc5218117165a1d845f48671100e4b540bd8d0e900f186430b861b1a0e140c6fc86ab09fe343c0658523157d15966e184cf098e35aca228da287ab186430b861b1a0e1f2451f8a430ad618541ea84a3100e2e5c2f78e3f0aca50244c045659c7e186430b861b1a0e1f242b585650b860fa44c0c3f31955201e3e488070d1206448d4874b1b0219c403a81cf03de07c47b084fe92ef186430b861b1a0e1f24281880310020f5468d868f25aa10066c791b51d790f56782874b0b8d0c6e0cd87d507d1037e18d861b00d2185c4bb8b971a221da4689840100d20c6c68886170c360f545968977172e1da468985f101be15ac3098e3e81bf186c30b87691a2620440f181dd10160fbc3f1897f110206b404c861b0c2e037c55f80cb262d25de18d861700d2186c68885030ed22b0c71d840518964e0c1898c7282f7186c30b851b0a46330c0bd8abe8f7b3aa42b88e6487ab01a418d8d110c36185c51f8a430c32341c408861503c60774405876d0ed21d74689807515862b5490b8cab0f7a25dc4c088cf11c20f5492b833307460eb41d38bd9192a427c1cd826524292b563c68c95074e17b472184169587186c30b8d1307fa312a200c40118950c6e0348503063618e497f92ad2342173c59380691022078c405861b0bee2b0c59a8ad514e60ffc9bb9422966b01a440881e303ba202c30d84f71502148c5cc4b319a162cc45cd85f709ee346218dc0690ad60c6c58bc99915af140c9d8881103c60774405861b0c8218e411385f722322df458b8cc709ef0ffc56b431b80d2186430d850319824ab428e8abc80d3140c18d81ef03fa032c27b80690c82186430b8ac51a3a2cd428e8cc8966b1e2c8ea40698a06185c30c831b09ee47249398cc908a6032c56281ef00d24a1ca15941080d315ac40a861903ba079c4058617166a01a464c83ab01c201fa034c8710eae47941d183b500fe01a45ee527389ee0c6c8e486190c2e49ca8e4c31b03de527a27bc31b03de140c32084f69b2713246c944f7863613dc2d491c90a06170427c85b70ad648b296dc4270a063cf494a522d9d5a13142668e571b161a3c96a51c989ee140c18d85a9250e17064108599251d16a6065820303fa185428188310b52109422e84f308a6185c91692f3242916a62d485c109f113de18d81fd104e13dc2d34f3d932639e63478d1b9a3639e26fcc6151a3637e441885bd1cf3396c2638ebc9bf334b42638d329bdb140c45292db25e6251c9714ad78be24ddc56b4d1b898a132c7324c558d1e10f40098670943f1a0c3bc4a078e52117427f4a059cf211dc2388e468637186430b85030636281c4138a050e964a1c2d2845303da19048fd4a05904e1df4392856b1e7a114c2788a050d1e10f40098e72940b28149798074940f0c6c28184ff08a63152502c6192232287a4ccc68f086d264e213868923910c6e2b586150c2e140c4cc88a509fe109c251845308ba))) (q (ReplayFast.packedGroup 6 0x197c2b2837503a24674110929f231515960e988010e3113c6034861d0c32185c67382b3032213c227ac36107d113c6888861d0c2e01a45158a290c32339c68d922308d6197c8d3922888d748544c985ca84fb131c6be40dfa6f21f8a034c0df09ea1a0c344868f00d213c42818fe908d6185c3de8cd081bf01a440d84f10efa140c7f4846b04fa037c40e86172576315c33884a3114a032c89192a686630cc41f48b4289e3444430d846b0c2e28fc521827d01be01a440e85031a1e148c28d8abf1986032c98344a58e6e1f844f7446b84fa01a442488190a0611ac2fa937f0c76128c0f589f70b92160468d446b80d2212442580df0ef21a3c6b6929087ab0ffc24d427d80d2186430d86170a0609f468383d51fd233221eac27d0c32185c8f9427da4f201a430c850307aa09f47f48cca84fb01a4424827d0f36037c40d850308d213d43bc84a508d6447422e86d6894b16042c392c70b490f56252868307a91296034827d0f36140c7f48cb3140e1b5c1ea427d81be01a428184a509e209f2252c069094a207430c86170a0634747f591fa89e30e8c252881b0c32212c68f84f116720e9c1d68c9d17c20c1412e831d18f113c60a98227212205d42bf926484fb01a413e84a58c32186c30b8d071096342a13ec27d00d2186430b8d1d0f62389a13ec0690c32140c4258d1f1fd209f21c1c2290c7509f628d8ccc82f70ec41d48b0a81bf01a41c18849109609f43a6881b102218640ee880b0c36140c0bd8d0d1a16037c84885cf094a126c1d183a9262a324a252c6190c360fbc1ff83f5172a463c654449b8fc64cdc4f740df8c3618646848d0b1a1a20540ee880b01be0f54359879f12e2238492b83ff07ea2e544ff8ca887ab1ce4759417b80d20e0c424884b04fa1d2c32c8661103a206c281817b08a616948f392650dae07b431d85cf0ec60f544cc911c87ab20544088619101633346658ccf190a2c641d587a11d6625a43998a828707185c13e86190a0601a440d881d0e96186c683817b08a63324333851d158a032c45292251036140c07685a484fb1d2c034881d1032140c1ea827d0ec648b219dc5c903d618ea13ec76300d21fdc19d827d07050f5627c928f11490e0e30d86171a1e344c32c86670e220f5213ec33b00d2207430d850304fa4eac27f80cb14c909f6333865900d21fdc388884b0c6e17e419d874b0cde19b4330881f103a206430a861b0a064a3c45285bf094a081c02f8465070625440a6812f02ee0db41b483c124564e4c4c3827d1d721ccc24d427d9732345c5ed83ff04f90e0e33386590e2217e4408861903c607740f3880b0c360e0c5988eb90e6e2cbc5cc8d1707fe0ec42da449b8cb24b7475943838c3633fc67e8cfb171e2c9438483ff076239141b48e30867701a43fb874b0cb2207440c881b0a0605ec229928f114a51044cc929082f749ac27f40698a0601a40bd833b070615943a5874709e249bc229849b12aa169224dc6590c32185430b8d011992161c3ad912f223a1acc24d44f18aca1d2c19d86150a0644bc27892868acb16a497985030b5213d42b28383067605ec03486170b6e4a1c2298777197916a6281833b0aca17040bd80690c2a185c2d48a370aa24a1c2298c568b8310a42138425147116a603a92bb252a485433884a3114a080c2e088308acb0e0c19d817b00d2186430a86170a06293c6808a4d0afa161c943845308ba332488e84f500ea19c42b2882110561e2c7aa45658b4a07f40ff88a50df220c21c1c33b02f6186430b83830aca114c8fd44f58d1e13d22b2c33b0a0615943a592868acb140c30c817b0c2e0e0c5278a4d067601a468085a900ea13fc0fe8565250e41ec2c089931a3516a630c86170a061a3c3418a05091633222b2c17b0c2e18641c18a4d149e0cec28192f30aca49bc27c874b00e915960bd83830c3201a430b8d010ec605ec1c192f30c2e18645268a4f00ea185c1c1817b0c320cec2298cc90a0649d21c1c33b02f601a430b85030706171c92c84290e9615442cc845308ba28dc65e85650b5222922b2c7251ce6315427ac68322390e0e19d817b00d2185430b838303ee080c27a84f31c5216a441087930b92154451b92da8707128c19d8503140e0e0c41088230e921f2427f84530aca004c32e843b0e3237e22b2c4270ce2264c3478df88707140c19d8a07084e05ec03486150c2e15941c1845309fe379c2a885c3146e3cf41a143838c2a0cec2b28503140e128c21385f3070639e4338438382f601a430b80130cba0e0a2f9c615067615942818a0702f601a430b86891326004c1c1ca3708760e0a2b2c74b0b9207d40fc91e11c510e0e19d86150aa217240fa81f923c238a44bb833b0a0613fc2298a070946109c0bd861718ae19c219dc17b00d2186430a861b0c2e140c6838a43147e33e419d83831a261d7c3e4877100ea4df425186710aca13fc22a86ab1a62330c4188477104a34b22b2c6170c3605ec5218a3f00d233e41c18d130ee21d7c30c8d070a060cec3e4807526fa128c338861503ee080c27985c9289e47fc2c0848a870705ec30d86171a1e1f6419d806919f2186468385030a462afc06583830b8e16046f6438382f601a430b861b19f20cec2b28d0f0e120e0c3ec8a3f148618646838615094613c44fb8d1b1a661a3c71486708acb185c30d8d0f0a46) (q (ReplayFast.packedGroup 6 0x17d40c38b87066211641138124830f05ec34780ed01be17d421f800f00d2140c0c38641024a206c40c86670e9612b4949418782f61a3c07680df0bea10fc009800f1332511421180690c2a07ac0f681f10c6e4a7c27892151baa17343a58e1b0ce21e2c376883081bf05ec0cc944501be1ffc27840df82f606642c38503101607740f186190c3a204403480ed288a33b406f8eff1ada13c20bdc50301da01a4408861d0c32078c0ee880b0c36061c66e8199067633b406f86411dfe206c675817b1ada09f4977417b8b9e4ed42be91e7171249940bd83d484fb01a4254923f0de209f219dc0690ffe4bbc91f827c81bf088c5c482291562173c1ff80a101bd066630e80690c32140c076863b045233a20c3cfa50a0603b48a7911900d2204430e81e303ba202c30d81870cc204940cc81ed044e0cec5c3929f16f50cee28180ed080201a4408861d03c6077440583310aa24a7c6588cb909ee2c4a198c50301da100403488110c3a078c0ee880b0c36339458f83ff09ee335c2fa91d70762129467041878a0603b48a7840100d2204430e81e303ba202c30d83310e921d2c0c38b8708b217d419d41878e8e03b428192d9030d11666728cd70be213dc1ff8b1f1e1a338c4a8849b075232220c3c7470e961d24333850301da100403481870b4a07d42e691a71ada09f2198c50301da100403488110c3a078c0ee880b0c360494113822303320cc45138a33136a269c2a884f714490cc6281861b101607740f1861d102201a40768199085204940f58401242a19c419885f508d6346a200c8490bee18e2198c5030c36202c0ee81e30c3a204403480ed0332049411381f10c2a1de442586390b6e0cc497786ed10621e2c66b8ce509ee2c7a198c0ed044608a4034861d14fa148c5c64199824a088c11381eb0332079c2fa8779030e335c6728b1f09ee2e1a0f3c5c9103218e20ccc5f723990496320863b1dfe1fdc2fa877881db186c30b861d00d2337c888840101da129c22c8331090a2e2c22d812502762c840a992ab0c36185c30e806919be444420080ed094e116419884851716116c092813b1642054c3d98ed68277187430b8cd9171620440f181dd101616d40f341258c3a186430b8ce7145628a490a861b19be20440ee880b024a2c843b1813a824b15445158a2924ca1e2c67881250b92173c2c585fb02ee33cc1d183d4824b0664092925e8277185c30e8a29145619c430d8cdf0c32339c2a891e719161acc90a881110160e9c2bf8cf11f52259c4b488c512963ba419985c1033606546538775027633cc2c783f90b9e1f8a2e0ca2b145248542e685c920f2173c2fd83ed19e6329c1fc87e28aff154430a878b0f664e8c69481f523be1bd42e643318afe1dbc30e861700d215fc200881103c607744058331164233645c585b58ed213dc67943318c3a185c0348cd901da186c66f857f222218646738a2b1452129c22c921508b610045c5881103c6077440585030b6a044424a8047032a1da41b18375066233ca2dad2af0aff129c30d86170c3a01a466f80ed08b610045c58a2b14521864673857f0b6a07ac0ca81e7164204bca0841e78c3a185c66c8cf10c36337c40a81dd03ce202c08b89df07460e9c6db8c8b06c647922dad11100d2187430c861719ce28ac514861b19be129c0768459242a170c2e685c1001e37542e385b48b87170430e861700d215fc66c91110c32339c5158a290c36337c25380ed08b210045c5874b0b8611ac2f78d1b1b1e3af22e1c57f0e9603b470d85c30b8f010c27845c38a0612522e0c57f222203b4281843f092909f613e8d931cc916d630e861700d21ef4677457fa22201a430e86190c2e339c5158a290c36337c25380ed08b2485422d85030aa212542c384330b9206560cc819481db185c30e8069196a44644cc861700d2187465a91110c36337c30c8ce70a0615442c3918723ba03b46fd938b2745129e30e861700d2129c9548cb4894f185c034861d0c36337c253874b0e8e1682253c61700d218742009111145628a430d8cdf0c32339c281857f094e16d40a98f750ef210fc30d86170c3a337c0a98b8b008e010c0b98177044a2acc65b8369014234146bc45b58c3a185c30c8ce70c36337c5148a2b094e33649c78c8b171620540ee81e710162c842da83a713be33c2253c433094d16d630b861d0c36337c9c78c8b16420e9c5c5861919ce1e2c7ba93c302ae336408b85b51b3a1ecc24945b5808e04f22bfc5030919100630d86170c3a01a466f857f223232d4200866108b21702200c5b50afe187430b80690c32339c20085ff222228ac51492150ce21d2c6d591a704fa1c6475c45b58c2e01a430e857f223232d430c8ce7080217fc2fe91110a06199c3bc85b50929170630e861700d2186467384010bfe44442fe87790afe446465a8503091616d636a8cef065a2f4a2d4c08f095909f6267827c8aff01a430e86190c2e339c20094450bfe1c5c278456582a6087c0b944f1a2da3ae2200c4f12222187430b8069145628a430d8cdf0c32339c20091dd008610fc9c084a708b24852200c4f1235e187430b80690c32339c0c89111145628a430d8cdf039a4934110918b0aca4a7c90a9381080115961598191145628a4235865f0ac913c6034861d0c32185c67382b3032244445158a290c36337c2788d1b08d6) (ReplayFast.packedGroup 6 0x4cc2555c40505992aa61c8827094b72aa452d884114c12aa641d883d14b12a9e25d915e9507008433488230f960b348de4a818cb619a438a4943884e10a46f74909a5f624244a14a7d8e5a109421380d50a0129d60fa81ed039d29ce06a91ba94cb0cfc24d4a4f8316049c0e7498799ea261a526d0412071290e10f93b28ff3032477147ef8ff21fbc4184a3f8d12281a1fbd0550acd05ee0c185e907ee029c0bd47e587ea1f9251cc5d30bd217845c840378bd6084491b4035806a3d9401b903e806b00d401e8fa2890310b42404a3784523bfa519c6ed0dde20c20edc18903b528ae51581d692b719fc4ad4a2b9dc602042074a07a4e219c437991bc87270e4c69b4a05867e10324fec8470f6d277e37686f325d1269e81c82e71f35261e5dd8b451f822f024bfca9b294231620d7d389035e25fa161c2c30e4e4ba24c0c4bb21c125fe8e2830892ef411482f85711fa125c63a5856692d31d643b2867092b700f4997843092ab40b432790d092a3206c2d2493395760c9ca584927a712471248fc2cb058e1bec1f4491d85b60fa2477c6ab0f16119a469c9fd010115662ac860e8dcf1bcc37348c38e820de2456c6f121c5207e87484c721ed201606580c509591f8647790728f4b4eb40594719a75a02da388c74b13251b9e6d482c9011a0c32327c67f1a8119363ff89f68b13416439c9066899b212c3c587b6881f032418644038f1616921e6c6f30dd10cde4258bcc85e705449c942dd86da0d848f242458afa091215dc02b05750b6e37c85bd095d0b662749082811f023c27684aa857b16f478d427b8b123c7a13cc64d09d210ec006800f1b36118a12bc4e908c509462449260848b1d2c0fcc5b70acd05d612e830c823f1e043d240f783060fe40d6400985260022037c4b9097e4502003c1cf288a072a000c0071c2600041b18db48003001c7098d35000e384ca218e9b00023aac2b780f71c72069407c812103fe080c0f881f90072047c437889506ae1e2413c806f284903de003835d1c2500060038e130002395420784110e9a0d3c0088824800f03dc6ee8377000e38e420781f103f2104c6da82451d56073c0d281751c065184a1f8e81098236220bac121081e104c0ba424580023954a228db5000e38e410181f103f236240e581a1287635620bac3cd05fa2d9207bc0011caa103c20980f71c0650e4a3082c71d6e3a0400784bf104a3aaa07bc0071c7201bc090840f08260f3417e8bec80df0bcc16c84031d6d001e1ba80011caa001c6c4806f1d6e1a2c07b841d083e39b474086f10e321f844028e91099a3aaa07bc0071b120dcc6ee806f1d6e50e470182db00f236d407b8039024209ec6ac406f800e36241b98ddd081e104c17a81751c060b1c007806e82eb0dcc6ee80071b12048417e895a800f000472a804306e6001c037c3691bba000472a812103fe080c40f81f103f21044415878902ea0df413c8bd50d1e2eb43b787b70daa10f2003d43f1c060dcc1688ddc800300040038e3903fe080c0f881f906da10543c4400786e600066ee82dd1d6e000401e806f1c260dd46da80f72872380c09081ff040607c40fc827705fa095c1be83690f1100066ee806f1c2600f433f840f082638e400086e7066e0bc4122888f1172229c03c83cd057a001c92e864f1d363a0419e874b0afa16dc0798566800337740378e131c720b7475b803d085604840ff820303e207e42098d8904a24ea470183cd05b200041b787888dcf134c7554403a872380a19bce0328c212f474042e18d021c42037d4431d3610ac037867f06c636d46bf857106ba376c71c42dd88560b7470984d500dd0b764618e0305c222b445f82dd1bba0dcc71c83cd024207fc10181f103f20ddc1b68db50f1203dc1be833685c3230c70182dd1bba0b841b98e3885c31b9c09082e1079a373216ec91d0132230c701867b085608ec01e82dd04a2091444a88d3123e067c0e181c51c723aac1e68402923f247404c842b0476094401f84bb25c23a0248ec4d51b11230e207841328c212ec74048a98c464d423efc7df1681227e3448714904b161c40ac68f087d201e2cf84668fc313a42418d728fbf0c9c57e47c98442073a3ded05b16811e7e07c8ddb0c8e37ca3c7c78f167a1424590478f8a0e398a3b8c1f103fe05ca3afc1f507d11cf696b8579123e24ea07ac7cf01e9192e0649011237a081c39593928b230b1c04685908c8b1e343db45618b72158231bc0fb2155185636586d10ce117ce6ec82068b8f3db416c8f808b871a042bf87108b83434487785711fbd16d692284cf098e3e9a2c7c58f19aa45742618fbc8b1f45cc7e384b722d515fe32f86570db113de332865d0db113c618681d6895319ac32e8710894f197c32b86d6894b08dc798449b8f1a0e7222dc3410731116641183e887ab227c12c433b874e2bea19ccfff228215c48bd4219842a086453a4331809243fa15dc0db1de109f628f8c3683cf147c19c41e38d16510203ec07d0c8a190c45482ba80fb090403e888f0c96229c15d407d80fa09020eec191044617e40e741a98f1616820ccc933124d061e3b581a882f7084497240ed86ba479206fc6a308bd01a6076850302f6037c034812588021a3c31d863903d6212c0f3874b0b021de2034c50301da037c8a7840102f61a3c03488110c3a078c0ee880b0c36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ec28a899c80ab22fc02a828d00fb2674193898e80ab007c03e88bf03060cbc1e580bb1392015405e821b046608d411b8755060e209c38e882303ee07f405f8a13030a0e8c1524185908a460c76f88df0b9e243c27384e50882125c2d385cb148e29443c2814b03d1060e45f832f047208d411b8755060e208c1a58a1a817700d4516401f803e22fc52b828d065e266a03ec8bf051a0cb4195899c80f3007c45f803500fa01e44cd407d803e22fc01a852b0a2e28a203cc513132901564fa83f1143500d606a872d0949008e0cc896c803f08dc11a88bf060e1d540f7881d051a08cc00f8a450c7a008c3008034804722fc1468235046e1d5440e830703de007c31e8a450466008c2fb803589522fc2011c0130cba10fc45f828d046e1d543378e11003e291401182330ace22848d28e2113d21864009865d087e22fc1468235271208dc3aa881d10460c1c0fb81ef0cde384411c83ed003e18f42e78a45104e02fc0fe80bb0e3a199428185a524921f0c0c28543006a12645078995142e26d40a5820d0306221c4b64035846608d411b80351f6642b48289081228a0b5403c827700aa01f20c2c9b7132e2844512820d029606123e1ca191372291c51387c30932242200fc81d253a08cc11b86050952007c5f848bf939e0c9c50448b99ebe0b5480a48a18cba19ac38a4895845251c2448c927202121c600a8dfb015a0632409c78326c90f961f483e50f7f1bec734479fa97a3a24a06479d838a1df604593128b5f0b5c2d7475f8ae615c4878472183421e7a32dc7850cb51c1e36a82ac8d77212c4f246698f1a0e7a331d19b1f1d196e2a191488ba7325c20745ad842e53122a7d2d10c5910a6064817483c3243c46a85090932078497a4427880a4e1a212c5350a7e108e065850088330f1c0bb4185830a12642d643bb8a261c7c44e43b390be05e21adc49923a50cf63df88390fc509fe16882e71ef5096e144827f201d02a633f80a881831e341cd40838c3618642a7406f903e434200dd3cb003644a42618fa6804338cc12d912909823e9a00dc4bb0679005606084250846006c29492b30cb61c3c0418e59084e44a40108669002a000438a837f00de130c46c8fa7016e02cc07181c922020bb420a89f900da4344384831d0f5a280c54189d08107020c00d425b8972134c7da4025992e4ba200dc0c1004a006c010801504b6276a19ec4d51f69096e1938a2281071094041846f067a108c29480c10cb6198c36d82a321b610541b9910681070cf40418275257d020e2128f35067a108c294842901060a7c35d92bd10e229f44e384431389020e19e8083084a3cd4779825b1142109421185290cb6030433186db05463c4c45f84291e8e18dc784841506b23c8219ec33d084610942e994f6867b108c21285290182196c331833d05421b6a19ec423084a53dc33f83bb010610a419e8f471e260a24902888f117218dc784841506ba3c8219ec423084a53dc33f83bb010614a4060846f0516436c90292b3112a1e6c46683b302ca10547f98375220d020e1bd8425084614a400d866308521c1ca7b808308de0a2c8a885d304e20a8486d8415074e441c77d83751fe5020e21184250e0e53dc33f83bb06b60dec294801b0cc610a47a38f09010609c413a82a11e2610541d38f211df60dd476e408388523d1c07d8745084e3cec2128f35045619a420c83211de6481402a888f109e22f445c808300f637dc19e8f011daa0bec1e58d3c8e0f0d6c1bd8425084614a435d870705464afa383c4250e0e11bc85e90db06fa41fa383cf091e260df477946bb8036198c336c29f04e10d6e211842506b611bc33694f706b20d4c79084151e2519b61ab836306b611bc789828908523d1c76e83a71df50d6e21284230a52030432d866308523cd48a8836129ee0a2c2e986db0542436c20a83a7220e3bec1ad8ff28ba7109421185290182196c331823b0db64acc1e182a48ba30cfc1cd839910421d7a1ddc031007a3baa190d55104ee1742060c0c1065a0c844fc417b9e5a3cec25d8f4e81832d340bd83bb065e030484385d30e12297429989a0818305ec2348425084612440608327065e109c54085d30e0e19b489091291e5a12fc029913d1306411415190d1082a200c880466d884a109c21484bb1e7645948a38053006224d4038857110c63fd4448824106ee414a2e9c17b08d21094211849101820c9c18e832f1e9e455c8a08053006201c44308863117a22446fb9089053e41a433f824087771094211849101821b541dd817b0d662d3428185d315d224fc4a688410cda1cec3858a008cdb1c8438f8a3114fa28322e9c5cf0bce174c534894314a90eee0bd8841169a140c1dd896f12822a821ddc17b084a108c24886b3169a140c35d877b10261e043be866d146a0eec4f3466d8d76109421184910d661e8c060877b0efa1e04336865b0cd2198c1d883d313511aee212842309221acc0bd88410f3905ee21284230922030436a86b3169a140c53086bb1386267c2998a5b14b205ec52985d3254618a20bdc425084612440608b4d0d661b544e1899f0a66296452d8a610d76140c213842924aa28740bd89bd1d9e299c951946882f71094211849101822d3436a89c3133e14cc52c8a5b02f627e24e1c32513f11aee3bd87810d75030606089c284b71a7412d4ab1880a) (ReplayFast.packedGroup 6 0x2c35341db8016076a3a8c00b14650fde00583f68d8b002c3f7439380160e4a2f9c00b0be5164600585908c97002c325467980163d520c4c00b0311192600590548c8f002c7144625801621da311c00b1db51886005909e8c3f002c75f460d8016513a2a6c00b0ea114de00593b2893f002c45f410b8016042a227c00b1311107e005928a850b002c3d6426d801620e2103c00b23bd081600591c08403002c41841fb8016081a08ec00b015a02ac0a6821f082603241038a43031a097c895411b8016272423140e980c20104044823728ee02dc07280e30a5e26549614049838a02d2005c04901d2002c72c841f1b2e3aba005ce95023635740058de1085619fc24684411be230d406e81fb1b1903a647680491aba002c6f080d901d239645068489030a3ad2074c0d9023635740058de10cfe30d46f8805303e5012608d8d5d0016378408e8eb5141239c402980e90092396433f853701b207ce1458c0a81d3187c3128e9523163a540058de11aba046c08e8eb5040a07cc074944d1cb207ee31086250962351208ec61f0c4a283c149867918160364501411b9aba188c3128469023638f475a411b88d228945048049142639c2024c2050c3e07cc31288f11d61002e1b68205040207cc0fd8789023a107c7578dc506da08040f9882906ee0d840b8839d1c2e35746dc8e9f140200b40058469009239642b8811b06fa2c22024c11d161d002e1b6800b1d6a280420f8eaf1b8a3a7c6dc81f3040205c408e8a090092285c72c8571162904766ae836d040a08040f981fb0f12107c7578dc51d3e002c75a841f1d5e161c512858b14360db42b5811d00a20a146dc8a0101f2364208ec36d083e3abc2c585871436002c75a8a25144615ac08dc4210c4218946dc8a011be203e44398053023a192432386430cf621b475d91b71226213c715844f0a9a127c742400b86da392c1368a2306da392c136841f1d5e002c6cb8e1e80170db4725826d12ae222420f8eaf1b8a002c5878e528017002c1438e4b02ca283c016807310ca21bc20f8eaf0c3e188407c811b0d8a067c33a860d0ffe3aea4abc46900923962362c16500160a1c507802d1b6201cc4308869117a255c63283a90d8922261b68e4b04da107c50e8eae84db002c20f8eaf1b8a3574102820103e607ec3c48e9f04da2222513c0f50ce10e867eb83a0944b11a45048a17942e39c2511c41f1d5e161c72c4a1d9b2e353250dca1b007600c469d4a1b9b4a00b46a6466d8d4a19b250cc6a308cd2806102820103e607ec5004a179aba11bc72c4a139aba11cc74a4a118d4a1b6a504c6230c4a037a501d18b0a7a3a52500c7891aba05946dc44b38cce196438a441f883e2804742441f9402187c31284b3098212e420f85351406393c7338d82883f12e472c841f0912282220fca011d0a12e472c8a011d0a12cc20f8e950c3e189429a84831ce1107e6ae84411422280474284c109663ad423a8f0f1ade39dc20f8d830926399a20fc02d050e08b423a8053083e187c312853b01b201c443091b7117a352479b849d05f6213c6ba80f927520bf47004a1194023a1425f8eba940338b45004a0f80a2014c6f84a0d9ce2120c72c4a0989663a52503c00d1b3d280e50184cb097e39ea501ce8f09663a62500c6210c4a48fc75d84d71b1921ae10a818314e2093c43547298e521c9418f40ed86d203b24fcc8a1133527a63c2914893cf31f43b78c7089eb0dcc27a49e582664aba4e8c5e71dbd0c7e3b6875d0ce101f600f807d063e27424edc5510b45274618a89f4939f05340b949c980be46b2367c6cf0d9219c24e3c84125d527162f381e69387025437e82ca8813063c20487c881a7034c01349bd843e07d40e580ab015a05324dcce8b237e420a2c1d1a70cae4b5491f87d10116010ca3580b3247a17f43e4858325f126de345921e807b00f41478db30151153607c854c936b3d3c8a0847922e5176e01f817d810e05f20f0c5db0e3e0782115c22b1ded26a62fa863d03da4e8a4d0c74b0b024a124cfc6a5046a1a0c3d791df1c521bec33846a78d4e3d82011c0230cb5005600a8a06933b005451f4969802a25a24cdc0152719185600a8614830f00540c3446b802a11aa1a1c0150685265e00a9214832b00540ca4995802a4d720c6c0150319263e00a8fba92f700547ee4787802a1e1a4b6c0151c49256600a93289287005453c490f802a2cfa484c0151675239e00a8bde91b30054473487f802a21fa03ac01500e9194600a86508baf00542eb48d5802a501a466c01527e522fe00a921a914300549384887802a25ea41cc01524a1207600a923a902700549174807802a46aa0a6c01502991c6e00a871a804f00540134671802a19c23f2c7e505a24ce23f2d01d05aa3d9a3e1c239046a0ee4060435b8bb60d6a3a9c8390fc9047e41d811e84db0a14136471d87722992337c8451541199635588068ac31d4c2b04219843a086222dc15508b518062038d028a2b51b400f44e5811241b213cc48304f101260248f44894b01a4726449980d23a5a1f6c0691d250f2e00a82fb003e4b021a5ce0d179109de1d88958841b1c7c7bc41e98bce489a0ccc5ef1b5d06161498cf683070e9ca1340bf8196229205ed51f0756204c49e407980f202ee189801e80f3007c18e89f480ab054c7ba401f917e007c02a828d00f2)) (q (ReplayFast.packedGroup 6 0x24761048041276e0d2448e4a7d8c3e29e410480e501c6010403c868d0e2e1c5432f8a7d01562a040c68775161e4b12540c24f024207ec403862294fb0824020868d0e2a197c38b824f02424edc05b827303120e5c3fa875094f30824176861f14f20bac52a8fc694f30324127812100f20104074c0e514ce097c52d93ad25d202dc45c818d039e20940744a678082032412781212482195432b8005275a4ba405b82cd05f2017429b40e9849e048403c8a5b25d203a42484a5b800a289a52ac68d1135187e2ea8209092a2f2c14e861f123b1054459461f841203ac02087a7105a2474127812101120d2430f80b6948f0c9c3de491d81d6082403c948d092a1a4c48e92e9144f02043ae88a0934f0b04302491d841222c602093ec8c0b01e41248a268bab03ac2c4c49506230a4496442f984e2063440381fa823b104c064825f093e0974180808900f202dc08e818d132a07ec0e78e1912e6140448e91ec8413082452a42e5828a086c58193e8841317544d3831105ca532c52382f904121a04172831114a614360b4830888af07dc20bc1ef039d0b964d382e50baa0c4428693ad14ce0be638b853f0a7202cc05a82230c0a49b406a803f14ea14dc1e642e5841217544d38e6705ca0c4403c8a450a1a4ba45e28a8e85330ff41fd8b84841317544d38e670e02026417283110a1a115c7729037207630ec07082990e722abc5e880c925d21ed407782af0562334410483a305f22114458841688af17544d38e6705ca1c5c2c480b526022a3c89184568b13269c2868311275a28b405685d51cce0b945e2858914b529a60e081b903f528b6059948d016d17561729039145a17541888079148e12cc77182a90d021c543798886948f03244ef8a4694b300b47784a2d85ca28b22eac5d514b122e607288b88bab0b9451683110baa299e4ef889e94cb0a847eb45d58baa29561728a2d207117564d380b50baa0c4403c87170a1a12cc77193ad04c202cc01f8a5505fe267252ad26d237a14ec0fb81ef0c0a073a33bc08914aa4c4a2eac9a7062201e42ea804301664eb4002808111421d6c21f45d5934e02d42ea82e50622104c33b82d305da4174811904901120bfc52a8fd50962131482b906b0dfa4894a2e85fd20c615c44ee46778baa0b9481b903d098e40ca2eac9a70baa1bcc188850d275a0e2479787148bab175418889a70a1a49b475382e5275a0e2433b903905a612c480d4a61800a02043768969128d297664b830c94b70fec5c14a458d021bcc5224a5985ca40e252bc315065231fa45cc03f105205f443b42e585d20b9445c911694ab022422781bb00ba127a528c183154929165228712949b0c9c65f4a4588260c043528a44948f52dc1864a458dae1e1c1364a438fea191a45cca311485226e4ef8714896b0e240b493ac8713010c0594311949a12d41c48a45062251f445c82d305da408c6f5889a91732914a3e84b507120c446e5903d05ae405444dc8751cd2197c32b86fb050a1b5a25aca45113628b444d8389148a40f416b9015138640d425a8489097640ca25aca45096a226e522832307121b4c45c93a911360b4c80f48b9948e22e21c4ca45149a51f444d82d305da408c734865f01120b1c6f5838906220c8c154831901ca0ed434dc2730c46063c9db4389948a2934a3e831106321e9c34d82d305da408c7348089058e197c1f2838905520c8a1c4cdeb0712188c139822127dd1a6e5268a45096b40f481b82d7202a12d434d48b991720b4c1758f5a8d37270c81a4677a0660b4c80b431580a21a6c14c80310cee0c52526c89b05a6291452693a9203d29365228a4c9137291481c46c384e60aa218ac89b0d860c549414a45934e290c9d482e905ca445a521c2d105ca426251fc3b528a928a6028869b1a850c465218a3f14520ba418893a9222d0c4617382e9147e28a47d0831114a20a94191431194520b9c1748fa1148a28fc9d3800f209e3e5476682af1f3e11ec1884a538d02378a528c6a500f24e9c3798681002e0244164867123221f3c1f44a45948a290a523cde328f9291651f8a2905d20b9c19182af0da629149d482e9222d29166f18fa0869339a4044865f06920b1a51fca3f148728a481c4a3f94520b4484c4a35a8ca1b5a514c2d305ca28a480f4a33831202ca514ca2914631bcc44f4a2d85da41a21a4c079004e09cc0c9834907c928a617682e520d1269e82089a6944b104411080ad0156038c4038063031a07ea080c101004d288e9de9172943b2a341d48a9c8b9306542e44a1b932e17124b9c10502bd1ef682d89730f790e7e334839f0d421b5a181c78b0605285e64b840c832f065c509c193004d283e790846f220d283631d863903da5072504c5811331280e30f93b694031494337411d8442032408e80e6939307bc995499f882205440fd4989878e089c0a8817892af088429b4913824604bc1e548ed844a03240fd48d9876e4d0a45fc2bf032e4cf48de48898d160052187c3cb061d21de02e805903f521ce0fb923d23321c9427f429388f60a4c327429b80a60a6c23a8165005a01ca1f0c3e103f509f6284827c90df3a2ca2a83bd23c921b604881fa90cb213ca868c2c909f1c2caac4839a5ee0e0c05a4831876a2362414c0e5093d1fbe60d8eea8f5b2b2c3bc42518b0e0942005c00b13911e26005899e8d4f) (q (ReplayFast.packedGroup 6 0x97c03c8249144e289413093ad11ce0bfc45f8719031a049c16686fb0cce104c042822114fa477408e811b0ed22934294884e91a7234c7a74a4d84be01e40c682ff04c2104c04282210f920474085811b2a520ce43018529149929f612f8079031a0bfc9d6825d04c2104ca468221132a1f2408e87992a5218cc1004a619c3214a2512c079041209245138247155201e41048a61010a228c974926d21060cc40428ea4914708241248de28ff322948418e5c81d332b47c8408581d20214191431583de4d22074c20901d2021418a8651951201e4064830d000a228405c800f26622c1c07a4315810a08245e5928d0082492c920865701d21944734831485af0b5c84d4651800a1fe41864085810a03a41048079048e194458586d50102228c18c822114fa23da451c0791146049c4cd46518412091c0748add158e2c2c36a80811576021458180e900f2194420780571626121c5128ae921892c4e0428abb160601e43288b0b01d21b54040840f00ae08845638209048e03bc46a845b15d22c0c8624ae9864e416a563c209048e03a45638addaa8e0c62563c2ed05a62c2c36a8081160603a42078415211e4ea487b46439cd21bec3214abb86ee082253bc7a70f9123de5839494914701e4186899b03de4f32321c8e727e20b1a18ac0e908d2190c574854706fa0c5484d82d72235190e16982ed20e242e47838315214d0216074820916160a8c36686d5010a0c6418b826f81020c340688309011a07bc1048079048e21fc4738abb08b60ca409e408581d22c2c36a8081081e1b341048687048e2b1c04280eb091209bc2c1837b9386378c53b426f841209bc4e18de3003502161048b0b048e03a436a8081081e0a8c13a808506f64fb427045479e4e0b5c77c44e1a22e0b5c84c437da12a0b5c882437b961608241238ac70d9a4fb4137c26f07d61f4c30242599e9e095646990f6810b2b1c074846925c24ea405b8c7b09661c5c56e826f010a1214478907716263c840288255114623dc886910b09c2441a042c4b301d241dc1898f2100a231ec06c8469010a121c12a88a310ce01c4018910084ab37dc12a90c306f60df41a790ba810b021406c84692596015c8808051006201c443088bd04b20c9c3218c7d16ce151c49a4b1385fa4262573c30d133607f4046930b0599295e79382ef1d990c5e0208ae6862b295c18b8314961703a41568b0386da0822574d06f05ae41f256bcf6f05de41f256ac08907ca0b1a565c2eb1ef52b1e63b8b0695530c344cd81f706122aa437383451c1529863958a6084df0c9c5ba40e9841203a4137829f15112b168e2801a958701e40fb81ef12da072a554c68d282d09be13780e915112a0e3568aa88d370ddc20c426f84de03a418c426f84de1a6c5618a8304de1a6c7cd8ac385da2af61758fc691df1dbc58748bf917e269c473469b84be09741308209053a09bc0748abd0412091c124807909661c5438b80150de607bc06680d50d3621fc29d832928e21aec4778b36957b097c12e82610412091c124829d04de03a403c87150cce1bcc00a869b03de033443f83290ede2c3c24a4abb9576239a09ec13d05da0bac7c9469b8d360b4c1758f72957736a44d3c193134d2ae619390a491a705947ff43298f7a0ca453747a5a18a187e5578f208a9b093c090854d072a1d44338426f841203a418c804100f2296c3d240e98412187c0748687053e4ac435280b917964904006885f04de3f5c52a871d17e60d268f68a76827b3e0c17790c681d303a419183490c3e2a84104813d0d260d2430f87150de6160e84c82d51f3504f607483490c3e04f45f989c314ed04f610483490b0614bc34687150de61bc409e8b0700f2091c55c80e7018a234a55cc07903de025c469c83111671e5c55b413d8c3e0d24104829d0b061a3438a86f30d362c1c38b865f096603a4299824f0242188c1398221044a003400c8057027a1dbc523413d84121a3434d8079027a2ae43ff846b0ed20b547ce8199145d1a6e7c182d521150d26074832301d2160c104804101ca187c14e88d3161e0f4c3b78291222e0b5c193869b04c60d2484c469b849e04843de88b3011239a4163865f0d352ae677c81651fb1234e2c18209053a0394020852f049e048403c88d304c627cc55bd2c30921279e18983b113cd27ce3cb815d03122332469c0e90b135154248458381d208242c4858301d516265e58e8b091d160e104804101d2187c127812100f20a7441687a70b1212545018b0f0692234c3b783d3212e22cc02b8a47231a099442a8ab728d627cc2c14ab7808202fc55b818904520ec43704ab7849220c43388821104e1bfa557c1651fcd03a630f820901d22954550cf9b15070bbc88b4a7984122f2c52a8a77a22e0bbc7cc40e98192093c0908079008203a4020807914b6523438c461f84120bb4175861f0d0e0a7c95886a501724904006826f1fae29541dc84151f25187e1048a790c3e2a0c17682eb0646217c76c829d06ee0bb41758f931eb2410c53b4a838c3e29e417582d304121a3438a86f306460a7420a8f7294fb049c48ec8d501cd187e53c83230c3e03940718a7905da0b4c127812104120a7453e891d01562a840fa81b3031e4a642c88a8300ad2a86104804105da0b4c127812100f207ec43b871b029a201c1a480570be62a0e7838bf71165) (ReplayFast.packedGroup 6 0x1e5c10087fd208e0ba4236cf4f228211ec8c040ed8f2a3b8c2368a2b011202dc021852f09221e54076805a88db03a402d84070f2a022405b8043155228ac8f684951371092e02d84e501121e5477180c90826092c4238aa514b9092e3ca805b145609c432f8de881d3298402d840d07be0afc16087951dc6032417682fb003e104c07580e710be08a4074871d010228ac426813104021ab43cb824b2aaa386455d91a3179611b2125c52f238a468c5e5824b12ca156401340e98f2a3b8c0648a6100b6103416082ed05f6007c4af80e91f622b0418640e980b6468c1b8836517961244aaa8a3b1e6603a455d81651831257e77180eb0792257c5d78bcb01d20e04aaa852f2389298602d840d07be0f7415f82c107b21e5477180c9082602dc9db8043157a2b1c07281fb14c21e341dc839b04d221fa530c15d0f2a3b8c209808114560e5c100884d0a662984aaa4ac78f2a3b8c0648413105a2aa43da871d010221341008797092a3d0a55ec7951dc6032417d801f157a0c345158ac18e560c7a55ec7951f6214a44c2955493fb1e341dc89fc95770b9c177852917964614a6d91ca955f211c3104aa99cba123caaa46ad85f6007c2098201061a172c3568270954b107c13840ed9f6203b49614aa19ec60b5480c488b91160b441a495651d8d0d9e1b88367055d22a61e081708f2722a43c98670947b28f476a4a7d9f6e3b52074c0e905de43ea53cc04128ed299e29c870e94af1d644504a5582164a1216bcab905ae24ca526ca4d1f6e3b2a528cf8d149b0bbc87b4a3b8a5205fa512c3dd036e1032192c325064e2b32507d08f05aa3e324dac6a708c51e56104879186e6016a137c08104dd172e3ca87910ce106560ca85ca91db147c47649a78df20802476c5212a79158e174856913ba158c19c48bf85d226d21e7c327079d228e87b82e9205921fe17d801f0fcb0b0418f46e78cce1e62328c7ab0f62080230fc04314590f561ea91fd0c5d14de373830889c31bcc33843d5a4da462c29e87e486f700740af4349a0420b547b5427f84fe3da416a901e85db016c175c8010e2d0b5e02d83ef064a0c9c52842d380b60fbc192832710d62a92116c40723d90826157836900b5021651d8ec880cf283c880405b87aa019c104805b0d0e490404286db0d4a194202dc20900ce016c1758bcb045a295c1a482d6845b08240428067045a4e245e592410caa001416b837b061908b602d820900ce2f2c04280792aaa3b8c61d852905b229e40728a6680b708b49c482eb0412019c5e5808505ae0b4c29492410caa001402d830c845b019c04295551dc60324176841305d608240338bcb00f20b4c2948041248208b40308fb10cae02243748807004e064c0fd80e513690f56033832285d7019c175832286f7016c29442eb8412019c52a8ee285af019c042955485a70bb41758fad1db211ec7e5426f9bc60c22116c2d705a60bb47f1413d88260534476411d829a4d0a033c37b0632082408e82a31146138409e8bf306f60a7c12380790c3e09bc51288a30412047414f84e100f2091c151837b17e604f430f853715ae08b452b8051010a2a3c9c482fb04ea0c344cd81ef011a034402d80f3134e21fc45f91ed1572107434e806707aa3e6c03d910a8c3f197c34f86cb15ce0c34194817183de07f448981708a6f082408e82a31146138420a813c89c30dec18c837b0412047414f82472a8d0df639388a113fe0b321bdc8a3041204741518249149a0df409e841506f62fca1beca4d1146082408e82a3048e0df429b84e101ca23c41048079138602241638943218a015c30f8f271e3212ec78e461f955e0d7c0be83e48a6f0df445184e1041204743d3882d06fa29341518ad506be410c862861f00ad0df653e82ed05a6228c85b80e501c6047447882ed010a293463688a30412091c04482c7016e14dc0c7837d00be0dfa53ec209010a0cc41768085149a31b445189b4949b082408e829f144f01e452d840e944b1c9c18f48bfa2120bbc7cb48a3841204740428249109f1c5438b865f0ed2357a2c1c0ef040631d206bc08d01ad04762c1811d109e2a821bdc08504120cc41bd484f8b060bb408e8abc8b0704744518583023a0b4c4518aca8c87087c0e5454798d20e9c582437d8112190a16bc54706fa293423d82d686a713a491e411d909e04741048249010a2b0208ec8bf05da0b4c08e8209048e0924042884f144a477415683531fc602241638ad5031e02da512c84f05a604740428e6727523c0485a847b214527ce00081fa917f0474551884f04120a7408e82470492021403c89f3049e04848ee80e5117e14a24f9c209109e0474042872506623972392c29d0492515470c908300c247943cb89090e4a43f41a088e6917f515470c806113e5213e08e808518d90476104808506620824042811d109e01e41248a27081e0c34184808d2712289429c81af1c41213e03c8249144e103c1238da1133504761048085066204721a4ca4d05de3e7c23d8f94823b289408e8209109e2fcc17f826104be22fc1a44a4da23611ec882484f810a082419880850412289408e8bf305fe098412f88bf05da0bac76c8fcb109e3eb423d8a8e909f3f2c76c80e704422db423d83311f59047610480790492289c9d68247023a4ba4059411d841201e41248a27275a091c0598209048e)))) (q (q (ReplayFast.packedGroup 6 0x24604882cc85f320b40b941b793be2b4a081c03f02ed00162f980c90826015c28a80e900b6040c11080ab036e02b417c830d202200141be41038be6040c4ef8ad301d1040e2f980c900ae03a492193b7243a03a402d84e50112040c3528c3304e21b6455787f08db303a434186d882070c34895810314550be6352887705f11c9600285b08be7015c19141ff8002080205dc8d52595021e41e88331a45015e02b83c100ae331402b83c10176015c112805b0be600fc0e18371054a093c09081ff04be032424f820525d2009c00288a1142e021c93141ff80ae016c07485f306e20a9435281fe8be705dc02b45898d4a188a277d04b05a2262a0ffc9ed044a484c92d82a503fe188a1ecc37102ed0bae76a8b231f5d05fe3a8871480af016c175805682fb1a0451a405780ae05f4074817f23450c4e0b28efa82ff032414f9389081e237436a808082fb015c8d180570ff5040e395887e80af03a41ec86d500ae032402d84ef0452212c9678bcd039231ec9db83dd062605fc1e1805b01d2072463d93b707ba1b2c36a8413054a096412e803f02fa17cc081830289df03a41ec86d500ae104c277853524da4e24396878889df03a41ec86d5289a1b2c02b80bb291a31ec9db83dd0e4a05fc1e1948d04b200fc3828a2d0586061a1eec29f2996239a1ecc0570102103c12e80e905420a7c52388a286a312e48b542e98d061b5a02bc0e90f22015c36a8c6d05d2212c189c0e9289a016c3f992cf179a37d40e493b685d303a402b86d518da1e4407486d5289a1b2c02d87250fe6000490e80e50a6a13bc2729435050a0f741ec82a510de08b202bc79100ae0ba41da832700b60fbca4d831306a11566a82951e85d303a402d82a50d4a0ba42ac88f10a6614c463690830fe51566114824f02421e9c4168839255a188c0e4881b0ffa28141ce42e9849e0484040921d0ab2038c45c82598fde0ba412c4559a43a270c2ac8a23017e141c28f858891170c0415247fb80b60d9402b82ef85de29423f9d4f705d20dfa3f8c87f08191f4e3e787d30c291e56351907a8e5f288c52582e922ae11cc7a74725917e2f122a5c8c10a95046e000811a86f720841bd42ef86e2082653e820905de3ffa386d0d71e2e11bc86f46ad8ea21c4a2c4c31318dd1566193953487bf02ac4ca437b8dfe172a1b3c7d52ac10d464358c668693062405b42ed802e0dea125d2c504e5080e8f28e1883e307c410180e6845b002c232419d853a06240ce40e9849608b419880e8841329f40b282ef1e9d03a60748209064508b611680e9049631b4191805b06a20ed415691e504c609942328528845b092c1a4833101d22a8c1768b0706460aa41258c6d28aa08b416489c3055e0f0c040850111b90d260748323049631b41a4805b0a5251545b9434981d20d2415442ed84960bb4198805b05da0104a84836708220bb4074824b18da2a8c191805b07be0a740ae85291c322dca1efc36705da03a41258c6d064639741da872505590d9e176824b0662016c17680e90646092c636836716e50bb6074832305520abc1258c6d076a03a4a2a85291cce0bb4929436781d20d26a2a852885db39a4021865708750b9e040884d04010b5620f8622849703a4191824b076a1e44157424b80b603a4191836715460b5412582ed055e4cb41738b0f0ede291c50742e781d20c8c17382ed85aa092c02d836504fd0b9e2c482ac85ab016c1b980e906460aa41258aa3055e0b5490e824f024208d4074805b0fe21fec20f82e704e61c340068017018e08840db8a8085cf093c0908391077a020410042d584961c5c90e42c989be07bc173424b85da092c074805b0112101c163429d81ca038c0fd424b81d20c8c16491e305aa03a4191829d05922a8c02d834901d614bc42f824b06a20d9c124824723ca410c9618057092210fc2b58a51064e279a16ac0e900b60c8c16482d5069302241638349008242321a4c3b5055d0b2616482ed80b60dcc16a42e7a7ee197c31142d58496468a164c0e90646016c1648b7305510b260748e690cbe016c512943f154609cc02e8a02849703a4191805b0de64e9ca1c82c9002e0f7c6f187170caa1a3400287fb05520abc100839104e508b644582e705aa0d2455084751dc104f60f78913237103a6074879505f6007c7718a5b25d103b605682f881d31e5477180c901d24c5c3ca8ee301d2089402d8089027a02dc9db8043007e08b48dc80ec845b1e5477182250192104c02d938910ae0c3448c89e30a521cbcaaa413d85f6007c0db80ad027903b63ca8fb1011202dc021852909225552074c7951dc60324074947b011203a407687951dc60324558805a81db02243ca8ee301d202b417d801f0442104c064805b036e07ec40393930cbe2aaa074c0ed01d21e5477180c900b6092c4fe82ed11ba4e247d8822d23750bb607680e905da1e5477180c9192e0c342ac8bcb234515667d8849084971e5477180c901da03a4176805b010228ac4af813104d2092c2ac88dd080e0d641b291ed23ca11948dd45598f2a092c5e582ed01da257c0408a2b1dc603ac074841300b614bc8e289650fe61ff44598200849703b417691a281db03a417d801f00b613949db824b01da2abc0028a5681db1e5407493b7011202dc0208043049628ac040805b09ca0bb4209840723da03b4aaa85291c32) (q (ReplayFast.packedGroup 6 0x269a201c55d080526f60368a048eb344d44de91608a7b145403681d725d2277ca0b8759114214f2507c07904d91d963b2826c8ca31bec37b86509337266c5494a05a5d2075a2d3c5a30b4e15ec40d92ce94073ef48ae84c122dd226e44d81d693db466c7c249e7800a2ee24f1c1ef0a0127260eb8ac525d126560d78994937b12f47df49b9863637224cecfc303423fea1d2d26d23da29ca1acc3a506b116c63b685b09123197c32b86da85871e34334889105863a2a4cdcc410a56310a4cacdc9063651824c5cff71f7a06848864981938646924afc1f7237914f6423853c92b31a0436d865f15a50a5e14b8c4892272284186417f8d121fd40bf49098b9620e246cc1ed039519de26f867691130a34444482981c620a200ac28d00292346146899c919b001464648c18d5646c2164c2ff059122fe41f9370916b01e44de47558eaa266a443c79712111f3e14688868e4f1f3c39340879076021a459c15111b1199602f8664851b0a3403e46598b6e15ec32b84af003a19642b34329849e0ca2454c83b27e9192e209864a84a70014129439388220e4a390c0390e41228e1fc88d0912322d4466406d800a01b2438d0d121c612c4874486fa1d2215e7c684b721c516d62da91411f8e13248b9436586ca33d23c8c791098e26023c8d0e7096243b2265c4cb0f21158e3a685628ff70e7445a880689971fec26284cb21ad20e645a89588fe7436c78980530fe51ff6a268331055d1fee87690cd09a243aa3f9d0f721a23c4c81690db0cfa11bc4c147f1a05a256c8684793897643923c8d0f921a6131c8754109821207ea3c3c07911a91cbe7c784b721c91cae1078a71135e1e045e34727868e0f9a08ec6670df604741004725a2fa41948a980091e950fde08583f68db30004142466187de21aa2f9c5f315f109be13783048be70ec462d45c78f26080220fcecf18a1106657c8419083d16265aa8c311f8230aa2b1c74b021d155611291b88a7b1e1c3f482008127024c255450d815602b401344efa8363102145cf13051640b2238c3ff0f750e961d683a515d5107e20f84711dbd13965b083ff18c512d61f98c2088e7000410344718a0e2bc220fc5e715fd106657f83f515d90f769018c5c87b3049c09a802687ab2bfc1ff8ace879f30c41ff8b54878f3c8488a847d22190ebe0978123004d0d961d783ad15f90bbe0c682ee86b32b841d38bac8653048420f409783ea025c40341cf80f221c40e7432589623ee218bc5e90bc22d2217bc6470ef10bc61b49522850f0a1c51442df85ee171c16f82f120450bbe0cb840c85cf1954330877885af3bd416b915b08fa3ce216bc47108e63d4a081c10312850b4638d8807023903a61fd80e885470b1c176859084ff1dbc4cc426fa1064e3a0c2cf4f230241a40c29156841304cc78f411d8d421e62074c3f107fa2de202dc3fd07e2329202bc78b02bd00160028a890b12082407480570d02016c15083c704dd016e2c4820900ae0014074805b054609fc36a8a8f023a0f5414f837113920c1a08ec0e90daa1624936820900ae1a04002805b2956047425a85390c5e0a948c5908309dd09fe2c482a30412020445491bc841303a413f86d501020b44002805b15462ae415191bd06120334150825d0652404c717820884ff0a8c07480570d020014551827f0542143213fc00515460a8c9368a8f05a20a94841926d01d2015c340800504fe12d453342d386120c62168c2a300ae03a414f86810a1a1622151c05714a603a212cc14528924fa2104d08f05a21fba02bc057000a3b8a0e1c0d51e8614fc9d5405780ae468c1048259078e0f6402d405780b6082412c84190386015a08ec07d053e010418b94cb0239096610483c304b20a8c8d14259800a2ae402d80e9041200142c482a30d9601f412c8e2f03864eb435b8727030d0a8e00282a305a62ae2151c58900b603a414f938904120dc436a8005062e072455c8005280614f48c5888c84130a8c1e082090546016c1ec91a28413082415182270102162400280e900b64eb4717817303fa0c34150817685470a8c0028ab923460b4e02d836505dd0a8e02d8005010216249d68e2f041203a415182d305420c349c4830903de07f4068805b09ca001407482d705ce121c8e28da1016a52ac564929d1036169c47880050ac6411a173c00500b652ac31d42d7800a03a46fa8a8f0fe623c439742d3800a096455c42a3853e010416b420981d2082415191a30b120204074820905420c3406681fd03de016c0028e2f02e603a40028209054624cc55c83b5000a0b4a16bd4770611082616b820923450b5e0408589000a016c16b93ad1c5e05da16bc2090b120a94002824f04ba0b5a104c0e900b60dc42c48081053e0c344e480051572082400283cf126603a402d837101020a7c18689c915720334184906d01a207f442b841300fa0fbc020831707ba0d64202840b08b6043c37482e7109a0c9419486490cbe465c3cc855513b9162600283188413082452643238dfe19c20dbc5890549015e05a800581d2015c00281b7064507c63408fd71455001636c800500ae03a402d80eb10be07c42f980c90e4a122429791a300360d949258359238a2244006849b06151c9600285f30192015c0748725061a1a945e186da8db303a402b86df0afe020400280eb091214bc2f9902f0035) (ReplayFast.packedGroup 6 0x32843c28d148e63328c71546a98e7e1aa20dec173036b06f40da81fa896f44b425b8faa8743172c1d04199947206622e3c81b0b8d1c762ec85ef173d1b6e4548f7e8b8f208441385c68d9f2084413882b0b8d189637c91a68c1702d409a81bb1465076e0e081b903b517364cb85cc85570aac0044189aac606221eec3dd07fa0fec5d244a38946182a046c08d10d90d9e1b389c324a9117e1fd8624866b117c230865f06690f3e8f48f8c85330a641e746c198062db45388c2e8d7300145ea46b5874e3242278cf1309e24342354c4ed03f51a6654b8afe8d2f2b3c334c3a716a116c62d88af88c8b20dc9b5462587fa2b7a2d8c3a7181916764fd8aee8b131bd49124575812a265229ec2a5001113c623790da89030ab4004409f813e28ba04bc39b0732172c0fe86f1012d113e227848109a6135487c44819f2613447c743e192e60f820c4c481031213443c94481a1ae43e425c90e68437086c1088a6a88f30104ab14189a1a612fc86540b1831202c2227d0d721a6135c7c2430b8c8e287a121c0e11199090619890d084631a149044003800609020d8c79121ae390486641638ffe1c5a004c1b10012212c23c81631dc628ac96741b1800a08c40b18bcb1dda11e40048bbf0362496c0bb806f044e267c5d683a910a207520d8c23102c62f2c776800508f20d9450941638462090c0d88009044e05e40a7806f24b6267ca198ee3144a058c18541b1801200140d8884b0c8a50c493387b706b21e2c7718bcd0c4a28545dc41b1800a0d940d842438462002424084948463002423c86df0b6208c492d806f044e05e44cf814f204a13c2118c47911221b7c0028ee304860d643e18231063d090e00484790dbe3b8c29e85310b6228940eb8243089e4ba229ec0090dbe28dc771452ba9322ef223cc00908f212062998ee288f3002477187b503ad114605380a314fd113e3548788875b1a1421f42dd8b3a2952161d2b7052f212438b42958c1a47d2145c30b144908fe09580b483e308dc103831e801307c4004925b1dc6484c11281510c96075a0f8c0091dc6058e11b806f02ee4c5c909803f029b02240a64119846e00fc044943f029a113a037c1ef249d013e351822c8013001403780090eda1dbc3b481f117762b845de8bb51782210410b85e3215224f447e804f14ce3b8c11f827f1762085c2948441023205942404119976210b439e404f8ede2ed45708769177a1db43cd8ee3047e0d6402782dd1796293424a8a510921013e2348217178242a449c8907127a248449485e3177a2104027842b0e7a15d4088811902ca058c2a087ef1e9a479c9a58bb70d321a5c2cb404f81b211a45e08bbd092a1244281852f08821c5c5d987090e3e139c8348f4f009e24ba11fc00121ea14f48fb41f1801201bc3b4876d000a3bb414b8bcb24820dcc1b0837703e234841ac849b05ba07d40f68e19039614a41d68aee83e3002403782970eda3bb405c800d17961254248898505ba4b0c2978ee2801301bc002836510a234845df8a1303e200245e5924111362762004c00500de0d946908bbf1e26284c0f88bbb177a0cbc87a86c115c2085c816800921b608fc241851f21d108fe789832f205a24bc02790f50012210486884950526147c29785e117661cc49cd41f1800a2ef45708bbb00de2a1c7bf893d127224a448381f117961244220940d110a2edc2298bb283e300145dd8bbd150e3dfc49e896b0a5643a45708f1300ca01bc87a86b90d6a11a4420902d047e223c8db81f10906436c9e9845083e300145dd8bbd150e3dfc49e89290a5643a4570806f09221104a06853b08a62eda0d8cf1321ea434423d86be80df01bc0008a5703e201be0378ee303621a1c36d82318d4a28920d8c06f1dc61b7c000800505122ef418e8bab00da28943c492e880df01bc24481b124863b8c297806d139106c6037848709121acc0028289137e2eec5708bbd1dc6036429787f317660834036870917820d941ac898f155d01be234800500de2f2c2428289137e3b8c06c8231149606c47a090592296014c4664231977a1a145e5823108f2291c530406f80de490c2da406f891a00140378289137e2b841458ee301d620b41ac866910aa1c740308e8b0d9e4e0c16181b1007e2232145c00506ca01ba144c28b05120a5414543ad875a1622533cbb1177614945de4a619e8241648b98c1f2109224e9348b0c88fb1834338425b84b631aa23cc6851fad11de44984791e9a11dc796447988fa11e489f4a5d8976459a397c72f21d5296e2e5839a94af1a0c3d487af0ed21ab2103c6f70df6081a529c105069d294629792c2840b08148aa4a4d86c20302525c7292419291e5dd8503036214ac9068a86947714bc7c54a3580ea28b629780be94571a3c2c3843685130a247754a13977e2ec436086df21e925ee38594928faf0f9c1f482bf14251a9e7f68ff90ada3fea285c6a708c91326291850a85c725ec100419983322e4a16fc2e305bd0c9626483248d4f1f5c35348d983ea2362514d1bf2585289651381d6944700041024a17880a001a1bdc82706f528162838c388213009c082c105021105fe0bf87168c8b212c32249ed8f961832331d19b0cc627b425c8f888d7f2ec461786bf18591c4e34487510fd21c4a0fcd45d0cce07e24fbc6f5095d277e352840e934f1d9c4fb46f58dea))) (q (ReplayFast.packedGroup 6 0x1b9600286e518b11c4e11480cb0a6203ba385c68508751afe25f91288cbb19745aa469381722c7428f8b1a8cbb14945af464b95aa063ca1a43498a0e0d222f6c00501722d7c5b08b51159e02145ae45c5985a147c615451b8a32146c62c405f80be057a1b5c00506d516fe05c93c48aab0c7462f43f18a6622da1e9cc2f1806060c57743c597fe0c74630436b8172300c6178c2b15de0214616434987a60fec1f88b6e85f317a42e2427d800a16fa0dfc005017206fa112c41d00a63c2a0ecc52f299106d60028554829b00140368c43081e0762091c5990d561d3c3cc40b9824602e405580ad044a04ac03c89ce824702e40958cae81771e1c0da40b980f202e4075814d007e048c05d414d8172089417c40b98002053405c800902ee08940bc803f02a2496c13e81b700da1c6213ec0b906ee05da0b9c009022605da0a6ccc5017309f411280b9029a05b4023834901cd053605c827d078208940b9925f03ae0bec00f8151044a4c5c3258043029902e605c827d2612038c95a865d0d7d09f61e290070d26038c1e283c1044a0dac13e8531276e1c2c112941108c214a400289a5176109f6349822504fa05b42f6427d87820f14349836b0746140c112941102e605449578a251c32269413e8529168d0dae112823306d601044e7808913791a4e1e082250b290f161e08693078a13dc1db86bf276e4094512470b82da176c0fd46bf844a1fca349c3c109220edc7d88a24836f06dc15745ed807e0d222dfd00916bd15560ec8c4289df434c3af8fe089cb1c2c7e443f38bda13ba1e9cb5707e6305a01ec0530079008e60a8c251806309c0118c28825b034444840b9817204b496685bf11690a2e4d98ba0817304cc2aa80b884e3258c89f414fa3860a2a05cd35b00f2139411283c1029e010405c836b139e195400b82711449053e0a783c107a613949db898514491776000834887a70f042ee814f0ad60f148038775144a3ec42948299000a0f4a2eec1330b7f0da40bb435189a20d42049c5bf012513960998cae87a7232c35f87ee8767208440c8712829f0ecc021814f0d260f4c05c414f829e00241d98225029e05e441688f1055d0ece112814f07650ff627283fd07f62ea20a7c133029d17162ee8c50859b50248f682cd0fa21712393c4d7098245aa13ec7bb04f90a2e393867084fb2f3c5f28b4b17c61af4395414f829e0f041128173195e477432a82f31449053e1e0822502e6053c984925f133e1dc41458433044a05cc11b89cf0112217a087c27d140a3162069c1fd021e034a519c0b5038228ca509c6d5092905d603681750631234612e93888ddb01f4771836d0d121c5c3fa87e90ec22a8437688d106d20d5c18c8a4b14fd234638b836d1dc61d843ff87e90fea1a2403e8aa10cbe1bcc468898f0a75234618c8a1311a12a86550867106520aa250cca8d153a286453645eda83617b462e490f921e2bca50ccec915311d665e089d11775026e04d8758925f15bc867490580a624ba125c905049512de25b872492fb185c30d861d19bd244e0008646920b520c21f48b9865209ca185c001061521ee50a810e85ef000417b416f85ce511c2e640b182de00fc0b6812b016112de7a580db1f850c96482897c81af0bfc06b422b9432123204dc325096d019604d806504550df611b837c869738341a5443594e610d23fcc28d1225021e31380868807055c20142c983ee0b22080c2390201138611b84e081db0884076419d81ca067237bc4690ff1137e26f88b8823b1bdc08e41cf8442073a1bec37d10f52a0611a8a808a9b08e42a647ad8d061eb2235c68908d51f5e1a387d695472adc1564aa18d021b343384a97890e018a4bfd4a518c1123e366848f0d5e0aa228bc97f21622a6428b8c368437086c3164a8987e22dc253fc30d0a6e07dc8304a71831a0742187c25d061d29ae5af8a67865e29ea2eec5dd16b929860508a9294af378c4c749498de6252499d4a5191220c6c1d2459f8b3e07ea525c2a10929291e9c4831885a701b41694a3f953228e61978c58931f49b418c4927a37a0c6210dc2170435243e6208c071d923112291c92713851486291851f0a422a6a291ca990a46316241cc13104ce209c41c46cf90361b3a12dceed1fae096a2e5c5cb121d18ee1cd839910362b4227dc4f9099110d627c84fb00b210d22cbc781028e3a8c2cb46398b42168c40d8d708c1b448c4c7450980fa120c284853a862b18e418a863a8a3b000430645058a36141428e8ab49453000408544ff81a613fa3c9c79320b1288e424863e90db212496747f390be05cc091812f0fe51f3ea2a83cba4da21b2068cf4301a20354230434d8f9e0d341e5486d90da420c32a8e34942b15f4a234a1383de18f24fdc0e3278127263f487f50cf121ce0008a54882f13fc4398416932b249ca3043cb87960c1a4c7d1890a46147c55649739e06036c7be490da072323c88048fd9452123a476cfd112b63fb244dd389081e14e2448d26d1b9229ca442c3b91f6116ae180871c86970d2c28f85aa9107288c8aa471d947e3a2a0ccca390e3a0662436d26d21061f3c7918306899323b4264485583ee07bc0e5482b879646f23f9c8d5262d1fbe81d8c8f2205142606985008993132455985092a79021e043883710823492069c0cf01a51e4e4ad91308f23220c29c473d921a) (q (ReplayFast.packedGroup 6 0x1b1438b4751831a001a356c0010d021ebc3d486cb0ea225a4356419787d2065c0fa81f7152d1e463c89163097245d24cec46f1345261614f8fd692f701b454792e90e5911462288a6104f925ce88084d5222d258e45a8fde92b31c3c15347078e0e167248fced10c251ad614f9242887b10f41d883a9161110f635a8b2888431dbc21e40f9884203e46bb48cb937247b2307c31b1f9e183a44fc4e9234d211e029869d0502361a41bc0e1153520c679081a11da920ae51889bc9053511424a46598a26547a0fcc6590af610fc007801103f11fbe8b484c30f863f123f2c24f121d1f0e8b484bb0f8644fa3ebc089240d03fe07f91548f8751148b484bf22f90b7631987f70c2503fe07f82dd1ac516fe2df80b9278d141e3e185068f23131c3c8460b8002182a08cc0b902311f2e0008828893f000424f40d786da0022067c0cf1fb5016602c80d681db08d4076425b84ea096a1efc22107bd1f1e0c78a1689bf038c26f445f846e29121d5c07914e109661d5825887ab117c1ea47c595c202e45434765845217d479f472d800a0a9a283c78d10610a2e145851f0a0e2e32163c4b30e2e4b2439682c7021d1d564f58ee88e5b1a2c4db80bf80ea02fa2b3c5a50b461aac231410ba89616dc333808f0ace4d0408546478d0e191a142c2850011155e2748ea685f30be413e4459a3ca15341824371a2863d44237915886bf02d418c8001036606ec093835f06e201f401f896d08b2127c036882a82b305641cc445990ee155c22c87548dc33f5c2bf8a5a8d2f163478f441fa5ce107a346c68913910fde378864c817723dc583885f0175072e11483f7259d024637480910395190e92f86428cd311a4244856b000a0a243f8459f8b3e080232ec10f064f02e43c783b1064d0f860878327864e1b82151c079054619740cb83e1123d08e62d28466821308e4a31809502111976176808c8c9315442fa940883b7281c0ed80b48b8f171c2d04647853e284229bc2a10a6d0c4e2348998851f0a3c189463f82e20c322f6c48906610fe60028739185900de3e083f9006d174e52e917e8b7b434487b84d121e511f6000847c882f105c8d3447d8fee1fac323847c800719f400145378d0a284216ec0fd0539069e00281a683f70b740fd4407855e00220d3c1d3034e09f21a6c72d237e37248de4121849e048411a876481671a3405981690a6d02ce05982471dc502ce3468de306990096346828d251a010438b8025079a1bcc04487cb080e13f42e980b289fb097c13087d70ce10096020868d004a36840b4882a80af188402b43f78b720fda208c24f271109f613e8acf017229aa13ecb5f14ce104427e85bd0c920584036827d081e093c12e87ee89fb16f427e8b550daa058413e93850d2e16f45af82e316c619245ae87170bce1c241e1876f0c2643e22dec95916bd13f65af895909fa0e8c0b0806d119609f434b8b610a171e349b944fd94d619245ae82e316c620dc5af85252a3a2514470821700da26c4465827d13e22d8420792e907ea09843f28b5285c70b8c535441388262aba208c649113d0b8e3248b5d05c62d5432e864916ba2d7c420951d127a231c1968b45119610445b044138f8a1f1c30a89fc882301b44d8827d08260324207825d04c22d443348145213a1d92171c64916be01b444f832d168a0b8c13e840f049e09742f642e396be0cb45a281610daa0b8c4fe869685c719245ae821716be2104318832d168a1b54423893d118e01b44d8827d082603242079385049e2d440a293fd213a0b8c5ad43db909618842088ed10a6213f431f920d0b7a386428585d107b60302324c27d14d62d7c3248959865a2d12324c64916b6051c0b0806d29c6103c12e8b55049e2d4434b878527fa23244968dfd0e262d5a324c95912c62d844b98a7b04fa0cdc42592cf08d21e2c03684130402289c8418f750b42055c32485b90afa159a4b9c32f16bd258e465895996aa2d7c13e832f29c629ea465cb5f0d7a2d7c41d806d04fa0cbc1968a7b168a103c127825d12ea2d4244fcb5d0a3e2d7a2a7c6f1113d12de00284b682cf085c2a78166845708ac24a48b7890e37d20a4c33b063a052219dc0b90676303a45ac1b5037e045c13e47f38a124eea3ccd137224e12fc899479189a22a9a284c50927f645023c3d24722e51bb61d180088a13134c2688fc684af1a8c2438256862f17d42a889a90c7a208485042fd805e298a141c67113da1ba2125c00104960a0c24486ec8507092c4ac824b078605f2125c24b1b421e1c3c886ed193e26dc021850884971e1c1b6835706d20a0c1da87910dda0aa424186890a761c5ca338a510eea092a141c7870d120dbc1b6835706d21c5c3ba87ff0fea1fa40e987910dda327c21f8201001a2a0c3cc82830fe600145dd8b45150e2eac18b8f7105fa25ca3accee70eb11e4629f87878f221bb438b84b328ce21243ff87868f231a2438b88490ffe295c3c840d383ee034a444c3c11dc51fce37989491ddd1fbe5678b5d16a23b245b0479990422a0c186853703ee0fa23c3c63d03de222418c40bd907a02f22c8c85f01ce03242c8452b92f614aa133c1d704ce44aa3b8c0430e311cae023870a858f08a461f41d185960b1c37d949c817708840e88127026a02ea2e2c005021d146e28d85c4834f1cac0d3899c8e573f9c7cd81a32225) (ReplayFast.packedGroup 6 0x6442968cc11412168a034c2790346173c926868f0c32186c30b8069086e33244ed8cc280d309e42e7924d03a6019634780650b463dd42c0840b288d019630d861712fa14bc687832f157d00ce03d83ed03461a3c30d86171d5a161c5158251161e20942418033001a003c0098ddf02de092424b826b03c604540348d1300ca24146e140698a5a17e4255406580f62044405861b0c2e019468983ef0fc60c9403441158b8e06a46d3406980d2186c30b890509b101966c5861b0c2e23643218dc10b462cb455f8cf91482344c08a80a30656019468787091acd09ae3ec87ff1006361497382df1259092630c861b0c2e09244018ecf25ce23642d18d068493187430c861b04d61de46d387490b8e36ec6d5824884d7187430c861b035209ac124860884d706a42fc81911b5617344be88211046499c3588a7307860ee4135416f904a004c0088a2b0906161c34782511b16187430b8971134207e42dd85f90bfe15940b7878b1eea07f446c82f106d2140461b86c516420bd44698e308347362c0d18483091210ec2b58581094234e46a88d57221e03ea250cdb71cde112e4cc88f510b23a7221dcd8b0346362c21d8b0f1bbe120c22588f9133239ba225c48922e23aca21dcb0f0912120c6b28d3f1aa2112c8f888f8849314b466e41a38d1e28ac21b843b1412004c1248db703463ab2124ca2b0d1e187430c861b0c2e2dec5c08b7d16fe246422e8279143501ee1248d8b00f6395c241869680f701ec8d78e4680f701ec124d1af094901ee8d784a10d0626cc47c88990e8a399403d8e490de2510432687e90fea01e428e871113261cc42758248936726646a54745a35e352c8d78d470e8912868d78e61089623e444c89b280f723cc480861d0c3201ec25084c10dc6193472d49b39cc23b043a2c3771b9d03ee22589991ac9020e3a280fb010526c637784729333187430d90c8925b186430b8c510bfe3172493c0b9009100ee018803b1a7124669e1881b062d24163848d0e91fb11346ad48b98b7207fa20fc41f131e3a9a20fc005016a186430b841e90b321642a4444d8c3a186c029846f08990d461a886bf2281174e2e9913c8ddb09d437644f3975e119444984691cbe121445c84f31e2e3c442678eca917340ac7ae84cf206113ce279890521bd13ce33e81f300a643642678f8688cb12244ec41bb88ca13cc0dd45d98bc2176462846e7a44a197c91286e70b11222e4328338911304ac0bb887781722222230c00b08c11fe630a9266850b1b5414246fd9d8a1242090c121056d1726013855d0b910ade0028c43065a2ed2090c0b9003e06d4002814d00da310c579824f04c2097412f92e90ff2301c518887711160adc61294e31882021462286d5024225a43c586fd03b223f215bc24f000a2bcc03682b7188a0c0409087ab1355222e4cc80b9000a2bcc62194e3188202143b48c4490ef00140a6825d180e093c05c8af3188621dc61282b7188a0f0c43b806d25d2053400280b915e6093c621825d180e309415b8c45060228c43fc89aa90ef0014623806d25d228c40a6825d180e02e43fc824f15e6310c06494e31882021462286d50786008c8cf947b08e209f240ec3df28f51fe660383a715e50fee5ac83fb15111e2641a930e8e071c241bf43078192097438183b51ba2103c18387f90d0e222a3a8c217190224f44b5883b27a51d0e10e92a48df70ca445c867111421bfa37ac06d124d027e5ea809f14dd1aa613084b482170aa438e82ae80030004085468d8002294a0e5c00103950a8e00082a28cf30004814459f8002167a328c0010d1902ee00080ba83f700040fd41db8002076a046c0010119171e00085c685070004141459180021642058c001016106f600081bc836f00040db4623800228ca14ac0010529181600086a88b1300042c444fd800229a2027c001009d07c600081f087c700044fb4105800204121efc00107bd0ece00083b285ab000432842cb80021bd2164c001141d05fe000817e823b000408e422d800208b20cec001033903b600080ec853b000414e426d800226d2126c00105a909260008a42840f000443b400b8002002a102c0010f110806000867883d7000431141d1800236520ddc0011231065e000826c8327000440e4103a74615446df40f5800206cc1ec81bb0015008e07a8023055d016e35385c102ca3f4a011c0f506c2022402081030a0e1d741bb8373055a0b240c9865f0df61bf445886f303a20b0412f8a79000208dc0c680f504421f241ef948d14aa1d442e78dbb27ba07641f885290046219402d9116832708dc1658261063d040e07a8089046e0b9c6d386e905960abc124824706e618141f184fd055903d60008009046e03d410386cb063d03d63d68a1f0e8e1d2434187411b4e002408182010002022411b86e901ea27fc3a181eb03ee064c10288c32562091c473824d032e4c42100c0010012287c3a387491b4e02241b986e90596222c4ff8201109a538c05a430180020c043c44103811202e405a821f046e040a07bc5eb04224cfc91a80f6896b409c3fc40e981d212d219bc0b91dc6382418c426f866e09ba43cd3fd119224b443c931d08ea4c0a25ac4b504f9247e3b7891e93532284974428580020a1207fc00101fd268e1d889ee933f1d843b9867084df0ef4137433589d20cd2362c001193e))))) (q (q (q (ReplayFast.packedGroup 6 0x6ae0af840b0442293c0d487690812049403c850d01de038c05c8267079106a61b78125081601e40d9822102be293c2868207001206061bb82a482d7002436a840682bf049405580ad00f203bc07184fd0c0e17fc9738c97100e1c6c3fb87eb12261da43b981ff05a21b9c46086fd13f504960af8125038e02ea092c12528f5057e20588f681df03bc075412588164652077c0ad01de1dd440a40ef82d6057ca4380c701de01e44de818107a204920c0c0ab015a12ac31285ff0b9208aa092c06d290e05ac4de815f018e07f40fb80ad024a01e446a80ab07b2158c0c081cf06e620043f6848f064506063ff8a4882d7521c06480ad00f205ac46a415fa90e0324056807911aa057c0b5d435068a24920afd487015a03bc06380c902be1c2c6fa800512b1057ea4380c701de057c23186af0abe26f20afd4211cba25ea077c22101dd0496110812501df032c0774125a5ce1712042ca6d02d624f4337862715360c6428b84110109027604e8125076a3b8a092c125022e082c0b0809d033e0e8c00283b50772050c0c085e50c56077c49d92330356057c4c3832d0d8d057e09283a3013a0ed40a1818103be082c2f28117077218ac49d92330356075c5128269072226f4518815e828700140a18bba82bf075c28a8117033e0e8c036836f0ec21dcc3388813058207fc5bb8b7516d61fdc2ac85e50e6a400a092c09d000a049405c800515f601b40df832d08521f12092c3b714d902761d18005013a057c0928ee3000a02e41968afa824b00141d1809d02be04940a1c32d18b104960028181028a0cb4607409d824a050c2f28005074606040a28c0f02c209d41e1809c8287045c105806d000a2a6460683c30dca050c62d4125800a04940d1ca9901722be2092c00507822bac2f2800515f6271c49e896b000a0f0c45f8afc813b00141078125013a2be43ef8aeb138e24f40b5c96b117d0276002806d022e02743728c5b181a050e207824f04b1027608b83a31082271c0c0811502d64c8449e81430282027405289d713a630444b5885310c619cc038415f8f8a2eec66d8bac824b0e8c0028a9914da2a1c0c08145076a2a3208ac8411dfa0602081c3510ba5037e7968f4b0ae63b72041c15f03b501a634189130ce100ee6188a9f00d62bfa019c10301063ae40198ead07da06a401d8069022a15f409280de822b0fb40d4803b00d204540d180df835200ec1f684870d460c0c06f41a381063ae41f681a9024b13a425d8e82822b00cc0418eb907da12ec08a40838066058c7564033835200cc1f6403b807639bc1f681251ab6068c08181af1c4e377c7768e9d051e36dc1b18e150152383c04141af8346377c3a58d5b020600c409281a31dda06bc7598ead08f615f408a84bb1d721a2470d879b01524d2c447869511fe13843758e04835f040c019c0330972134474185571d71049608183ed1ab6068c7598ddf035e3a7409281cc835f06bc0e6c36f1b6d06be149856b0ae63ab408a84bb02c63ae20d4c03b1cdd040e72b868f0205068e1b683731c76105471341258ae223a44b04103807600cc73783ed1cae03ee24191dc80f701e407a40698d061a8c6b4403b80d200ec03d84410a5203ec47c889910d2356c7598db705363554713836d1bbd01a61bb836f080e00ee03d8441007601a43a58103093212340d1812500f2175a0d1c4a91aa605ba092c6510fd211ca081c103027604920b7c5d70d06357c4d8867082771a0c427412580763ae2081c03b1d7201a4019854f1462058c1d98717083e187430c8617017214bc299897d19ce2c842a892fd027501a601d807b00d239447548d57089a23cc480854f1cfa1bac5188dfe807701ec1f681251cae19ec268856b020601a40b7803b086223948db844d1aae15f46b0416f8b161614750412580f6395c25d84d100d23a7408ac0331d5a0004741410380f6395c2378d5a80f71a3c03480331d8a160474e40698066150403494450d1e3ab48d791dd1b6e11a42b7844b1ab501a672b803300d215ac2b8856d07da36dc75681c5124e03fa034c0690a92020c6db83631c2901a648a88bb11f900ce0348ead0066134c6c5406982c600cc0348d8a80cb0c5c40d806480d3135475c403380d2395c0198d8b07da1a3c23484370b0e356c7568eb3098211d474182791cdd01a601984691cae01a434784370e16004c03d87b30f5e1ea43ad82cb0c2a002203dc03308d2395c3858013001e1a3c21b858714120cc4034807b0c36185c36b84a70d461a9425784ad0b8e06bca048981132a312c092853109da1bd203dc68f0de210dc0f189a70ca101a672b868f006611a46c5806900f6040c74688011dde251c3778473094d040e51584d71d0d01ee234869700f628ac2608dbc80f711a451583130ad616042608ea10a92245c48084c30dd63af493b8e0680d3395c347803308d21a5c6c58a2b066210dc504856b00d2130430c8dad1c6e375c3908e7c80d318646f28dbd1c7e1c8475040659032040a019ce5707da01ec30e86190c36185c34781a30066173c034811500ca332465a8cc314420acc0c8834300ea073422e89e280cb173c92681d30906019208ac1a3249a187430c861b044607340c88115090614b494e941d19b9045634786190c36330421b8a0912a24862034c1a30b9e493430c861b04f201a411181cd247a) (ReplayFast.packedGroup 6 0x81437a42518d06017435286d7285a3ddc8f3815c84931f0c80240658bea01920eac9df0dad05a60b4848904fd074e3bf8bfc82d3074c244816883a71a14478848903aa28ac1b481a683670f0c046416986621a14795407389121a1421b876702f900e601c82cf00e50576a2a83010f9d021e0438630812f1a240b481ab009a1c5c04b815d032b1a2438a86f102c600820aec487001214bc07280030902101c5519455008205742ee40978012013424886d50d121c5437886ef0cd61c5c2599467146202e40b181e3000606cc4c283771352091c3ba8361012e4edc0ca819903a5025e04b86b90cc506ce3fa8003092200243448169146202e43ba802101fe4edc4d482a51cfe06cc139404d8e2e0134118c775161d0136344848909061c5c026824b046226dc0b181e30006001458392df05f212da118c7751d89087e001871683c70b0c38b88490ffe18f451881e283ef1a0414b92b71bc6058c0fb42198daa02320fbc63d03c707bc37a41db8a7628c44c741d7826608c20e9c8b51ff5073e1bd839a839b001439b883682b7152c31b41438b4a16840ad88b6825704ac38b41318fea07fa08ad4350b2103b608b85e5022902367718a2503ae26f417f80b900da00240e68143079204c4134838f039e538c114871313ce420c04685950a5203b43b841cf9dc602e4004814306da28941e4838f039a0e8c0eb89bd05fe20ac00289a5177a244428181cf0eb2255c4c341cf800a3b8c0e6800906da26944158bbd1222140c0eb82fb01b2000c13e809d0eea04820a1cee30012075c17d8a25137a0bfc06c8005039e1654a3d80eb045209f4281809d02421d9c77181cf01d6074c0a184831796073441580d9134a14ac0c241439dc600245128885039e3b8c51281d7137a0bfc46e89e7000a51ec13e85950452050c2f481d317960bec06c80eb0a06002404e8121039a20ac44889a50e4a0ae42fd852a839f3b8c00489bd039e0b5437441cf9dc6075c03681db291a1dc40e741db9dc601b451281d7137a03940e984df0f8e1dc20e9cee3001228940e681d313ce221424841d39dc6002451281cd110a14a20e7c1cd000a11dc24a8bb8839b3b8c0048a250d4a48aa034c7a9059601a20e3c66703ea07f438d868d058a0faa0dec30504ca11620d9c6a50d02153209bcaf70cb62bd2094c221025201e428681d3026e0eaa0d7cb010a8d04b6096853880e31a6c0b54051a0e609d478982a500a201c443088bd1bee436c2428487035d01c62348071005a0ddc7ef41afa44221c20d5ca3125d106a676e92891e8d064622182b508fd06260ff899707c5057e20d841d224104d61599225020504ae00180b4824b1e443cc4083933a436a02cc38d072a0a92026c489080d007e17d801f114100ce0b680088007049402680030ffe2004019837703a6009418c403380b2020c019804d0de9020e02c800310021ffc02681fd0c16115a02cc04d00061ffc40091950dea000c40087ff03a60d8c001868910021fa43fa804d00fa24944a4805903fe1d8445040598de61a2441387470d521382019c0030d121fd4026807d27520f3437989250e9a138414182611a9d000e3ba8002805300cc8f5400380b201b4026840b26a6000c1da93730631000e0958769000a020c2058059009a2f540c8813506de115c0018027a2560c62001c40b00b204d41b784570ed200140958bd503224b9c026824f004e1bd48f68ecf000617648bf4003809a0164205813506de115c00186f4804f266c4874003800601643b4800502562f540c8815f23da13442e94003826a0a84205805906de115c1b68769000a04ac5ea819102be020c13a804d00fa1f640c481a90dea02248f694350dd2097c37180270052411c3f78735000506a62058457009a450c7f889dd0dea15bc8f6913b1d9e25c20c4c04d1b4104d63b4800502562f540c8815f010601642058761009a04d40208188826b2f540d48135031106a61bc8da1069d06460af8059124a0d5c2de415f81061dcc762408380b2102c9a987730ed204ac0e9919d000a0dbc1b18135073a2f5421f844e80b3020c3b4812b25ce0164002804d0a4201b43fb87eb03fe1dec2e782af05520e8c1da824f143224cc41f87a112de25043148a38810704ac03692e7009a08643b487eb0fee07fc3bd85cf009a4b9c0af40598256181c40180590ed22c3c1b6800506ee215402686f502ea36145ea838080b301343f5812b00da17fc3fb8da100b20c640dc81c101aa224446884fd0b3e017a02cc773009a3684503944500da1fdc3f581ff122617fc973812b043201f491f81910a76016493f837b0dfe1bec36784b50105016653c82a900b21bdc24a8a8e83231da43fb87eb03fe1dec2e7815f8d66001449992a5147d04ae205885d0256057c401821f11b221540de415f809a01241e0817682b314a4248872c829b1224157410182021fea092c04d1dc503be0fe8622809b03bc0af840b03521f240c8812500f20884527850d009a02b405c80d925ce00143ba814d0bb21da44b8881509de1bb41b28bd5035e098c1b08158829b05340da825f056d03be0af840b03521f240c8812500f20884527850d009a03bc056850301720364973836d0ed206ac13a83b50ee61dd421f8971000a06bc3f2814c835f3f3435385d9035e15c489e41afa2723d24217842d1305)) (q (ReplayFast.packedGroup 6 0x4c6036831915860c341278afb181e04369f491cf117d041e1e180bb126503ee9da843e81f300144bf40e1a8d21c2445440dd800a146a059c0050a41028e35186d681431fa409840838142028c13e40778cba4432039c0b90be62dac193910c80a302e435c402b816e0bb42ee402581722bec4718af0802b3c4c05990d101ba43dc00a84c721d1005605990d101ba43dc03b801521ea0094323802b0a4612ec871402b80da01dc00a90f5004a191c03980410166434400287e106122fbc23790db0056438c045956304ae02dc0728353001500ae06e90f701660542012c077016643440028073002a43d4428802b21ee009490f928d03ee1ad49d490e30daa1f84258805117fa2fe436d8bfa80571c040398077008202cc868881f097600acab190e280ef214400a90f500e60a2400280b301ba01dc79580b321a2037487b84c7010643a206ec01521ea0374874813b03ee025c0ed40dd8166434428184c510e20fdc87940b380e6005487a88f1016611a42428107002a43d4059848500e623c487480091322001442880dd21ee487c0fb82c700da13ea06ec01521ea02cc24290db00120a7c839869d00a601cc47890e901c209d439b85af04a6423c17d87bf286a07343d384f4816701cc3fe8008810701cc00a90f50976134487190f301162da416d847280ef434487b84690fe215ac40f84bb09a200ac07c90e280e7001403b902d1f1a005487a800904ea0f3c152807321ee03ec33e84c308ca05a487190d105b2020a039c01521ea3e34910871721c621bc0398ba280ef00147c6810d21d2037400a90f500ee43dc004829f01d62a6c0598a8a821b005487a85ed21a2005487a807721ee3e3491091f881f743a407581cc80ef3e3400a90f5131a17b426790e8802b005407d86b3080e01dc23d824080ef26ac0028c2c802b1acc00a810d027e438c359801501f643dc203807704f2434426a84791f1904fe07d90f70d6604fc20380770906054625d90d080ef03ec87b86b321b6124415d80771f1904fe3598015021b43a407d81cd21ed03ee35980fb21d2043409f8495136e215a09fc0fb21d21acc66983f8821b1acc07d8cd321d2001403683f9002a12540f18251071103ee08690d108f603ec3598005027e3e3401282a7002a0c6209fc851097a22b438a410d81f6013419840fb8d66101a07cd0f300021e742e0407790a2477407d8ec5002a436c2b5835f14f2014c7ef908f005a08bc1c480b500ee067c07c858121dd00ae00a8097091243dc868895d002a1224868809721ee19ec789848721b6014c0af852f08d2036426884bb21e6438c04991a7238a48fc14e86e3211e16dc01c822f21de41cc3f08281108e1a7485789352366151432940159e26036487a80091c3a00ac04b852f002a43dc07280e3055e0ab4020810d0922434455192c50d5e134425d881d21e6438c4588b690116024c8de8a80821b214407d8ec521b63bc4016858d1fbd00ae00482af092a2b8c7c6802b062243da015d0e9000a2b8c7c6849500da00ac001936328d603f6516810e80572b8c7c690f521d21ce4002849518c20dcca2290c50fba43ca00acf8d012e43dc00a84d521a1005687a8f130056036404b848321ee3bc486d401180221a0c00a8019204a09d4352866d01fa1b5c0ae84f112a903f600280150032409413a84690cda1fc4008c011075a03f400c90250d4a09cc336801d0eea1c5c24482750c3e13ca07ec6830d4a004421086d6802b15ac00c866d002200e411a8683002a158c3ae876105de230a00ac56b00220eb411a86830d4a006413988a1002a15ac81282750cda00e42e0810d01fa1b542798e7f143d03f634186a5046a1b5c0ae816f0f5e01a42398f750ac2259200acda101fa1a0c352801904e6032401c8235160e03ac2b180151352119418086d681fb0064812866d0d4a09cc09f86830ad608d407e8151021a1d2c4d48bf50045054609f85c081fb3f7c07e84ef0ebe24ba07ec0c901fa28a209fc56b00220eb207ec22118f500e601c80d7853e035a01cd1c703da00e43d7868301fa3f7c02e81fd03ea1a9411a806d04b207c448980e7135207ac0aa876f0a1a22d201cc6830d4a1b5c23491c70072121424481079e2640b486d90e900a6090a01cc6831fae09d435291c701fa04fc78980050d061b5c2348fdf007243443f8856b0b8215cc08b810712e2511c87985ff04f900e634186d7090e00142348fdf205a436c0298038827f1a0c7eb882d0d4a1b5c246827501fa471c0fe813f09e6132c0d894ab0dea0de43a69078827f05fc2598397118103f68e3800901fa05448e382350d6609d414f8005036e04fc0238485091220b40b384f3112601b438081e3153629b454c84ff041a2a420b3c1b7027e1224416805d03fa07b40b3413f80ba07f40f6813f093e075c41686f484a343f428b41d7827e06dc14f80fd02a201748e381fd03da08d40b386690a1a220a0b3c49f0de904fe0db86d5000a0a7c13a811102a2471c0fe81ed027e039c27981e302ce076c449416783c62a6c5368a9d153220ec2d68167098a43420dbc005053e09d48e381fd0d4a1cac4288f13205a434436b82510cfe436c4ce80d904b1054613391c70d4a0bcc14f81f503da05440db80b903fa01b48de867704d2117c0eb89d884d309d451884f284cf471c0bb425980da) (q (ReplayFast.packedGroup 6 0x3f63d986de81cf07fc0f89266800f001462f8933000e53aa064c6b308f6272a052c0070dc90216012808d010a0f0c4994085800a009401c83a3011a0f041da807f010e02140128005027e02f412793890a2d021e0028131151901fe002895315f500e60028a3e804b01b40468429081e093c043807f00720dac0128005000e000c13e826125d2036417d87750ee61d84090907901fa027201cc0b9010e01fc0028007000609f401c82fb29c62bbc617883f0eea0efc09040878ed2001a03fc00700da023404380c90006103c13092e9051a01fc05240c980da02340438007081e098423482e90452000c12f87b51af60fc43b88528810f11a40028007000609f4046806d081e098497480d9051a0bec01287750ee61d840908671013a0b042819383240101fe16a8968804b0234003806d085202e4002876917aa0052003c07f004a00e4046806d081e098412f824f085206ac0028691010e0a841b783690212039c1b5800701921e0c9f4883f20150326002827d18be318c62d83fd231a11c2003c0c9051a088440e948d28f602b40c6800703b104260468025000a01fc03684290d2200e4207825f049e0324146810d18be318c0848c5b14023f0449e827d118e20749fe8c4e82130234043806d081e11a4150826104be08a43da8d7b07e25084294408780da021a073c07f004a00e4046806d081e097c12792e9085202e4002822929c61ed43898d7b185e30b461883d30f96308c9f483ef053223240ee81e11851021e0468025000a01fc2148691002901fe012800501722bfc03f809900722bf43c18afb00da4ba4158808d081e097c12780c9085203641468bd501ce0f7ca468af50a064ff446488c51282259c08f8aef29c62be410e808681cf2bfc13e83d5041e23ac46d88df11ae231c44088cf27fa0e141eb8af503be2bb40d693570be2177c0d18af30c922bda03fc0c900da023421480b9000a039ca3d80eb17aa08a413e850308e22be2012c76f01720234002807f004a2be410e8afb15fe00e4036840f04be093c97480c9051a0bec09085e30b7e079c49d894b0ea62bb415f81090172001457f8af915f6207413e83d503d1042605c800515fe16fc57c85e315f608740f3893b12961d4c576893d118e24a457a813702961e144f4819b0faa0e1c2a08333059a0fa42028612804b0bec002808d00fe009409080b929c62bbc036840f04c2097c0d585bf085a28dc8a083f124c20ae2012c84b017250143b28bcd04fa0f5401240a58452103c13092e91af622c40f882ae80ff1dbc036808d25d2103c03f83c3040a044a03fc2fb024200e40a2808d00da10a40d580b9000a01fc052827d022e0424a71859d02a9042600283f304fa045c04686132006219407886d5108a4004969873506750296046806d019251ec056881504420324207825f051a51ec2868a29291a207417d812104c206ac44586d503b101fe17d8121085a01fc00283f308d20234036840f04be4ba4064828d014a088440e952928f603442119333015a44f408487d71195029600284690a36036413e8613013a253c587808d00da050203fc22908d201fc9998d7a80ff02341e182fb024210b4046803900da103c130824f25d210a40d5800503e21334138833b189a085443c90d480730234036840f04be4ba40648429035602e40028aeb181e01fc01c85b1045235ec24f80a51826054638488d2814b02340368429000a01fc05c80390b6208a46bd83a329c61ff406492e9081e097c24f8c0315d60bec00182e3112a02920a0c205055d00e6036808d0852001401c8c1100fe1054207826125d202e457582fb0ede1da443f8121182624ac600407f800a01b40468429007230443b4828d00da0234214840f25d209840028039182206cc60981f1063e0abc160837315ca300201cc06d011a10a400280b915d608541d88c0f051a01fc01c89ef11b625ac339407f800a01b4046842901722bac1d88c0f1076103c12f80c9051a300ca718c0d0282302451d881d180a09f4289807f02a21eea0a0c00500da02342148c0329c6303405c8aeb042a0ec4607883b0f021d442818739291a26bc222815104f900e6234808d00da103c12f92e9019210a40028141182200e40af827d07fe1da4609415f882a0234110947b093e05561e18fde80731054234800500da02342148c0f081e097c06481ab02a209f4001948d28f620742868c1301a2062c14e870900720ae20a0c41507de0014036808d0852300c607884301722bac207825f25d2032435e814102a209f4110947b103a143460480d1020a232c22385011809054605c8aeb07fe045c6098775180d0506002806d011a10a460786bd01722bac20a8843042a103c12f92e901920bec2228c09103a09f403f83ff0452304c6bd8895093e1dc4052c85b024101fe002806d011a10a4607840f049e1e6c606807f06d6149435e855880ff0014036808d0852303c4e980d904ea11a403f81e503be05049e88a3b180a144c32c871f26aa24e448392fb09ce25e424e80a5044901fe0028c0f0a3e16b2035c21300da0c6418681ef05a605143c1808d00f2000c4b680f908ae20cc30182a900fe1acc0358755151e0ccc3698da705ee463c048413f85ca02f2098c32f181d041e0028107076a0f0405d806d06322b0c186824f02620cbc536810d1519) (ReplayFast.packedGroup 6 0x28e8e880a3141905c601f90b28287212c3c58143039607fa09dc13106fd028609d8045011a0084518805102e204ec29a926d043e0ed41b680a1276e519c3614171811a008402880eb06da0aa41278e67146204ec1e183b50f9e39741b5413b8d121c5c4248a0b027505be583824d055104ee1258de30dea1c5c424935e81471a1424280a28257002c0dd4125a4b608b203ed2f709920492010c13b00a204ac09d86cd02c605bc36a829100a201f46b6899f0de200820b7c1630d061c5c40081618eea3b1495a81a6828f105c092413d887a02e44ee412d8e12011a088c0970fdd039e00285070292059a061c7cd0fa21fe204bc73500a901ae18e81d280a3014404b806a80a328c438b835710021fa41f387ff00060144035852f009a519c0bf854f0922199405093b700e6119c2cc8dee81431c5c40087ff00ef0dbc0d3407398f60672035c5d500a301441b4871700a20dbc1ab87b30d6628c464b80030ffe1dd47e780a10356077c3bd806b116a3f9a035cb7707f62dac0ed874280a31c5c64b868100a21b2414288210591014638b87ff03be325c04b806b02fe1a840d5877500061d8403c805100e607644b14073932637ec397846b033101ae38b8a310c021ffc0ef8c97012e1a043fa87751002000c3f48761052a06f403c851d132628d47828015033201dc039834922dd015600280138026317c02a808d076a01ac0eb8afa80d7023405c8175027a0c62009c05500263164046806d13ea26241de884b0f1a2bec31093730d76447c5fd8319185a0634626814708261dbc1ed8c431872030c391844317d610b4769819112161acc49482ad0b261db41328543132e314a02ac08d00aa0f0c0098c5900d64b9c13e8055181e023462f883f07822bec3ba83bf188501ae02a8c0f011a0f0c1e0836d18be2bec330812d1536004c62c80e70446023402a83c115f60f0c62f836d02220e8c607815303ce060c127806a82a70dbc213412d802631640738223011a01541e08afb0786317c1b68111181e009443583ef03ce063c93e835507c9044602a887715f631840098c5901ce180c1d18c0f011a01b41e1836d18be1e0c457886b12ce0fbc0f388c527d23ba412783330552463c18540e7981e015443b8afb011a1b1c1e1836d10d6317a02acc0f00263164046806d02a609f4107805515f6059c18c80150752317c317884b0c7e05c42e7825f04c21bd4073812d18c24abc15889f502220ebc45182bf183904b618c862f1e1a1e2c03885f70259015602a8c0e82a7303c4448afb00ab0e9c00a40138026054c62f4013802609f40f583b107522bec4598c0e8027058454d802500aa004c3b78c5e82c3015406c816115f605bc4f28c5e82df189c18c808503d6015404683a9181e04cc49b91b882c317a40b0841503d505860b080d9033e054c62f821b128a23840b741538ede01560468c430bc207d40f4806d13ea07dc05c8071066e2a6c18c8c2d181e149c49e8939125224c40e1815300aa43741e5863f0ed2150412f8c61033609f498d85b3183a314c15f82c10806156c4738615055d070e6168627189a4c7c0e18c3883ef2bec4fa806d011a07d40f583a7181e104c6308c430bc207a43c6937306324ae449e8921082a4c640fb87b90f82150460e857711f622d20fbd2b91276252c98c833d0f82314c60e833f06cd07d662185e103ea07a61d181e883eb317c0fa801383d6004c18c41f5804a317c04681eb07620ea457d8c0f02e205d20f5c1e903d617a413e41eb8006179c630407180e202320f4d2b9127a25ac00a808d076a303c45f948a83cf2dd460e800307ea31820f2c5290262006a0f0c7f30b12040a0edc5cf03b6077e2998a2283b7066471185e116d5076605c87750e09075e1d88014839b15fc1d041bf89260d2a0dbd3d3254218b20d6c9731f3501fe0b3807e8347059c52f419b87824d0a0cbc00d10710636768826e83171a1c4c2416f842a268a0b3c025037d057e13a808c82ab01f405c89ac829f13dc370405780ae07fa0a4c0250291052e341847c828b01e40a74141851a27e2058c74f03f5029e05c80b08107020c54e80a7150904fe2f389d4826f140c1a5920d0c1902be04480ae826313a429a8093057a18d4319800b04d904863848788823f0094396411386da0052060c20301810436a2a815881ab1e343688196808f00141e24045810a0c62007c36f011a011401f800d055e0a94352800f10be0094139801500720d8c24d4039804a02e400281d30aaa004e01283b1037d003e06a8045011a0a9412782af0d660c6401c825d010e003c36a893328e6044a007c08d008a0a9418c825d000a004c007800d002a04dc06a8a8f008e04340468045055e0a9418c825d02b903560468045055e0a94023803f0026003c00681210632097406a8131151e047c0ae870e8263023402282af04ea001401f8013001e003436a81e3026e13ca06ac08d008a0abc006800f002600fc02382a502420c6409880d504b2047a098c08d008a0a94157800d001e004c01f804702420c6412e8005026214e436a8465026f0ebc5ea413183c614e2090c6a5011a01b407580250e2614cc13981210d5a357a090c7f3003618cc16d84ad0c42195c100411f811a011415782a506320974043824f0d6624cc41f8975022704bc03f410d8a7e1c3a084c0d50699)))) (q (q (ReplayFast.packedGroup 6 0x4edc2ee80b700ae022440987d3243a004c13e820f063a2ffc0908bec81a7036c29987fd055a14c484180d281b714c4299800b06da0aa484180d7a842034e0128158817b02e43de831d035d024e34b913081231a147924081804e0a92023c025008d01f6795805b84b613ca024c005123500f645a87e68047318c57f80bd182500060138001017205dc11f8027000201bc0bb80b909120024010801b06ea0d8c46586f48003009c0178027002a024406b8027002a0244024805b000212242438469007a009c00a80910092122400087f306ba200c011403d801220248d18015035a00f413e80bb10aa05d45ea403d802a06844188f691f4e3ebc53e803c80b700042448027002a1a0c359800900421b5436689910122062c1ba8363000a06b43f98509003601b400988cb0046051400188130fee2f540ff825d0ef62a2c299818c800308640138001002a1a0c0488fd7031608d4001800500462f540098263068209742868a8a8003009c000802f8daa0022000c489090e11a4013801501221a94024802f01ae0a24775904d208a41a400280530cf6134425d80e120ca414c06c852f01c603945b4808b000224d404991c5237a25dc0078a80805f009c00a8091005e012601091ee805f0014013823b051200540488489090e11a4017895b0ad603fc024805b1e9e037c0d484bb00023cea02dc2350d4a267c0138d99112e219c11d8289002a01f4268808117ea1fdc02d4081a2a639d47fd407da2ae39d47ff405b8d06366444b8867004e08ec144801509763f5c02d8ff51cea451a02dc2cb00b22f52024c027002a1a0c3a08022805f01f4796402381a600140138289091211a4341804900463cb47a7895b09aa13442b58ed51e96511c07480ff0351008e02480d3000a009c1448091046a122424384690d0600bc11e889710ce008c3f9805b1b4e3f5c5ea801304ba172c42f8a8a80b715ac2c5895b11da39d48904023804e0a2400280d30d4a08d4341802300fa256c33f856b0ef2511c07f8747067212ec02d80531fe60a3c8a8405b8ad60bf46e9805b1fea0b745b4808b031101f68a091210cfa014c03e88cd01b202043be86bf2279008e0138289000a00bc11e889710ce1a0c7eb80e901b644840298e75119a3fb406c8005001e04e4093802317aa0c64036830e81b700144ad856b0ef2369c09a404981a6009c1448489090e11a43418eeb209a411402990690cf6036c49a84d509a212ec2b58f6920ca414c6d39447234e25dc297804881b7411400280d901b63da426880e120ca03a60e481c506f10386822867b09a212ec8329053000202044bb905f1836321c47640d38042170a048c6b9012202be013853c8123009c22d868304660dcc1b085d1029e296c1cc8021048e199c0fe8807028205d41cc81ed10be045404581ce8103162c35b912480fb374c7f64063804e0052005d0070015009e04683c100170014031802700161ecc1d186830d6601fc532807d091202041c1944501d50206215827d06320b4c4998315015e1e8c2e785871e5225bc5498923022e15e203ec027011a1b3434187b314ca018c00580a100fa0c641699389016a2b1203ec53324161c4c956838304521234416881b142a4c4411c40638f66002c013836d000a1a0c53280630d6609f4190800500fa140c1d18085063201fc37280d90ab202740038775188901f6002801308d20e8c042804500fe1b94075809900fa03b43c9407d800a004c042851f0dc9018e1b4800b000a09f4013848509120dbc031910d1fee262c0d2944522dd018e00280b301d651ac4e0810e804f0dbc1b4802724c250842c381a6804f00143d986830dae009c34f86a30dba0284009806300fa1c3c54781d50e5901f629c8535113621b43968703008d018e3d9800b06d21a0c36b801306da1a7c35186dd094e01e4050814b05ce15ac031870f06fe226c096406385322432013c36f06ae0db43d986830dae1a7c35186a10dba0da400580a10d6603f49c483b500c62b64013920d00fa05a490e80810c1e0f9c18d881903c102063608067187a03a43ba88b4804f1ecc013407d8aea109427c40638f661c4c013c6830dba291a005c7b30016000c3d686df0d061b5c34f86a30dba129c1b783690142009ca268063044607743018a4f14ea1e542b44063826e01f453a8457028e018c094853e80fb04dc2fe9225084a2922005c36f06d2002c46c807906ae1ecc341807d039a0f2203ec00b004f0da4083400b801601f404686830f66009c00582a106d20d5c1b680a107461acc040853b295e18cc3d981828103140c05585330102103c1be90108103000c325921d0026029400380e1008d009e005808d05420da403c836f14ea115c54b807d004e0884527850c804f115c29d822302a6009a03ec52f0a5a0112005c00b015a01f497b804480fb023400580ad0382000c150836f06ae0da43d98045276a4bfc6d3918f01220b4a005c08d00060ed4150836900f20dbc1ab87b301421a0c07d848d00fa06e40e08a150016020411580d3105a21ec28640d381de070403c819301120b4a040c1c100f2114c069951b09fa368402f407d88ae29dcab1807d0102229207dc2a106d20dbc3418485115603eca228a7508ae018c0948044831b2dac3a18b76803b16dc122801d0955060e05a806d00060c2a000c57d0001) (q (ReplayFast.packedGroup 6 0x14444681711491012e0038049001e01443c3404982ce46bc003888c808f11a400740418af622aa01ec491005500de2818717016600d60f18fef260900c672e848b0055003e012800701d6001c05c802b000a01b400981a30062009c007920d0092143c387888d0856024a007c08d0062009c003882d0172068c002800f27b20e7c0a48014801f00ac0028013000e00c4351858304521b94292808d004e02e40d1806d210651541318e1921fa1e5c446800f020100c601580070062035c046855f2106032c03688a528d611da018c0070f4e20b40028013011a00ac00187170cf2011c2af870921060b5a015c11f151d008e04082a8801b001c075400b88d204c42944007811a0014011827d0016001c28180d9001a005404e80250eea06d2006c013001a02e45ea830700d500363b4800780460034005850301722b6400280a5008e004c012827d267e17ac49c8907126200ac29780490e3e0d6c38489e1006e0eec35981590882001c271402b804a1cb40158099000a004c023800d0e2e1c2400d813b0fe500ae012802b0e5a140c00580a5008e008c002827d267e24ec48185eb002602e456c870909ba1c5c018880f07fe04fa018c00b014a140c0238023000a09f499f893f129a211400980c90e7500ae0238023000a09f400580a50a0603dc99f893b120624e449885eb004a004c297804906b61c2426d89e1000f125c002827d004a02e403f8013008e0c741c58bed000e247c9784023804a000c0158041076a0f0c01a803106da0284110800b0a0602e408a803d243a03c43848022808300c40af852a8063000c0188025006b1014015818f01760d5c1f24031806200ac046836d01420364013810b030900c6018852f006a032ca3d9389074a034403083de807b0db4050921d002500c60058005014a00ac1d1800b0a0602e404683c3076a008c20c94690bce085c49e864512d6001c406940e805702e403f802b0172000c38b8005007a02b4055804b02be00c40208221001a002c027835917aa16c434c88d30bce176c07a83d906e2081c383404f815602b40018717100e0a742ed88d28097004c05c800302be16fc295804b0a0e0ec49e4404b8e121a62020c0ab015a038c00980b90006071427e88070d321c2405c80030e2e234c03f403d82be02e401580030e2e0014018801328f6031406383d9008e054403f4031932226fa015c005000600ac110800d0016004c01e80e3015a02ac10f8079014a011c2f3870921f213f40dc871b006225ec87d804f0e1900c601e80ab015a01e4071821f0006011c00980250e12002c05285e721f213f438d80990a0602e403f8217138a24ec48184db0056424c1178f17001a435c01881b9011a057c11080d908d214bc024871f113a326c3599075055e1274961820711ce437c0798224807b000c05d83ef0016140c05289d1008d00ae01582370442002c05c8003004a04544e18405031e02ec325829d01c602b43df88751cd2041419f81c700be27ec142884d023900ae04682ad055e091c0128237044202e408a8405031e02ec10380e30c960f7c1c982a2801b00ac8d7868f001a01440b4800b00823b1458791a306d223dc00980850079010606c8169001a0144241802b00ae10cc2c38581009603640b4800d00a2120c8d780410056015c29784d700ba3f1491f808b0c4a4be405b405d81b205a40068051090600ac04b805786da0612025c0d902d200340288483235e161c02087ef097e3fd479d8a59228d00ae8d7800d00a205a4203823106e600ac20a801480833d2c7fd917d22fe29648a9402ba22e1e942df4019876a0232006c00d28420da41b78a2b034d00361988169080d002e2988533005601040058073003201dc044806300ae0cc40048a3d05564e3c70e800d04e6195432f84370b8e01942bd945100950036006805d0b4e10e2044c057003201cc015853303ca1fca03bc01900e600ac299807700ae14a419a801a80ef14cc19880190016101a031c53306620064005853121060aaa00cc53300c6129c0b4802b0a622374402801880c7023400580570d9605a401589910036212c03680688033006c00c82e080af1c5c00cc7ff10d9002e299800b005608a4298801900c628ac03980570a5101ce29980410e59018e1b4807680971c9c417401980560dbc1b481a7045200ac03c836d06de14cc515804b0a62018c48e801902ae159a031c02b011a0da41b783b506da06cc299800b008208a42988a090096069c31980630fd605ba031c57d00f22854288806312e24f3430840638b7216ec2ae81ff11aa02c202bcb0708c1010601582291af500ae046853301a601b4020802b11364ba435281f105d1010606982290a661c5c0be87ff1e7d00ae069853301b6015c9ec8063094e00ac44380728057034c29980db00ae4f640318531094e469c73482a50082264411480b9011200ac1b081ce8113129c055890900e702f400a406381a6038c06d8057054a02240208229017201cc01580ab01ce018a044c06d0a621dbc0a1407381b62934152405781a601b406d89910d6a1a9402b800d007e02b4139808910961b4406a86210fa6265c039840d1905022606986a50a660ba202bc0570d06034a02bc0d30d4a1ad403680db1322038c11485331e56212c02b80ab150221f479f40578d4a1ad404c80b918f6) (ReplayFast.packedGroup 6 0x210c043807d2472018a008c02300ca0d7411d82a504c209741b1868302ee00646e38011047600145ea816b02ba167420a80668047023400fc23b28bd00661a3802d003e0b044af93448017002c006c04901ba024a004c0270046011c00c8489001a006400486d500860602011c019011a01f436a80630762044c00c8489011a1b5403180050026000c0568835090a014c9d5807d006211a4359832f004a1c7c01480230c72028c02081f90b1d00a610a83b10f3e1e048ed844904ee00a446687db20d1006619880af0032386484186851422024429b815d0182479c3a6858100ba1d5c03c8472803305a404885370d4a1cac0bb801900da01a427c804d111a1a14508825d0345006603680910d4a01a421a872b0a6e0014019800d911a01f2003c0070e2e000e0278035000600dc013800d01421dd4973800504fa014400c809c80a304447e3404f80061dd43b98051086e013c0044051806a000c00687ff25ce014400d4035a5ce014402a87f3006a1dcc0b04035806a0156424863d03de28c4055403586d24a6c00a80350eea4b9c3b4805506ba18ea01ac77510924b9c01a92970ed2005402ac051027a28bc3de8bd5013e17bc272404f961e053201ac08d04ba0192001c00500264b9c0018401006a04240324035806a014471580310ed205f4015809b0d7a018a001d1930802000c97380510b1d011e00280848007000c2fb800d0fee19040f78dc901550036023804f001a13b429180aa8007000c5eb404f8bee372402a40478fee1fac194804712261dcc83c87750162000c02785f700ab023c055404f89460032023c4eb162217dc0064043849e1acc032807d00aa018c421825d12ea021a01cc00500de2f52019c01317d62f9a005c0330016029c10480a10035002e015822700163c34848827b0e1e11dc35184a70e7e01da005c03302da2224040802b0412010c0508227001600e43f9400b8c5e002c03686d88073002c25380388087089c40c86f92a064a5c01cc73f0c0a16a44f94033841204cc918822724b600cc317929b00561eb429482e7045900ce113812f00be222409992310066212c78680390ed218440078073019d00ce1bb804b044e05e415780328073049435186ab0f6d00660378089033e011c04183ff009e1da4021883f0032010c02383bf0071022619780128107004c13e81170bde0e8c40b407f877a142a01ac035000d01f6037807e802f005c0cb40778256046a034c7af00d101c6044808c80df02341e0817300de0234032806d01560c3414f825f02ee01dc04c809500e101de04680ab00ca01b4186826103e20234032806d061a0a7c0254071811a02ac0bb8119011200c4038814d003501c60388031011a1b4c002807d1e5201da026c0b3005500c60f180078e2e000c02881950e2e000c0188007136e01340288163140500c638b800300620374024817d00a200140158fbd00263c5404140318142023405282ad009205fc3c58e1900621a2c3b391d8814b0294046403d8a5200f201bc00300a1001e00380368167001c282407980f2030a058c079133d01160038044810f001c0434083800e020a056c00701f101a603c80688077001c01d409f800e027a055c0070de9029603c86ac813b001c228409980f20eba04bc0070c1502260038174810b001c2904081800e1df203bc007143901d603c831e80e701e4394406b800e51da032c0070631018e003893280bf01e44a1405d80f201d2029c0071515014600380b4809f001c54f4047800e29b2021c007153900e60038a8c805b01e43384025800e2a42011c0071529003e0038538801b14ec003c047000e0884027400780c6008c2b5800f007202340138275001a011c050800706da0da43bb87750ec601e405f83dd01e251ac029903d0c9e4412011c039011a0ed4003882d0072009c0068047004a008c1a5802d2586515424a80430d1e154c00f8718805b00e404680270abd003e01c8027008e0e8c01180070172018c016800f0a3e1464349815515b6124c22a805f042217a45978845036e01445a0400f801e017401680630072009c003849308aa01941d180230a3e01ac7e087751a49019601680630072008c003851f13762e9c028c1870f561ec43b5875b00a101760168039004e0e8c011800700ba147c28c802b0926017c22080651731017641e8217005a00e41d185e90c5a24f44b587a100ba003c02fc039004e001c7f2405d8f360234011851f00720ed439e402d80be00e41d180470172008c3c78027001a0094220806b07c20194031805d0b0246bca22828b041638342b580a101b23fec8be917f1e9645e4316802d0e6619d449e8287118e4fa41ab815b217d01ae0d9803880cb20f42cb40638072009c0068e6b00b90186387848d0055013e0118007009d017e02380230bd20a2a02ec00700af125423b802a808f001c1c180070072011c01580eb004e20a2029c007078d00e6007805300720052029c0090daa0abc004800711de284a028c2cb017d013e41687a7000a0744087404b8d063caa024c0070a7d00960118007037d008e011804901420154003802729fa0db40244023809e19f4025823b0092028402a800701b2008c0078025139a025c234871d03e6014c8a6402380460232027c0490142001c8b9404b804e012600380eb0096059c0248007001e))) (q (ReplayFast.packedGroup 4 0x8ec00c801b00020a940148011005e121c005800f001a06c2007c03f011601ec970400b8052006c00085b5090e008c00740018036002c1bf802900560004030400b8032002c01f809700d607f4055400b8476000c15282af0036002c26384d51f7a0004015801105d50076017800c801700140098709000608ec1578019001600bc369805b000608ec157802f054a0036032825d0071002e005800c8033000c00c825500f90066001801900fa059400a4019800608ec152801d0032007c0128029000200aa014c23b00060aba012c469187a009401482d9049100a62348c3d0023004470c91e504760574025402588d230f416c8f5709863fd200fc0091ff9007600e84c71fed00767f6801b800608ec00482ae8033000c11d8b4e80070dbc00180a1000a09d401280a9111e229c00f83b50786004411d802706d20aa4236803d00ae0434327856b06721d2c091801b006e369c44f8103222e00642d582ff003a070427e859b10e5007616e88b90c21006e050801b0fe613a400e40258006028400f9140800700140098709008a000c056400d801a000c01d402389d2006a00fc23b00120aa41278005076a0f0c1d18013108601f4031900d010d006686090b7250245aa008c08d0022002400f4011811a008c359833300220f0c1da80050026) (q (ReplayFast.packedGroup 2 0x2c00a806d00720034038845b000e00240fe80030732239c02c400b802a01b40058087074e01f2005c07f00c9002600b806480030004a6e4007a6e60192001c0cd00c9000604680070006005411d82af054a0074001823b055e002415286a500020ba43d787a900ea0b2c0bd40018002008401440018006) (ReplayFast.packedGroup 0 0x8d0006009c001836d0142001400080128007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38120 : (runProg 6 (evenMask 217) (s38120,get4 s38120 0) p38120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h68 h86 h88 h90 h96 h102 h108 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s38120 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u122 Z3221 122),Z7167,(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R Z4308 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1520,(R Z5340 u86 86),Z1520,Z1520⟩,⟨Z2386,Z6328,Z2386,Z2386⟩⟩,⟨⟨(R u1 Z212 1),Z3456,Z7371,(R u1 Z212 1)⟩,⟨(R u24 Z976 24),Z4762,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1840 u44 44),Z5591,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2568 113),(R (R Z6610 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3665,(R (R Z7692 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1168,Z4953,Z1168,Z1168⟩,⟨Z2029,Z5843,Z2029,Z2029⟩,⟨Z2753,(R (R (R Z6788 u44 44) u68 68) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z620 15),Z3879,(R (R Z7846 u44 44) u108 108),(R u15 Z620 15)⟩,⟨(R Z1363 u31 31),Z5153,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u122 Z2170 122),Z6070,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u63 Z3024 63),Z6944,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3253 127),Z7199,(R u65 Z30 65)⟩,⟨(R u79 Z786 79),Z4574,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5362 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6458,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u38 Z262 38),Z3503,Z7446,(R u38 Z262 38)⟩,⟨Z1005,Z4807,Z1005,Z1005⟩,⟨Z1897,(R Z5650 u120 120),Z1897,Z1897⟩,⟨(R u113 Z2622 113),Z6659,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3710,(R (R Z7736 u44 44) u108 108),(R Z485 u26 26)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5032,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R u38 Z2045 38),(R Z5869 u120 120),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z2815 63),(R (R (R Z6834 u44 44) u68 68) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z688,Z4048,Z688,Z688⟩,⟨Z1393,(R Z5187 u120 120),Z1393,Z1393⟩,⟨(R Z2236 u108 108),Z6130,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3094 u44 44) u58 58),Z6990,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u63 Z3272 63),Z7250,(R u65 Z67 65)⟩,⟨Z887,Z4679,Z887,Z887⟩,⟨Z1765,(R Z5399 u86 86),Z1765,Z1765⟩,⟨(R Z2505 u108 108),Z6522,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u15 Z318 15),Z3560,(R (R Z7625 u44 44) u108 108),(R u15 Z318 15)⟩,⟨Z1064,(R Z4891 u120 120),Z1064,Z1064⟩,⟨(R u38 Z1933 38),Z5774,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2667,Z6702,Z2667,Z2667⟩⟩,⟨⟨(R u15 Z513 15),Z3762,(R (R Z7761 u44 44) u108 108),(R u15 Z513 15)⟩,⟨(R u90 Z1264 90),(R Z5054 u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2083,(R Z5970 u68 68),Z2083,Z2083⟩,⟨(R u49 Z2929 49),(R (R (R Z6864 u44 44) u68 68) u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z712,(R Z4191 u86 86),Z712,Z712⟩,⟨(R u90 Z1434 90),(R Z5207 u86 86),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2338,Z6162,Z2338,Z2338⟩,⟨(R u63 Z3128 63),Z7020,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3351,Z7279,(R u65 Z130 65)⟩,⟨Z950,(R Z4724 u120 120),Z950,Z950⟩,⟨Z1813,(R (R Z5416 u86 86) u120 120),Z1813,Z1813⟩,⟨(R u113 Z2531 113),Z6559,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3619,Z7660,(R u24 Z372 24)⟩,⟨Z1085,(R Z4921 u86 86),Z1085,Z1085⟩,⟨Z1978,(R Z5825 u120 120),Z1978,Z1978⟩,⟨(R Z2699 u120 120),(R Z6749 u68 68),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z565,Z3830,Z7800,Z565⟩,⟨(R u122 (R u90 Z1323 90) 122),(R Z5086 u86 86),(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨Z2130,(R Z6015 u68 68),Z2130,Z2130⟩,⟨(R u122 (R u90 Z2998 90) 122),Z6907,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4284 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1490,Z5305,Z1490,Z1490⟩,⟨(R u38 Z2359 38),(R (R Z6216 u44 44) u108 108),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3199 u58 58),Z7114,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u63 Z3233 63),Z7178,(R u1 Z14 1)⟩,⟨Z758,(R Z4358 u120 120),Z758,Z758⟩,⟨Z1536,(R Z5346 u86 86),Z1536,Z1536⟩,⟨(R Z2395 u102 102),Z6338,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3463,(R (R Z7390 u44 44) u108 108),(R u65 Z226 65)⟩,⟨(R u24 Z981 24),(R Z4781 u120 120),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1856,Z5626,Z1856,Z1856⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6616,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩⟩,⟨⟨(R u65 Z449 65),Z3682,Z7703,(R u65 Z449 65)⟩,⟨(R Z1177 u88 88),Z4984,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u38 Z2033 38),(R Z5854 u120 120),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u38 Z2767 38),(R (R (R Z6813 u44 44) u68 68) u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z643,Z3884,Z643,Z643⟩,⟨Z1369,Z5167,Z1369,Z1369⟩,⟨Z2180,(R (R Z6082 u44 44) u108 108),Z2180,Z2180⟩,⟨(R u127 Z3049 127),Z6974,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3258 127),Z7229,Z35⟩,⟨(R u79 Z793 79),Z4634,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5377 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2475 u44 44),(R (R Z6476 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨Z268,Z3519,Z7454,Z268⟩,⟨(R (R Z1019 u68 68) u88 88),Z4861,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R Z1918 u102 102),Z5693,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2633 113),Z6667,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z492,Z3719,(R (R Z7743 u44 44) u108 108),Z492⟩,⟨(R u24 Z1198 24),Z5040,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2049,Z5907,Z2049,Z2049⟩,⟨(R u127 Z2849 127),(R Z6839 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z693,Z4098,Z693,Z693⟩,⟨(R u32 Z1401 32),Z5192,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2241,Z6136,Z2241,Z2241⟩,⟨(R u122 Z3099 122),Z6997,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 Z3293 127),Z7255,(R u65 Z71 65)⟩,⟨(R u90 Z905 90),(R Z4683 u120 120),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1783,(R Z5403 u86 86),Z1783,Z1783⟩,⟨(R u49 Z2513 49),Z6539,(R u49 Z2513 49),(R u49 Z2513 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3578,Z7643,(R u79 Z334 79)⟩,⟨(R Z1071 u86 86),(R Z4898 u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u38 Z1937 38),Z5779,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2681,(R Z6716 u68 68),Z2681,Z2681⟩⟩,⟨⟨(R u15 Z525 15),Z3767,Z7774,(R u15 Z525 15)⟩,⟨Z1273,Z5066,Z1273,Z1273⟩,⟨Z2105,(R Z5990 u68 68),Z2105,Z2105⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6870 u68 68),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z717,(R Z4242 u120 120),Z717,Z717⟩,⟨(R Z1445 u96 96),(R Z5244 u120 120),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2344,Z6182,Z2344,Z2344⟩,⟨(R u127 Z3153 127),Z7032,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨Z158,Z3359,(R (R Z7285 u44 44) u108 108),Z158⟩,⟨Z961,Z4732,Z961,Z961⟩,⟨Z1818,Z5441,Z1818,Z1818⟩,⟨(R u113 Z2535 113),Z6570,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z401 u68 68),Z3637,(R (R Z7668 u44 44) u108 108),(R Z401 u68 68)⟩,⟨(R u24 Z1089 24),(R Z4937 u86 86),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2004,(R Z5829 u120 120),Z2004,Z2004⟩,⟨(R u49 Z2717 49),(R Z6757 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z590 u44 44),Z3859,(R (R Z7809 u44 44) u108 108),(R Z590 u44 44)⟩,⟨(R u122 (R u90 Z1327 90) 122),(R Z5124 u120 120),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2135,Z6030,Z2135,Z2135⟩,⟨(R u122 (R u90 Z3004 90) 122),(R (R Z6912 u44 44) u108 108),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4294 u86 86),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1496,(R Z5311 u120 120),Z1496,Z1496⟩,⟨(R u38 Z2363 38),Z6222,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u122 Z3208 122),Z7126,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3239 63),Z7186,(R u65 Z21 65)⟩,⟨(R u15 Z762 15),Z4442,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5350 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2399 u102 102),Z6426,(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3489,Z7431,(R u65 Z237 65)⟩,⟨Z985,(R Z4791 u86 86),Z985,Z985⟩,⟨(R (R Z1868 u68 68) u108 108),Z5636,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u122 (R u113 Z2576 113) 122),(R (R Z6634 u44 44) u108 108),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨Z459,Z3688,Z7716,Z459⟩,⟨(R u24 Z1183 24),(R Z4999 u120 120),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2037,Z5858,Z2037,Z2037⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6822 u68 68),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z648 79),(R Z3988 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1376,Z5173,Z1376,Z1376⟩,⟨Z2189,Z6090,Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z6979,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3263 127),Z7236,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4644,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1736,(R Z5381 u86 86),Z1736,Z1736⟩,⟨(R Z2479 u44 44),Z6487,(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨(R Z295 u102 102),Z3531,Z7471,(R Z295 u102 102)⟩,⟨Z1023,Z4878,Z1023,Z1023⟩,⟨(R u38 Z1925 38),Z5761,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2645,(R (R Z6678 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨Z500,Z3733,(R (R Z7749 u44 44) u108 108),Z500⟩,⟨(R u24 Z1205 24),Z5045,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2065,Z5943,Z2065,Z2065⟩,⟨(R u24 Z2866 24),(R Z6846 u68 68),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z697,(R Z4126 u86 86),Z697,Z697⟩,⟨(R u32 Z1413 32),(R Z5198 u86 86),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2315,Z6144,Z2315,Z2315⟩,⟨(R u122 Z3110 122),Z7009,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3318,Z7266,(R u1 Z91 1)⟩,⟨Z922,(R Z4698 u120 120),Z922,Z922⟩,⟨Z1789,(R Z5408 u86 86),Z1789,Z1789⟩,⟨(R u49 Z2522 49),Z6547,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3595,(R (R Z7647 u44 44) u108 108),(R u79 Z343 79)⟩,⟨(R u24 Z1077 24),Z4908,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u38 Z1941 38),(R Z5783 u120 120),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2688,(R Z6722 u68 68),Z2688,Z2688⟩⟩,⟨⟨(R u79 Z544 79),Z3794,(R (R Z7782 u44 44) u108 108),(R u79 Z544 79)⟩,⟨(R u90 Z1315 90),(R Z5075 u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2110,(R Z5995 u68 68),Z2110,Z2110⟩,⟨(R u113 Z2953 113),(R Z6879 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z721,(R Z4256 u86 86),Z721,Z721⟩,⟨Z1464,(R Z5274 u120 120),Z1464,Z1464⟩,⟨Z2349,Z6196,Z2349,Z2349⟩,⟨(R u127 Z3164 127),(R (R Z7048 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z164,Z3418,Z7305,Z164⟩,⟨Z967,Z4738,Z967,Z967⟩,⟨Z1824,(R Z5491 u120 120),Z1824,Z1824⟩,⟨(R u113 Z2540 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3644,Z7674,(R (R Z405 u68 68) u88 88)⟩,⟨Z1093,(R Z4944 u86 86),Z1093,Z1093⟩,⟨Z2015,Z5833,Z2015,Z2015⟩,⟨(R u113 Z2732 113),(R Z6768 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z612 u68 68),Z3864,(R (R Z7824 u44 44) u108 108),(R Z612 u68 68)⟩,⟨(R u90 Z1331 90),Z5131,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2145,Z6042,Z2145,Z2145⟩,⟨(R u122 Z3008 122),Z6928,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4300 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1502 32),(R Z5319 u86 86),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2367,(R (R Z6276 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3212,Z7135,Z3212,Z3212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3248 127),Z7193,(R u65 Z25 65)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4490,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1659,(R Z5356 u86 86),Z1659,Z1659⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6438,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z247,Z3496,(R (R Z7439 u44 44) u108 108),Z247⟩,⟨(R u24 Z989 24),(R Z4795 u86 86),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u38 Z1873 38),Z5643,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2597 49),Z6648,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z474,Z3703,Z7728,Z474⟩,⟨(R u32 (R u24 Z1187 24) 32),Z5016,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u38 Z2041 38),Z5862,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6829 u68 68),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z659 79),Z4024,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1388,(R Z5180 u120 120),Z1388,Z1388⟩,⟨Z2229,Z6110,Z2229,Z2229⟩,⟨Z3068,Z6984,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u63 (R u32 Z3268 32) 63),(R (R Z7243 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4661 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1760 u102 102),(R (R Z5394 u86 86) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2501 u108 108),(R (R Z6514 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3553,Z7486,(R (R Z299 u86 86) u102 102)⟩,⟨Z1045,Z4884,Z1045,Z1045⟩,⟨(R u38 Z1929 38),Z5767,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2658,(R (R Z6683 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u90 Z504 90),Z3758,Z7755,(R u90 Z504 90)⟩,⟨(R Z1257 u26 26),Z5049,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z5959 u68 68),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u24 Z2878 24),(R Z6854 u68 68),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z706,Z4166,Z706,Z706⟩,⟨(R u90 Z1424 90),(R Z5203 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2327,(R (R Z6152 u44 44) u108 108),Z2327,Z2327⟩,⟨Z3124,Z7013,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3324,(R (R Z7273 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z940,(R Z4712 u120 120),Z940,Z940⟩,⟨Z1799,(R (R Z5412 u86 86) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2527 113),(R (R Z6552 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z353,Z3615,Z7653,Z353⟩,⟨Z1081,Z4917,Z1081,Z1081⟩,⟨(R u38 Z1945 38),Z5819,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R Z2695 u120 120),(R Z6729 u68 68),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u79 Z555 79),Z3813,Z7792,(R u79 Z555 79)⟩,⟨(R u90 Z1319 90),(R Z5081 u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2116,(R (R (R Z6010 u44 44) u68 68) u108 108),Z2116,Z2116⟩,⟨(R u122 Z2992 122),Z6899,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4264 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1478,Z5299,Z1478,Z1478⟩,⟨(R u38 Z2353 38),Z6204,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3177,Z7071,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3437,Z7349,(R u1 Z200 1)⟩,⟨Z972,Z4749,Z972,Z972⟩,⟨Z1831,Z5501,Z1831,Z1831⟩,⟨(R u49 Z2545 49),Z6591,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3651,Z7683,(R u1 Z415 1)⟩,⟨Z1101,(R Z4948 u86 86),Z1101,Z1101⟩,⟨Z2024,Z5839,Z2024,Z2024⟩,⟨(R u113 Z2743 113),(R Z6782 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3874,(R (R Z7833 u44 44) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u90 Z1335 90),Z5137,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R (R Z2162 u44 44) u58 58),Z6059,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u122 Z3012 122),Z6939,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4304 u86 86) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1510,(R Z5323 u86 86),Z1510,Z1510⟩,⟨Z2378,Z6311,Z2378,Z2378⟩,⟨Z3217,(R (R Z7158 u44 44) u108 108),Z3217,Z3217⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u122 Z3222 122),Z7168,(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R Z4312 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1525 u26 26),(R Z5342 u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2387,(R (R Z6330 u44 44) u108 108),Z2387,Z2387⟩⟩,⟨⟨(R u1 Z213 1),Z3458,Z7374,(R u1 Z213 1)⟩,⟨(R u24 Z977 24),(R Z4765 u120 120),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1845,(R Z5595 u120 120),Z1845,Z1845⟩,⟨(R u122 (R u113 Z2569 113) 122),(R (R Z6611 u44 44) u108 108),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩⟩,⟨⟨(R u65 Z441 65),Z3672,Z7694,(R u65 Z441 65)⟩,⟨Z1171,(R Z4963 u120 120),Z1171,Z1171⟩,⟨Z2030,(R Z5850 u120 120),Z2030,Z2030⟩,⟨(R u38 Z2756 38),(R Z6789 u68 68),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u15 Z621 15),Z3880,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1364 u31 31),(R Z5154 u120 120),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2171,Z6076,Z2171,Z2171⟩,⟨(R u63 Z3025 63),Z6971,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3254 127),Z7200,(R u65 Z31 65)⟩,⟨(R u79 Z788 79),(R Z4580 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5374 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6462,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u38 Z263 38),Z3505,(R (R Z7448 u44 44) u108 108),(R u38 Z263 38)⟩,⟨Z1011,(R Z4810 u120 120),Z1011,Z1011⟩,⟨Z1911,(R Z5651 u120 120),Z1911,Z1911⟩,⟨(R u113 Z2623 113),Z6660,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3713,Z7738,(R u90 Z488 90)⟩,⟨(R u24 Z1195 24),(R Z5033 u120 120),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u38 Z2046 38),(R Z5870 u120 120),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z2826 63),(R Z6835 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z689,(R Z4058 u86 86),Z689,Z689⟩,⟨Z1394,Z5188,Z1394,Z1394⟩,⟨(R Z2237 u108 108),Z6131,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6993,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 (R u32 Z3273 32) 63),Z7251,(R u65 Z68 65)⟩,⟨(R Z888 u26 26),Z4680,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1770,(R (R Z5400 u86 86) u120 120),Z1770,Z1770⟩,⟨(R u49 Z2509 49),Z6526,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3561,Z7634,(R u15 Z320 15)⟩,⟨Z1065,Z4893,Z1065,Z1065⟩,⟨(R u38 Z1934 38),Z5775,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2670,Z6703,Z2670,Z2670⟩⟩,⟨⟨(R u15 Z517 15),Z3763,Z7764,(R u15 Z517 15)⟩,⟨(R u90 Z1265 90),(R Z5055 u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2084,(R Z5978 u68 68),Z2084,Z2084⟩,⟨(R u49 Z2930 49),(R Z6866 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z714,(R Z4192 u86 86),Z714,Z714⟩,⟨(R u90 Z1435 90),Z5212,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2339,Z6163,Z2339,Z2339⟩,⟨(R u63 Z3140 63),(R (R Z7027 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3352,Z7281,(R Z139 u68 68)⟩,⟨Z951,(R Z4725 u120 120),Z951,Z951⟩,⟨Z1814,(R Z5417 u86 86),Z1814,Z1814⟩,⟨(R u113 Z2532 113),Z6562,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z383,Z3620,(R (R Z7662 u44 44) u108 108),Z383⟩,⟨Z1086,Z4924,Z1086,Z1086⟩,⟨Z1998,Z5826,Z1998,Z1998⟩,⟨Z2700,(R Z6752 u68 68),Z2700,Z2700⟩⟩,⟨⟨Z568,Z3831,Z7801,Z568⟩,⟨(R u122 (R u90 Z1324 90) 122),(R Z5087 u86 86),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2131,(R Z6018 u68 68),Z2131,Z2131⟩,⟨(R u122 (R u90 Z3001 90) 122),Z6908,(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4286 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1493,(R Z5307 u120 120),Z1493,Z1493⟩,⟨Z2360,Z6218,Z2360,Z2360⟩,⟨(R Z3200 u58 58),Z7116,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3235 63),Z7180,(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R Z4360 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u90 Z1545 90),(R Z5347 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2396 u102 102),Z6410,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3465,Z7423,(R u65 Z227 65)⟩,⟨(R u24 Z982 24),(R Z4784 u86 86),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z1865 u108 108),Z5628,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2573 113),Z6619,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3683,(R (R Z7707 u44 44) u108 108),(R u65 Z450 65)⟩,⟨(R Z1179 u88 88),Z4986,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u38 Z2034 38),Z5855,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u38 Z2769 38),(R Z6819 u68 68),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u79 Z645 79),Z3885,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1370,Z5168,Z1370,Z1370⟩,⟨(R u122 Z2181 122),(R (R Z6083 u44 44) u108 108),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3050 127),Z6975,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3259 127),Z7231,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4636,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1712,(R Z5378 u86 86),Z1712,Z1712⟩,⟨(R Z2476 u44 44),Z6478,(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨Z275,Z3521,Z7459,Z275⟩,⟨(R Z1020 u68 68),Z4863,(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨(R Z1919 u102 102),Z5694,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2634 113),(R (R Z6674 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u90 Z497 90),Z3721,Z7744,(R u90 Z497 90)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5042,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2050,Z5911,Z2050,Z2050⟩,⟨(R u127 Z2850 127),(R Z6841 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z694,Z4100,Z694,Z694⟩,⟨Z1404,(R Z5193 u86 86),Z1404,Z1404⟩,⟨Z2300,Z6138,Z2300,Z2300⟩,⟨(R u122 Z3101 122),Z6998,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R u127 Z3296 127),Z7258,(R Z87 u68 68)⟩,⟨(R u90 Z910 90),(R Z4684 u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1786,(R Z5404 u86 86),Z1786,Z1786⟩,⟨(R u49 Z2514 49),Z6540,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3579,Z7644,(R u79 Z335 79)⟩,⟨(R Z1072 u86 86),(R Z4901 u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 Z1938 38),(R Z5780 u120 120),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2682,(R Z6719 u68 68),Z2682,Z2682⟩⟩,⟨⟨(R u15 Z531 15),Z3773,(R (R Z7777 u44 44) u108 108),(R u15 Z531 15)⟩,⟨Z1274,Z5069,Z1274,Z1274⟩,⟨Z2107,(R Z5991 u68 68),Z2107,Z2107⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R (R Z6874 u44 44) u68 68) u108 108),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z718,(R Z4243 u120 120),Z718,Z718⟩,⟨Z1447,Z5245,Z1447,Z1447⟩,⟨Z2345,Z6190,Z2345,Z2345⟩,⟨(R u127 Z3154 127),Z7034,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨Z159,Z3378,Z7288,Z159⟩,⟨Z964,Z4733,Z964,Z964⟩,⟨Z1819,(R Z5451 u120 120),Z1819,Z1819⟩,⟨(R u113 Z2536 113),Z6578,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3639,Z7669,(R (R Z402 u68 68) u88 88)⟩,⟨(R u24 Z1090 24),(R Z4939 u86 86),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2006,Z5830,Z2006,Z2006⟩,⟨(R u49 Z2719 49),(R (R (R Z6759 u44 44) u68 68) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z591 u44 44),Z3860,(R (R Z7810 u44 44) u108 108),(R Z591 u44 44)⟩,⟨(R u90 Z1328 90),Z5125,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2136,Z6031,Z2136,Z2136⟩,⟨(R u122 Z3005 122),Z6914,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4297 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1497,(R Z5314 u86 86),Z1497,Z1497⟩,⟨Z2364,Z6226,Z2364,Z2364⟩,⟨(R u122 Z3209 122),Z7128,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3241 63),Z7190,(R u65 Z22 65)⟩,⟨(R u15 Z763 15),(R Z4458 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5351 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2400 u102 102),(R (R Z6430 u44 44) u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3491,Z7432,(R u65 Z238 65)⟩,⟨Z986,(R Z4792 u86 86),Z986,Z986⟩,⟨(R (R Z1869 u68 68) u108 108),Z5638,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2577 113),(R (R Z6635 u44 44) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z460,Z3697,(R (R Z7723 u44 44) u108 108),Z460⟩,⟨(R u32 (R u24 Z1184 24) 32),Z5013,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2038,Z5859,Z2038,Z2038⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R (R Z6824 u44 44) u68 68) u108 108),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u79 Z656 79),Z4010,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1381,Z5174,Z1381,Z1381⟩,⟨(R Z2211 u44 44),Z6095,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3061 127),Z6980,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 Z3265 63),Z7238,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4646,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1753,(R Z5390 u86 86),Z1753,Z1753⟩,⟨Z2494,Z6494,Z2494,Z2494⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3545,Z7472,(R (R Z296 u86 86) u102 102)⟩,⟨Z1025,Z4879,Z1025,Z1025⟩,⟨(R u38 Z1926 38),Z5763,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2647,(R (R Z6679 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u90 Z501 90),Z3735,Z7750,(R u90 Z501 90)⟩,⟨Z1235,Z5046,Z1235,Z1235⟩,⟨Z2074,Z5947,Z2074,Z2074⟩,⟨Z2871,(R Z6849 u68 68),Z2871,Z2871⟩⟩,⟨⟨Z702,(R Z4128 u86 86),Z702,Z702⟩,⟨(R Z1418 u26 26),(R Z5200 u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2318,Z6146,Z2318,Z2318⟩,⟨(R u122 Z3112 122),Z7010,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3319,(R (R Z7267 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z934,(R Z4700 u120 120),Z934,Z934⟩,⟨Z1796,(R (R Z5409 u86 86) u120 120),Z1796,Z1796⟩,⟨(R u49 Z2524 49),Z6548,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3602,Z7648,(R u79 Z344 79)⟩,⟨(R u24 Z1078 24),Z4909,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u38 Z1942 38),(R Z5786 u120 120),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2689,(R Z6724 u68 68),Z2689,Z2689⟩⟩,⟨⟨(R u79 Z545 79),Z3795,(R (R Z7787 u44 44) u108 108),(R u79 Z545 79)⟩,⟨(R u90 Z1316 90),(R Z5076 u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2112,(R Z5998 u68 68),Z2112,Z2112⟩,⟨(R u113 Z2955 113),(R Z6881 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z722,(R Z4261 u86 86),Z722,Z722⟩,⟨Z1465,Z5288,Z1465,Z1465⟩,⟨(R u38 Z2350 38),Z6198,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3165 127),Z7049,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨Z165,Z3420,(R (R Z7338 u44 44) u108 108),Z165⟩,⟨Z969,Z4745,Z969,Z969⟩,⟨Z1825,Z5495,Z1825,Z1825⟩,⟨Z2541,Z6586,Z2541,Z2541⟩⟩,⟨⟨Z406,Z3645,(R (R Z7678 u44 44) u108 108),Z406⟩,⟨Z1094,(R Z4945 u86 86),Z1094,Z1094⟩,⟨Z2016,Z5834,Z2016,Z2016⟩,⟨(R u113 Z2733 113),(R (R (R Z6774 u44 44) u68 68) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3866,(R (R Z7825 u44 44) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u122 (R u90 Z1332 90) 122),Z5134,(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨Z2154,Z6050,Z2154,Z2154⟩,⟨(R u122 (R u90 Z3009 90) 122),Z6934,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4301 u86 86) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u32 Z1503 32),(R Z5320 u86 86),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u38 Z2368 38),Z6298,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3213,(R (R Z7140 u44 44) u108 108),Z3213,Z3213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3249 127),Z7194,(R u65 Z27 65)⟩,⟨(R u15 Z767 15),(R Z4502 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5359 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6442,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u38 Z251 38),Z3498,Z7441,(R u38 Z251 38)⟩,⟨Z990,(R (R Z4796 u86 86) u120 120),Z990,Z990⟩,⟨(R u38 Z1874 38),(R Z5644 u120 120),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2598 49),(R (R Z6654 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z480 u26 26),Z3704,Z7730,(R Z480 u26 26)⟩,⟨(R u32 (R u24 Z1190 24) 32),Z5017,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R u38 Z2042 38),(R Z5863 u120 120),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R Z6830 u68 68),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z660 79),Z4034,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1389,Z5181,Z1389,Z1389⟩,⟨Z2230,Z6118,Z2230,Z2230⟩,⟨Z3071,(R (R Z6987 u44 44) u108 108),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u63 Z3269 63),Z7245,(R u1 Z44 1)⟩,⟨Z864,(R Z4663 u120 120),Z864,Z864⟩,⟨(R Z1761 u102 102),(R Z5395 u86 86),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2502 u108 108),(R (R Z6515 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z300,Z3555,Z7579,Z300⟩,⟨Z1046,(R Z4886 u120 120),Z1046,Z1046⟩,⟨(R u38 Z1930 38),Z5768,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2661,(R (R Z6684 u44 44) u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u90 Z505 90),Z3759,Z7757,(R u90 Z505 90)⟩,⟨(R Z1259 u26 26),Z5050,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5960 u68 68),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z2880,(R (R (R Z6858 u44 44) u68 68) u108 108),Z2880,Z2880⟩⟩,⟨⟨Z708,(R Z4178 u120 120),Z708,Z708⟩,⟨Z1428,(R Z5204 u86 86),Z1428,Z1428⟩,⟨Z2328,Z6154,Z2328,Z2328⟩,⟨(R u63 Z3125 63),Z7014,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3325,Z7275,(R u65 Z127 65)⟩,⟨Z941,Z4716,Z941,Z941⟩,⟨Z1800,(R Z5413 u86 86),Z1800,Z1800⟩,⟨(R u113 Z2528 113),Z6555,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3616,(R (R Z7655 u44 44) u108 108),(R u24 Z365 24)⟩,⟨Z1082,(R Z4918 u120 120),Z1082,Z1082⟩,⟨(R u38 Z1948 38),(R Z5820 u120 120),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2696 u120 120),(R Z6731 u68 68),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u79 Z556 79),Z3823,Z7794,(R u79 Z556 79)⟩,⟨(R u90 Z1320 90),(R Z5082 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2121,(R (R (R Z6011 u44 44) u68 68) u108 108),Z2121,Z2121⟩,⟨(R u122 Z2994 122),Z6902,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4274 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1480,(R Z5300 u120 120),Z1480,Z1480⟩,⟨(R u38 Z2356 38),Z6210,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3186,Z7080,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3445,Z7350,(R u1 Z201 1)⟩,⟨Z973,(R Z4752 u86 86),Z973,Z973⟩,⟨Z1834,(R Z5503 u120 120),Z1834,Z1834⟩,⟨(R u49 Z2547 49),Z6604,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3652,Z7685,(R u1 Z426 1)⟩,⟨Z1129,(R (R Z4949 u86 86) u120 120),Z1129,Z1129⟩,⟨Z2025,(R Z5840 u120 120),Z2025,Z2025⟩,⟨(R u113 Z2744 113),(R Z6783 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3875,(R (R Z7835 u44 44) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1341,Z5149,Z1341,Z1341⟩,⟨Z2167,Z6062,Z2167,Z2167⟩,⟨Z3018,(R (R Z6941 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z750 79),(R Z4305 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 Z1514 32),(R (R Z5324 u86 86) u120 120),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2380,Z6314,Z2380,Z2380⟩,⟨Z3218,(R (R Z7163 u44 44) u108 108),Z3218,Z3218⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3223,Z7170,(R u1 Z8 1)⟩,⟨(R u79 Z755 79),Z4330,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u90 Z1532 90),(R Z5344 u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2390,(R (R Z6331 u44 44) u108 108),Z2390,Z2390⟩⟩,⟨⟨(R u65 Z221 65),Z3460,(R (R Z7378 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z978,Z4766,Z978,Z978⟩,⟨Z1847,Z5612,Z1847,Z1847⟩,⟨(R u113 Z2570 113),(R (R Z6612 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3675,Z7695,(R u65 Z446 65)⟩,⟨Z1174,Z4964,Z1174,Z1174⟩,⟨(R u38 Z2031 38),(R Z5851 u120 120),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u38 Z2763 38),(R Z6790 u68 68),(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R u15 Z622 15),Z3881,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1366 u31 31),Z5156,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u122 Z2172 122),Z6078,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u63 Z3037 63),Z6972,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3256 127),Z7227,(R u65 Z32 65)⟩,⟨(R u79 Z789 79),Z4622,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5375 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6474 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u38 Z265 38),Z3506,Z7450,(R u38 Z265 38)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4835 u120 120),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z1912,Z5671,Z1912,Z1912⟩,⟨(R u113 Z2624 113),Z6662,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z489,Z3716,Z7739,Z489⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5036,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2047,(R Z5872 u120 120),Z2047,Z2047⟩,⟨(R u127 Z2846 127),(R Z6836 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z690,(R Z4060 u86 86),Z690,Z690⟩,⟨(R u32 Z1399 32),Z5189,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2238 u108 108),Z6132,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3096 u44 44),Z6994,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 (R u32 Z3274 32) 63),(R (R Z7252 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R Z889 u26 26),(R Z4681 u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1772,(R Z5401 u86 86),Z1772,Z1772⟩,⟨(R u49 Z2510 49),Z6527,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3572,(R (R Z7638 u44 44) u108 108),(R u79 Z328 79)⟩,⟨Z1069,Z4894,Z1069,Z1069⟩,⟨(R u38 Z1935 38),(R Z5776 u120 120),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2671,(R Z6713 u68 68),Z2671,Z2671⟩⟩,⟨⟨(R u15 Z518 15),Z3764,Z7770,(R u15 Z518 15)⟩,⟨(R u90 Z1267 90),(R Z5057 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2086,(R Z5982 u68 68),Z2086,Z2086⟩,⟨(R u49 Z2932 49),(R Z6867 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z715,Z4224,Z715,Z715⟩,⟨(R u90 Z1436 90),(R Z5219 u120 120),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2342,Z6164,Z2342,Z2342⟩,⟨(R u127 Z3151 127),(R (R Z7028 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨Z146,Z3355,(R (R Z7283 u44 44) u108 108),Z146⟩,⟨Z952,(R Z4727 u120 120),Z952,Z952⟩,⟨Z1815,Z5436,Z1815,Z1815⟩,⟨(R u113 Z2533 113),Z6563,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z394,Z3632,Z7663,Z394⟩,⟨(R u24 Z1087 24),(R Z4934 u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2001,Z5827,Z2001,Z2001⟩,⟨(R u49 Z2705 49),(R Z6753 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z579,Z3854,(R (R Z7803 u44 44) u108 108),Z579⟩,⟨(R u90 Z1325 90),Z5090,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2133,(R Z6019 u68 68),Z2133,Z2133⟩,⟨(R u122 Z3002 122),Z6909,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4288 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1494,Z5308,Z1494,Z1494⟩,⟨Z2361,Z6219,Z2361,Z2361⟩,⟨Z3201,Z7119,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3237 63),Z7181,(R u65 Z19 65)⟩,⟨(R u15 Z760 15),Z4364,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5348 u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2397,Z6414,Z2397,Z2397⟩⟩,⟨⟨(R u65 Z232 65),Z3467,Z7424,(R u65 Z232 65)⟩,⟨(R u24 Z983 24),(R Z4786 u86 86),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5629 u120 120),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2574 113),Z6623,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3684,(R (R Z7713 u44 44) u108 108),(R u65 Z452 65)⟩,⟨(R Z1180 u88 88),(R Z4988 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2035,Z5856,Z2035,Z2035⟩,⟨(R u38 Z2773 38),(R Z6820 u68 68),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u79 Z646 79),(R Z3985 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1371,(R Z5169 u120 120),Z1371,Z1371⟩,⟨(R u122 Z2182 122),(R (R Z6084 u44 44) u108 108),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3051 127),(R (R Z6977 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3260 127),(R (R Z7233 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4638 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1723 38),(R (R Z5379 u86 86) u120 120),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2477 u44 44),Z6482,(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨Z284,Z3522,Z7462,Z284⟩,⟨(R (R Z1021 u68 68) u88 88),Z4864,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R Z1920 u102 102),Z5704,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2635 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z498,Z3722,Z7745,Z498⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5043,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2061,Z5915,Z2061,Z2061⟩,⟨(R u127 Z2852 127),(R (R (R Z6843 u44 44) u68 68) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z695,(R Z4110 u120 120),Z695,Z695⟩,⟨(R u32 Z1411 32),(R Z5195 u86 86),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2303,Z6139,Z2303,Z2303⟩,⟨Z3106,Z6999,Z3106,Z3106⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3316 u96 96) u120 120),(R (R Z7260 u44 44) u108 108),Z88⟩,⟨(R Z913 u86 86),Z4694,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1787,(R (R Z5405 u86 86) u120 120),Z1787,Z1787⟩,⟨(R u49 Z2515 49),Z6543,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3585,Z7645,(R u79 Z340 79)⟩,⟨(R Z1074 u86 86),(R Z4902 u120 120),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u38 Z1939 38),Z5781,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2683,(R Z6720 u68 68),Z2683,Z2683⟩⟩,⟨⟨(R u79 Z539 79),Z3774,Z7779,(R u79 Z539 79)⟩,⟨Z1280,(R Z5070 u120 120),Z1280,Z1280⟩,⟨Z2108,(R Z5992 u68 68),Z2108,Z2108⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R (R Z6875 u44 44) u68 68) u108 108),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z719,(R Z4244 u120 120),Z719,Z719⟩,⟨Z1452,(R Z5255 u120 120),Z1452,Z1452⟩,⟨Z2347,Z6194,Z2347,Z2347⟩,⟨(R u127 Z3162 127),Z7043,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨Z161,Z3412,Z7290,Z161⟩,⟨Z965,(R Z4735 u86 86),Z965,Z965⟩,⟨Z1821,(R Z5470 u120 120),Z1821,Z1821⟩,⟨(R u113 Z2537 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3641,Z7671,(R Z403 u88 88)⟩,⟨(R u24 Z1091 24),(R Z4940 u86 86),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2007,Z5831,Z2007,Z2007⟩,⟨(R u113 Z2727 113),(R Z6761 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z594,Z3861,Z7815,Z594⟩,⟨(R u122 (R u90 Z1329 90) 122),Z5128,(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,⟨Z2141,Z6034,Z2141,Z2141⟩,⟨(R u122 (R u90 Z3006 90) 122),Z6915,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4298 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1499,(R Z5315 u86 86),Z1499,Z1499⟩,⟨(R u38 Z2365 38),Z6255,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u122 Z3210 122),(R (R Z7132 u44 44) u108 108),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3242 63),Z7191,(R u65 Z23 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4460 u120 120),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5353 u86 86),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2401,(R (R Z6431 u44 44) u108 108),Z2401,Z2401⟩⟩,⟨⟨(R u65 Z239 65),Z3493,Z7434,(R u65 Z239 65)⟩,⟨(R u24 Z987 24),(R Z4793 u86 86),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R (R Z1870 u68 68) u108 108),Z5639,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2594,(R (R Z6636 u44 44) u108 108),Z2594,Z2594⟩⟩,⟨⟨Z463,Z3699,(R (R Z7724 u44 44) u108 108),Z463⟩,⟨(R u24 Z1185 24),Z5014,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2039,(R Z5860 u120 120),Z2039,Z2039⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z6826 u68 68),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z657 79),Z4018,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1382,Z5178,Z1382,Z1382⟩,⟨(R Z2212 u44 44),Z6102,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3062 127),Z6982,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u63 Z3266 63),Z7240,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4652,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1754,(R Z5391 u86 86),Z1754,Z1754⟩,⟨Z2495,Z6498,Z2495,Z2495⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3546,(R (R Z7480 u44 44) u108 108),(R (R Z297 u86 86) u102 102)⟩,⟨Z1037,(R Z4880 u120 120),Z1037,Z1037⟩,⟨(R u38 Z1927 38),Z5764,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2652,(R (R Z6680 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u90 Z502 90),Z3739,Z7751,(R u90 Z502 90)⟩,⟨Z1247,Z5047,Z1247,Z1247⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5954 u68 68),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u24 Z2872 24),(R (R (R Z6851 u44 44) u68 68) u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z704,Z4158,Z704,Z704⟩,⟨(R u90 Z1422 90),(R Z5201 u86 86),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2319,(R (R Z6150 u44 44) u108 108),Z2319,Z2319⟩,⟨Z3115,(R (R Z7011 u44 44) u108 108),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3320,Z7268,(R u1 Z104 1)⟩,⟨Z938,Z4704,Z938,Z938⟩,⟨Z1797,(R Z5410 u86 86),Z1797,Z1797⟩,⟨(R u113 Z2525 113),(R (R Z6550 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3613,Z7649,(R u79 Z346 79)⟩,⟨(R u24 Z1079 24),Z4915,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u38 Z1943 38),(R Z5787 u120 120),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2693,(R (R (R Z6726 u44 44) u68 68) u108 108),Z2693,Z2693⟩⟩,⟨⟨(R u79 Z550 79),Z3799,(R (R Z7788 u44 44) u108 108),(R u79 Z550 79)⟩,⟨(R u90 Z1317 90),(R Z5078 u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2113,(R Z6006 u68 68),Z2113,Z2113⟩,⟨(R u113 Z2956 113),Z6884,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z723,(R Z4262 u86 86),Z723,Z723⟩,⟨(R Z1470 u31 31),(R Z5289 u120 120),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2351,Z6202,Z2351,Z2351⟩,⟨(R u127 Z3166 127),Z7051,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z167,Z3432,Z7341,Z167⟩,⟨Z970,Z4747,Z970,Z970⟩,⟨Z1828,(R Z5496 u120 120),Z1828,Z1828⟩,⟨(R u49 Z2542 49),Z6588,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3647,(R (R Z7679 u44 44) u108 108),(R u1 Z411 1)⟩,⟨Z1095,(R Z4946 u86 86),Z1095,Z1095⟩,⟨Z2019,(R Z5835 u120 120),Z2019,Z2019⟩,⟨(R u113 Z2738 113),(R Z6777 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z614 u108 108),Z3868,Z7828,(R Z614 u108 108)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R Z5135 u120 120),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨(R (R Z2157 u44 44) u58 58),Z6052,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u122 (R u90 Z3010 90) 122),Z6935,(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4302 u86 86) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 Z1504 32),(R Z5321 u86 86),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2375,Z6302,Z2375,Z2375⟩,⟨(R u122 Z3214 122),(R (R Z7147 u44 44) u108 108),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3250 127),Z7195,(R u65 Z28 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4504 u120 120),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5360 u86 86) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6454,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u38 Z256 38),Z3500,Z7442,(R u38 Z256 38)⟩,⟨Z998,(R Z4797 u86 86),Z998,Z998⟩,⟨(R u38 Z1875 38),Z5645,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2610 49),(R (R Z6655 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3706,Z7733,(R Z483 u26 26)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R Z5018 u120 120),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R u38 Z2043 38),Z5864,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2806,(R Z6831 u68 68),Z2806,Z2806⟩⟩,⟨⟨Z669,(R Z4038 u120 120),Z669,Z669⟩,⟨Z1390,Z5182,Z1390,Z1390⟩,⟨Z2231,Z6123,Z2231,Z2231⟩,⟨(R (R Z3092 u44 44) u58 58),Z6988,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u63 Z3270 63),Z7246,(R u1 Z45 1)⟩,⟨(R Z885 u26 26),(R Z4664 u120 120),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1762,(R Z5396 u86 86),Z1762,Z1762⟩,⟨(R Z2503 u108 108),Z6518,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u15 Z309 15),Z3557,(R (R Z7600 u44 44) u108 108),(R u15 Z309 15)⟩,⟨Z1048,Z4889,Z1048,Z1048⟩,⟨(R u38 Z1931 38),Z5770,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2664,Z6695,Z2664,Z2664⟩⟩,⟨⟨Z507,Z3760,(R (R Z7759 u44 44) u108 108),Z507⟩,⟨(R Z1260 u26 26),(R Z5051 u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2081 u120 120),(R Z5962 u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2912,(R Z6860 u68 68),Z2912,Z2912⟩⟩,⟨⟨Z710,(R Z4180 u120 120),Z710,Z710⟩,⟨Z1429,(R (R Z5205 u86 86) u120 120),Z1429,Z1429⟩,⟨Z2329,Z6155,Z2329,Z2329⟩,⟨(R u63 Z3126 63),(R (R Z7017 u44 44) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3328,Z7276,(R u65 Z128 65)⟩,⟨Z948,Z4720,Z948,Z948⟩,⟨Z1808,(R Z5414 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2529 113),Z6556,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z366,Z3617,Z7657,Z366⟩,⟨Z1083,Z4919,Z1083,Z1083⟩,⟨(R u38 Z1950 38),Z5823,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2697,(R (R (R Z6743 u44 44) u68 68) u108 108),Z2697,Z2697⟩⟩,⟨⟨(R u79 Z557 79),Z3828,(R (R Z7798 u44 44) u108 108),(R u79 Z557 79)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R Z5084 u86 86),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2122,(R (R (R Z6012 u44 44) u68 68) u108 108),Z2122,Z2122⟩,⟨(R u122 (R u90 Z2995 90) 122),Z6905,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4276 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1481,Z5303,Z1481,Z1481⟩,⟨(R u38 Z2357 38),(R (R Z6214 u44 44) u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3197,Z7107,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3452,Z7351,(R u1 Z206 1)⟩,⟨Z974,Z4760,Z974,Z974⟩,⟨Z1837,(R Z5506 u120 120),Z1837,Z1837⟩,⟨(R u49 Z2548 49),Z6607,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3654,Z7688,(R u65 Z434 65)⟩,⟨(R u24 Z1130 24),(R Z4950 u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2027,Z5841,Z2027,Z2027⟩,⟨(R u113 Z2745 113),(R Z6784 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z618,Z3877,(R (R Z7843 u44 44) u108 108),Z618⟩,⟨Z1343,Z5151,Z1343,Z1343⟩,⟨(R u122 Z2168 122),Z6063,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u63 Z3019 63),Z6942,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4306 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 Z1515 32),(R Z5325 u86 86),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2381,Z6318,Z2381,Z2381⟩,⟨Z3219,(R (R Z7164 u44 44) u108 108),Z3219,Z3219⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3227,Z7177,(R u1 Z12 1)⟩,⟨(R u79 Z757 79),Z4354,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u90 Z1533 90),(R Z5345 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2393,Z6335,Z2393,Z2393⟩⟩,⟨⟨(R u65 Z225 65),Z3462,(R (R Z7389 u44 44) u108 108),(R u65 Z225 65)⟩,⟨Z980,(R Z4768 u86 86),Z980,Z980⟩,⟨Z1850,(R Z5614 u120 120),Z1850,Z1850⟩,⟨(R u113 Z2571 113),Z6615,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3680,(R (R Z7700 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R Z1176 u88 88),Z4979,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u38 Z2032 38),Z5853,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u38 Z2765 38),(R Z6791 u68 68),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u15 Z634 15),Z3883,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1367 u31 31),Z5166,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u122 Z2179 122),Z6080,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3045 127),Z6973,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3257 127),Z7228,(R u65 Z34 65)⟩,⟨(R u79 Z791 79),Z4626,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5376 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2454,(R (R Z6475 u44 44) u108 108),Z2454,Z2454⟩⟩,⟨⟨(R u38 Z267 38),Z3517,Z7451,(R u38 Z267 38)⟩,⟨(R Z1018 u88 88),Z4836,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1917,Z5683,Z1917,Z1917⟩,⟨(R u113 Z2632 113),Z6666,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u90 Z491 90),Z3718,Z7741,(R u90 Z491 90)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5039 u120 120),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2048,Z5903,Z2048,Z2048⟩,⟨(R u127 Z2847 127),(R Z6837 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z691,Z4090,Z691,Z691⟩,⟨(R u32 Z1400 32),(R Z5190 u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2240 u108 108),Z6134,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3097 u44 44) u58 58),(R (R Z6996 u44 44) u108 108),(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 Z3291 127),Z7253,(R u65 Z70 65)⟩,⟨(R u90 Z904 90),(R Z4682 u120 120),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1782,(R Z5402 u86 86),Z1782,Z1782⟩,⟨(R u49 Z2511 49),Z6535,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3575,Z7641,(R u79 Z331 79)⟩,⟨(R Z1070 u86 86),(R Z4895 u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z1936 38),Z5778,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2673,(R Z6714 u68 68),Z2673,Z2673⟩⟩,⟨⟨(R u15 Z519 15),Z3765,(R (R Z7771 u44 44) u108 108),(R u15 Z519 15)⟩,⟨(R u90 Z1268 90),Z5063,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2096,(R Z5986 u68 68),Z2096,Z2096⟩,⟨(R u122 (R u113 Z2940 113) 122),(R (R (R Z6869 u44 44) u68 68) u108 108),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z716,Z4232,Z716,Z716⟩,⟨Z1440,Z5241,Z1440,Z1440⟩,⟨Z2343,Z6174,Z2343,Z2343⟩,⟨(R u127 Z3152 127),(R (R Z7029 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨Z156,Z3357,(R (R Z7284 u44 44) u108 108),Z156⟩,⟨Z960,(R Z4728 u120 120),Z960,Z960⟩,⟨Z1817,(R Z5440 u120 120),Z1817,Z1817⟩,⟨(R u113 Z2534 113),Z6564,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3633,Z7665,(R (R Z400 u68 68) u88 88)⟩,⟨(R u24 Z1088 24),Z4935,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2002,Z5828,Z2002,Z2002⟩,⟨(R u49 Z2707 49),(R Z6754 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z588 u44 44),Z3858,(R (R Z7808 u44 44) u108 108),(R Z588 u44 44)⟩,⟨(R u90 Z1326 90),(R Z5099 u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2134,(R Z6023 u68 68),Z2134,Z2134⟩,⟨(R u122 Z3003 122),Z6910,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4292 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1495,(R Z5310 u120 120),Z1495,Z1495⟩,⟨(R u38 Z2362 38),Z6220,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3203 u58 58),(R (R Z7123 u44 44) u108 108),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3238 63),(R (R Z7183 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4438,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5349 u86 86) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2398 u102 102),Z6418,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3488,(R (R Z7429 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z984,(R Z4789 u86 86),Z984,Z984⟩,⟨(R Z1867 u68 68),(R Z5635 u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6624,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨Z455,Z3686,Z7715,Z455⟩,⟨Z1181,Z4989,Z1181,Z1181⟩,⟨Z2036,(R Z5857 u120 120),Z2036,Z2036⟩,⟨Z2775,(R Z6821 u68 68),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z647 79),(R Z3986 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1375,Z5172,Z1375,Z1375⟩,⟨(R Z2184 u108 108),Z6087,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3056 127),Z6978,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3261 127),Z7235,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4640 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1729 38),(R Z5380 u86 86),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2478,Z6486,Z2478,Z2478⟩⟩,⟨⟨(R Z294 u86 86),Z3525,Z7465,(R Z294 u86 86)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z4865 u120 120),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨(R Z1922 u102 102),(R Z5705 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2636 113),(R (R Z6676 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3724,Z7746,(R u90 Z499 90)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5044 u120 120),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2063,Z5931,Z2063,Z2063⟩,⟨(R Z2855 u120 120),(R Z6845 u68 68),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z696,(R Z4112 u120 120),Z696,Z696⟩,⟨(R u32 Z1412 32),(R Z5196 u86 86),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2304,Z6142,Z2304,Z2304⟩,⟨(R u122 Z3108 122),(R (R Z7004 u44 44) u108 108),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3317,Z7263,(R u1 Z89 1)⟩,⟨Z917,Z4696,Z917,Z917⟩,⟨Z1788,(R Z5406 u86 86),Z1788,Z1788⟩,⟨(R u49 Z2518 49),Z6544,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3589,Z7646,(R u79 Z341 79)⟩,⟨Z1075,(R Z4905 u86 86),Z1075,Z1075⟩,⟨(R u38 Z1940 38),Z5782,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2687,(R Z6721 u68 68),Z2687,Z2687⟩⟩,⟨⟨(R u79 Z543 79),Z3793,Z7780,(R u79 Z543 79)⟩,⟨Z1287,(R Z5073 u86 86),Z1287,Z1287⟩,⟨Z2109,(R Z5994 u68 68),Z2109,Z2109⟩,⟨(R u113 Z2952 113),(R (R (R Z6876 u44 44) u68 68) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z720,(R Z4254 u86 86),Z720,Z720⟩,⟨Z1454,Z5273,Z1454,Z1454⟩,⟨Z2348,Z6195,Z2348,Z2348⟩,⟨(R u127 Z3163 127),Z7047,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z162,Z3417,Z7296,Z162⟩,⟨Z966,Z4736,Z966,Z966⟩,⟨Z1822,(R Z5485 u120 120),Z1822,Z1822⟩,⟨(R u113 Z2538 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3642,(R (R Z7673 u44 44) u108 108),(R (R Z404 u68 68) u88 88)⟩,⟨(R u24 Z1092 24),(R Z4942 u86 86),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2009,(R Z5832 u120 120),Z2009,Z2009⟩,⟨(R u113 Z2731 113),(R Z6762 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z603,Z3863,(R (R Z7823 u44 44) u108 108),Z603⟩,⟨(R u122 (R u90 Z1330 90) 122),Z5130,(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2143,Z6036,Z2143,Z2143⟩,⟨(R u122 (R u90 Z3007 90) 122),Z6921,(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4299 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1500,(R Z5317 u86 86),Z1500,Z1500⟩,⟨(R u38 Z2366 38),(R (R Z6274 u44 44) u108 108),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3211,Z7133,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 (R Z3247 u31 31) 63),Z7192,(R u65 Z24 65)⟩,⟨(R u15 Z765 15),Z4482,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5355 u86 86),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6432 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z244,Z3495,Z7437,Z244⟩,⟨(R u24 Z988 24),(R Z4794 u86 86),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1871,(R Z5640 u120 120),Z1871,Z1871⟩,⟨(R u49 Z2596 49),Z6647,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z472,Z3701,(R (R Z7725 u44 44) u108 108),Z472⟩,⟨(R u24 Z1186 24),Z5015,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2040,(R Z5861 u120 120),Z2040,Z2040⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R Z6827 u68 68),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z658 79),Z4022,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1387,Z5179,Z1387,Z1387⟩,⟨(R Z2214 u44 44),Z6108,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3063 127),Z6983,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u63 Z3267 63),Z7241,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4658,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1759 u102 102),(R Z5393 u86 86),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2496,Z6503,Z2496,Z2496⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3547,(R (R Z7481 u44 44) u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨Z1044,Z4883,Z1044,Z1044⟩,⟨(R u38 Z1928 38),(R Z5765 u120 120),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2655,(R (R Z6682 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨Z503,Z3756,Z7752,Z503⟩,⟨(R Z1256 u26 26),(R Z5048 u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2078 u102 102),(R Z5958 u68 68),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u24 Z2875 24),(R Z6853 u68 68),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z705,Z4162,Z705,Z705⟩,⟨(R u90 Z1423 90),(R Z5202 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2326,(R (R Z6151 u44 44) u108 108),Z2326,Z2326⟩,⟨(R Z3122 u108 108),Z7012,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨Z113,Z3321,Z7270,Z113⟩,⟨Z939,(R Z4710 u120 120),Z939,Z939⟩,⟨Z1798,(R Z5411 u86 86),Z1798,Z1798⟩,⟨(R u113 Z2526 113),(R (R Z6551 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z349,Z3614,Z7650,Z349⟩,⟨(R u24 Z1080 24),Z4916,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u38 Z1944 38),Z5817,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2694 u120 120),(R Z6728 u68 68),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u79 Z551 79),Z3800,(R (R Z7789 u44 44) u108 108),(R u79 Z551 79)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R Z5080 u86 86),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2115,(R Z6007 u68 68),Z2115,Z2115⟩,⟨(R u113 Z2958 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4263 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1471 u31 31),(R Z5295 u120 120),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2352,Z6203,Z2352,Z2352⟩,⟨Z3175,Z7064,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z194,Z3434,(R (R Z7348 u44 44) u108 108),Z194⟩,⟨(R u24 Z971 24),(R Z4748 u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1830,(R Z5500 u120 120),Z1830,Z1830⟩,⟨(R u49 Z2544 49),Z6590,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3649,(R (R Z7680 u44 44) u108 108),(R u1 Z414 1)⟩,⟨Z1096,(R Z4947 u86 86),Z1096,Z1096⟩,⟨Z2022,(R Z5836 u120 120),Z2022,Z2022⟩,⟨(R u113 Z2739 113),(R Z6781 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3873,Z7830,(R (R Z615 u68 68) u108 108)⟩,⟨(R u122 (R u90 Z1334 90) 122),Z5136,(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨(R (R Z2159 u44 44) u58 58),Z6054,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u122 (R u90 Z3011 90) 122),Z6937,(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4303 u86 86) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1508,(R Z5322 u86 86),Z1508,Z1508⟩,⟨Z2377,Z6310,Z2377,Z2377⟩,⟨(R u122 Z3215 122),(R (R Z7153 u44 44) u108 108),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 Z3252 127),(R (R Z7197 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u79 Z785 79),Z4570,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5361 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6456,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨Z261,Z3501,Z7444,Z261⟩,⟨Z1000,(R Z4798 u86 86),Z1000,Z1000⟩,⟨Z1886,(R Z5647 u120 120),Z1886,Z1886⟩,⟨(R u113 Z2621 113),(R (R Z6656 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3708,Z7734,(R Z484 u26 26)⟩,⟨(R u24 Z1192 24),Z5030,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u38 Z2044 38),(R Z5866 u120 120),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z2814 63),(R Z6832 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z671,(R Z4040 u120 120),Z671,Z671⟩,⟨Z1392,Z5183,Z1392,Z1392⟩,⟨Z2235,Z6126,Z2235,Z2235⟩,⟨(R Z3093 u58 58),Z6989,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u63 (R u32 Z3271 32) 63),Z7249,(R u65 Z66 65)⟩,⟨(R Z886 u26 26),Z4678,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1763 u102 102),(R Z5397 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2504,Z6519,Z2504,Z2504⟩⟩,⟨⟨(R u15 Z315 15),Z3559,(R (R Z7623 u44 44) u108 108),(R u15 Z315 15)⟩,⟨Z1063,Z4890,Z1063,Z1063⟩,⟨(R u38 Z1932 38),(R Z5771 u120 120),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2665,Z6696,Z2665,Z2665⟩⟩,⟨⟨Z512,Z3761,(R (R Z7760 u44 44) u108 108),Z512⟩,⟨(R u90 Z1262 90),Z5053,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5963 u68 68),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u49 Z2926 49),(R Z6861 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z711,(R Z4190 u86 86),Z711,Z711⟩,⟨Z1430,(R Z5206 u86 86),Z1430,Z1430⟩,⟨Z2330,Z6158,Z2330,Z2330⟩,⟨(R u63 Z3127 63),Z7019,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3340,(R (R Z7278 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z949,(R Z4722 u120 120),Z949,Z949⟩,⟨Z1812,(R (R Z5415 u86 86) u120 120),Z1812,Z1812⟩,⟨(R u113 Z2530 113),Z6558,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3618,Z7658,(R u24 Z369 24)⟩,⟨Z1084,Z4920,Z1084,Z1084⟩,⟨Z1977,Z5824,Z1977,Z1977⟩,⟨(R Z2698 u120 120),(R Z6745 u68 68),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z562,Z3829,Z7799,Z562⟩,⟨(R u90 Z1322 90),(R (R Z5085 u86 86) u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2125,(R Z6014 u68 68),Z2125,Z2125⟩,⟨(R u122 Z2997 122),Z6906,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4282 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1482,(R Z5304 u120 120),Z1482,Z1482⟩,⟨Z2358,(R (R Z6215 u44 44) u108 108),Z2358,Z2358⟩,⟨(R Z3198 u58 58),(R (R Z7113 u44 44) u108 108),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3454,(R (R Z7365 u44 44) u108 108),(R u1 Z211 1)⟩,⟨(R u24 Z975 24),Z4761,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1839 u44 44),(R Z5507 u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2551 49),Z6608,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3661,Z7690,(R u65 Z437 65)⟩,⟨Z1167,(R Z4951 u86 86),Z1167,Z1167⟩,⟨Z2028,Z5842,Z2028,Z2028⟩,⟨Z2750,(R Z6786 u68 68),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z619 15),Z3878,(R (R Z7844 u44 44) u108 108),(R u15 Z619 15)⟩,⟨(R Z1362 u31 31),Z5152,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2169,Z6066,Z2169,Z2169⟩,⟨(R u63 Z3023 63),Z6943,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4307 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1516 32),(R Z5326 u86 86),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2384,Z6327,Z2384,Z2384⟩,⟨(R u122 Z3220 122),(R (R Z7165 u44 44) u108 108),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38120 ok38120)
