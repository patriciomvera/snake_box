import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s19862 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297996775047603634216) (lf 57349) (lf 57349)) (node (lf 100067236446375) (lf 15839256684) (lf 100067236446375) (lf 100067236446375)) (node (lf 9076798002144061571270) (lf 15570108496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3285391)) (node (node (lf 11476885643) (lf 819750795330633774) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1099000919121363032) (lf 1466419) (lf 1466419)) (node (lf 13060808272824844697634) (lf 972886377069412422) (lf 13060808272824844697634) (lf 13060808272824844697634)) (lf 3342667)) (node (node (lf 14161436819) (lf 1117024657037197396) (lf 14161436819) (lf 14161436819)) (node (lf 11806492703664705568800) (lf 90169885884436) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 13577380161132323242064) (lf 6443139107)) (node (node (lf 121506840682645) (lf 945837291984273428) (lf 121506840682645) (lf 121506840682645)) (node (lf 129757137682572) (lf 11140530214) (lf 129757137682572) (lf 129757137682572)) (lf 16980599003) (lf 774704903452196892))) (node (node (node (lf 2483101701) (lf 1134999473396285480) (lf 2483101701) (lf 2483101701)) (node (lf 10920940896786378424328) (lf 122610311200828) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 16711885015) (lf 118753161871416) (lf 16711885015) (lf 16711885015)) (lf 3391773)) (node (node (lf 10537279629) (lf 1080963973643927606) (lf 10537279629) (lf 10537279629)) (node (lf 16375906452) (lf 9127297032) (lf 16375906452) (lf 16375906452)) (lf 7047274537) (lf 3391835)) (node (node (lf 1237127) (lf 107764958093380) (lf 1237127) (lf 1237127)) (node (lf 117661570228358) (lf 129752305074196) (lf 117661570228358) (lf 117661570228358)) (lf 68727597867093) (lf 9150341744470226436112)) (node (node (lf 778263) (lf 122606553006116) (lf 778263) (lf 778263)) (node (lf 5436465169) (lf 107763548586026) (lf 5436465169) (lf 5436465169)) (lf 1153060609606910172) (lf 864776895999770652))) (node (node (node (lf 13221666949) (lf 819749696624312364) (lf 13221666949) (lf 13221666949)) (node (lf 102266259734699) (lf 909835982755938374) (lf 102266259734699) (lf 102266259734699)) (node (lf 53332555817045) (lf 134148203872312) (lf 53332555817045) (lf 53332555817045)) (lf 3309867)) (node (node (lf 13892722831) (lf 1135009369001033786) (lf 13892722831) (lf 13892722831)) (node (lf 1405189058262908968) (lf 8560172030501967134728) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 1941613) (lf 3211625)) (node (node (lf 118757994446996) (lf 909801897895477256) (lf 118757994446996) (lf 118757994446996)) (node (lf 5436383241) (lf 107763145932836) (lf 5436383241) (lf 5436383241)) (lf 16712130775) (lf 864770299735310352)) (node (node (lf 8191210140627507527822) (lf 122606955462698) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14631485651) (lf 15838576696) (lf 14631485651) (lf 14631485651)) (lf 2105567) (lf 1116978477548699676))) (node (node (node (lf 9740061023700435124228) (lf 9150512896649229615148) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739125925) (lf 1044946171204460618) (lf 130303739125925) (lf 130303739125925)) (node (lf 1826911) (lf 1044953867785797692) (lf 1826911) (lf 1826911)) (lf 3473729)) (node (node (lf 79724123619464) (lf 9150566958536455831630) (lf 79724123619464) (lf 79724123619464)) (node (lf 68723570860061) (lf 9395732492) (lf 68723570860061) (lf 68723570860061)) (lf 16980484269) (lf 3252619)) (node (node (lf 14698373275) (lf 891789698409218060) (lf 14698373275) (lf 14698373275)) (node (lf 14698504331) (lf 1098968476816965668) (lf 14698504331) (lf 14698504331)) (lf 136905775456473) (lf 9150666003643397701648)) (node (node (lf 417827) (lf 13289119814) (lf 417827) (lf 417827)) (node (lf 64327403610181) (lf 118760409858116) (lf 64327403610181) (lf 64327403610181)) (lf 8658067521) (lf 6715398561528040243240)))) (node (node (node (node (lf 155659) (lf 864783493874843688) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 16375513183) (lf 1384489) (lf 1384489)) (node (lf 9076798001593970114710) (lf 127557442535506) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293449)) (node (node (lf 1155085) (lf 963865983540953134) (lf 1155085) (lf 1155085)) (node (lf 12550856883) (lf 1062977062656868447) (lf 12550856883) (lf 12550856883)) (node (lf 1908901) (lf 972888576092667978) (lf 1908901) (lf 1908901)) (lf 3490127)) (node (node (lf 1243039678052057092) (lf 9150566962934502342742) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 565315) (lf 9002758786880050085908) (lf 565315) (lf 565315)) (lf 141303419347177) (lf 7084252365015470014480)) (node (node (lf 990879889489084564) (lf 1062972117538930708) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 100949364644900102929465358) (lf 127554489745446) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68727329366109) (lf 8855211860285916020764))) (node (node (node (lf 4630618117) (lf 981877084186689576) (lf 4630618117) (lf 4630618117)) (node (lf 92919873962120) (lf 891820484734795844) (lf 92919873962120) (lf 92919873962120)) (node (lf 104576584825608357357961290) (lf 134148203708472) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3359007)) (node (node (lf 11610988677) (lf 9298276005921082507318) (lf 11610988677) (lf 11610988677)) (node (lf 93696104730989123407855638) (lf 9127460872) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8121032745) (lf 3318163)) (node (node (lf 14429642899) (lf 1004384089891045384) (lf 14429642899) (lf 14429642899)) (node (lf 5436399685) (lf 990873288056438804) (lf 5436399685) (lf 5436399685)) (lf 1675407238955417684) (lf 7600833256674315042832)) (node (node (lf 1319055) (lf 1004421475165995044) (lf 1319055) (lf 1319055)) (node (lf 7584096337) (lf 129753781469226) (lf 7584096337) (lf 7584096337)) (lf 1056879) (lf 9298023790048298139676))) (node (node (node (lf 9597689991) (lf 837764094328520748) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 1004418178912763974) (lf 1417261) (lf 1417261)) (node (lf 51133398294557) (lf 1098993765584617528) (lf 51133398294557) (lf 51133398294557)) (lf 3227955)) (node (node (lf 13892706439) (lf 1080969471202066496) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550665754) (lf 8560181037701221892104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1639371844329750572) (lf 3309933)) (node (node (lf 1269787) (lf 1004418174752014344) (lf 1269787) (lf 1269787)) (node (lf 7047159889) (lf 118758262374436) (lf 7047159889) (lf 7047159889)) (lf 66528440295481) (lf 927820694518611984)) (node (node (lf 4362346513) (lf 1004418177033715754) (lf 4362346513) (lf 4362346513)) (node (lf 119861130453138) (lf 13556596796) (lf 119861130453138) (lf 119861130453138)) (lf 2056415) (lf 6420241649148895789096))) (node (node (node (lf 11342520453) (lf 1135001672419541036) (lf 11342520453) (lf 11342520453)) (node (lf 129753983303820) (lf 134155384815696) (lf 129753983303820) (lf 129753983303820)) (node (lf 778319) (lf 1099005860212703292) (lf 778319) (lf 778319)) (lf 3178821)) (node (node (lf 1204243) (lf 9150666037728258162766) (lf 1204243) (lf 1204243)) (node (lf 68723570745373) (lf 115458116829196) (lf 68723570745373) (lf 68723570745373)) (lf 7584211023) (lf 3449251)) (node (node (lf 51129237020685) (lf 990868890211549196) (lf 51129237020685) (lf 51129237020685)) (node (lf 15906463941) (lf 7305793448880598712356) (lf 15906463941) (lf 15906463941)) (lf 141303956185305) (lf 6862945485923151052828)) (node (node (lf 1315073083908046852) (lf 655423) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 51132995510293) (lf 134153572876356) (lf 51132995510293) (lf 51132995510293)) (lf 8657969249) (lf 783718700582027304)))) (node (node (node (node (lf 1138821) (lf 927833887852838952) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 105015306485810) (lf 31338833174537) (lf 31338833174537)) (node (lf 66526426882133) (lf 129756868477016) (lf 66526426882133) (lf 66526426882133)) (lf 3326221)) (node (node (lf 9887652997285959254020) (lf 1116988373153251374) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12013838485) (lf 90169080578056) (lf 12013838485) (lf 12013838485)) (node (lf 2007237) (lf 1044956066809086032) (lf 2007237) (lf 2007237)) (lf 3277139)) (node (node (lf 1220755) (lf 9298276023513268551766) (lf 1220755) (lf 1220755)) (node (lf 1613893) (lf 107762072190996) (lf 1613893) (lf 1613893)) (lf 140753663541484) (lf 9297861653864642740240)) (node (node (lf 270363) (lf 14966620196) (lf 270363) (lf 270363)) (node (lf 131405532684431) (lf 7748515307749944885286) (lf 131405532684431) (lf 131405532684431)) (lf 114852675792889672658419772) (lf 7084369465202851627036))) (node (node (node (lf 9463472261) (lf 1134999473396383784) (lf 9463472261) (lf 9463472261)) (node (lf 127554691563656) (lf 945863680263340100) (lf 127554691563656) (lf 127554691563656)) (node (lf 138003542139091) (lf 108857020432440) (lf 138003542139091) (lf 138003542139091)) (lf 3260709)) (node (node (lf 1140973579) (lf 9150449853951027707962) (lf 1140973579) (lf 1140973579)) (node (lf 1107989974220161174) (lf 127552476479496) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16712016041) (lf 3473761)) (node (node (lf 10134659209) (lf 14966390792) (lf 10134659209) (lf 10134659209)) (node (lf 5973352519) (lf 8560280123490093989908) (lf 5973352519) (lf 5973352519)) (lf 2040053) (lf 9150359758868735950864)) (node (node (lf 1269903) (lf 1044925280483532836) (lf 1269903) (lf 1269903)) (node (lf 12396716473473078771728) (lf 13153894456) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1007711) (lf 85768350105628))) (node (node (node (lf 11208351879) (lf 864785692092792876) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898317) (lf 1044943972181205062) (lf 33538124898317) (lf 33538124898317)) (node (lf 68725987057693) (lf 1062977062656868408) (lf 68725987057693) (lf 68725987057693)) (lf 3326265)) (node (node (lf 44531361882121) (lf 1080969471202164800) (lf 44531361882121) (lf 44531361882121)) (node (lf 1126004372998078634) (lf 1062924286098538504) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1974509) (lf 3441009)) (node (node (lf 10537361555) (lf 1044909887320743944) (lf 10537361555) (lf 10537361555)) (node (lf 12101532535098593296392) (lf 134151425392676) (lf 12101532535098593296392) (lf 12101532535098593296392)) (lf 66527500640313) (lf 79171280338960)) (node (node (lf 10805813393) (lf 12819251250) (lf 10805813393) (lf 10805813393)) (node (lf 51132995625029) (lf 14764703804) (lf 51132995625029) (lf 51132995625029)) (lf 2023615) (lf 7600833269868454576168))) (node (node (node (lf 5033271307) (lf 981879283209945132) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 1044950569250971730) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332555800657) (lf 972885277557784644) (lf 53332555800657) (lf 53332555800657)) (lf 3342661)) (node (node (lf 10134659219) (lf 1117010363385823316) (lf 10134659219) (lf 10134659219)) (node (lf 516143) (lf 891789696731381772) (lf 516143) (lf 516143)) (lf 16175194319) (lf 3416479)) (node (node (lf 85837127663781805736280084) (lf 12819005460) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15906463885) (lf 891802891542118436) (lf 15906463885) (lf 15906463885)) (lf 1121531563521933528) (lf 8855193845887406506012)) (node (node (lf 1417381) (lf 14094426194) (lf 1417381) (lf 1417381)) (node (lf 103367511432038939215151174) (lf 127556637229126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249050865) (lf 819747497601056808)))) (node (node (node (node (lf 1204363) (lf 963862685006069800) (lf 1204363) (lf 1204363)) (node (lf 57728185999397) (lf 122608834625592) (lf 57728185999397) (lf 57728185999397)) (node (lf 6510288981) (lf 134155183489116) (lf 6510288981) (lf 6510288981)) (lf 3277077)) (node (node (lf 10537246859) (lf 864791189650931766) (lf 10537246859) (lf 10537246859)) (node (lf 11946721428) (lf 91268592222216) (lf 11946721428) (lf 11946721428)) (lf 7047274567) (lf 3408215)) (node (node (lf 1237015) (lf 9298276025712291807322) (lf 1237015) (lf 1237015)) (node (lf 5839118407) (lf 115458653700116) (lf 5839118407) (lf 5839118407)) (lf 7852679219) (lf 7600815242275805528080)) (node (node (lf 221207) (lf 1004410480049553444) (lf 221207) (lf 221207)) (node (lf 1071978770998018190) (lf 9002956955159259398182) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 139104664527069) (lf 837755299040804892))) (node (node (node (lf 10000375941) (lf 783720898799976492) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532266470469812234) (lf 1044942872669577284) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9224371956933029675162) (lf 945866977925742648) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227943)) (node (node (lf 5301985295) (lf 1135009369000935482) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023607) (lf 972852292208787464) (lf 66524816023607) (lf 66524816023607)) (lf 8255283307) (lf 3162467)) (node (node (lf 14563942549) (lf 882780300131205128) (lf 14563942549) (lf 14563942549)) (node (lf 5973270537) (lf 93469494558756) (lf 5973270537) (lf 5973270537)) (lf 8121147447) (lf 7084387473004291375120)) (node (node (lf 1564823) (lf 1004410480183771174) (lf 1564823) (lf 1564823)) (node (lf 102158438020456222141603906) (lf 14093533240) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 115457138689183988937637950) (lf 963856088607408156))) (node (node (node (lf 13356032135) (lf 9298023798844391161900) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723173) (lf 945866978798223434) (lf 59927477723173) (lf 59927477723173)) (node (lf 16980353243) (lf 118753162035260) (lf 16980353243) (lf 16980353243)) (lf 3350935)) (node (node (lf 10035389081661512712200) (lf 113256140800078) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 35738222026781) (lf 90169349013516) (lf 35738222026781) (lf 35738222026781)) (lf 16175177901) (lf 3539313)) (node (node (lf 12550627475) (lf 1004392886252634124) (lf 12550627475) (lf 12550627475)) (node (lf 12175328513094792527882) (lf 972867685371543588) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 113643491687329514818043960) (lf 981863890047156240)) (node (node (lf 12953329809) (lf 1826876) (lf 12953329809) (lf 12953329809)) (node (lf 46734814781461) (lf 108864805060676) (lf 46734814781461) (lf 46734814781461)) (lf 2105473) (lf 774711501327269928))) (node (node (node (lf 11476770955) (lf 1116987273641721900) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971407) (lf 1044953867785855064) (lf 131403384971407) (lf 131403384971407)) (node (lf 106390194929471083827036192) (lf 8560262135479863541828) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3162443)) (node (node (lf 12013723795) (lf 1135026961187029076) (lf 12013723795) (lf 12013723795)) (node (lf 1564847) (lf 1098955282677432332) (lf 1564847) (lf 1564847)) (lf 1974385) (lf 774704900767768604)) (node (node (lf 86322065875085) (lf 891794096455729172) (lf 86322065875085) (lf 86322065875085)) (node (lf 15906611341) (lf 8560262117887677497380) (lf 15906611341) (lf 15906611341)) (lf 8389615723) (lf 6715389547731715719196)) (node (node (lf 100617059377319) (lf 14765514844) (lf 100617059377319) (lf 100617059377319)) (node (lf 119311441748167) (lf 127556905664586) (lf 119311441748167) (lf 119311441748167)) (lf 17248952513) (lf 7084387486198430908456))))) (node (node (node (node (node (lf 155653) (lf 7600923341861002149928) (lf 155653) (lf 155653)) (node (lf 95668787273862) (lf 15838576735) (lf 95668787273862) (lf 95668787273862)) (node (lf 8191327264458147414166) (lf 15838576720) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293443)) (node (node (lf 13624369291) (lf 837765193840148526) (lf 13624369291) (lf 13624369291)) (node (lf 11289668611578869858322) (lf 1044956066809110620) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1941737) (lf 990900775847329862) (lf 1941737) (lf 1941737)) (lf 3359055)) (node (node (lf 7748434236364146507923) (lf 1135039055815114836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953567392) (lf 91269397528596) (lf 12953567392) (lf 12953567392)) (lf 13577380161132323209296) (lf 6443139139)) (node (node (lf 121506572181645) (lf 1004418175557320724) (lf 121506572181645) (lf 121506572181645)) (node (lf 129757137633420) (lf 11140562982) (lf 129757137633420) (lf 129757137633420)) (lf 16980598971) (lf 7895981168451274506268))) (node (node (node (lf 4630585349) (lf 963862685677174824) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 127550328922172) (lf 92919941079177) (lf 92919941079177)) (node (lf 16644776150) (lf 120952453562424) (lf 16644776150) (lf 16644776150)) (lf 3473693)) (node (node (lf 11611021453) (lf 1116992771199762486) (lf 11611021453) (lf 11611021453)) (node (lf 1499191) (lf 107761266884616) (lf 1499191) (lf 1499191)) (lf 8121098345) (lf 3244381)) (node (node (lf 1499287) (lf 115461539487826) (lf 1499287) (lf 1499287)) (node (lf 13826056326) (lf 134150351650836) (lf 13826056326) (lf 13826056326)) (lf 13724936103172250681428) (lf 6715389541134645952528)) (node (node (lf 86441664369572614215221262) (lf 945846088077295652) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 62128917192783) (lf 11409162282) (lf 62128917192783) (lf 62128917192783)) (lf 1139548161054703836) (lf 864776896805077020))) (node (node (node (lf 13221798021) (lf 8855256905078282829868) (lf 13221798021) (lf 13221798021)) (node (lf 95669055742090) (lf 1004413780866187334) (lf 95669055742090) (lf 95669055742090)) (node (lf 68725987057755) (lf 990907372917112888) (lf 68725987057755) (lf 68725987057755)) (lf 3359023)) (node (node (lf 11745222795) (lf 927847082797678656) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 8707745983091911983112) (lf 1531963) (lf 1531963)) (lf 68727060930667) (lf 3178861)) (node (node (lf 118757323341960) (lf 1004413776705437704) (lf 118757323341960) (lf 118757323341960)) (node (lf 7047159877) (lf 108862657576996) (lf 7047159877) (lf 7047159877)) (lf 16712130743) (lf 8855301925681393827856)) (node (node (lf 2214830097) (lf 122606955495466) (lf 2214830097) (lf 2214830097)) (node (lf 119861130453138) (lf 16375513144) (lf 119861130453138) (lf 119861130453138)) (lf 2105535) (lf 1134992876326617116))) (node (node (node (lf 9731907719) (lf 94564443127852) (lf 9731907719) (lf 9731907719)) (node (lf 130303739076749) (lf 122609640030288) (lf 130303739076749) (lf 130303739076749)) (node (lf 794719) (lf 1098997064119550012) (lf 794719) (lf 794719)) (lf 3506497)) (node (node (lf 87970662170764) (lf 1080977167783559246) (lf 87970662170764) (lf 87970662170764)) (node (lf 35738221912093) (lf 107761535320076) (lf 35738221912093) (lf 35738221912093)) (lf 1957999) (lf 3375481)) (node (node (lf 8043618171440365453450) (lf 909804096918732812) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 120410416439435) (lf 90165322678308) (lf 120410416439435) (lf 120410416439435)) (lf 141303956283625) (lf 9298239956233342550032)) (node (node (lf 1351717) (lf 14966898758) (lf 1351717) (lf 1351717)) (node (lf 48933972254741) (lf 120959433146436) (lf 48933972254741) (lf 48933972254741)) (lf 8658034801) (lf 7084333443002902364200)))) (node (node (node (node (lf 286739) (lf 8855301938875533361192) (lf 286739) (lf 286739)) (node (lf 31338833174565) (lf 16376389748) (lf 31338833174565) (lf 31338833174565)) (node (lf 1777753) (lf 134154512400466) (lf 1777753) (lf 1777753)) (lf 3178765)) (node (node (lf 24740957921293) (lf 981880382318870574) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282388627) (lf 1099008066416705644) (lf 12282388627) (lf 12282388627)) (node (lf 2007277) (lf 990910671452045392) (lf 2007277) (lf 2007277)) (lf 3260753)) (node (node (lf 10182981046450943836164) (lf 1080981565830070358) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 581699) (lf 97866467393556) (lf 581699) (lf 581699)) (lf 1153054011731837160) (lf 702640712344371216)) (node (node (lf 990879889489084556) (lf 1099000914557960212) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 100949364644900102929432590) (lf 129753513033766) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68727329366077) (lf 9150359765465805717532))) (node (node (node (lf 2483200005) (lf 8855419032465845207080) (lf 2483200005) (lf 2483200005)) (node (lf 127554691580068) (lf 1004411581708681284) (lf 127554691580068) (lf 127554691580068)) (node (lf 104575551798932480008470554) (lf 945863679390810168) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3178789)) (node (node (lf 11611119757) (lf 864793388674187322) (lf 11611119757) (lf 11611119757)) (node (lf 93696104730989123407757334) (lf 115457848393736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 13282196226605860044840) (lf 3375457)) (node (node (lf 12282159239) (lf 738665112055087112) (lf 12282159239) (lf 12282159239)) (node (lf 5973270597) (lf 1098959680723943444) (lf 5973270597) (lf 5973270597)) (lf 1675407239156768852) (lf 774698306382430224)) (node (node (lf 1564833) (lf 990882084351082532) (lf 1564833) (lf 1564833)) (node (lf 6510223377) (lf 1044928579018129450) (lf 6510223377) (lf 6510223377)) (lf 1056863) (lf 8043708243428550230044))) (node (node (node (lf 10134560903) (lf 8855274919476792344620) (lf 10134560903) (lf 10134560903)) (node (lf 33538124898341) (lf 972886377539240006) (lf 33538124898341) (lf 33538124898341)) (node (lf 68725718605853) (lf 1044956066809086008) (lf 68725718605853) (lf 68725718605853)) (lf 3359031)) (node (node (lf 13892968591) (lf 1116998268757901376) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550600218) (lf 972852292208951304) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1639378441399517228) (lf 3342701)) (node (node (lf 3959660571) (lf 972852292678778888) (lf 3959660571) (lf 3959660571)) (node (lf 5973352457) (lf 120957285662756) (lf 5973352457) (lf 5973352457)) (lf 66528306077785) (lf 8855364976076177129488)) (node (node (lf 6509830161) (lf 990885382885965866) (lf 6509830161) (lf 6509830161)) (node (lf 51133264076883) (lf 655420) (lf 51133264076883) (lf 51133264076883)) (lf 2056383) (lf 6715389554328785485864))) (node (node (node (lf 11342585993) (lf 963864884700430380) (lf 11342585993) (lf 11342585993)) (node (lf 1062944631225090188) (lf 972892974609006674) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1827035) (lf 891820483728162884) (lf 1827035) (lf 1827035)) (lf 3227973)) (node (node (lf 3422724115) (lf 9298239990318203011150) (lf 3422724115) (lf 3422724115)) (node (lf 532543) (lf 118756651761676) (lf 532543) (lf 532543)) (lf 7584210991) (lf 3539321)) (node (node (lf 51131384569877) (lf 1044912086343999500) (lf 51131384569877) (lf 51131384569877)) (node (lf 13624713357) (lf 882795692287361060) (lf 13624713357) (lf 13624713357)) (lf 9445854497302812360920) (lf 7084306414808068325404)) (node (node (lf 1315075282931302404) (lf 1564752) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 64327672045589) (lf 13288210502) (lf 64327672045589) (lf 64327672045589)) (lf 8657969217) (lf 6863008542915004121128)))) (node (node (node (node (lf 1204357) (lf 927833888658145320) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 972875382422962226) (lf 57728185999399) (lf 57728185999399)) (node (lf 6510288983) (lf 134154915053656) (lf 6510288983) (lf 6510288983)) (lf 3457297)) (node (node (lf 95117487743115) (lf 1135002771931168814) (lf 95117487743115) (lf 95117487743115)) (node (lf 16443138213) (lf 7231862342004387381256) (lf 16443138213) (lf 16443138213)) (node (lf 2007205) (lf 9003056058540317540434) (lf 2007205) (lf 2007205)) (lf 3342675)) (node (node (lf 10537312389) (lf 1080983764853325914) (lf 10537312389) (lf 10537312389)) (node (lf 1459212463387459588) (lf 108861583835156) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 140753663541480) (lf 6346436645261274316816)) (node (node (lf 270359) (lf 1004400584444756004) (lf 270359) (lf 270359)) (node (lf 1071978770998051014) (lf 7969876236634862157862) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 114852675792889672658288700) (lf 9150404801462079504412))) (node (node (node (lf 10000343173) (lf 9150666016837537234984) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 1004418178778546244) (lf 1400875) (lf 1400875)) (node (lf 121510733439131) (lf 990900775847247928) (lf 121510733439131) (lf 121510733439131)) (lf 3309861)) (node (node (lf 1140973575) (lf 9298023806540972556346) (lf 1140973575) (lf 1140973575)) (node (lf 1107989974220062870) (lf 129751499767816) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 136905372803241) (lf 3490145)) (node (node (lf 14563860629) (lf 801715506838388744) (lf 14563860629) (lf 14563860629)) (node (lf 7047094343) (lf 9003056024455457079316) (lf 7047094343) (lf 7047094343)) (lf 2072821) (lf 9297933711458680799248)) (node (node (lf 1564827) (lf 1062939679261450276) (lf 1564827) (lf 1564827)) (node (lf 1728595) (lf 13288128568) (lf 1728595) (lf 1728595)) (lf 974959) (lf 1080949679992766492))) (node (node (node (lf 13355835527) (lf 864785692898099244) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723179) (lf 1062958370959122502) (lf 59927477723179) (lf 59927477723179)) (node (lf 68725718556701) (lf 1099005860212703288) (lf 68725718556701) (lf 68725718556701)) (lf 3359035)) (node (node (lf 10035389073414974177288) (lf 1116998268757999680) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1126004372998078618) (lf 8560262102494514708488) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16175177901) (lf 3457393)) (node (node (lf 10537361547) (lf 1062924286098661384) (lf 10537361547) (lf 10537361547)) (node (lf 12101532535098593280008) (lf 891802890870915108) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 113643749955258445950943320) (lf 1080943082922999824)) (node (node (lf 12953329821) (lf 1564728) (lf 12953329821) (lf 12953329821)) (node (lf 64327672045651) (lf 15570108476) (lf 64327672045651) (lf 64327672045651)) (lf 1958111) (lf 774711500521963560))) (node (node (node (lf 5033517067) (lf 8855419034664868462636) (lf 5033517067) (lf 5033517067)) (node (lf 11142328850567594819598) (lf 1062964968028889170) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 106389051217826615441096736) (lf 1044942872669454404) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3162439)) (node (node (lf 10403094675) (lf 119853210615892) (lf 10403094675) (lf 10403094675)) (node (lf 1581247) (lf 945832893065134092) (lf 1581247) (lf 1581247)) (lf 16175194287) (lf 3539325)) (node (node (lf 85837127663781805736280076) (lf 9932890132) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15906611397) (lf 8560181053094384680996) (lf 15906611397) (lf 15906611397)) (lf 1153058410315186392) (lf 9150341751067296202780)) (node (node (lf 1368103) (lf 14093639762) (lf 1368103) (lf 1368103)) (node (lf 103366625961301253300994070) (lf 129755660517446) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17249050817) (lf 8855256902879259574312)))) (node (node (node (node (lf 80273610948740) (lf 92365419872296) (lf 80273610948740) (lf 80273610948740)) (node (lf 57727112224777) (lf 12818448440) (lf 57727112224777) (lf 57727112224777)) (node (lf 66526963769429) (lf 129757942218856) (lf 66526963769429) (lf 66526963769429)) (lf 3293461)) (node (node (lf 11610988683) (lf 864791190456238134) (lf 11610988683) (lf 11610988683)) (node (lf 16376021156) (lf 7969741112153366380552) (lf 16376021156) (lf 16376021156)) (lf 7047274535) (lf 3424599)) (node (node (lf 3691175955) (lf 1117024657037197408) (lf 3691175955) (lf 3691175955)) (node (lf 98531217821735768159698950) (lf 118757188632596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7718199347) (lf 756683907872915472)) (node (node (lf 221199) (lf 891802892548751396) (lf 221199) (lf 221199)) (node (lf 8781650092016033906830) (lf 8560280133385698639910) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9445872513900345131228) (lf 8855274910680699322396))) (node (node (node (lf 11074117765) (lf 6863008545114027376684) (lf 11074117765) (lf 11074117765)) (node (lf 102816082665643) (lf 1062957271447494724) (lf 102816082665643) (lf 102816082665643)) (node (lf 9224371956933029609626) (lf 1098989367538040888) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3424553)) (node (node (lf 9731956875) (lf 963872581281824826) (lf 9731956875) (lf 9731956875)) (node (lf 66524279136297) (lf 7305793433487435923464) (lf 66524279136297) (lf 66524279136297)) (lf 7315742795) (lf 3228003)) (node (node (lf 14563844233) (lf 1004410478170505224) (lf 14563844233) (lf 14563844233)) (node (lf 7047012361) (lf 8560054952304818077732) (lf 7047012361) (lf 7047012361)) (lf 7986896951) (lf 9297996761853464100880)) (node (node (lf 1826967) (lf 1004421475300212774) (lf 1826967) (lf 1826967)) (node (lf 102158438020455122562727954) (lf 14496235576) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2105595) (lf 981870487116922908))) (node (node (node (lf 1122313) (lf 927836086876094508) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 972888576562495562) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832853149) (lf 120952453726268) (lf 14832853149) (lf 14832853149)) (lf 3375425)) (node (node (lf 79724190736521) (lf 1080977167783460942) (lf 79724190736521) (lf 79724190736521)) (node (lf 68723839311931) (lf 738667308461096972) (lf 68723839311931) (lf 68723839311931)) (lf 2072813) (lf 3277173)) (node (node (lf 14698111123) (lf 12818939916) (lf 14698111123) (lf 14698111123)) (node (lf 12175328519691862294538) (lf 990882084149461028) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 113643749955258445145505848) (lf 1080943082923098128)) (node (node (lf 303139) (lf 13154902084) (lf 303139) (lf 303139)) (node (lf 64327135158293) (lf 111063828348996) (lf 64327135158293) (lf 64327135158293)) (lf 8658067577) (lf 8855211866882985787432))) (node (node (node (lf 13624254603) (lf 1135001672419639340) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 1044957723592818776) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 876647) (lf 8707836088069808390212) (lf 876647) (lf 876647)) (lf 3244363)) (node (node (lf 14161207443) (lf 131948912312404) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 891789696731414540) (lf 1581121) (lf 1581121)) (lf 62129722695761) (lf 774704902311346204)) (node (node (lf 121506572230805) (lf 1004411578487455764) (lf 121506572230805) (lf 121506572230805)) (node (lf 129757137682628) (lf 9002983975657512042532) (lf 129757137682628) (lf 129757137682628)) (lf 8389615707) (lf 6862963500321660567580)) (node (node (lf 100616656707719) (lf 14967079004) (lf 100616656707719) (lf 100616656707719)) (node (lf 119311441748119) (lf 14093533264) (lf 119311441748119) (lf 119311441748119)) (lf 1157563659344281792) (lf 837761895305265192))))) (node (node (node (node (node (lf 90119) (lf 864783493069537320) (lf 90119) (lf 90119)) (node (lf 100066833784966) (lf 15839518828) (lf 100066833784966) (lf 100066833784966)) (node (lf 9076798002144061571222) (lf 16375513168) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3318163)) (node (node (lf 13624500363) (lf 864786791604420654) (lf 13624500363) (lf 13624500363)) (node (lf 11289920813158002606098) (lf 1062972122370768988) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2007273) (lf 1044943972181082182) (lf 2007273) (lf 2007273)) (lf 3440975)) (node (node (lf 1220629) (lf 1135043453861691476) (lf 1220629) (lf 1220629)) (node (lf 140750441922720) (lf 7231871355800711905300) (lf 140750441922720) (lf 140750441922720)) (lf 13577380161132188991568) (lf 6346382602065745772560)) (node (node (lf 720662262378037388) (lf 972858889748545556) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1695823) (lf 11140726822) (lf 1695823) (lf 1695823)) (lf 16846119099) (lf 8043555121041219354652))) (node (node (node (lf 1409392645) (lf 8855401018067335692328) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402121) (lf 129757338239036) (lf 128104447402121) (lf 128104447402121)) (node (lf 1794139) (lf 127550328635448) (lf 1794139) (lf 1794139)) (lf 3490077)) (node (node (lf 95118293049477) (lf 981884780768084022) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339772796967) (lf 108860778528776) (lf 31339772796967) (lf 31339772796967)) (lf 66528037642281) (lf 3277149)) (node (node (lf 1761431) (lf 118760074371160) (lf 1761431) (lf 1761431)) (node (lf 14362927238) (lf 882786895388934164) (lf 14362927238) (lf 14362927238)) (lf 1675407239156768882) (lf 6862963493724590800912)) (node (node (lf 1319067) (lf 1004418176631062564) (lf 1319067) (lf 1319067)) (node (lf 53331750412305) (lf 118758665027626) (lf 53331750412305) (lf 53331750412305)) (lf 1153060609204256988) (lf 8855301932278463594524))) (node (node (node (lf 2617319431) (lf 9150404810258172526636) (lf 2617319431) (lf 2617319431)) (node (lf 102266125508746) (lf 122608834707526) (lf 102266125508746) (lf 102266125508746)) (node (lf 53332555816989) (lf 1044950569250865208) (lf 53332555816989) (lf 53332555816989)) (lf 3408175)) (node (node (lf 13892706443) (lf 8855365002464456196160) (lf 13892706443) (lf 13892706443)) (node (lf 33539064487979) (lf 891787498379329544) (lf 33539064487979) (lf 33539064487979)) (lf 68727060930605) (lf 3244397)) (node (node (lf 118757994446984) (lf 122604673957896) (lf 118757994446984) (lf 118757994446984)) (node (lf 5973254153) (lf 11006509092) (lf 5973254153) (lf 5973254153)) (lf 16577650871) (lf 9298023783451228373008)) (node (node (lf 4362346525) (lf 882798991828877354) (lf 4362346525) (lf 4362346525)) (node (lf 14363025554) (lf 13153894460) (lf 14363025554) (lf 14363025554)) (lf 2056439) (lf 9150666010240467468316))) (node (node (node (lf 11342520455) (lf 1080958476085788716) (lf 11342520455) (lf 11342520455)) (node (lf 129753983303844) (lf 118753631862864) (lf 129753983303844) (lf 129753983303844)) (node (lf 778331) (lf 1044956066809086012) (lf 778331) (lf 778331)) (lf 3522881)) (node (node (lf 87970662170760) (lf 1117005965339394126) (lf 87970662170760) (lf 87970662170760)) (node (lf 68723839311917) (lf 108861046964236) (lf 68723839311917) (lf 68723839311917)) (lf 7584211051) (lf 3408249)) (node (node (lf 1286173) (lf 945832893937762316) (lf 1286173) (lf 1286173)) (node (lf 119860593516682) (lf 990882084149493796) (lf 119860593516682) (lf 119860593516682)) (lf 141303956283609) (lf 6346436651858344083484)) (node (node (lf 1315075283132653602) (lf 13557555274) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 64327403610133) (lf 127556503011396) (lf 64327403610133) (lf 64327403610133)) (lf 8658034785) (lf 7600842277067709333544)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150449844055423057960) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 1004410480989077554) (lf 22542605918217) (lf 22542605918217)) (node (lf 53332287348821) (lf 120960775323736) (lf 53332287348821) (lf 53332287348821)) (lf 3244301)) (node (node (lf 9887580933094851559428) (lf 95663954755630) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550824083) (lf 76974940848136) (lf 12550824083) (lf 12550824083)) (node (lf 1941701) (lf 1044953867785797712) (lf 1941701) (lf 1941701)) (lf 3162451)) (node (node (lf 1243039678521843716) (lf 1117010363385905238) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 614467) (lf 9932570644) (lf 614467) (lf 614467)) (lf 1153054011731837160) (lf 702640713149677584)) (node (node (lf 990878240020267148) (lf 1004396186398179364) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 131405532717255) (lf 891803990382542886) (lf 131405532717255) (lf 131405532717255)) (lf 68727329235005) (lf 9297933718055750565916))) (node (node (node (lf 4630683653) (lf 1080956277062631464) (lf 4630683653) (lf 4630683653)) (node (lf 1044928033423917192) (lf 909834883244310596) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 104576584825608357357961242) (lf 972885277557686328) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195173)) (node (node (lf 6346382602072256233604) (lf 864793389479493690) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 855784546461073558) (lf 118756383326216) (lf 855784546461073558) (lf 855784546461073558)) (lf 16712081641) (lf 3408225)) (node (node (lf 14429642887) (lf 1004392885984198664) (lf 14429642887) (lf 14429642887)) (node (lf 7047012421) (lf 8560172037099036901396) (lf 7047012421) (lf 7047012421)) (lf 16980582645) (lf 774698307187736592)) (node (node (lf 1826977) (lf 1004423674189283364) (lf 1826977) (lf 1826977)) (node (lf 7583965201) (lf 11946033202) (lf 7583965201) (lf 7583965201)) (lf 1007735) (lf 927827291588378652))) (node (node (node (lf 11208302727) (lf 9150422824656682041388) (lf 11208302727) (lf 11208302727)) (node (lf 24741897609229) (lf 1004421477447696454) (lf 24741897609229) (lf 24741897609229)) (node (lf 68725987057749) (lf 1062970465587003448) (lf 68725987057749) (lf 68725987057749)) (lf 3424567)) (node (node (lf 7600842263877932630150) (lf 1135012667535818816) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102816351084699) (lf 990866690986868744) (lf 102816351084699) (lf 102816351084699)) (lf 1639378441600868396) (lf 3285391)) (node (node (lf 6107144219) (lf 1004421473286946824) (lf 6107144219) (lf 6107144219)) (node (lf 7047094281) (lf 127554355527716) (lf 7047094281) (lf 7047094281)) (lf 66528306077753) (lf 9150512881256066826256)) (node (node (lf 6510092321) (lf 1062972119015325738) (lf 6510092321) (lf 6510092321)) (node (lf 48933972369477) (lf 14093533244) (lf 48933972369477) (lf 48933972369477)) (lf 2023663) (lf 6862963506918730334248))) (node (node (node (lf 756683911430455428) (lf 8855401020266358947884) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129753983254668) (lf 1004421478253002834) (lf 129753983254668) (lf 129753983254668)) (node (lf 1827031) (lf 7969885260326791331908) (lf 1827031) (lf 1827031)) (lf 3260741)) (node (node (lf 5570207763) (lf 117654187327572) (lf 5570207763) (lf 5570207763)) (node (lf 516155) (lf 127552744914956) (lf 516155) (lf 516155)) (lf 7449927727) (lf 3187075)) (node (node (lf 85835946946058649289785356) (lf 738671709124853780) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15906611403) (lf 7969876235535350530084) (lf 15906611403) (lf 15906611403)) (lf 1153058410315284712) (lf 756690504942682140)) (node (node (lf 11611218085) (lf 778320) (lf 11611218085) (lf 11611218085)) (node (lf 64327135043605) (lf 118760544075846) (lf 64327135043605) (lf 64327135043605)) (lf 8657838145) (lf 7084369471799921393704)))) (node (node (node (node (lf 1138823) (lf 8855364989270316662824) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 107758515421240) (lf 57727112241161) (lf 57727112241161)) (node (lf 66526963769431) (lf 127558113624156) (lf 66526963769431) (lf 66526963769431)) (lf 3490065)) (node (node (lf 9731940491) (lf 981880382721572910) (lf 9731940491) (lf 9731940491)) (node (lf 16443138197) (lf 738665111048454152) (lf 16443138197) (lf 16443138197)) (node (lf 1613989) (lf 9003056064037875679324) (lf 1613989) (lf 1613989)) (lf 3391829)) (node (node (lf 1286293) (lf 1117012562409160794) (lf 1286293) (lf 1286293)) (node (lf 1613957) (lf 111060607123476) (lf 1613957) (lf 1613957)) (lf 140753663525096) (lf 6715371526736136437776)) (node (node (lf 270351) (lf 105014366765092) (lf 270351) (lf 270351)) (node (lf 999912930287337614) (lf 9002893904764476096550) (lf 999912930287337614) (lf 999912930287337614)) (lf 114852675792889672121417788) (lf 7084387479601361141788))) (node (node (node (lf 11074084997) (lf 9298239969427482083368) (lf 11074084997) (lf 11074084997)) (node (lf 32438747504683) (lf 972885278027612228) (lf 32438747504683) (lf 32438747504683)) (node (lf 138003407855819) (lf 1062958370958917688) (lf 138003407855819) (lf 138003407855819)) (lf 3326245)) (node (node (lf 3154255887) (lf 102261024522298) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 134149546344456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 136355549880488) (lf 3514795)) (node (node (lf 14563860617) (lf 105012487716872) (lf 14563860617) (lf 14563860617)) (node (lf 5436399625) (lf 91270471270436) (lf 5436399625) (lf 5436399625)) (lf 2023543) (lf 783705505637187600)) (node (node (lf 1826971) (lf 1099000915631702052) (lf 1826971) (lf 1826971)) (node (lf 50033618231379) (lf 13556596792) (lf 50033618231379) (lf 50033618231379)) (lf 974943) (lf 1116978477548601372))) (node (node (node (lf 11208417415) (lf 8855301941074556616748) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964941) (lf 1062972120894373958) (lf 59926403964941) (lf 59926403964941)) (node (lf 12839492374438441861204) (lf 1099008059235991608) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3391803)) (node (node (lf 10035389081661512728588) (lf 1135012667535917120) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1126004372998013082) (lf 8707836055084459556872) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16980517101) (lf 3482023)) (node (node (lf 12550643867) (lf 1062972116733624328) (lf 12550643867) (lf 12550643867)) (node (lf 1663051) (lf 90165322645540) (lf 1663051) (lf 1663051)) (lf 113643749955258445950943288) (lf 1116971880478834704)) (node (node (lf 1319057) (lf 1826872) (lf 1319057) (lf 1319057)) (node (lf 51132995624981) (lf 15838576700) (lf 51132995624981) (lf 51132995624981)) (lf 1958079) (lf 7895981175048344272936))) (node (node (node (lf 9597722763) (lf 9150566939844758159404) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 1099000918718709842) (lf 96218744414351) (lf 96218744414351)) (node (lf 106390194929471084095537184) (lf 1062957271447371844) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3424585)) (node (node (lf 12013707411) (lf 1080983764853276756) (lf 12013707411) (lf 12013707411)) (node (lf 1564859) (lf 990868890009927692) (lf 1564859) (lf 1564859)) (lf 16040714415) (lf 3359103)) (node (node (lf 85837127663780156267462668) (lf 14966489108) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14832672909) (lf 972867685371740196) (lf 14832672909) (lf 14832672909)) (lf 1153058410180968664) (lf 9297915703657241051164)) (node (node (lf 30239724216359) (lf 14966997074) (lf 30239724216359) (lf 30239724216359)) (node (lf 103367511432038939215151126) (lf 13556645962) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249018097) (lf 9150404808059149271080)))) (node (node (node (node (lf 1089541) (lf 1080956277062533160) (lf 1089541) (lf 1089541)) (node (lf 57728185999369) (lf 127556167467064) (lf 57728185999369) (lf 57728185999369)) (node (lf 8120901717) (lf 134155988795496) (lf 8120901717) (lf 8120901717)) (lf 3326229)) (node (node (lf 95117487743109) (lf 927841584434233398) (lf 95117487743109) (lf 95117487743109)) (node (lf 16376021140) (lf 93467615510536) (lf 16376021140) (lf 16376021140)) (lf 6912794663) (lf 3473751)) (node (node (lf 5838921751) (lf 1135039055815114848) (lf 5838921751) (lf 5838921751)) (node (lf 118211393151111) (lf 120956211920916) (lf 118211393151111) (lf 118211393151111)) (lf 2007157) (lf 756683908678221840)) (node (node (lf 778267) (lf 1004411579561197604) (lf 778267) (lf 778267)) (node (lf 6510223439) (lf 11408965674) (lf 6510223439) (lf 6510223439)) (lf 1153060609606975724) (lf 9150422815860589019164))) (node (node (node (lf 13221601413) (lf 7084369473998944649260) (lf 13221601413) (lf 13221601413)) (node (lf 96218878664843) (lf 1062972120760156228) (lf 96218878664843) (lf 96218878664843)) (node (lf 9224371956382669815962) (lf 118753162035256) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162411)) (node (node (lf 9731956871) (lf 9150548933142830039098) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023593) (lf 882780299124572168) (lf 66524816023593) (lf 66524816023593)) (lf 7315742763) (lf 3260771)) (node (node (lf 14563942537) (lf 891787499385962504) (lf 14563942537) (lf 14563942537)) (node (lf 5973352517) (lf 11006312484) (lf 5973352517) (lf 5973352517)) (lf 7986798647) (lf 7600923328666862616592)) (node (node (lf 1564815) (lf 12819185706) (lf 1564815) (lf 1564815)) (node (lf 102158438020456222074355730) (lf 14764703800) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 2105591) (lf 9298140883638609985564))) (node (node (node (lf 1140924421) (lf 927836087681400876) (lf 1140924421) (lf 1140924421)) (node (lf 59927477723149) (lf 1004421477716131914) (lf 59927477723149) (lf 59927477723149)) (node (lf 16980353181) (lf 127550328799292) (lf 16980353181) (lf 16980353181)) (lf 3408193)) (node (node (lf 88520417976457) (lf 1135020364117213262) (lf 88520417976457) (lf 88520417976457)) (node (lf 33539064438813) (lf 93467883945996) (lf 33539064438813) (lf 33539064438813)) (lf 16980484269) (lf 3309941)) (node (node (lf 12550627467) (lf 14966423564) (lf 12550627467) (lf 12550627467)) (node (lf 14698537163) (lf 1044925280483213348) (lf 14698537163) (lf 14698537163)) (lf 113643749955257345633878072) (lf 1116971880478933008)) (node (node (lf 319523) (lf 13154115652) (lf 319523) (lf 319523)) (node (lf 64327672078421) (lf 13153992772) (lf 64327672078421) (lf 64327672078421)) (lf 8658067569) (lf 9150359772062875484200))) (node (node (node (lf 11476787339) (lf 9150666019036560490540) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 1062968266563772504) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 942183) (lf 8560280149878373056580) (lf 942183) (lf 942183)) (lf 3260747)) (node (node (lf 12013756563) (lf 136347495694420) (lf 12013756563) (lf 12013756563)) (node (lf 96718788228421268288241696) (lf 909804095509331980) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 70926084186193) (lf 1080956277062172707)) (node (node (lf 121506572230797) (lf 909808494965243924) (lf 121506572230797) (lf 121506572230797)) (node (lf 120959836651660) (lf 8560280132286187012132) (lf 120959836651660) (lf 120959836651660)) (lf 8389615675) (lf 7084324429206577840156)) (node (node (lf 100617059360903) (lf 15570821224) (lf 100617059360903) (lf 100617059360903)) (node (lf 135804250415303) (lf 14496235600) (lf 135804250415303) (lf 135804250415303)) (lf 3187075) (lf 8855274917277769089064))))) (node (node (node (node (node (lf 155655) (lf 7896071247040891846696) (lf 155655) (lf 155655)) (node (lf 100067236438150) (lf 16376127604) (lf 100067236438150) (lf 100067236438150)) (node (lf 9076798002144061472918) (lf 120960372670546) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3350935)) (node (node (lf 7453250302387237781643) (lf 927837186387722286) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920815357025861650) (lf 1099000919389798492) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1908933) (lf 8560262136579375169606) (lf 1908933) (lf 1908933)) (lf 3457359)) (node (node (lf 1243039678521843730) (lf 981902372954128470) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 140750441922720) (lf 7748380189865518874644) (lf 140750441922720) (lf 140750441922720)) (lf 132507192107241) (lf 6862891436130552741904)) (node (node (lf 8117288054694580748428) (lf 1044916484390510612) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 44535523139655) (lf 118758396592166) (lf 44535523139655) (lf 44535523139655)) (lf 2072701) (lf 774704904257503260))) (node (node (node (lf 2483134469) (lf 9150548923247225389096) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 134155384815676) (lf 128104447385737) (lf 128104447385737)) (node (lf 51133398278219) (lf 129749620326456) (lf 51133398278219) (lf 51133398278219)) (lf 3522845)) (node (node (lf 10537246853) (lf 1116992771199860790) (lf 10537246853) (lf 10537246853)) (node (lf 65424767508519) (lf 111059801817096) (lf 65424767508519) (lf 65424767508519)) (lf 7584161833) (lf 3293533)) (node (node (lf 12282159251) (lf 630578720997998600) (lf 12282159251) (lf 12282159251)) (node (lf 117661570228358) (lf 945837291111645204) (lf 117661570228358) (lf 117661570228358)) (lf 1675405039932162132) (lf 7084324422609508073488)) (node (node (lf 1319063) (lf 972867685841567780) (lf 1319063) (lf 1319063)) (node (lf 62127843434513) (lf 127554758180906) (lf 62127843434513) (lf 62127843434513)) (lf 1056887) (lf 9150449837458353291292))) (node (node (node (lf 4765048839) (lf 7084387488397454164012) (lf 4765048839) (lf 4765048839)) (node (lf 102266259726474) (lf 945864779774967878) (lf 102266259726474) (lf 102266259726474)) (node (lf 68725718605909) (lf 1062964968028782648) (lf 68725718605909) (lf 68725718605909)) (lf 3162419)) (node (node (lf 11745222791) (lf 105559559405632) (lf 11745222791) (lf 11745222791)) (node (lf 67624059232299) (lf 7969885227341442498568) (lf 67624059232299) (lf 67624059232299)) (lf 1639378441600868458) (lf 3260781)) (node (node (lf 118757994430600) (lf 945830694914506760) (lf 118757994430600) (lf 118757994430600)) (node (lf 7046995977) (lf 115459727441956) (lf 7046995977) (lf 7046995977)) (lf 2039929) (lf 927820693713305616)) (node (node (lf 6509830173) (lf 1004410480452206634) (lf 6509830173) (lf 6509830173)) (node (lf 14631461010) (lf 13288128572) (lf 14631461010) (lf 14631461010)) (lf 2056431) (lf 9298275991627431346204))) (node (node (node (lf 9731907717) (lf 1116987273641623596) (lf 9731907717) (lf 9731907717)) (node (lf 1062944631225090188) (lf 122610042732624) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 778327) (lf 1062977062656868412) (lf 778327) (lf 778327)) (lf 3547567)) (node (node (lf 87970662154376) (lf 1135020364117311566) (lf 87970662154376) (lf 87970662154376)) (node (lf 68723839311901) (lf 9395896332) (lf 68723839311901) (lf 68723839311901)) (lf 7584211047) (lf 3424633)) (node (node (lf 33537050976269) (lf 972854491702034444) (lf 33537050976269) (lf 33537050976269)) (node (lf 14832722117) (lf 1044925280483246116) (lf 14832722117) (lf 14832722117)) (lf 136905641238745) (lf 6715371533333206204444)) (node (node (lf 10773096719422698307588) (lf 14966931530) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 64327672045637) (lf 129755526299716) (lf 64327672045637) (lf 64327672045637)) (lf 8658034753) (lf 783718699776720936)))) (node (node (node (node (lf 1106053) (lf 9298023796645367906344) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 1004411580500721714) (lf 57727112241189) (lf 57727112241189)) (node (lf 5973401685) (lf 127557845188696) (lf 5973401685) (lf 5973401685)) (lf 3293453)) (node (node (lf 9887652990688889487364) (lf 1080959575597416494) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102266796662930) (lf 81372987424776) (lf 102266796662930) (lf 102266796662930)) (node (lf 1941669) (lf 1062968266563715152) (lf 1941669) (lf 1941669)) (lf 3227987)) (node (node (lf 10537312403) (lf 1135024762163822678) (lf 10537312403) (lf 10537312403)) (node (lf 680003) (lf 9932603412) (lf 680003) (lf 680003)) (lf 132507124990184) (lf 8855139796094808195088)) (node (node (lf 990879889489035404) (lf 12819136548) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 113813078204559) (lf 990883183661088806) (lf 113813078204559) (lf 113813078204559)) (lf 68726792364093) (lf 783712102706954268))) (node (node (node (lf 4630814725) (lf 1116985074618466344) (lf 4630814725) (lf 4630814725)) (node (lf 127554691580040) (lf 122608700489796) (lf 127554691580040) (lf 127554691580040)) (node (lf 121510733439179) (lf 1098986069003108408) (lf 121510733439179) (lf 121510733439179)) (lf 3227941)) (node (node (lf 1171471) (lf 8855301948771138011194) (lf 1171471) (lf 1171471)) (node (lf 1107989974220161190) (lf 120955406614536) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16175145129) (lf 3440993)) (node (node (lf 14429905047) (lf 12818907144) (lf 14429905047) (lf 14429905047)) (node (lf 4765294601) (lf 8560235087493820203028) (lf 4765294601) (lf 4765294601)) (lf 16980582645) (lf 8855211853688846254096)) (node (node (lf 1269911) (lf 1044940127917113380) (lf 1269911) (lf 1269911)) (node (lf 62128917192721) (lf 491576) (lf 62128917192721) (lf 62128917192721)) (lf 1007727) (lf 981870486714220572))) (node (node (node (lf 13355786375) (lf 9297996777246626889772) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964965) (lf 990900776048754758) (lf 59926403964965) (lf 59926403964965)) (node (lf 53332555767837) (lf 1098999263142838328) (lf 53332555767837) (lf 53332555767837)) (lf 3277113)) (node (node (lf 1187857) (lf 981890278326222912) (lf 1187857) (lf 1187857)) (node (lf 855786745484361882) (lf 1044909887320621064) (lf 855786745484361882) (lf 855786745484361882)) (lf 16980517101) (lf 3375473)) (node (node (lf 6107389979) (lf 990866691188293640) (lf 6107389979) (lf 6107389979)) (node (lf 7047159817) (lf 129753378816036) (lf 7047159817) (lf 7047159817)) (lf 66528305946681) (lf 9298086833846011674640)) (node (node (lf 1319069) (lf 1099000916034355242) (lf 1319069) (lf 1319069)) (node (lf 64327403610195) (lf 14496235580) (lf 64327403610195) (lf 64327403610195)) (lf 2023647) (lf 7084324435803647606824))) (node (node (node (lf 2885787659) (lf 9150548925446248644652) (lf 2885787659) (lf 2885787659)) (node (lf 11142112669538808283150) (lf 990907373118521426) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1827023) (lf 8560181070686570725444) (lf 1827023) (lf 1827023)) (lf 3293509)) (node (node (lf 5570453523) (lf 1080981565829988436) (lf 5570453523) (lf 5570453523)) (node (lf 516151) (lf 129751768203276) (lf 516151) (lf 516151)) (lf 7449731119) (lf 3391869)) (node (node (lf 85837127537679366701088780) (lf 1004392886789505044) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14832722061) (lf 8560172045895129923620) (lf 14832722061) (lf 14832722061)) (lf 1153058410315284696) (lf 756690505747988508)) (node (node (lf 1384613) (lf 1826896) (lf 1384613) (lf 1384613)) (node (lf 102762974726248130400518164) (lf 120959567364166) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 17249050873) (lf 819747496795750440)))) (node (node (node (node (lf 1204359) (lf 9150512894450206359592) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 122608700391480) (lf 31338833158153) (lf 31338833158153)) (node (lf 8120901719) (lf 129757136912476) (lf 8120901719) (lf 8120901719)) (lf 3522833)) (node (node (lf 95118293049483) (lf 9297996782744185028662) (lf 95118293049483) (lf 95118293049483)) (node (lf 16443023509) (lf 7969732104954111623176) (lf 16443023509) (lf 16443023509)) (lf 1099008067021340836) (lf 3359063)) (node (node (lf 1220741) (lf 1135026961187078234) (lf 1220741) (lf 1220741)) (node (lf 1630279) (lf 9932767252) (lf 1630279) (lf 1630279)) (lf 7852679251) (lf 7084306408210998558736)) (node (node (lf 778273) (lf 882795693293994020) (lf 778273) (lf 778273)) (node (lf 1071978770998050958) (lf 972868784883367974) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 141304224719085) (lf 837755298235498524))) (node (node (node (lf 13221568645) (lf 9298275998224501112872) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 1004421477313478724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9224371956933029675210) (lf 1098987168514752568) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162407)) (node (node (lf 5301739535) (lf 1080966172667183162) (lf 5301739535) (lf 5301739535)) (node (lf 35737953558569) (lf 972852292208754696) (lf 35737953558569) (lf 35737953558569)) (lf 7449976939) (lf 3539297)) (node (node (lf 10805747849) (lf 122604673761288) (lf 10805747849) (lf 10805747849)) (node (lf 7047159879) (lf 8117315080136474017828) (lf 7047159879) (lf 7047159879)) (lf 8121147479) (lf 819734302656217104)) (node (node (lf 1237135) (lf 12819152934) (lf 1237135) (lf 1237135)) (node (lf 63228026216531) (lf 655416) (lf 63228026216531) (lf 63228026216531)) (lf 909407) (lf 1134992876326518812))) (node (node (node (lf 13355901063) (lf 9150449846254446313516) (lf 13355901063) (lf 13355901063)) (node (lf 33538124849165) (lf 1099000917913403462) (lf 33538124849165) (lf 33538124849165)) (node (lf 12839492372788973043740) (lf 972885277557686332) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3506491)) (node (node (lf 10035389081661512728584) (lf 9150666030031676768320) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35738222026797) (lf 81373255860236) (lf 35738222026797) (lf 35738222026797)) (lf 139104396091565) (lf 3506545)) (node (node (lf 14698127515) (lf 1099000913752653832) (lf 14698127515) (lf 14698127515)) (node (lf 12175328519692063694914) (lf 945846087204667428) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 113643749955258445950812216) (lf 1134986279256752144)) (node (node (lf 1581217) (lf 1564732) (lf 1581217) (lf 1581217)) (node (lf 64327135158341) (lf 16375513148) (lf 64327135158341) (lf 64327135158341)) (lf 9445859000902036996286) (lf 8043555127638289121320))) (node (node (node (lf 10403029131) (lf 1080958476085887020) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971431) (lf 990910671653404760) (lf 131403384971431) (lf 131403384971431)) (node (lf 106390194929471084095471648) (lf 8560235113882099269700) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3457353)) (node (node (lf 14161191059) (lf 1117012562409111636) (lf 14161191059) (lf 14161191059)) (node (lf 1564855) (lf 1044912086343680012) (lf 1564855) (lf 1564855)) (lf 131957436039342) (lf 3383707)) (node (node (lf 85837127663781805736230924) (lf 882786897200971796) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15906414733) (lf 1044925280483409956) (lf 15906414733) (lf 15906414733)) (lf 2056315) (lf 6420241642551826022428)) (node (node (lf 88859811120682653817520134) (lf 14497079384) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 103367511432038939215052822) (lf 120959835799626) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 17249018049) (lf 9297978760649094119464)))) (node (node (node (node (lf 872488965) (lf 1116985074618368040) (lf 872488965) (lf 872488965)) (node (lf 10920940896786378440712) (lf 118753631862844) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8120967257) (lf 134156257230956) (lf 8120967257) (lf 8120967257)) (lf 3375389)) (node (node (lf 9731940485) (lf 100062001266742) (lf 9731940485) (lf 9731940485)) (node (lf 134152365310100) (lf 9127264264) (lf 134152365310100) (lf 134152365310100)) (lf 1908841) (lf 3359067)) (node (node (lf 1237139) (lf 1135043453861691488) (lf 1237139) (lf 1237139)) (node (lf 14362984647) (lf 127553281785876) (lf 14362984647) (lf 14362984647)) (lf 68727597867123) (lf 8855193839290336739344)) (node (node (lf 188431) (lf 909817291058266148) (lf 188431) (lf 188431)) (node (lf 7583965263) (lf 11408998442) (lf 7583965263) (lf 7583965263)) (lf 1153060609606975708) (lf 9297996768450533867548))) (node (node (node (lf 11074183301) (lf 819749695819005996) (lf 11074183301) (lf 11074183301)) (node (lf 837765199746654346) (lf 1099000917779185732) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1810525) (lf 129749620490296) (lf 1810525) (lf 1810525)) (lf 3244331)) (node (node (lf 11745239183) (lf 981886979791339578) (lf 11745239183) (lf 11745239183)) (node (lf 1405158271937331240) (lf 7969876220142187741192) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 7181262891) (lf 3309923)) (node (node (lf 87970997764232) (lf 1004411577682149384) (lf 87970997764232) (lf 87970997764232)) (node (lf 7047094341) (lf 11006345252) (lf 7047094341) (lf 7047094341)) (lf 7986667575) (lf 864770298930003984)) (node (node (lf 1826959) (lf 14966669354) (lf 1826959) (lf 1826959)) (node (lf 120410953375891) (lf 15570108472) (lf 120410953375891) (lf 120410953375891)) (lf 2105583) (lf 1080949679992864796))) (node (node (node (lf 2751602697) (lf 8855364991469339918380) (lf 2751602697) (lf 2751602697)) (node (lf 95119232770189) (lf 990902975072010314) (lf 95119232770189) (lf 95119232770189)) (node (lf 138553297944732) (lf 129749620490300) (lf 138553297944732) (lf 138553297944732)) (lf 3440961)) (node (node (lf 720655664502898824) (lf 981897974907617358) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 68723570860077) (lf 9395699724) (lf 68723570860077) (lf 68723570860077)) (lf 1941677) (lf 3342709)) (node (node (lf 14698111115) (lf 122604942196748) (lf 14698111115) (lf 14698111115)) (node (lf 13893197963) (lf 1062939679261130788) (lf 13893197963) (lf 13893197963)) (lf 136905775554793) (lf 1134986279256850448)) (node (node (lf 352291) (lf 14966882372) (lf 352291) (lf 352291)) (node (lf 51133264076821) (lf 115461874925636) (lf 51133264076821) (lf 51133264076821)) (lf 8658067553) (lf 9297933724652820332584))) (node (node (node (lf 13624270987) (lf 9298239971626505338924) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 1062972122102333528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 942187) (lf 9003056050843736145988) (lf 942187) (lf 942187)) (lf 3293515)) (node (node (lf 14161240211) (lf 138546787385428) (lf 14161240211) (lf 14161240211)) (node (lf 11806492703664705601568) (lf 76971183144972) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 13577312605488510992464) (lf 1080956277062393896)) (node (node (lf 88521223348365) (lf 122605479264276) (lf 88521223348365) (lf 88521223348365)) (node (lf 129755929673868) (lf 9003056033251550101540) (lf 129755929673868) (lf 129755929673868)) (lf 8255135803) (lf 7600833263271384809500)) (node (node (lf 819750800968704134) (lf 15571083368) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 119311441649815) (lf 14764703824) (lf 119311441649815) (lf 119311441649815)) (lf 3219847) (lf 9150422822457658785832))))))
set_option maxRecDepth 524288 in
private def p19862 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ad434446158d6a185231ac6590c69184632c8610801b1aa400646a78d521a9a307c6a90c1d1afe36a86d28d0f1b5434346778daa19da34dc6e90d3519d637486748d7b1bc437746a18de21a8234ac6f10d29195637886548b731bdc2dc41a38dee068a34fc6f70d3d1a5e37b86968d071bdc34146538dee194a325c6f70c951aee36686da8d4b1b34352464f8d9a193a351c6e10d4519ee370867a8c1b1b8430646298dda18a2346c6ed0d1916e637a85b889031af424046b98d761202314c6b90901180e35f8480834718a40d1400d8c060032164c2ed05910b2e17682ca885b119421643f188ce0fc21fac46707e90fce23383f287ef119c1fb438b88d20e2a1adc30d06b50d5e186835687770c3c1dd447588c611d2239c46308e52e460e68b90998b11ac6624d1b88da346a689c2f51a6133f60e58d128c8717b467e44bf897e190a669c30919a533de1768cf6998f0be4663427f85f209fa1cdc46f073510de2358436872b11bc1ca439388de0e4a1ccc46f07310abe17b82ae85670bdc15942b585ee0ad2168c2f505a10b3e17a82ce881311b4204440788da101a202c46d08090ab617b82ac85630bdc158440188da1002201c46d08050c0e1798302887b11ac21e443988d610e221dc46b0875333e2368cce99b30bdc66c4d7181ca0144101463b8dd218ea326c6e90c9935be02881c096132c242934d6d83aa03926b5c15503092c2631f86dc960b2c145844d6983a60c1a6b3c6130db9359602880c30405358e02c83268187031c061801a9ac30bdc2a1812305612e4623185ed08e92c1e16c8d5c960b2c1458383ed17212c161ed83d71609357e1718d5d889e15fa6adc2f9017e331a6acc1c505b2355e0a5817098ef0fb41ed8c769a8b057c05d81c08d331794233814f076a1a7c35086f70de21aac34c82c303260fd2313c6670c4d15fe0e68d44829f053c2bf83b5085935560ea813e88f3118c23c4d5388da108a6a8c2f702460ab26a7c4630bca0b0c2a98d4d8d5e1b9e37486e69163118c0e3844f08e91e7645887a70f3a0b5c3c54b9982a6025c0c24b958be2135c2ce4b0996122e641ec8b949a972fa459183d91815352608083c49a8f112422789149a8b118c2f684751a02329a215c14d076a10aa458c8b110ae0b6442642d385ea0b4a6a1c1a5035e04fa6a0c1ad037604fa69fcd37039e06bc0c44d3d81ee0f1a1e5c9ad134a0f2c4d44d3b809a081269cc46b08da0f02142c1e1050934de0e7813e91630b7417188b09a6b097456c4d3381ee0f12698c58305a5182635486089a5f07540a24d2d82460aca182c2f303ae0c12695c0b504e50b5617a82d49a530bd42c182d49a4f0214122427d85f209f2692c2f303a60c0a691cadd15c2094c5774d2183be01bc11c4c799a4231e419d8c6c9a430d1c1978c869a3f17142dd85729a3b17742c94d1b824a101265dc30d097e32ec321466f80520c4a321c1df00e608e231fc6a90cdd18e60d281af02891876076802b07b607ac30dcccd0211184e354861a8a77196430e42c3883611d208dc3af039617a423184eb05e202d416186ab0d621bdc36a86290c861bd430986d31a3209cc06a80d70a02140c119849b008a01bc00f84bd0472190431f86a90dc2180c35d8639001a12040fb811b0a76068c2dc81490aee0b5268cc4eb05e202d41384d17817e038a68ac5f3060d0bfe2ef82eb039a0b9417f4d1388c617a41d784768c8f07641834147804233ca073c6ed0c8d038607381a901c1050e0a181a7028d344608083c885530bbc1544cfd85d633f2687c65b1a1b1bdc3214d0b8d5a188637886209a13075c683c125028934162758502872f11bc06583969a07118c0e68cfd08ee340633186b38d6a1aca67fc2ef056e33f60e6830099f700e4078801a99f3048c0eb814499ef15fc0a782c8831f11ac17a85850bad06360c681a5031d33d6279851099e7076c12c81ea8aeb160c2eb45718aea16f42b84cf18d8a18ba677c589099533b600f80d1011d33ae24086c30dda1ae2674c58907d614a266dc1db004e336a673c25b19cb13ec25d84c899c712f412a84c899c3073c0a04179815a05e40bf81c099bf19ac362c6e10d8933762c585288c03180436d852899b7096c0f54cd98a8a04bc1584cd780ee335a33cc6790dda18aa66bc07519ab04dc09881c099a700b41f6831299a30f6c076810a999f15140978404999b18c430cc6cd0c31158e2af85630bad332e2788510999306a40d3827d0b9a0aca663c4f304f933162c08438998701e405645158ac215a42eb450f8a1e16fc28a4cc18976132a078c0f301e207021cbc4f5072d09ee17c827a8b4b11bc27a839a8b47168c2dd85a4997f048c09f467f88de0e5a31ec67f0c7919ce37686788bfb17f43394cbd8dda18f2360c58b0995194609281c08c0f181c32846918c021a422ffc5ff0d8132ee1ac86050c8132e633c867f8dda1b0a302c6050cfd18de3768636996f1b8431f4cb58d6232ce36a8612825304a4096801a825704ac093801a9963048408f801a860f0bcc1834caf816a035a656c5110906144a655c059040932a6235835d072d329e17582fe994b2b7412d8ba899472b645a78255167132860e781230289327e196834706862b1a0f3c1db03cd32762e185bb02aa0b4a64dc25d04a62b7264cc25304b22ce264bc1cd05f9) (ReplayFast.packedGroup 6 0x27f273fc9db06ee280273ec0ed021117fe17b89b705f20804112892f090e26dc73785ff13b539ee2c78cc08bff0cbc4f0426184c23962255c5ff095539e617a82f71cef03d414748a3856e228a6e1cdc3095539d603c82469ce701bc0474e71810a091a737c2f705f239b602c82069983199c6788cc09cd718ac319862f0ce6183c3628359011e0e9c2644e6989f61322733c3f91ccb013c1924e638c7e0c4a292c6310d761492730c18506ea062272fc2f505ee3976080828e9cb706e40d5813e847f0bd417c823e9cb30bd417c82409caf04246b385269cab01bc048460d8c1a18ba11fc079047d33360158109199a07a2729c13b045134ce1fc8d329ca30fe41924e4f8a4e393635d86309c9714642934e4985ee0be40ffc04d03fd391e275850085db0bb42be85b89bfb06a40d88dfc9c8b17ac6c0c1c91b01390e2fc83049c8317d4259850c8b2b15f42ca41a38036030c0d1469d8a6e105c2a9469789d60eb42814687835219fa2d4c0b70d3a1a5c34386ab071616a47184e3f83ae0c0a37ac5df0de938f605d80bd003538ee0338063003538e60a58e378afa0b2271ac5df088611da719c5ed1c6137560e583a51ba938c60e583ab08f138be22888209c5b085c5a64e2b953e2efc10d8b3c9c5304ac00d828b0561389e14682d28c471afc3114cfb80f233ea712c1d90605388e658813e9c43112c22488fe95bf2b7c12d8b3c9c3f14843704d2d894a34b270ec12f08111bde2bd86f682a305440c240fb81fe03ec0e048e985ea05540e048e582aa0b523aec91b073a23a23a6c74d12361d841d288e88e9b1d341d783a711c91d363ae83a30e99386e27a80cb07313866126898e9b1b03146c64e17967e2b841268b9e9be304746f84e15859638446534e138596384632a865c9c1f01e41214d7f839a35fa706ce0d0eba0e844724e0d87560e743a64e0b83da09b2367c5b90d9d38266dc8e07996a0352702c0c703fa09f2701c0310159380602281f69beb13d46fa46578cae05c26ffc6870d6137f6055818499ef194c67b4dfb824a101a37ac4750dea164a6fcc2330c811bde2ef86f69bef030c13e4df5819609f26f9c155031137c629f82a89b630e5c693864086c30d840af843a8d0b36c43424def82b607026f6c05b01ad379618385bd0b7e3792313c62702e5195e31286569bd700e46614de9807202b20d1c23d04f50466176865303460b2408c82810561379e0d8843a9bcb07e413e81b70565378e02c832499ff08ec320c0cb19fd003600686409bc306c40724ddf85c637626c8c5811b21377609181409af307346bc4ddb8176038a350c6a10d5910a61da84289bb3329c0b98dd78c4a198a6eac0b701a9374e60182591689374609284089b9f17e43234db5829636d26e6c15102a6006a6dac2e11b6934560ec8d148d9f1b3c2804617894e017c30b4dcb8b7a17142d04dc98c221b2a6e3c5e105b636026e2c1d30bf20c1a6e1c5ff0c59370633186b308f136fe11984c104d136f60a582d902e536ee17385e1194d13b617084ec9b7311442ef84769b6f17cc1824d058d621afc65986ab1a1a02d42758d0505e2085406b4db58afa0b2a328c46d0ca119de33b86b09b67044c087801a9b631a6c1fb4daf82ae36426d6ccb508f136ae0db813e9b5304ac1594da781720e2a04ec451013935f62c2843c813b071c1d7808b19fa35f4358819b19660352049c09d0126006a6d2c413063214fc08e83f68a7b136428744ed8afa052c17684510bbe071c23186ab0d5a194c31086bd05960b240b881730b2a164c03784bd0a3203ac26486c3197a039c3148237050a14f427685b89b4701ac06fc1d501bd36861d78d789b3f048c158438989d20e226cec0b707160cec2814d9b816a36066538d8101a9366605e80e49b2f08ec13d46278c4e1bca6cac04d0405332e27880c11996038c1b8867e8def1bdc23b4d9389e232b26c8c35d0875363e12d8cdb19e2132a6bec1c71af936361af80869b17030405080e29b130d740b085850875141605180e289ff14142d484fe9b0f07146c2c5eb194d360e06080e29b0318543314d7f8bda329a6beccfd1a1605ca6bdc0bf1a0535e62f68ca71aef340423b4389816e0e226bac4e101460e0a6b9c4e91a9f0c641c546d98cca1b626a2cbbb07c22ec269acd2b08f134c6025806c829b05342bd83b5085934b627485029a571acc36b4d0389e609ea67fc4f504f533265568aa307c22ad230bc0d70c2e140a65dc6910cd932be2bd842c992f06dc0a246f78b2a1bd635e86ac8097012402581c08c2f185c36c46f189e20e62377c4f10a151bb62ef845108e91ba61eb8b1082370bd408d4179807205e234cc5370d311b8620d8d4e8db70bdc696442b88ca10aa161c5e505851b561758d028da711ac6a2414f88ca053a366c07319751ad612c8d3485e30bc4695461d83b61872354c1ab199107ae01581ea850717b467f41e183c20a0a180c2eb060109c617882708473077c11c423783be08da344c1c9195d11de231847685570bbc15541f783ba07da139c2f104e509be178826e86b30c341ac41e983b607a20f2c1db03c9199e0ed81ea850f0784143431b85d6325a17ec2eb05f90c4e184831286170c2c18d43b9861e0ee21dec30f07790e2623483888853119421446658cce199230bc6670c2d189635a86248cb3)) (q (ReplayFast.packedGroup 6 0x25d64ba8c7292ff0d044bf4989865a0cfc5b8497f868e0cbc6424975869a0cd4637495d92ba2b3c1968ac492bb0cfc1948ac892ab17fc107820b14391a8e23780c103811a3e351868e928713a405b86630cc2185432c86bf1b3a035a498c1c70bda377a36ac5ed0da9246605b83a709d20e2a470c07904891b4e0ea86d31c7617de2358dee8a0b17dc18241d9818207642824473881a053c35084728ebb07146de466b8d6e199432146118922277a2b5ceb30f61148e46d88fb074a1d4a24cc22300d90f461ed8526879703b41ed8108876f39340f4436987ae29220efc36903be0de44ff81df06d225fc2e985c10a160dd44ff85cf08de28f450b8a2f09f60a5c2b68a3f0a9a1d721b4c01f12b9077e2e485c1091e16844ba848f03be0a5c1b48a8b150e163c513436986d216242c68a2486d32a142c58a2083bf25d42e089ff0b9e11ac14b856d13f6282c4ea854d123e24642208904803f007c0ef836911c1077e4ba856b076e007c4ff85d30b82077c24c89ad1d720f444d483cb0a16268427d847111f50f464ff8ec7131a12644d683d1126226621e8c4bd04aa01bc1848029128626d475c89a507a219bc33486710cd61a3430886c5052a0244265899308963a5224cc367133225541a189a883bf27fc2b5801f1d8e125475c852303be27fc2b5801f092a0d0c24c452389320d0c29144999d721264291898912aa29b24c4c517052e255454045239d7226fc51944999d723b1c24c81df938e26e451981df04aa12f41878ceb145d126676384990a4627042a6898889330c2475c81df097a2554536829715020f5c33786690c52126c24c89ba8a47262475c89c906120f5c337866d0d76148c2c589c293130a5c4e74955865a0d1c75f813b127d250e18483e719de337c337456b928627fa1dbc9ff0ad60edc4a1c9891d7e295419d833712aa04ec53f43b792ea264400f8ec70ad6250c4ff81e30112174c2e0850d04ce0edc75c89f4876f076c1db8ebf13c50ede25e849913de0c3c236846b09f633ac43683b710e526fe28d8517141a0a5451f4991803e3b1c4df494384b609344e6456b93fe25fc00f836913bd007e2b5801f1286009c4f38a0504b6336c25d807114e9250e1b988e19212277a00fc8e113fe007c4a1893189223b2a00fc943003e24c453349438052277a00fc01f092a24b47678337133924c600f833312623b3c4f148e191c228142478990921325fc4ff48e191c224244c88297141524262b588e113b2279c75c8a431212130475c84951285242628e890913bd290e25d807108d619c4335861114b9276612e89d886b333941c386c30ce60d624a1c9ff0ba617044d0850b19ca290c4a186c30ce60d641c38ecf133929d623586330c5e183c52ec6c50122132c2c3c1650b0e117a521c07119ca3724676494388da250c4a4894500e212ec27d8ce50d861b24339860f06b20d6c75383a511f60ed4485497f868e0cb419f8a451d9e2512484c9ff0b82173c2b683431aa62422494c1cd0bda0c046808b90921328dc5408e8914d915ae2b588e091ef242447b48e191c227fa484c8fd088a1ed2470c97f066625ec767834d125115ae76b89fb148629747658eb913fe17042e7856b11c23ae44848427069e0cdc4a48ecf14912426236846b122a104c48448e188d611bc5368427122a23841ce8a6694bb27ec76b8a431d7227fc52e8a750a9627fc53d8ecf149a0ccc5334a7588da11ac5408a75084e107c20b890694bb151c6a94a4393fe290c7658a5c94870d3c19b89431d9e290a6b1c3a5016e072c6d680d6937311b4237849b093226e46b18a2a937711b423789bb1ac62932765c5c10b9e3b2a76bc49101120df276ac21903d135366a6855a9da714642944ed18976109c1ab4ecf88da11bc75a4ecd8c0219b2765c56d1aa533be12a8cee9d9311ac3db88f9088a23fa763c46b08de3b1604283649d8700540564ec188da11ac6884ebf88da11bc18f4ebd838e34ac23b4ebb8bd20ebc67e8d2b9a56140a6d1c0a31b4529ee2368a7b082e107c20e88ec94f729ec4a6834d14cd3ae6236846b1d6f03dc1e14eb5809e0c82759c7b70f5f110c3d74eb18b0a058416a4eaf88c6113429082c31a9a155a756c5f50ae515d62f8857483d7096c0f54eab99b639ae03884bb1cd539a62c486cb899a1b2c31a8cda99d733ac7344ea982ce3342753c071011d0d6603884bb06b1348625e82551a413a9612d861c8c37186c66d4ea38b8a16f4750c5330b3938762a28e1c9d3f10bc69e4e9d8c6618fc74dc02f06253a662f684769bb307146ec4e9581de3a5274bc02f0ccd398e0178e629d2b146c1dd4e9399ba0a62748c2a505810a1e00482869cc7398c3334e8f897a132a746c6650dd53a1e2f38300909f0b9c42746198216186433683129cf300b473c8671062539e60758e869b8f07246e34cdd9cf233744c74e878a76042266ece8f1d1a0a4472f89db12e227c44eb8cdd1d0e1b72747c293140d3a362478a009d17097c11f44c9897a1322744c3d7062539e673c897113a6276c72f8e8907b227c2744c5ff1d0b00bc7424e878c7e334a66ec3db0a2e3372742c20b1cc607a249ac5ff0416083449a4e838bfe07cc1144e818a9a149a731ce630c6539be12d81e699df12f467749e183ca26de67884c88bff26dc2ff8e6f13c20ccc4f545ff8bfe) (q (ReplayFast.packedGroup 6 0x30be60f83ed164111c62388454985730ac1f683d9189130ae61783db18553c0627d8ab29dff2e941278c109dfb304c1f68b1a9c572fa45f083e5162126467158991156208645484efb9a960f6c1f68bde8a53145c2944ef79dee250a774cee917ba3bec5514ee99dd23bec1948aa49dd33ba45544efb866a0d045ec4ef99df20d2c19e8aa29df32aa41a28bdc9747300c1278ba29def120c77ac3771de33bc4779caa918020d1c5ee4ef19de20cfc1a68aa29de32ac41a08be49ba337442114d8b85b2362a54bca971065209e4138417083e208a76fcedf181d3bbe6d08d2e84ef09dc1214eed97fa2ab41a08be09dd732c40a248c183aa2302774c32f17d53b965d88bb3065e2a7a770cb4504b62b9a5f8cee11dca2fc41958be49dcb0cdc1a18bd897532ea47724ee78a66125a76ccab1068a2f925d0cba1049e2d0264ccc991db22f941948bf099332f745f5832d18012ea664c8ba904962d3a12acb9f04aa2f5264dc25119362ea2772cb9f17aa093c59f4d2b8bd234aa6c5c14b1bb1321e6f0807b024a321a460cd8b027d15662f3855906011e6e460878905ae1e6a771cb6d094634aa462c4a30a0504b62e6812d063d230e46283a911853b866078bed065a2f8276fc33f17c13b762f583009db717ac28046e98dd22c6276cc333067e2f6276bcbbb181e15346094ecb839a17b423c8d011afd3b1e297856c9d870d741ca4eb38db23612460c2e305b2212a306c24d0c191e6646082db05ce1e62460c8c105b21f0a757c7070e8919de2ea85d3048e19dc03e81c09d53148420d844d0de915667468558808f011c0fb47078e0e1c2417087388e0f0b6c17387069bdf073423c4d6f9bde006a569cad31ade081a753c4d71285290e2f28537082a290a74ac101078d3a4608a8d369d1304541504dbb851236ec1694e73839617941d58a549cdf0e743a7498d931a1d0271cc4af0a7938b60f6822a9c43040470e4def8baa174c07c8b30991b088c15946778102091a1a8c67706a1321e192839485fb179c17e4c818f4622b417088d498e317942f388d095a701541034ac7991a2b4c1a68333158d2b4e5698335190d1d6e3ad8acb18e20cbc6404c8d9596323419d8c809b43069c6d04de5814603826f0c5d50ba6377e03b80750381370601e80ac8e331c741ce871896d3014c19143f78a6e0c645b483f6904f20bc20988269b5b32c46d6801a9a7f073c08a8d3f031201a40328dcc9b7b06946f04d138512344c6ddc1af056136760d38d9c807700ec6614db9873a0c6423c8dff1b4d0e2e1d58728817302e41ce838a9b5f0ddc2874dad822204fa6c5cd8b028536860db80e49b3b06dc0714d9b834a0c1a6c5c125084507460e88d8a9b23055414482d294eb1e24173887e8803128c437412d880a100409683228d5337940fc86a890df0ae42ad486b90d621e4209886e90d7107c20b886a8b4f128c53a455d8252101a2acc55d0b4e15626bbc157078d35ce2df85cd1ae314c42b64d4d824a10842034cef838e1c22394c39d0e5133ae03e824299bf02e41c5c11d063214fc1c54c9f85ce1e1a1a9c4a906a532166ca8d7098f3179423c4c7389a2143a637c28919b131b608e83f496ef013c1ca4b6f86522dba342c5df089a11d21c5c68507152dd64c48b7694db11441738a6c96d707e4115498993122daa5b8c2891a2510ee21d843702b60f1218dc5ed1aee0c6a5b6c5e908f12da60cf838a950f31e454348c3873e230a598c0fd03812bae2c7858b189d2b3e0b08159078d04be09782b295930ea43964ac5805e07a233cc1151bd10aae32582aa8c1b009c739860d03cd05de33c835a82eb05d40c8817695830fb47314a0b951601645054abf9202232415c88a0952f202c15c87f2952b01541024a93952e2a541a5833d15252a565b5834515292a5e54b8b7506822db2545c05904052316462839d11a1176e29c85da950f2b4c64f8abe87ff015c1ff8324950b2cb44ba8b329503003c7614a5d839a297253fca7f0fa119de33b847894ff0c643ea4a7b86320fda53ac4a90fb529b65c88d01063529762f68dc10635295620f8a439a9a11e251ec1f90565289e0fc86da8ab714e42ad49f593ea1f6a512c04f0645288641a82e51015282e27a8322940b203c174876a93eb128c3ee49a58fbe1d9417387ce9287171c2df8ea08def0eb44a1461b804e186a239c44108e5176e2ed89a48887110c37b45a9874216a24f3c1c91b351a6620a869893c7009c73749d9805607a22bac2f50ae907ae0ed81ea93ab009475449cf888a388204ec2e9013927361cf8d729393072c6d0414d88920532215c44908550b0e23182c280df095403749c785c6361a4e1c2e11c7127060e28dba937f071c6dc49bb88b23642337c45b1b5d0c26184866e863717b418d41df820a077a4dcc0c10de126d60d281b101c526b6199833f16d101be03784bd046d26a61058e90934b106c75742a98a720aa24d0c229091208ba471c4771bfe0e2a3adc75b06820cd4636475b958e0ca455f474b835e069c0c347498e961d241d083ad11c51d263a58749073e1d6a3a5c3ab07520e743a5499380a607024c8c21d1c5926361d088c292ff2ff455680d115d525d61f383ed166125764c6895d12fe0cec4ba495d931a257455e8333158126364c8897f131a25d24c8c95d157526364bf834d18d5) (ReplayFast.packedGroup 6 0x11ec1d68987011e34cc002830b14a1002e53084bb06ae19cc361868f1445000e24a8333069a0d2418a83b108c2000c4a08a5f133e296c1ba89631d4a04ec4be40038a2e0c3c232846709760d5c340867d0c0a18d434883b9077a0f6c00580030c0612840f4892b12da269a1d8c4fb092a1b2c1d8893d06ae24cc33985890d861a4c673837512c2249c7338966927b250452d8e67148124ce25d83571972131a349c94f149e24f473243b189f6296452384bb06ae252c33983970d86339c67284c712ca0924127858906ea383c4e5431586920d34199836b0d261254365831506ce0ec2365c92b1336269c73389a2876313ec4a9894b06ba0ec428c89331cca24f43658a6b1d2a284a499c9471d2a24ca4a5c31f144a252c1fc894692a72584527825b1cd10ec61d8894b128e0fe41e043b189f6013c732893d0d96259c535825b004e34f41d889850d7633a2365c58909f60fe44b2825b0d9524f653783f914ed1a4e1b584fb069a0ccc24a846508ce145c18a846106ce25a44d5894f149e096c013804f144a0ec41af86910d26006a492c5f50a151a4e07483bc8d1f096436041eb83d628222fbc46508c617da1dcc46508ce145c1dc41eb83d61a3c1a0833f067a0ca44a88a7914a239941fc8a7108ce145c23283d707721a4c29d813b130e00b473e468f83d628e4199834d069228a449c8a351cca0fe45188463027610844bb8a1507b6153447e446188ca119c28b83d308c21a3c1dc446188ca118c2c483d308a90ffe03d801a83d72774244846106820cf4194895303d6252c5258925134e2894027802f07fe29ac49e831319a60f9c4c28d3d14ee00cc07b84330036031466a493d8ce218d46798a1e83d712240f5892b127a00bc1ff894712470fe4192801707890ffe2328467197507ae244846508ce07ac4cd802f07fe32ec52343ff805e0ffc4b0825b1d2e398c73583e707da29045278e9f12f10ffe232846307fe0c4c334866d0ce61a941ab8a4106de293c2fbc58908a90ffe1f6813b12f107ae2448a251cca0fe44d989a303d60fb449141eb805e39941fc804f07fe0c4c33486710ce618d41ab8a59071e17dc4b281eb124704ec4c045f792461194231803100f6006c09e85f711e526ce232846707ae145c1dc86910cda0c4c669802f12db04ec4b649538912120c232846714a626cc4a98a7d1cca00bc1fc8a7319770f5c28b831319760ee2795c07500f619fa1abc46908ca12ec1ab468b843227621d8c46908c618c434581e707620824067806c9e5303dc00d451b8a360a12793c0631a5d3c9625d835a9b4f13a422783a31b4d3b662108ed89e47114417389c88637073418d4499806a013424c45d785ee150c2eb4ca58bd63292790c05906452a961958aa48caf052c32b8db49e3f070c174808b02e53c761728ca69e37072416b8ca69e330b4c081858507813c5e0f682a08a0313a41d385009dfb17a477e4f158bde166a2a9c5e3075e3bf435786b10dce1afc2a985b30a053bf60e583af08f13b662a08406994b13ac05a8616869f0d3c5568c0f068e2f821a7ced9069e0d0c5514b27994a2c9c10c8213166936ce1e98b2287ef105c1fb41539bc609f427a831e8227044c08782f9018607040a98db29df7006c061804d04f923160e48ca68def07242f586f7194d1b462f188c487ef13a42f184a30a061b4436b869b0cb20fda771cee30725042e0858c7e9c573bec77e8e2a94f714dc20b8a7a9e1f3c3c5f18c1907da2c72789c28f05313c460368049009e0e62783c3a71c8932965df8ca516792d9e1298b669dc70c94029867e9d7b04ec1504ea1809e01b2713c81f09462072604cc0917ca0f6458f4e1589c2168a6c2c5e307523b8a138c0ab031908d62e385bb0a21064616b82350bd613ac0c88271032a066c70a41918c8a343432a865b059606446c2410d8bea144a083c10d0006041a6d3c5e91d791da616d87689adf2d345a28333168532060428e711c4e006a3fcc76b101e0b843fc47998f32320234cc4410d3131c62f18c709a5713bc6d3412f8a8a04ba30bc3ad0c2d16662e385bf0b323a82643cd2b16d92c9e5c4820b169916665938599090612340ea8f111b062c9c24784830b321234788806300ce075406d8c871ade0a646f0c111003516662468b27091e04ec14c859900c6019c09a81d50baa171c6f089b501c61a8c05d801b06fa040421c83649bc32c9c247813b0532018c033813503aa036c6f08d6e8b3316641504ca5841e2e0259bc21304322cda5c7cb8f1896083c5ad4ca39dae153c2a88c1c97db0ca45f6424d99463c1c652824d15dd3c465128bf09df738ac1f083e31645352e41f81f51071324e10f863b0cbd2fbe60a833317dd2cce441888505b21e3a085cc9307b22cca046c1690216002404646e99df61ba46a54b8397062f4a787cf0f16460f9c5884f0f87d60fa45f44f0d968a30041078b8497072cfc1078b829e170ae43f7489b9136229e15b82bd114d1fae3f582d90ecd085654f8bbf042a2e02784c7cf0fba0ae43e54f079946093c65246d98db2361244dc8d30576226a782c8090fe20ae44174ef7839a071c3b54edb8952129c48046d98db23b6a595c79b10a92126428878105b22122593cef701c1216e43288630746216a592cb2516560f5c593483d857a0aec41e4f03842e2a62624c3750b35)))) (q (q (ReplayFast.packedGroup 6 0x3412467c021136e079a285c289055e0ab42e2850a876f150c1db449d8b8a16ec2b74047893a011a460c5c50b391a860e58e0708ed11d603580e0829b11440e385df081a05343508474917f0a2414c4617816e13a430b48bb85120a6a452c41f1b0916a618c8da5082616a244ac5ed1c66340478d45a581961692438c1cf022a06220e9c1d3031120a66558df48f73073c47447598eb220bc20e881a8eb3107c20c881e8e2f0b6c754470d824a10840a046f59bea0c8a1c8c28907211bce29885708ddf151473241938a72064a2cac2db0b290d4620f84a906a11bae2788a248dcb0754665436588be0d92371c2e30e211b2e2f785728d6b10bc22f44978a62125a34ac101199d1a4e22c8cc48d032de42a68b7a8227073c08981408cfb2d742a58b608cab1c5c15c87148c9716f42e68512850f0b14143823884fb02fc13e4645818211a231ec1250a8210842024627816e104c4e68dff1df9181626a85108c07071c22284768bfb072c63c45fb82462a522f9cc9b1a4516de35a8b4f04ae2bba2dac29319b116c6102820100a209ea2d5c42f078d165e0fc827c8b0b0a64249829c8acb150c36d455b889e1b522acc2891ac1132e16c8d86897f094c265863d097d05ce0a582e102e515561d386d88a53123c11841958a2e03b472b40d980663ca2069c0d3032a036228dc3df07ba2c8a285c1af05a50fbe23a83ef0d2a1ab2264c0b71e0d119e16c8d870296384a232c4f10a2510f615e8642841b082c1068a9e88773c0c5c043ff98562c921dece951c3903be077851a86cb0d941be43bb804e096c75543b789663ab21d8c2f7024e2cc41c8c54305610e3e14582ac871b37340c2437b804a059c04842ab936e278a0fac4ef19bd064e20f85e509520aec0fa855b14aa1b8c0c982aa86af14bc2fe4315856e07d45c041bf837e06b423780e30e910c2e1db852885fb03b41ed82a98a2e0eea0ecca8b01963c820d0c451038e1bd20cecefd1a023b72079c15f0c05023e01883fe80170c2c2c840038006121424880f3011e289400540f381e61a020cbc7bf075a1c32079c19701e616fc2dd835d072619fc18a81a9018a0fe469983c51cce004c711419788c61194079837b032e119c48385470b7a000c2db85b1033a06844528cd9025e0a040f981d9119e0af44148a2718de0a5444a88bf05521d641d6891305e217c432289170caa0b6c16442a980d623020ecc46308ca03cc1bd80030be617e448b891303b2122c24284a315110686231846501e60dec0cb80030572233c2f9891703b219f20cbc37b01e61194231838d032e245c2f985f1119e0d5c4894197871a0dec1c886eb0cca1b8c32580f30b7611940cb81a108c6076446782a905f90766079846508c617e448983ad098a1d640ec8870871b0dec1c886e50d7a03cc001851d0b6211940d085ab08c60e3c48983ad071a1d642f981d9122e21c40e8859105d21eea1c7c5f10bf2245c1c788ce8723000c28e85b50b56155c1a48554871f16ec37186e50c961af42c882a985ce0b6c3dd88bf193a364414082a911490e361bd854701e6000c27c84a30bf6165c2428a8886af000c28e85b5032e16ac27d835686f703cc001846508c624542b28680862b0e4c1c7867e81e7118c079800306f60c5424584850dde23ec1ae80030916124421f851d0b6206740cb846308b611641bf87b111fe02241c882e7060a231a1bdc37b062b1194079831486f70dec00140f381e6000c232846708c6241c1c6837b8922122c1ae837a871b000c24580f308ce118c1c6890f08ca241c001851d0b6206740cb8491090a1bbc485843f06ba116c1bf87b901120e4417088bb063b05842508d4906390e463138d1c871b1194231846701e6241c22c846508c6119c483858106ba10ea18ec58505a50c2e3798665194d03ce2328463063a03cc060875900060eb448984f109161214285400b80160c2c51c435786023a342aa431d81e60c7406580c506ba0e4c00184910926122c242868107f212841238605071a28b451c8997138a0d5c27d824f0ce61b0c264438d867e0d04538895107b204ec4c3431d81e60e440018491076103ce0798ca90d0203cc761831d07f2000c2e3838d087a056c0af801b022e12444f9897307b22772005c33f001503ce079867f09e2000c232846312260eb42488493091612143ac837f06f60284773845e81e71a04001849101e60fe41d8c485011f0ef419f808e81e71a04349840b00061474232819708c6245424880f305e60bdc49088cf114a0cfc15c855881e7000c2318465024a0ec424584850a16244c1d684a30eb228e4538835f03aa0d041ec865112a2261c0798e3a8d2714c40014681800612442428681146a0d2451c4681867e0cf453c467d890a122c248860594760cfc544460382b6006a2fec5ef0add0e3e0d8838f087917de1c983950b8e379a250c1611af911a6278867e88c30f4c2c68528877b29441948a38877303041cc43b18b9a0e34204431588c623ca185c34112a107ae0748ccc811f0ccc514400b869a24e2001ca0903d6000c2468a0280071254243846508c6000c4d8808f14f20d2c198895114a22894005836706ba2a0c1ee88f2811f12542438003136211a4233800b06d60d9c4b58a8304b6009c230858914e2336c31586330c5e17f430786a70d8a17dc26584cd07d6) (ReplayFast.packedGroup 6 0x5740ac801a8e331c641d083ab1025237e64c8a251de1228e27586d0902b0eac33547bf85ae3b2a3dcc1a91b551eae17b812303810d462f281cb00be0d42308c111022e030a2ebc1d5017e07021dcc3b91e21174e2e983a9073e1c741dc88128ba720b438f839d07722052169c28905a5173e02a8051038117062a084210add15d604081c0834315f417081a0803f007c4c94563803e1ee2089c01f0225145600f85148763007c1d8453b803e377a237c01f15a511b600f8d3088d7007c2eb4369803e335219cc01f0ae90cd600f88e88637007c67d40fb803e03ea025c01f009505e600f81788553007c2b141df803e335a078c01f01e1070600f81c0836b007c4c98322803f077c4f781b5003e11bc5128329067a04ec52641df836a077c4f7801f08de2894194897a83bf06d401689ef003e11b4235846f06520cfc19e8eb5149a27fc5148a5707da334c73c8671141e14ec6888e7d149106fe0268225040506ee173831a836b06d44fd89df06e6174c2e08511036a27ec4ef81bb06ea06fa0ddc1df0376299a0efc9df0c22170423685cf0552108a0ddc9df0376121c4ff41bb803e3b3c19b8a44835b104c478401f83be11b400f87bf084612442b389091275007e0dd81ad028a17042e7801f1d7e34e46e882a9890e15b200fc1df12ae007c236893b1a823ae44a488df0846145c2a38a2c83bf0aa40ef8937003e085c01085c108da173c21185470ada350475f8eb9090e260c0f486310d760ce42938335065e0da219cca0d0a2e0cbc52442a986720aa20efc3390552124451489ff0f5624fc517401f837606b44a681df125a25bc00f89ff1d7e121c451899c803f077c496849f036a27ec082801f12b20dd41a38998866b0cd4515493f869a24ea3dfc7bf05533afc1548a4c8f7f0ce475f87bf127d0ce619c834b1d7e291249bc1bb035a253449b895f1d7e121c50c832f142d257e0da89fb13fe007c4af8375068e285a0efc1df037606b46a9814483bf077c2e085cf091215b246fc95712920f5c49d41df83be27fc5148ebf092a237a0efc1ad0376127c0ef813e91bf237c5268ebf127e0d1451546698cd20c224c1c957147e0cbc52b494d820a04fa4a2c021042e0c2a489c24f1d1d237e46f894d065e28da46fc339065624ea3dfc3390f7d228e1978998866b0cd4517832f12890cd6194833512750aa6154894d0f7f0cc44a242a986720cd453340099e4a002415447af82d6041a3d6c4a3094e1dca2e4ce9d1589168615e88a28893282446c41b58b9206d42e0843f089216823d5c34713fd112624585c10b9210fc0da84490b3506d60da87ab0f5e3b223d5c46b09de1eac22084470f851eae23584ef0f7a11343dd4449836a11ac518898314661eac22487ad09de113c26a89128f5b11ac1ce87ba8893110422384490f8613543df47ab8f5a1124235846f0f56113c46f4a339462260c235846f14661124227839f11bd28ce5188983036a0e7c3d6c46b08de1eb422087aa930728cc5318eb914d20fac4c14a3387a629a2518c1b5087e17242e087af0b3e3b223d7c1b508d628c43d787b0946311ac228844b11e528b65848e9a93170594083498393160f4c69c8982882f105c4764a298ace354a0dac43f036a21c2511c8e707421d7a50fc01500d91b660e686d8941b145c28c8a331d82283250ac5cd09a63902458c41b116126562e685bf0a6215ba4aac9551329284e0f78b6a860f14fc63642d385a636ec15885bb060d28261d283a711f5135e2f884d71d4e1442189c3e70b123b341894a0381163822302c5f10c0927ce0e580d493db188478f499380ae264a4eec08b1b0127366e681869397021412149c5839e350c0c249b38192006a4d8c1cb1d51042626e8ea2800f2a2c1cb8f20800300040038108935f2b5463d8341191d26b65cb8a9b06822e4a4d5c5810b39269e2e685bf0ad91a76251869c899b162426649958bfe26bc109899492db17844b645958bc21652281c4eb0a0524f629c893c833b07340ce49a38392329205cc4130171267e01781e6933717b46f74935926a263a2cbc4f30b2d265e0908f26871f072476e4127824e0e3a001c00313d926260018a64811b009404644018bce100249cc4131271261e4d6898890df179c437420d841a2cd459e8211152126165d18b4493032b741258ad892fb35fc687827292f300a472a4307834e0c1a4bbc1251db125ce2288d788aab07242aa496d85b623124b5c3ab1af116462ee84c50b2125a603b80e2812707544b480631c76024c6ed496981c235b405e809285a717142de8d9b05a51a263448e3292cf089469d496587f2378a4b1ce0f059d039606080e48ddf1bbc36d49619636146c58e4953806e01b248bc75b12a6245c5524953922e2aec1988abc922f0ce41a5834518d513be2248453089e245a05cc4ef017119ae2f6866a928314fc4a0495189d6254221dc5ef1d8d0836106843a8d1332d4344495183e609ca4a7c2891b3d252e1fa8199195d251e2c18b948aaf14e415c85568e2f15f40e6871692830ed4636493d89520aec739466b8cd637ba49cc4ef1b7124ce0f68e8892570b846ab41d382aa074a2aac4e90aa9249e0e78185124306bc0a045038bd6140a48ace111385243e0458dd892173bfc5a44907848a2ea2177cb4904162e1a15fc2ef05d60afa08dc11b075e)) (q (ReplayFast.packedGroup 6 0xc8e19187f905ce0b6440043238eea1da43b541759bae05d2177c8ff116a0b6c46341ad8832107c0d642b389b2015a072cde500ad037629e80578566015c06e80e50fbe166430240e581ba015c3ec80dd00ae373c3e780e505de1f740918a2905121f3438b87d285df07542fa856514a63212072c05701ba373c3e780e50f960ae43ee85f5065229546ad86e50bb61f22072c0e5056701ac0e8c1d51ada02ec05e8a0d0f71039607280dd00ae0754159864481cb015c06e87d901ba015c3ef83230fba373c3e782ef093e107c0e681d11486297407287d505b61f2c63787cc85df0dc4035822f03aa35b46d082ef017622ca1b8c05701ba0dc4322c7d1176e0e743ec43718a1e075432283711b050c8e06e8057065212cc3ec85f503aa1b943e88323073a25dc53f8c308bb703746e7805709661f3c3ec81cd0bda07543e88323127225dc3ea45d78966133c296880286470c8c5128d9883a303746e780570f9e0e7453687d103a21d92194c5f51ae6144a177c1f30bfe01346de85ce856717c466540e5839a176c3e940818bf607543cf40578102015c0ea8d6d017a039419184871dd1023e52788528103015c1f9899080af082402b8e4900ce018c047812305de0acc6bd80bf0bae0204523824485df023c091820900ae3924033806303aa0acc6bd80bf0bae020407842b38412365402b408f8412015c031820480af2944243808f0dd6015c198408f811e015e52887bd00ae373c24480dd056620f41948508856704d452882b309062172047ca5109120bbc52880630f7a015c19180dd12ae16f465640579b9e121c6ad806700c6075406e89b91b06023c73283fd02760fe402b84850dd220f46a58b80946b121c198408f818219144dc8d831cca364c2de85c3011d1ef652d86eb1ae6121c1988135027612240ea8a4c86631ef41988a34949b29340a04a5f907e214418a883894b712b40864a59967e398c5e24a5797c2398c5a442ef85de2eea194c487144a0ca45d84a558bea0804529c4f319592946287848f164d211e17088469493292420c841d10f1213e16c884e947f160c51f4a4f993e21ea526c5670541292e08b8de092af102c4ab48458f56020c71d483d907a215c15b8844948f0bd45234a4990ce107c43140dd89a20372523c8e90b59062e0c5818d00663732095ce2f0ed9021e0d78087025523c66ce88f091bf237c28949ef87d627ba522c44f089a1dd2507c40b1a0e209a46fc4f111bd1ef65f58bdd06562ff2284cb45170a082c5db45078a0e14246564331867a0cc45ec40dd81ba143a3b3ca0f04b2283c1278baa864f1dcc3b382b90ed501ee22087bc80af04bc1598da900ae01ec3228326941f2d9c59d47a9941e3baa3cfc5d719091e562e686da81bb03742448ba881bb11d41248a4500f2383c47084f3017e356c6b6803101b903c6658801b01e2050216ec2dd0f3e1e5416f87a8948b12242db480f975e2cf412c8bc08fef1fdc40782b9106d17ce1a38ab284ab17cc12a8d2294832e845f348b383aa28346aa479f85ae0b943cf42dd85c60ba416e88b2947f17c42ce4a3b937a094c5004475895e143c0358ef508e928e65e98aa106762f1a4c0ca9106822d0212bcbd3067e2f12128ce171302095c1288b38946f2d341a48b489463092472c8a308b6f16dc59f8ae104b62f5251acbed17c128ce5d88bb706530ca45d94a31937a38644ad4a2f9cca3262516c02d160128ae1a48be494530ac4511c5bd0b9a32b2237cd43197e11ba50cc1a9036e050250bc0810489283e01c8142941b045c6d64a098b9a16fc2b746958d2a33624d7c5d10372101a1a5c9af06962b0c19e8ad086970d141a58c74825330b461e8341156d023e018807b011e04a407d8404930f261c5ba8b6f16e528161af867e93ff007c19249fb8352184465f473d802a1cf2482c01f06411d562a1843a88d717bc235473d801e1cf239bc73f0eaa0ae439b47478e8e0e8c3a847c781f60f1235ac6b506fd1ed647e890508a21ed23e0c7c7089a1f024f7cb29189e0f6c62149df835206dc308813e915f01f406647a58f4a0b7445749839306277c634854f18c1277e2a6855118c526760e78184933304cc09c81c0932704544e24983985230942a58c208e731ce416f874492f71f8c2e2843a900f01dc0564803934e3902371c5f11286143218dc6e306351f8e29785ef0b391cf600b8efa8e1326341ce873c8b7717142dd856c8dc70b94371405580f201546f4431b8e120ba43a2417f940a0b8c172877480ab01e40bc817f00aa0c6a06ec0bf01ba34ec77d81590f550e1e57e8afb070e2bfa2d6c13d026a07022c7cdcd038110b63f188031272201a1f9c48918e50fc62c4858f17ad066635786ab0d361a7c1f883f30b5a0664216496f80922dda4afc2f5051a14ec00d472999623382391c7270e460ae4398438b87161ca24accee11805255e6fd886a929b2d145738257179525260d581bd01c521762de85cd0a210e2e1c583a110b91ca6394872c927f1f643e587d10faa02e43e4493b95be2f0249bc9e319e21332496c5d10b8615ba484c25b09760aaa0bbc4bb02ed1ae6041807f06d11a46166826a897f12f425f467b99260c02240ca23075639ba004c5ff03ba28044f289f9140e27c425d830d084e145c35c84810cf61a4400448f181c626d40818e3c91d3) (q (ReplayFast.packedGroup 6 0x4a47218055047e0afc0968a8b122d0afe655875b0347229c3ac412d89e6068a094c4ad090e050c08a81111c86015c27c805504921dac50f82bf0b9a13c475386db02521fdc1938f050912114448b834b0e322a4c0968acb191616ac46784bb19110afe24282d5198e015425b82bf128e122432a44b78912099431c826c857f1e843b58a1f0286045416a8cc71c86015c27c80550492217428889890db617641938f050fee1bb41a589ad0d56122454981e513c218ac318847b096e12e431b864f057e16e415387150fc21fb470082b28f432eec3b5c489041a1d6232ac29b1cee0a8231cc50b1ce912762798df687df12ec4674163802e058a167c83d1e11092e253887c847f2a7c5d88345177505d60458ae080ab0b3c1c88055091615c202ac055022a050a02ac17500aa1f741f787cf0fb2050c08286390eca1f4c227876b0d5a1adc31086651ab21f3432189c105721f7c5b887ca82eb01540ba8d2f024a209c167823f179e123c5d2824b169105d60a1811507de0e4402a849d103205d426a82ce893b122c1674175859e0e4402a8175132e34bc0928827064a1234543417587de0b3c1c880550286041408a817f02ea122c4c1417582fe20bc3b98721101a20dc045845102ea35fa1f7c50503ae05140908d09072201545078325158d0b3e0a181151dde0b3a06fc2d50f42037a167c2cf0a0a1e940a183910ae20a5c02a83ef12f619521f7cba90f5216da167c7a5072201540a186391c7e0fbc16787d90fba1d943e7849d0caa34a43e687d308362c1a24ec3910286127414b8430893b01546978123024a1272167ce3f04aa2ea40448297052210c4167882f103e20343b987ff089e052c49843ef9c7e1e941c880550286041411f87a910921f643ee87651dee31c4218851d0fa6106c22783ef181e0d1c55648499c7e16dc14b8819886220bc390881f101a1dcc419844f05c627223d4c2d5028605e403c81d50f511e961c8850e8f4302543d4472b8e56208c207881a8e57104c20c88188cab1f643e787db0e261d9479187de8c8b06ac0dc8144893b12743ec87dd0f9e1f2c3ea82b9082a2eea24ec82712150e462438688847f0b540a180df1a5e00e403c8cb082f300e403c823f196205e216ac1a9192d020632a872080ab050c47587a50906122410685fb028a073c0d4863901ca02040f9879711d614145218a09090a121c24e805504f6080c54085b705aa1cac51587a080ab050c244820d0c72039404085fb028a06a402a88eb090a121c2db8a290b6e05140e787970a0a0e443228a2b10922962322c7a10c8928a6244820d090e12144758505195628a2521c4ad11d528a63cb8ee5145628a2504c485141123ae52188eb1321229e15d8419083a229c4694a438286122425a8797041a17ec24181450352073c52185b71491290e02b8a8100aa340c101472b90ca214441c872b10c6212405a84eb12f928ae664821716a20f845a04a29907e0adc42844ed89da1bb250fcbbb155a08445c347978f2e2eea4eec7d90fb61f443b28da70fa503261cc80c9040525d65a28aa9042e2eda13fc4f5019609fa475c495069d058e00a81630b9d239e5598a9104b62a323d2c7a50ae122ae3f185c506ad1e9614b89908f2f2ab410b8b488ec7173c101475f8f62231c16c88b48e9f3b741808c71123501ee277844d00f50e9e693839685c30e9c3cb88cd05c222aa1d3c79705ce0b6445c43a5841e079207ec0fd074a1d7c1d388e6874b0e8c1d7874e835f17a42ee88fe834f06bc0d340fd8ec624741d288ea81f303e407e479b8f361e9459545738ba2170c2b949578ba2170c2b647a78f4e25d23cfca8512ae1e7a4dcc9b91dbd1c2e3d9870b075e1ec23fcc81d0752206a217c2490ff10f0e21783c2937326e45158bdc93730cf44bbc343180119de1ca83931c3606a40db86769023204439547a789521e9c46b49758f4e202a4abca8512ea0fa464a490f8bde167a414c8291c35232e3208d270b4922c62a18e2891472ec419e8bb6913314bc2d14821962e0fac602481190c60ebc432480397ae2c3c1f68bc490030fe464c47f9939609323f7cacf059d1f163fd880505b620823b6c80510420b9c3b647bd97622c341ec8bb88f4335145e147978f2e1edc16d87a08a37146c4b083e518311eb60d58184886b1eb43e284a90ee110c66518ed7177e152c5e1437d886a10c41be41a39c0a068a3d3c4a7094620323cfcc7f07d631f20d3c1a70309015672c80548f230b8c4ee469d875a228a1a8c3ab06a1155e2f385568bc7178c34e43f7873e0fda072c0e513a516662cc89d28077097c01d46ed838e1bb23bac1231d211dae2f288b087130e9c1c4419587b606520acc1591e311da62f18d2c8dcb0b8c48742ab84b60aaa32bc2e10cad1a2677c8eec8b432d045f3825b15c511d65808b2104b62b5a15dc5a111320aec46542b59c56295a159c3ab0d1103760088a1e80af015c05182b308ea03746ce86e510ba0ad417b89b501011bae16682648dcb037402b828b012519165d88e631679176e3698d6c846b207c785880481fb03f40e040dd81ba028c02b40e58bfe084449740dd81ca037402b89671ab60acc1368269090e00d41bf8235136a021464080171c7516662ff820b131d02e640c88110fde02e43f34417882e23f229ec7a705761e421b8c1110281) (ReplayFast.packedGroup 6 0x22ca05fcda3012b042c21081d1038e0254085842103a204ec03581d500ae036c0d881bd017e0304128849f090e159c3b189dd0a12216c3748d49053d09460e8806b01b602fc0858421018202546ca8565164e24fa06dc1d501c6074409a813b01b6121c749853b0216159c13e40db83aa038c0858505012a10840e8813b026a01ac033806300ae291c06d8e930a76176c71d83b10e8a2c9c3ed87d907521f5206dc1d109223af204ac10b0842074409a81d5012a06c40de832101b6122424a8c9881b7074404a80db017e094204ac10b0842074404a81c78912071a04ac1d501c6042c0e8813b026a025424385671d2614ec13ec29f01f238ea04ac1d103aa038c0858095084228ba04ac06700c60ddc04a8a47120d071e24a8a2e83273b6c713410b80ae074403584b5027604d421181d90fca0e9c12587f71a2a191c2df827d03261fbc27280db038e2c9c249848f092a1e7c35a810a838f1fbc3ee87650fb21f2c3ef81c70a72387a272c1d11a2a0bcc09a85db08be30520c9c19310c60ea443241d980d6019c0ea84e5017e38f40ec81ff1c42169a272c06b1c92018c369820500d639240ea8cd9077a03e42728006874f38940e88767091e0e9c05f80db19d609521d3c1d100d61d9c24a84930fca108c02b84b50276019c031840b148e0e9c40086e8874f12d411a83a71db62efa3b3ce2500ae074403584b5164e1f943b389eb13a6105c1d48a968ecf015c0e8806b096a1d9c05f80c101b61e9c5b48c9884a333ac12847a7891a33ac126476783a216b409a805700d612d459381d501c614ec3f2813b00ce018c2058a471c7603e407f829f09220e9c60487bd0f4e10d46af8416874f12d43fc876686530e9c1944767846a1efc3b38bbe8fab1f3c3e987d90faa1f343eb81cd08e51efe40d88050f7e1fea3fbc05704961f941678bbe877b0ef466c41938fa6064c43147ef8fde113c226878c8fe31254248829a80b3016400d47ef90f6114c3c347e9905a202c6ae8770832720e441f819310cd1f960978565084502e605c881a8fc3218c7658850813f025404f8cb08f87378c4ae45a7990a0ab218fc4b51931092e4fa85a7049509fe6f1827f063d1cce3998b8e8f77378c11641f58fd2208c3f881f510251d9e25484a70f751d1e3b38c668e8b01ac69d473396fa082c5cd4103836e040c234472d8bbe11e21f1cbdd07c62ff2392c1f91be9148e00d852301591a1e22c890e8c231c9439687270e661c5c39843e387c62c5a2e2cc01168a08645db427b8b9a09ea16bc74505ae20c2043c543010d09d613a88ae835306a40db8611028115ae6418acd06763242291cdcd020511be0df846e89cf178478e411b8bd2046a272c1d5108911be72d846e882f226c782407b8ad601ec20b444989ca139c31442b18a460ac43a343058b8a2f12181c305060616fc34343ff87fe042c1098b0485630ebc2244087810e0ac20cec77d0f0e1e240ce870484f309e467547c183f204ba0fece0503fa17346d447bb923619ac46b473b9ace14aa388c1cb19dd1c1e75787070e760b6438847b585b21eca3d4c04d12a5146e28d896118260fac60645a59956169410047a590422ffa3d1c34d17f11e866038b1d07b630623c9cc0517fe0f4c5fd476f88d20e623b5c01b08d228123adc9b917fa25dc5ee43218d462412101c02100c1058e1f385c882a7058c10140c782a6031c06583208eb30bd449a83228cef39c433b4745948a04aa39cc1c708f11c563da87c1089e114c48f45c587ae2f322bac3f91a9114f60d881a90309141e5a28c0104362aa226cc0c304f5135e5a58c1504362aba24ec3ab07521c7a234c0c51365103e726852a835b01441cc4181835a1074207890c82f706040bd81c0825704ac40d44479d623a543f7442f894a13fa20bc7c3088e1eea194ce1b195609fa193c1ad082d0b4613f8cab0b490aee144894f0b8a0b42085c10b18ee2cbc1eb8b2c814b029415d832885d31ec40458750857712b4052423f847e0c9a11ac2bb04690b5e229876e847f14f415e82b70f25023e047823f11aa0ba43d1423f85ca0b8c3e1420d8396280a052c0a51de106d6463889f057223f204bc097132505be42988790572210200fc01f038206d4062801a826717c44a18510825321bc3bc40a58912029204bc115012d029605284d904da04cc08a8229014a13640948139020a102c42e86db00ae135c1068e430112026c50682d701020c9c3fb82350386114c2838ee9003e05240b786210d5a1a147824133814a136413687b9198e08a405284d90252102c42e86db00ae135c1068e4301560b5c04083270fee3c14376845107561ac4659808917fe08fc1b78468814b08a402b8055014a04e409981150222045c24e85070b5610ba283c9db13d60d0449740a58f72331c052842f8a0e08a4106842f05ad029602b80a51502141c1148e4300aa083442e86db05ae3ba4192848507f21ba411a442f9c8621741bf86db085e3c22052c6391d21025e0528097196234da03ec07d0ae918e605380991961176609985ab8a7637a225ccaeb18aa1634626400b8bc2002a25bc7d90cd61f3a1a7cbd717aa16245e8434b897a04b216bcbb1153e0d045db4087836e021a15fc73905ca1d1416b873a825304a41a7423f93e6375405a87e4825b26dc3334129895a121c0a18111022e))))) (q (q (q (ReplayFast.packedGroup 6 0xb1e09c80630bb10a0e4f182ab0c5a11ec2554083810616b213ec4fb07dd09ee2de88c0836706cc3d6425185ee080405240b9817207020ebc5bb0b35067601380211519053e29281e882532e3c59b8732824f19f42a8854f16fd046e0318035044e3a82085c7810f0e042c20c80bf0f12053c093877900c61c140e5811b0f1a1cb435b8665017e1e2409482830cd61d9415c878b09a23902093c0630e0a072c08d878d0e5a1adc332819d024e1e2c2a18250824f06743be80630e0a072c08d878d0e5a1adc33286ab1a1a02fc3c4843d0eca049c3bb80b512da1dec15d850b046607cc137412783f2165c09389fb00d2030a0cec0bf1c861e2208dc0bf0f12046c0a7ce430ef9046e0ce811b0eca266c33586ab057a1a7c0a7878a833b046c3b287791b6e1df415b866a823702fc3c485f10252133c257850c817f09f40eb827b0f16018c38281cb16da1ac435f86ab09f20b4c3be819d017e0ae43bc811b02460b1c28184ff0eee13047518a3c858f1dec3be82b90ef20bac68685e908c6018c382849f0a92284c3bb84eb1a320b1c2dc42d39b6e075a13ec1d704f61e2c031870503962db435b86650eca10f46db877c83af0b5c3bc878d00c61c140e58b6d0d6e19943558d0d0bd2118c16987830a8a04bc12881f303ae09f451385b305e21dda0ebc78d05ae1de4169878318de1dec2be85e900c61c140e58b6d0d6e19942a2825103ae336414082f704f61e2c35886bf0d56194c3b28d05085e12942a9831f0eee162c3bf80cb0592052432842d385ae1de43c6827b0f16018c38281cb16da1ac435f86af0dce1a7431385e30eee1dfc290851f0e4a09ec3c580630e0a072c5b686b119661abc33a86fb0df21d9402f88a501a60d4c22486688237018c38281cb0df61be408d850b03f21dda13ec2d30d521dec13e82ec85af09ec3c580630e0a072c5b6878d0d5e1b9c3c085210aae38fc3be427b80c61c140e58b6d0d6e1994355869f0d061abc34d84f904f61de4282877d033a0adc3b283210f1a25b43bd82d70f06108429884b10ae10b5e3c087ef0f1a018c382830712820ecc3c284a106aa0e2416b877e8643018c38281cb16da1adc33286ab0d3e09ec3bc87810d5e1a6c2f7852f0b821e0c4a087850b021a1a13dc543029e1414128414f9ac204a423585830b021e043bd87851d2a11040a7863d0f0509463be80630e0a1e344b6894f0ef504a6190878b0252107c3c341298f0e09443c484f30eee13c43bf80570e0a09ec190878b09c617342f28e311ac61abc35586e71a1a1a0c1788d2b1c8607cc19d877d0db604a2128c27b06421e2c27185cd0da21b5c359865900c61c1412883f712321e0c18b8dfb08163bf43c3427b84f61dfc2788789075a018c38243218642042e085878684f70e841cf827a86431e1c190843f06ca1e2419385c70a5a133c78a436580c61c140e585bf09c617341b287810832321c24f8ec686cb0c84193c7ef0f010c8603187050b7e138c2e683210f123aec24f8d7086430c842f685050ef90c86031870509e21dfc05b84f30eee072c27185cd1272238c3c183171a990c7e2f483a31a6a1da2128c77f09e21e24271878703962292085c10b0756094216bc35506ba1e142bd842884fb13ac3bb427b8f12094602b8704847312f411c4245922a27020ffceb30a0507d61f685c882570b5c09541d9996a034a036c06300d90756667840504f639b20e8c4b30303060419341c79962091412180c30ac5063622e818c835b39b40d682068327004c00b806c819b012406641038362040a0c5c80b125220b20bdcc2f17cd047e22e85a2821f17cc5f3410b87521e22071c37706ea168a070c3771891037e55480db86762faa05fc7871d961df205eca7510a902e61fd87c6814316341f88c1e813f305c2c58c1880d7211c42c4067893607da031c06b0142252403580a103a2019c031806b03aa02e4098810f013e062a05cc1d100c6075403580670719027e71e817a812716fc2e3859c80d7015c049809f017a02e403584b5090a24b205ec093013e27dc17b82f3017201ac2b981a3143a0d2450d40bb823e0dc204fc0b900ce075404f81111c7a38ec4b48368813f024c0ea8141013e367205cc1d50126037a04aca5f0fa5024e04a81d50146345c4a48095014602f40ea805701c236744da80e300c6019c09d86a3017602e404984210a0a0c8405f810b0326036c2b28c990ace071c27b851506fa1ba20e3c8c314660adc44f88a10746227206dc1d501c602ec070806700c6036a0acc28d02b1064e0c98763091214220c9c0cf01b722c40ff40cf976e30041098b84817f121c05f40938172025405181d51b3a26d43518092817f075424a8c85164d024e02b80bd096a025405181d501c602ec070813b00ce367421181d9025e2c9c24a809302160efc478829307fe389405f40b9812a028c0ea8d9d136a1a8c05e8057019e064c2108321017213dc2e940b9812a02f405180e100ce36740ea89b50d46038c05d819301b6042c0e384210642141403180571162102c0858c990ac215a405c84f7031d071e22c8d748327064c05e8057063e025405181d516d2038a0c9c0950146036a085c36509c20dfc762826881b71254060c48d04d902fe25a8193046a2efa05cc0b9064607d477b87e91d9617a421640bd817e02f405d81b700d6) (ReplayFast.packedGroup 6 0x8240318565129e048c1518547019a12c42b8840b0842378c6a4826100d604543ba8c8d054101ae0e8808f05ba1e6c03580be84c32ebc5eb8bd3178e2f3416086070dbe0cec1a98aa102762c3a114c8110fc10856085806b909e01aa109c5f91959084600481cf0b1d079e004814300d203c20f0c123022506ee22881ba818707b406141b9859a012c4af41b3806e0c7a093c127164d05ae0b58b1e824f12541048127006a018c7508c98835706a46634155839e0e32093c127042a08741088b88824f2a645588213042903262788e1b01910396564872e819b12c43aa40c38a6222ea060c065027d0246093868116b101ce032806911d101be34a805880531a2c31886bb0a9a0fac2c4852a8013274c00489fd090e00a2004c0290922127c03789d100e625c472f89f10bfe126c0148a070a9a0d4c1ed86dd0c26275c4ea895b06ea0dac1bb800880e700a42ff81f305ee0bcc0668291052a08ac518895701820b3a037c029092217fc1528213093e00a40f982f7140e255c2a687f5092a08aa014c9db00520cfc4f5402980de0bd417c89fd137a090417c82f51ce227944ed85ff049201cc066895b005201c406181650122182c30780e70ce618cc072829104c227444e98a01054a3c9407784251a7a27c2072c9db0b32079a061c9d700e603344e980c301ca06ac14882611c1605520d5c5ff03e608a413684e106c9030e039813b13ee276c19e89ea80e7396c0dc81ab018601cc0a040c3815606ca039c06313ae01cc061895b00763a4a039c9d312e23a4c03182f905ea39c44f282f705e6098401d82271402256c11f82390ace281a037c06f13fa120c500406f8466130403980cd04aa01bc14b829113ae281c14389d080df01cc06681050b321304119825513b6263c037895a81870e744b8407392e2274c0398cdd13a101ce11984c113ae28ec4ed85ff05ea0bdc16282a501d620ec0f080c304d219244fc8cb706de01cc4f2425d80ca01a400d41e7933e263a037c02903ce18cc31f83090c5e1b14307862b197a18344bc81c319c601bc69089791d1e114c2ee892b0c461a5a129c4690729028e05180a08473097425d80710d8237241bd407384a60b140398238873f0714743439d82ce275a1c9c06319850a1e2c584bd1d1e1b0c65e80e70a320a1a10dc4db113105ae58d816b06862c420b5c495160205ac104821b041e2a3c5818389806e0b4a0b5c16b163a1244591848d164212545808389162a0dac58b8ad708ea13ec49b438982d62c741c48b13091a2c842488b230b1212ec58b84fb098e1b0c36486c70ce61a9c35d839316320f4c2138ed1073a11521c9cb230726005c080832516160fe428d8ed287272c741e283c707f2109458d851b08e105ae2468b21092a2c041b38375162a2c5c0b58ad687130ccc58b437d80c61262163c017002601b213ac0cd058d05e6031817883bf03340ef405180a209d20e6c1cd00c61c421b4c6430e9d0d961798758869f03342d543358b922f72157cab101a2300213cc10b0fde21a4228886284a3073c4e641d18e0e0eac3cc41bd8456064a0dbca4b0541063e1b28b5c830b018c389416b89f624220b1c73d00d905665ee85c9168903f66378de3055d028606681f1022a0b1c24a81f1022a37a403a8039100e03341b48688813f0d3c050809e81c317d42b740cd81c205644c780fd06de3a2c66e80cd06f2275c50389d1137a28044f282c50b1612fa0acc1e301c23374066829a81fb03844ed80cd01fa05644c78a0702c627e20acc9f901c2337406685cb0b86167c4e98e8b0bfe0bd417b8a0713a226f44eb82a5058a163444b40fd81c2337406685ff0b96170c17b85d10b32123c2cd80e5027627dc2b78a0713a227e450089d3054a16242a788a881c3018c0ac80cd06d6281c18885cb0baa06f42e180e106ea39fc4f5867f13f2162407e41598baa170c28985d50b86120c28840d9890e0292066c29713a6033406c8955022a0a540aac5ff05ea0bdc17989d113ae0a943f587ec81b3036432280d90072033418f89af13ee166439540d9819a0be409d84870ace094425a40cd819a17fc0f98e52819b14c44fb80d9019a082417a82f3090e04544ed898f0b9210743ce89d681b317fc0f9822a819b17fc0f9822b1d0604ec032849113b60824124898f133e18c432782950baa06f42e880cd1e560e6406c8154819b27dc03185ff0ba203320aacd1b1cc903365128dfb030207442a38749142226a450d40c5897230a46118589184d030e0b583e9005a186204ac1cf012a04541be8140812b073c08a8335012a030c210815505ea073c6b980c513fe0e4a062c11502aa073c438836f1ad5025606180c5019604546fe842102aa0bd40e7856913fe11bc3dc8d690aca02542e3827911c9025624484870ac215a42b3818f048612c41e0848307721ba4053824d0129030e08a81b7084205540e78185014e03340ac80c2819b073c08a8155030a026403180cd0f710cd619a837d8c7235aa079c0f3078d0dc65ae84fb16a90d961998b5286b713a41d186d8833310341da844103322e421a9c51707a10c9e258897a804f336c319860f0c5619cc01384bb00e20d6c6c78091084a161a0d6cde31c3606b2190c3df0f5d07a6010821703d10c7e0318ea08417082c4ec42f1844a0bae02682d7806201b2169c04d00d9)) (q (ReplayFast.packedGroup 6 0x24420b1c081090e228a0a2c4f3095e058a050c4f31c0a0b540a18d03047a292a040cbbb061617c42fc85bd09e6020439e81ab12ce02840f08bcf129e02fa050c1a909e6020439e84891a0608f412484871496121415a4081861617c42fc84af061213cc02b805505aa050c6638d031b2e17ec11e8145039e02844bf848902861e5c0408e0514950286050879706462ae462c8341090e315a186c96703550c2e2418cf4861312b4279810c860b10841e2430185ce25ca17ec0630e1d0be61c4812685ef018c3ab42f5862e0d42179c4af0a1d06960d2892083bb12ec186849b03ba18a431583a4843b300410e8aa885db013409342cd90ee3b2c42a41d983b217f2162c3830a2217c435a42a984b22f42145c25917890a1e318847f0c0109ee01589d90c66184c315868d06160bf42258cd08497040414f422393022d1203cc0791c0504ce2418132844302ec748421f8496039460042158c72050208fc533023d000e00186ce8427000c176411980060462100c201145a2d02100c02f00562c420c3c1cf030e1d2c0d880bb1a85039607283ab075a21da08fc1150542123c08f41b984462d120c6c79103361b92076c377090617d446f407781da0f54666407580ea01dc10a417d85d6049a05cc0630141020e21980b880ff01fc04140e18a9a370c76a40c3806205f40e040bb80d20194108409d8426018c39a809d0fce017c05d840b111a0eac06188850cd6266c76582b70d6222046598543129e034c4418b3301120b6c08a818d1125030e28282128177084c28282010176027444287e704260adc1458881037e159205dc201093e221406188930bc2018c39a81c9013a1f9c02f82130602197c32e863b0d7a088410f81e303e615944ca80e10a3a06e42bb827b0f1e02540e7811501763c4a13dc5e105ce164c228888c81c3221403180c31126080413d82130e6a0384744888f111a3c8c3c7427b893e17840318735039202743f3805f0426150c2a0855f1102222415b83010cbe18ec32682211be2078c140829a840302743f382130402027444287e704263ab4447888d094e0aa460740c3813a1f9c10980c30d9608062a182008187084c24188aa813b0a1c44780c31072223404e8885055209ea04ecdb7013909ee03187351dfa1adc3328213112a271c13d4287813a175c109409d911a224c06188390426018c39a82c5111e02743c7809511060a1c2828884850f018c39a81cb11260b7c1d5809d0f1e1314221888b04260a1c44a866f081612c468f42c580c61cd41d580c31072084c2598e43110a0b94765840b08263ab42a088888187030c440821300c61cd4162888f0bea12cc50a8ead111a108444485a908ca221a162c88d042614140318735110a0b3407c82c5012a1e3c791889305bb137419342cd910a0aa6109841311121504092840b00c61cd41ab88931e461e3c08a8ce08187084c031873500d6150c4468505110a0aa444780c3058a272407c843f08160d5c4498f231a7e1e3a162c8830426141444282db1666224c29789328553084c446806b0a0a22142f680630e6a0eac1db840b084238c444484d30d56390434184e309e2221c05b8d4e8517084c15b88810a863584650894f06ae0a043c78883048a224a100c201024d09ee3c7809511050426084894e8427084c4438891111a09ec721888500c61cd41d085e5083e072c23c86b70cca20547658d630572016c44087750f1e2ccc4e0894f1126136c751427b9122223420f827a84272244109841f1119084e448888d042609ee71f888f0946018c39a85e51c621adc33286b10d7e1abc37383ab110a3b2c2a984ff087a100428e84c10b161f9c440889304f6253c4418b331e3624cc41c421389e2223410980630e6a22442f28e310d6e199444284f10c0a224421e87e711260bfc71c8838850f224c44382e5098a0d6a130c1cd0dc1090e3d082431b662c62123c10b038a070c39342438f420f541f58c0a8013002435c40838012020a03ec00900f9007e004801e81e3002407842298012266210ac0090b59081600485ce838f002429d41c1801211b207dc00901f5012e004804a8373002415441538012070207cc3af1d9502e600480b8819b12b428740cb8e120eac4c640a9809e0b5a01dc03b00f2292c028813b009e1244198405189221214778403b8076124424280cd1de100ee01d825f090a02a4004829900c601e46588e23014e054c0dc801b01f2032c02841b9802e1cf40268795051d029e00481b880a300240d88051045611b201dc06300f219e401d407b80f6273c27788f908a223ca01dc079014e090c470848500c601e4701803b04622a046e082990512081437a895c814f238403c80a7038e0a342498298836f041414e4153801201f412340dd893a1c741d6882c80d714142a18d6100d617d40a9829301b9054e0a985310541054e2a1806b0bea358414a80dd895a15b205fc2dd042901ae2b2806b009a02fc03180dd093214c40db406b817e018c2b28543129e1dd402a840b0842378c0a9843b00d628e20a9c0091ac202fc02a84211a9215946f1840b0eea018c1458543129e048c2b38489090e120c2b482a1022e04e413a8d650b6e070450b826102a626ac0358bd7060a08a2130c8cb09b21d244a18260817f14c405f4261929a08545e540cd827a1d6a05fcd610a86) (q (ReplayFast.packedGroup 6 0x2342029c0b5039217ac46281ff0cb6127c68689510459011e3a48000808b2d045488347169900260048a4a805b04bc037855c800f1254003802589220a82003c48d092212542438115000e018c09d89830ae2044414d82811c7e04dc01b8025036607043d48b830ee6203439081750fba09ac34881130a1e205c37b8832804b38fc0988137020a08240328a4b001201f41c0826b049a10fc123810b0e62215c012814902ba057c0b8884d10ea33dc30f402580fa09ac126801f1b1a21841d086f7070e31745b1828318bd001e08a803709221254243836b06ea038c031813b026e04c400389830ae2071c0d8871501e231946118c5b16ca01944b782190e31001e09b8131038e012c52540038286249c018872880030004602849100023014242806680030114000851d0541000600180010d122f2c0228b1700062ff45db854f03c22ffc1b981f518050006000837d170900060228b1700062ff45db854f000200b40128bdd15ce2f2c0f0837517fd00060038aa9006a07cc00180010412049c18f8a348003000c5fe8045162e2edc2a78bcb03c22ffc0038aa907ca014c083816715ce0dd400080471801014e0018bfd008a2c5c5db854f03c22ffc0038aa907ca184c36e852b0b16300c1b9875b008f046c1984007808a2c5c0018bfd176e153c1f2805b179607845ff80070dba14ac2c58c0306e61a22003c045162e016c0018613020e059c0038688808b011414887f100a6011414887f1008e019e001875a808f01140018bfd0236121c5f5832b17b90116033848d00062ff40228c0100e230142a58c030b8a011c5a28bcb1ba6162c20781e480e31244033c0450b8a30045a281b917b9011e0018047008a1d6a023c00317fa011c5ff83dd019d011e0238bfb008a17145a2837306ce34f4212837517ea300c57389e300e205da023c00317fa0f3c067404580062ff40228bfb00ce0f340234067808a2fec5a2800317fa2edc2428c050a2e153c033852715521b7c0198063090e18d45ee8ac50662082475040678a9e393c0f4405380061a22022c483008a011e2438bdc808b12146028b4501ee000c5fe83e10b92398c10489750a1209244ac8985006635940bc402987f23adc2198e5100a608a2013c3f91dd1000e01484870006248c0138ee8805300a40018c0100ce2c5c02283f91a922eb40238b4501b630143d283ed0a322f744b2837306ea0d9c5c28c0312b207745fa40db804e124477940679802000c0138aa91a66036a023c027008d0116600802701bd00a60228067092a01140338c01168a2edc01480cf89223012014c003004e2aa40f4854d0c621aec725833b00522eb2033c0271de5011624380ee805315d45f5400786ea2b9a001cbfb0052033c0808003170a30046028b450a2e009c5548bb701ce08c40f48bdd0c621aec740833b0f262fac1b380068007009c2838c01180a2d14554802103b6145c18789e9093601145db81e90a9a0384315814f0892177431b862900ce15e426182a7000504065fd8029180a121c5ee83d701df033c013897502b1033e01384950202122460040298922009c2428ef2804f033c24380cf092230140778b4502762c5c5db8c01091a300c0148bff06ea0d9c5738959004e2fd2077c495019f2f7409d8b1701de30040738035005a000410482d3019d06e6017800081cf0c44073813b06223bc2073c5c501ce2c5a080cbdd1552127c0118bb7043a00065ee849f04762c5c77883470eb63264027823d180a2edc073854d03c600d403681b9170a07dc000819517f604041fc8e5d0792006c75a8363063908f624f823b162e3bc464c804f176e039c0f18035052601b40dc8001170908ee24f8ef1047304ec3ad41f795522f7419686ef17d507d61b3837517ea08e457340ef890a12245ee8c05168a03bc104850905d6120c4ac8ac081df2d145ee81f51809039e7798b4517ba30041a18bfd066a0f645fd8e671931011e24a8ef0800307cc4d08bad03e6082411d822b168a121c15280eb020a2f74562862b0c6618dc0738613008e03bc1428beb17f611f473381f707c6000211dc2271802041414e849f03e6124c11542119bfa084211ac2e3175d07e647d8abf1202232409182bd103a1d4c0e485e703f223bc63785450f8204bc45b809d03e6089405a823a83f32afc4648901057a207411a8a2703f2354414488b7047a120c16d8ea3120508f64648901082a1d4c1d58eca846b2afc48088c902460af440e87530392179c04e80b5046a253c36d88b703e6089411dce910f660b640a588c512fa196c2d78118846b1d4c04e8901082a2afc46482bd103a048c24183ab056612140f78ecb00b63a4475188bb05c107861f283210b1a1cea0e6caf515e62be413d8ada81ff03fc6bb41ab89e23c420d4c02b04b239ea0bfc24f0695058e2418528828b05fc4d241139c3619da050c0630e910206018803504d901e6257830b0b7a028402a8079024a101c5128db1129e20a203cc4f3095e028402a873d0912120c02b81ab0bf6044c04085b700f22ea2040c0a101020c2443540a181020c2c2de84af061213cc0d585fb02c638140f080a1028a00c4243848303020b142024163895e0c2c2de85f902c606ac2fd80810be20c242798417061a16c46558e91039a050c119823b1bf608fc08282350836103422788bd0cae) (ReplayFast.packedGroup 6 0x3fe08f87b5175d038671f88c8818f01a43d982fb120207e455f85e71426048c3a9809d01fe240c0808d5101c20a0406341019206270432d8d0d016a07b40f981fb04de08cc48182bb116e0914140858509be292c04d826a81ff07b405a81c90212137445b82d902962314331865b0c4a343407f81f304de09cc11985af04d604640448dcb087e1d7207fcea30db5031e12288b680d334944648151020203fc45082b7012e073c08a80ef00ca01a43868f171b9a031c2428e61193104060a88097039e0454001812301be2e6404081010421054669280630ea602744648097000623ec02d840b0565053e1d5831a818304540e780c1138a01a41c6414d90a2219c15e87d2824b018c0234003822a073c5cc800281df20740778771105a0534415844100c61c7c0e581151c7e202c09288350af6054403882c308361c5c4d885210d5e1ff451086e70fb6155c0a787f282a303bc3b880950ffa053441580630e3e20b40e581cf022a207406e84730e1a2092092c0ef02490536077877102ae116c43840ef903a018c38f86ff0dfa070c0778825029a01c420881530ffa20b422782c30d5a18840a8817282a703bc412814d00e220742088153106a05644164153905a36dc405881d01de20940a680710822113c6af87db02122a5c0c5414d81de209440e882d089e10340a685050ab2202c3f98b910d5e1a6c4a0830710560ecc0a981610d2620d20a6c7fd103a03bc412882d081a018c38f86ff0dfa05340b9c8351b6e2c1c405414d83861bb4685815081df053441a882d103a03bc20d814500e103be0a688351b6e202c40e882d089e018c38f81c317221adc332814502e62a5c0774173829a20d44168db7101620746af87db02122c1c3fe414d905a05340acce3f02a72074227880b05ce15fa0a6c82d08322072067c451019d050603180dc824b047c3b8411d838a111474c410b9e022ac207fc1b500c61cdc1d5800080a702d40e189c105ce198c02986151bd903ee1758f0c81e7054c07d80f2817b03740d58718815f018c07280bd0216056405e810b10ee02bc4368865081a03fc42a82cd039e0454031872f089a0b6c42580951ad621f4044812503b2210c02d8cbe81ff02bc4368865017a042c43b840d00c61cbc282887d0a6e17f435786ab0d361a7c07f845b10e6047422e887e823b0ed4206844d129503fe282887d10ee045443280af10da074c438884b02ae1a6443940bd81fe21fc4328db7015e21b443b840d02ca215416680bd0ab503fe031872f038602bc4368877137e1abc35886b70d3632cc33289c110aa050443e80ff033e047406b884300b6108c67c4141937e1adc33289c10a0a215207fc0af10da219443b814d10e6103429b852107ea06841d9884b09420d7453d885e815f21dc07f810b10ca050405740ff81fe21da0a0c44f028205cc42a817710fa106c0928b071086344c425417788420d5a0b9cdb7015d050622780af0a8a1504421887d024a36dc42a4125857205ca07fc11f015f219443f80af0216177c031872f0396039420c84790d6e19944e08e3f10a902be0e7811500c61cbc0e58125028234dc432840b0842016c342887d01ca076435880891966035c05780bb0fb624f407f884282e724a420c886482b3047c43f40bd8f3602f4085815910aa2dc442182b705721f6c43e84db064d056642a85ed00c603940d8816110e6111430186d50d5e1aac34d869f02b221b44328419033210ac4a0831706aa210c68985cd06320e6c42f415998de210c15c887d028b17bc29785c081ff21dc43281a70a7a1f6c0e7806b0f56158c43e815701fe212c439869910da0bd470e4107820e05643ec843f1c7e1f3c6bc8459028905660c2845f02161f6421f81730fb617a467e83af0d621adc35f866502ee05643e7838f09961f342c187e3059e3a8c4a7417789820db472385010f920e5c3e841738fa6117c3ec843f09aa05643e7896b0f9e042c16c87cd1286160c51f83390fc6147429a807104c2127c37141599b6e117a0a8c45109da022c0b9414f83e222fa04cc1511012026408a814f08b63a540f78298829f054469f8808813305444048d3f02b20544404814f013207b424581758076099204cc14f02ea05640a8880909220194018811500c6214c04c863908ba0de400d852311aa00ec242828d052622b44c28a4105be0cfc3a34159822a018c150874107e605620bac1150f720544404814f0c7208820a8c151029e057608a81cf042905461048151029e04540ae84170eea05f40b8c48902bf1214150415d82ba214c0a780630e82017c54f80df04120bac0938489101d0576055814e82a3018c3a0815102b301bc4684151829e03b607680cc829f05644698115133a069c29e8221029e12142488157039e05441e388c7101212a460441598a62053e4638115034e14f41108809133a055c14e8e951a6e0a8401a8155009a125424483fe821b269c086412192be258a089c4b7020f1f641d58184818737cc0618d6a805f3a5414e4023804600bc5484101801e07f2064c4af0191030609080c081fb078c12640f183aa100a077c2fb06d1039e14480fc81c717bc0eb40e185120ab206fc48f0276122c15040db86e22d7a038c071105d033e10689bf033627b43564071800201c402b83a9106501c61d5872080df0eb400040678756)))) (q (q (ReplayFast.packedGroup 6 0x7b4072814f011d007e2428e650236018c070803302623a8409b8225025e044432a8073003d038608d82a0817731cc0774057826631ca00ec123003a3a42025cc1b183a162460a401d8002038402b8043071613c4071804b07321bbc00e404b802e01240d8811505ae267200ec0cd01c2010c524804b177604d40008057071613c426884f901760e642b18f1106520104120801d167a2f040bf8b9c80970004070805700860e2c27881cf022a03346e280eb034a28646ee804b0cfe0b3c1af81e681d7010c0708057000203346e280e301d60eac3f2872281d7010c07080cd1b8a038c3f2816e819b134406640e381c2073c08a80e31ad6010c02b800118e60e2c6d881be81c70bc463940e189a203841be8e8902ea09b2070c1f10006015c08a80e3039e030c1508299090a1f9407040e3895e38b2070c057052606f414740dd8be226aa06bc33f0001010e6398043091213442db404380ae09240218170819f033c256810c819f015c721800101961c6470682bd144a28ca029c079037d010e08a81df1c05010601a8ea0803337d4023401789a20bca009c0110272033a008c0d701a6005c007801100260104021803d006e04fc3a580191ac2050c3dc8d4300a6108409283250731014e21080d300c617342e38325078a10e40298749087601ec2b54053934e386c296820700a601ec09480dd0ad5006600b80410086035c242829e802f121c06b8d6100c6038424a8491134e15c421080e30032005c023832507323b8c1ae83c11496040a071c5710842269c069806300021d243b781ad1cca04a411680dc81c3035c069848d0922038c4d38491092a018c14f8111022a000403d874908d232a206bc0d300c6035c08a80f5052a121c24680e10de616ec071830500f610dc1ae804681c3035c020829101ea034c03184870de635cc210813b09ae00043a480dd0f761dba06bc491092a0a82069c0cf090e124421089a701a60d9c77140d380c6269c1b98925008d033e24384910ae1031e0c08423177502ce0c983048163206c3b68d791009020e70e8083078d022e25184a700e1021e6a388f680d708c4038405d822a061a029c207003600dc116403f99e2199a006c3bd0845002e006811f0015003628288c70ea2014c45a88ff12da196c32986630c2a15f4177800b00d217ac0e481cf022a0034386889f11da0eb437b853f11b2084c275809d007e0b2c119827f1c3500fe4b686630c2a07240cd8dc701ae022402d8992801b01a46b0812305023a4471b805b03360eb406b400b8a0a231c0348053116a1d443d884cb0cba1af432d86530cc61854312814b0ebe0724380870300d623fc2be8db513860a0401f816d020a03ac14e851d0b22002c261800c807f1ec402988b50a0a231c03487510996196c329806b11fe270c1408db5046615f432e86bd0ebe072404482e910c601742ca8555001601ec0b488d90a3a2c3c1ae829b007e021c0f6889f05a2169440d831501390176174886301121ec402988b50a0a231c03484cb0cb6194c03588ff1b7e36d2006c3ad0bd639144f380d3016202cc11b805d001901ae28288c700d2014c45a87510f62132c32d86530cc618940a5875f0bd614bc035886305d21b94264843f11b2243c03485770322119c6fc809c80d714bc0a584e11c2a1f8c21f85771ab20424164405380d214144638751075a01ac045809d018e218c0f680950f62014c16e88fe818f0924063408b8116031e3a88505118e218c03483ad0bd602543d882e3031a1bdc21f88d91b12086c03d408b99fe011a035c0690a0a231c2f587510392206c4d184a70c2e017c04e88d91bea07cc33d82b70ab2227a034ce3f00d6240c03487b311920b9c04580ef018e240415e8bae80d7031c045806b1202022c07780630ea624f447d40c7818e141446440c791f601a43d980c7120603fc18040c780c6022c07788fb0ea605144778151056e01ae03588a08117031c05788fb01c223242f680690f660b8c0318753118a198c35980cf1206022c0a2815711dd038607080cf91f601a43d980630ea6031c06780ae8117031c04580690f6602bc031875311f6033e08080ce8117240403487b300c61d4c06380af0116070c4818db711920b8c2f388c50cc61acc312861511f604746ea88f511b6160408c843f13760d840a4815b04ba05b40828d42823323ec031875300d21ecc0e1810108ed03866db8902818f038403487b300c61d4c08c80c702a623bc0a2890305ce17840ac8663118905660a289030d6601a43d988fb020226fa0a9c0630ea623ec2f681530cc61acc0abc4131c61054e08c80c700d21ecc4e082dd1205046608c88ef00c61d4c47d81518826205208cc119028a23ec48180690f6603fc0dd411d823a23ea08cc9010232198c48085e70d6623ec03487b30202107c39c411d8d66018c3a980690f660eac08e411980d20e7c3d9406980c61d4c69288c90392047c48185e111f6040408c843f08ee1adc33284e710ca01a4321411982323494464411991f604540e7811f0202046447a81570311046648180630ea6072c71a86b70cca0bfc138886482130a040db410181fe23ea063c063018d03fe03183ab0ea501ae6db806b021222dc12488c901de047c07f87b3057a0b6448087550912121c52c406b919203bc03580af1202047c15e82350f65) (ReplayFast.packedGroup 6 0x78c011810b0175008e0108cc10f45007600b801d154600840118be30b12009c5ed828b1981009e00b801d00462f8c2c48aa30a3a00045e285a3028e18c435d846117be34f41ae81188047005c00e8aa300462b8c66d86330c1e18240f185a1000203446768005006a080a011c021002e060c1b7827517b6092425d86670c5e1b143478bc4803b00740118183000209d41248e6307ae3ba41a080291555008e00e801700460f5c015803100362aac0138aa680630eec000402b95d22a34197802915c9009e07b80270785008e00b81e30b92398c473821715bd00760f1801d004616dc731401d803a008e1f3801b155d0076006801700d2007401182a91cc5008e74d85891cc619b412486a51a7a09d4212816508ad00760f18023002e00741898e630a2e09645e6401d802e301c5578e63098a25145de401780562acc00b813b002e00ac5598033182200745f3848700622fcc02781b3026204dc0408e651e420444525846900fa03cc0784031982200745f38487066e306a00ec031183e121400e4031978200e45c583e100623a145a74039802e00ac5598033009a0d0c0368225183500c60158019156500ae00d8be7090e00aa00dc3410001005e00b8ab3003600ae60d8025869a000200dc4871782005c5598be7021e306c242817b00362d3c10b85c88037005c08784891835005e00d8016803b0d0c60d401b8032009200bc0170ce218d45908be700322d3c00d8485183e2f04560820b17160bc42db401b80322d3c5908c1b0d162f0200bcbe71642334c60f848501ae306a006c3f318e6006c06c802b09a216dc268802b04da006c066801700aa102c0068cab1c860b3c0898ee5090e2642006ce43002e006c02a840b0056134427c800d02262cf45e08991033a05fc0968487173a12ec7728bb51bc60ff40738d26801b005c00d80cd003a01540248039008618140188a0b0019010e13c8423029a31bc08080bf00be041c5e840398036012401584d109f22acc548819d02fe04b454e84bb154e0a8404289cb149609dc702401b9446006c09d80490541006e00d805318e5006e72186db0072010c02d801b00b30cf40004043819a005c0d140399c86010c066802b002e13445dd826d059d00c626880dc805703b401880010056005c02d8e430072006c18880cf0093121463940318056005c018806d009202a201cc0c1021a0af4065402b802e00ac01c80a515163ba201cc4871b5d00ae4ef8d03007600ac1f982a080571344639803900f1006e5d88007953e006454f802b000e006c00040578412121c17c401b97760d242438bbe800f001c0008057090e006c5ae836b06ce2bdc625805902762c3202cc5890165006e02b8487003606cc1c4836b09f60ccc0c78367171a083c02c401b89f601fc2488037090e0824199836b06ce0164027813b1cce031400d8b0d01f203a40e6861b002e028c0b48b5a80b3063c5788c3304b624da02bc491006e121c6298c4106660dac1b38c3715f2313c18f813b002e017458681690145001e02b849116c204ec5868c3b1882016457c8375189e06a400340598976121c62984fb04b60aac1ac8209036630da02bc0570002399c09d8491006e121c63980a10496094a02bc13b161a121c01b848d00ae0dd409a80d30002016406d8b5707b601a4063864b0812005c18f405980b230e41dd8af280b324ec30e4057892204ec07c8037090e12341c08059041201cc0d982c70712094c09480a10b12015c08c4059806e121c000805909f601a400b80bc81f327bc586402b891a121c6288c3f00560d245dd402b953e123461f848718a2124460f813b005606cc1998c34805712345af8b0d005608244ec86330c2603e461a8e670796311a07cc487091a0ccc62840b387d602ca05dc231132202ea005c06901f2002a07dc11504e9032625a8108814f00c4053402d8a8a00b2062c11504a102ce66d82871b1d02a605486f0814703fc1d480b280830eb41d4804080eb01d41d788c68107120c04180a30916123c75e81628147134424780a3010502ce1d582fc8147037c4c881410001026e27a8206810712343ad408184560064117407781020b4a039c019041203ea033c06700e501666258b0d188a01dc5ae4039822a09d472180570136028c01c84ad095e04ec24380a5027212140008111149601646b2820501920a6c37584af090a108c08680c10232032c15e80c501061952031c0630165046603184808017018c00540c380c6030a05ec063017904360318e0c8213018c10f40e580c60392065c0630195040e03181d08203018c30840ff80c6065a07ac063069d03ae0318dea81c7018c38540e180c60ac2060c0630e3102c6031874c815b018c398408f80c61c6a03ac0630e7d01ce0318742808f018c3b0404180c61d0201fc24f007e244a01acbb11682085c551401980c601041f980350032125471f8489000203040398256806b136c1be849507e60064056800100c6011c6fa80e506fe272c12a4019811e010401a8019023e01d200cc4950912006464c40ad83da010203ac1ed00c601d40564041892a018c02084891931026609580b0811f122424a875a8033018c0208227092a08e41be80630082089c63980190002013c01a8e3f092a095c0398155039e18e46e680ab0242039415f83ab075a0264172891c80e7)) (q (ReplayFast.packedGroup 5 0x454041801b049216dc0758ba880370064002401582760012007c00f002a0194775400580360014778401b8722122400d40058922001201bc491090e001200dc01b02bd00ae0158000801b022c01b400b801a002a009c00d002500460068010807300340344037801a03ba01ac00d00cd00b600680c8805700340724023801a10d2010c00d0ff1001e0068046800b003401a81e3000a0084218857100ae01c4032822b000e008c01b836b06ea057400080b1072e081c0158e65005a077c0b5402b801a000405180b117de17dc0434007804200d40f18105000a016c00384310ae2015c03889d9143208ac03286310c9e0b04151802a80470084218800500ae016c003803503c6008c4ec86310c9e0b04151857100e201941158105143200ae0068057020a00dc00080b101361dac33f81eb06ce146a011c00d004210c42b88005091a00d40f1805700e201940118131026e292c03e80fd04ce02bc03780ac804705ac010c005006a04ec00bc1e30541001601a81e3008600e45df8005091a005a002cc1d156207a43198613004213040028aed007a0dac1ba8bf90096305401f802319822e9c58f824907260fac4c540058002130455881e90c66183c3098089055e0eec002802b17f20d9c60a4039801a00d40f18991046203bc01c8000808715c421880308073123427d8016806b1254017c00d000200bc246801709f62d4405d803502762c046b78e67168e0f6c0344035946e0002018c99100d500be24a8b4c8057307458f83eb011900a61a48000804f003425a402584ca007600e848500321244778401d84c6007401285a30126003405c836f0002038433f80190f71009600e80ab04c6097c1248089004a027c1b78026804b003400e8069035e02ac12f80890f6e0bdc47f81c3075e009406a86a1196601ec3308eb11172132c71f88cc804b0bdc05a80b7013a190446e401d8172007424a8f0e803b02e412f80ab004a00741ba8803000238fc081402584c602e40124027801a01a400b800109fa10fc22f80e11d620c0c00680e1070a038c034807505c2362c5e486cd173d00962d183750dd21164017401d888e1ba41ba82428037121424380830912088c000813b003a2ad41a08be8800b009c0028051156a009400d8be8804b2ad424380251839009e0f185b6800b009c0008017033a199c31786c5003a0d9c00284fb099a0d34557400583c60074000819d0cce18cc3078609090e2ac457682af19da00144c88060804f000400e848703c6005c05d84fb15da00c45fc4023803a121c0f180170002009c0118aaf09ae305413e8bf6804f092407d4023802e1624000801d090e) (q (ReplayFast.packedGroup 4 0xdc1008045032a0d0c732800f07f200d2000c047005e000414b8117002a12440098037006a0c7c19580168003011c242801b005e011c282852f006600ec00480010922010401b806307b2003a000c039094e0002004c03b006a050c1a18011006d000604780010816002c00480950f89004e00a80350056004c1a28036808f011c00a857103e2121c00a803500b200da023c01b054100be0f684b1010608c40088496800b00140174045800a261a020c005008900f60028090807700145a64037800a2d0201ac005169100ce0028b00805700145484025800a2cf2010c00516a1005e0028b42801f00145a3400980420262002c005006e005c09d803300120c7c1984009801e020c00b8131026e045407a806500120dfa007c017026e04c401981e30056003c041806d004e01342b2826d004a00ec14d80a70ca900ae0078017027600cc18f8bf0801f005c09d81370262078c00781df00fa137c1334017807a00ac00b8083006a00ec012403583c6020c13640118de604f4008402d807a00aa001c03d005a000c0418041008e01dc3f24001806a0002020c03d0eea025c1674035808200d2023c1cf022a025c00c82c701863c4a021c2ed00d900fe2a3803e801f003c5254025804a09a201fc4a9001900f6041801b175216dc01d801b0542) (ReplayFast.packedGroup 3 0x5a00240008005004e001c01d8bd30032007414b829315da2c7c5df8167000638fc11f84950b6a1f0c6a8400780120014000800d011600fc003805f0016006400e8aa1151a2a7c0018297151e059c0114003800a0004692800280170004002800d007e022c003805f004e049c015807701be00040028027007600d4006834300ae00da004c01b0002001401382a1022e005401e8071008600c2002c1ed000a005401a8009090e00dc1a2832b0056007c00b40098076001400a800a800b07b40af80090009002e0148034801300ec24880d7006d00161188025007600cc01080050a9a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19862 : (runProg 6 (evenMask 217) (s19862,get4 s19862 0) p19862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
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
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h88 h90 h92 h94 h100 h102 h104 h106 h112 h114
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19862 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5257,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z965 u81 81) u115 115),(R (R Z6394 u24 24) u88 88),(R (R Z965 u81 81) u115 115),(R (R Z965 u81 81) u115 115)⟩,⟨Z2236,(R (R (R Z7549 u24 24) u88 88) u104 104),Z2236,Z2236⟩,Z3324⟩,⟨⟨(R u65 Z237 65),(R Z5436 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,Z6688,Z1235,Z1235⟩,⟨(R (R u49 Z2524 49) u50 50),(R Z7777 u104 104),(R (R u49 Z2524 49) u50 50),(R (R u49 Z2524 49) u50 50)⟩,Z3670⟩,⟨⟨(R u65 Z452 65),(R Z5850 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1631 u24 24),(R (R Z7039 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R Z2883 u24 24),(R (R Z4657 u106 106) u112 112)⟩,⟨⟨Z710,Z6147,Z710,Z710⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R (R Z7308 u24 24) u88 88) u92 92),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R u127 Z3153 127),(R Z5081 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5297 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z996 u24 24),(R Z6520 u94 94),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u76 Z2278 76),(R (R Z7638 u92 92) u94 94),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3452⟩,⟨⟨(R u102 Z288 102),(R Z5635 u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u94 94),(R (R (R Z6795 u24 24) u88 88) u94 94),(R (R (R u90 Z1340 90) u92 92) u94 94),(R (R (R u90 Z1340 90) u92 92) u94 94)⟩,(R u36 Z2657 36),Z3735⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5915,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z7093 u24 24) u88 88),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,Z2977,Z4782⟩,⟨⟨(R u15 Z737 15),(R Z6208 u104 104),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z2037 36),(R (R Z7401 u24 24) u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R Z3227 u94 94),(R Z5141 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5348 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1071 u81 81) u117 117),Z6571,(R (R Z1071 u81 81) u117 117),(R (R Z1071 u81 81) u117 117)⟩,⟨Z2349,(R (R Z7672 u92 92) u104 104),Z2349,Z2349⟩,Z3524⟩,⟨⟨(R u79 Z335 79),(R Z5704 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1418 u12 12) u26 26),Z6845,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,Z2753,Z3794⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z5999,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R u36 Z1831 36),(R (R Z7205 u24 24) u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u127 Z3050 127),(R Z4855 u112 112)⟩,⟨⟨(R u79 Z757 79),(R Z6304 u92 92),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z2130 u97 97) u106 106) u121 121),(R (R (R Z7510 u24 24) u88 88) u92 92),(R (R (R Z2130 u97 97) u106 106) u121 121),(R (R (R Z2130 u97 97) u106 106) u121 121)⟩,(R u127 Z3251 127),(R Z5188 u112 112)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5395,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1109,Z6619,Z1109,Z1109⟩,⟨Z2401,(R Z7724 u94 94),Z2401,Z2401⟩,Z3617⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5830,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1510,(R (R (R Z6948 u24 24) u88 88) u94 94),Z1510,Z1510⟩,(R u102 Z2799 102),Z3854⟩,⟨⟨(R u79 Z660 79),Z6067,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1906 102),(R Z7237 u92 92),(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3105,Z4901⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6366 u24 24) u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2150,(R (R Z7526 u24 24) u88 88),Z2150,Z2150⟩,(R u63 Z3268 63),Z5209⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5264 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R (R Z6399 u24 24) u88 88),Z970,Z970⟩,⟨Z2241,(R (R Z7554 u24 24) u88 88),Z2241,Z2241⟩,Z3357⟩,⟨⟨Z247,(R Z5488 u106 106),Z247,Z247⟩,⟨(R u90 Z1262 90),Z6703,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u114 (R u113 Z2571 113) 114),(R Z7798 u104 104),(R u114 (R u113 Z2571 113) 114),(R u114 (R u113 Z2571 113) 114)⟩,Z3686⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z5855,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7067,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2896,Z4757⟩,⟨⟨(R Z720 u94 94),Z6164,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z2001,(R (R Z7317 u24 24) u88 88),Z2001,Z2001⟩,Z3194,Z5085⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5303 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1017 u88 88) u92 92),Z6535,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2316,(R (R Z7642 u92 92) u94 94),Z2316,Z2316⟩,Z3460⟩,⟨⟨(R u102 Z292 102),Z5652,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1364,(R (R (R Z6799 u24 24) u88 88) u104 104),Z1364,Z1364⟩,(R u36 Z2667 36),Z3756⟩,⟨⟨(R u79 Z551 79),Z5960,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u36 Z1819 36),(R Z7114 u92 92),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R Z2990 u26 26) u50 50),Z4791⟩,⟨⟨(R u79 Z744 79),Z6216,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z2047 36),(R (R Z7409 u24 24) u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u63 Z3234 63),Z5147⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5356 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1076,Z6580,Z1076,Z1076⟩,⟨Z2355,(R Z7677 u92 92),Z2355,Z2355⟩,Z3557⟩,⟨⟨(R u79 Z344 79),(R Z5735 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1470,Z6853,Z1470,Z1470⟩,(R (R Z2776 u38 38) u50 50),Z3816⟩,⟨⟨Z618,Z6008,Z618,Z618⟩,⟨(R u36 Z1835 36),(R (R Z7210 u24 24) u88 88),(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z3080,(R Z4879 u112 112)⟩,⟨⟨(R u15 Z766 15),Z6328,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R (R Z7514 u24 24) u88 88) u94 94),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,(R u127 Z3255 127),Z5193⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5402 u106 106),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z6652 u104 104),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7731 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3632⟩,⟨⟨Z406,Z5835,Z406,Z406⟩,⟨Z1520,(R (R Z6953 u24 24) u88 88),Z1520,Z1520⟩,(R u63 Z2814 63),Z3861⟩,⟨⟨Z689,Z6087,Z689,Z689⟩,⟨(R u102 Z1956 102),Z7248,(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z3114,Z5061⟩,⟨⟨(R (R Z888 u26 26) u50 50),(R (R (R Z6373 u24 24) u88 88) u104 104),(R (R Z888 u26 26) u50 50),(R (R Z888 u26 26) u50 50)⟩,⟨Z2154,(R (R Z7530 u24 24) u88 88),Z2154,Z2154⟩,(R u63 Z3272 63),(R Z5218 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5285 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z978,(R Z6422 u104 104),Z978,Z978⟩,⟨Z2245,(R (R Z7559 u24 24) u88 88),Z2245,Z2245⟩,Z3380⟩,⟨⟨(R Z272 u38 38),(R Z5492 u106 106),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u90 Z1322 90),(R (R Z6750 u24 24) u88 88),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u114 (R u113 Z2575 113) 114),(R Z7827 u104 104),(R u114 (R u113 Z2575 113) 114),(R u114 (R u113 Z2575 113) 114)⟩,Z3703⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z5862,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1712,(R (R Z7085 u24 24) u88 88),Z1712,Z1712⟩,(R (R Z2909 u88 88) u104 104),Z4767⟩,⟨⟨(R u15 Z726 15),(R (R Z6180 u24 24) u88 88),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2022,Z7356,Z2022,Z2022⟩,Z3199,Z5116⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5309 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1022 u88 88) u92 92),Z6547,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2327,(R (R Z7653 u92 92) u104 104),Z2327,Z2327⟩,Z3493⟩,⟨⟨(R u15 Z302 15),Z5661,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1390 u92 92),(R (R Z6803 u24 24) u88 88),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u114 Z2688 114),Z3761⟩,⟨⟨(R u76 Z593 76),(R (R Z5976 u24 24) u88 88),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u36 Z1823 36),Z7167,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u114 (R u90 Z3006 90) 114),Z4797⟩,⟨⟨(R u79 Z748 79),Z6223,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2054 u38 38),(R (R (R Z7502 u24 24) u88 88) u92 92),(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u63 Z3239 63),(R (R Z5174 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5366 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1084,Z6591,Z1084,Z1084⟩,⟨Z2364,(R Z7685 u92 92),Z2364,Z2364⟩,Z3587⟩,⟨⟨Z366,(R Z5747 u112 112),Z366,Z366⟩,⟨(R Z1495 u94 94),(R Z6867 u104 104),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u114 (R u102 Z2791 102) 114),Z3828⟩,⟨⟨(R u79 Z645 79),Z6019,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1843 36),(R (R Z7214 u24 24) u88 88),(R u36 Z1843 36),(R u36 Z1843 36)⟩,Z3091,(R (R Z4885 u106 106) u112 112)⟩,⟨⟨(R u79 Z786 79),(R (R Z6350 u24 24) u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2141,(R (R (R Z7518 u24 24) u88 88) u94 94),Z2141,Z2141⟩,(R u127 Z3259 127),Z5200⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5408 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),Z6663,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2465,(R Z7749 u104 104),Z2465,Z2465⟩,Z3641⟩,⟨⟨(R u65 Z434 65),(R Z5841 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6973 u92 92),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2840 127),Z3875⟩,⟨⟨Z694,(R (R Z6114 u24 24) u88 88),Z694,Z694⟩,⟨(R u102 Z1960 102),(R Z7258 u104 104),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R Z3121 u92 92),Z5070⟩,⟨⟨(R u114 (R u90 Z908 90) 114),(R (R Z6378 u24 24) u88 88),(R u114 (R u90 Z908 90) 114),(R u114 (R u90 Z908 90) 114)⟩,⟨Z2210,(R (R Z7536 u24 24) u88 88),Z2210,Z2210⟩,(R u127 Z3292 127),(R Z5243 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5292 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z985,(R Z6460 u92 92),Z985,Z985⟩,⟨(R u36 Z2253 36),(R (R Z7563 u24 24) u88 88),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3417⟩,⟨⟨(R u102 Z282 102),(R Z5601 u106 106),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R (R u90 Z1335 90) u92 92) u94 94),(R (R Z6765 u24 24) u88 88),(R (R (R u90 Z1335 90) u92 92) u94 94),(R (R (R u90 Z1335 90) u92 92) u94 94)⟩,(R u49 Z2597 49),Z3718⟩,⟨⟨Z512,Z5868,Z512,Z512⟩,⟨(R u36 Z1770 36),(R (R Z7089 u24 24) u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u49 Z2921 49),Z4776⟩,⟨⟨(R u15 Z731 15),Z6196,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2028 u104 104),Z7387,(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3220,(R Z5134 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5320 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1048,Z6559,Z1048,Z1048⟩,⟨Z2344,(R Z7661 u92 92),Z2344,Z2344⟩,Z3501⟩,⟨⟨(R u15 Z320 15),(R Z5692 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1401,(R Z6834 u94 94),Z1401,Z1401⟩,(R u49 Z2705 49),Z3765⟩,⟨⟨(R u76 Z604 76),Z5991,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u36 Z1827 36),(R (R Z7188 u24 24) u88 88),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u63 Z3025 63),Z4838⟩,⟨⟨(R u79 Z752 79),Z6256,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2104,(R (R (R Z7506 u24 24) u88 88) u92 92),Z2104,Z2104⟩,(R u63 Z3247 63),(R Z5179 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5372,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1094,Z6607,Z1094,Z1094⟩,⟨(R u102 Z2382 102),(R (R Z7713 u94 94) u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3613⟩,⟨⟨(R Z379 u24 24),(R (R Z5819 u106 106) u112 112),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1503,(R (R Z6903 u24 24) u88 88),Z1503,Z1503⟩,(R u102 Z2795 102),Z3832⟩,⟨⟨(R u79 Z656 79),Z6036,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1894 u38 38),(R Z7233 u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3095,(R Z4894 u112 112)⟩,⟨⟨(R u79 Z792 79),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2145,(R (R Z7522 u24 24) u88 88),Z2145,Z2145⟩,Z3264,(R Z5204 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5413 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1171,Z6679,Z1171,Z1171⟩,⟨Z2479,Z7760,Z2479,Z2479⟩,Z3661⟩,⟨⟨(R u65 Z446 65),(R Z5846 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6981 u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2859,Z4125⟩,⟨⟨Z702,Z6135,Z702,Z702⟩,⟨(R u102 Z1970 102),Z7284,(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u63 Z3126 63),Z5075⟩,⟨⟨Z948,(R (R Z6386 u24 24) u88 88),Z948,Z948⟩,⟨Z2217,(R (R Z7543 u24 24) u88 88),Z2217,Z2217⟩,(R u127 Z3299 127),Z5247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5260,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z966 u81 81) u115 115),(R (R Z6395 u24 24) u88 88),(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,⟨Z2237,(R (R (R Z7550 u24 24) u88 88) u104 104),Z2237,Z2237⟩,Z3325⟩,⟨⟨(R u65 Z238 65),(R Z5447 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1256 u26 26),Z6691,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u114 (R u113 Z2568 113) 114),(R Z7778 u104 104),(R u114 (R u113 Z2568 113) 114),(R u114 (R u113 Z2568 113) 114)⟩,Z3680⟩,⟨⟨Z455,(R Z5851 u106 106),Z455,Z455⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R Z7054 u24 24) u88 88),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,(R Z2884 u24 24),(R (R Z4659 u106 106) u112 112)⟩,⟨⟨Z715,Z6148,Z715,Z715⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R (R Z7309 u24 24) u88 88) u94 94),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,(R u127 Z3154 127),Z5082⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5299 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,(R Z6523 u94 94),Z999,Z999⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R Z7639 u92 92) u94 94),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,Z3455⟩,⟨⟨(R u102 Z289 102),(R Z5636 u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1341,(R (R Z6796 u24 24) u88 88),Z1341,Z1341⟩,(R u36 Z2664 36),Z3745⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5931,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u115 115),(R (R Z7094 u24 24) u88 88),(R (R (R Z1814 u97 97) u100 100) u115 115),(R (R (R Z1814 u97 97) u100 100) u115 115)⟩,(R Z2986 u50 50),Z4786⟩,⟨⟨(R u15 Z741 15),Z6211,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2038,(R (R (R Z7404 u24 24) u88 88) u104 104),Z2038,Z2038⟩,(R Z3228 u94 94),(R Z5144 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5349,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1072 u81 81) u117 117),Z6572,(R (R Z1072 u81 81) u117 117),(R (R Z1072 u81 81) u117 117)⟩,⟨Z2351,(R Z7674 u92 92),Z2351,Z2351⟩,Z3536⟩,⟨⟨(R u79 Z340 79),(R Z5728 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,Z6846,Z1447,Z1447⟩,Z2755,Z3810⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z6000,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨(R u36 Z1832 36),(R (R Z7206 u24 24) u88 88),(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u127 Z3051 127),Z4856⟩,⟨⟨(R u15 Z760 15),(R Z6308 u94 94),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2131 u97 97) u106 106),(R (R (R Z7511 u24 24) u88 88) u92 92),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u127 Z3252 127),(R Z5189 u112 112)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5399 u106 106) u112 112),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1121,(R Z6632 u104 104),Z1121,Z1121⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7726 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3618⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5832 u112 112),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1514,(R (R Z6949 u24 24) u88 88),Z1514,Z1514⟩,Z2806,Z3858⟩,⟨⟨Z669,Z6071,Z669,Z669⟩,⟨Z1912,(R (R Z7241 u94 94) u104 104),Z1912,Z1912⟩,Z3108,Z4902⟩,⟨⟨Z864,(R (R Z6368 u24 24) u88 88),Z864,Z864⟩,⟨Z2151,(R (R Z7527 u24 24) u88 88),Z2151,Z2151⟩,(R u63 Z3269 63),Z5211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5265,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z972,(R (R Z6400 u24 24) u88 88),Z972,Z972⟩,⟨Z2242,(R (R Z7556 u24 24) u88 88),Z2242,Z2242⟩,Z3372⟩,⟨⟨Z261,(R Z5489 u106 106),Z261,Z261⟩,⟨(R u90 Z1264 90),Z6712,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u114 (R u113 Z2572 113) 114),(R Z7823 u104 104),(R u114 (R u113 Z2572 113) 114),(R u114 (R u113 Z2572 113) 114)⟩,Z3692⟩,⟨⟨(R Z484 u26 26),(R Z5857 u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7082 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2906 u104 104),(R Z4761 u106 106)⟩,⟨⟨(R Z721 u94 94),Z6168,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z2002,(R (R Z7318 u24 24) u88 88),Z2002,Z2002⟩,Z3195,Z5086⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5304,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1018 u88 88) u92 92),Z6536,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2317,(R Z7646 u92 92),Z2317,Z2317⟩,Z3488⟩,⟨⟨(R u102 Z293 102),(R Z5656 u106 106),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1366,(R (R Z6800 u24 24) u88 88),Z1366,Z1366⟩,(R Z2669 u50 50),Z3758⟩,⟨⟨(R u79 Z555 79),Z5963,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u36 Z1820 36),(R Z7117 u92 92),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R (R Z2991 u26 26) u50 50),(R Z4792 u106 106)⟩,⟨⟨(R u79 Z745 79),Z6219,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z2048 36),(R Z7441 u94 94),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u63 Z3235 63),Z5167⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5360,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1081,Z6583,Z1081,Z1081⟩,⟨Z2358,(R Z7682 u92 92),Z2358,Z2358⟩,Z3572⟩,⟨⟨(R u79 Z346 79),(R Z5736 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1471,(R Z6864 u104 104),Z1471,Z1471⟩,(R (R Z2778 u38 38) u50 50),Z3817⟩,⟨⟨(R u15 Z621 15),Z6011,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1836 36),(R (R Z7211 u24 24) u88 88),(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z3085,Z4880⟩,⟨⟨(R u15 Z767 15),Z6335,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2137,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),Z2137,Z2137⟩,(R u127 Z3256 127),Z5195⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5404 u112 112),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1127 u94 94),Z6655,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7734 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3635⟩,⟨⟨(R u1 Z414 1),Z5836,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6954 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z2815 63),Z3864⟩,⟨⟨Z690,Z6091,Z690,Z690⟩,⟨(R u102 Z1957 102),(R Z7250 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3118,Z5062⟩,⟨⟨(R (R Z889 u26 26) u50 50),(R (R (R Z6374 u24 24) u88 88) u104 104),(R (R Z889 u26 26) u50 50),(R (R Z889 u26 26) u50 50)⟩,⟨Z2155,(R (R (R Z7532 u24 24) u88 88) u104 104),Z2155,Z2155⟩,(R u63 Z3273 63),Z5235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5288 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,Z6431,Z979,Z979⟩,⟨(R u36 Z2247 36),(R (R Z7560 u24 24) u88 88),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3395⟩,⟨⟨Z276,(R Z5493 u106 106),Z276,Z276⟩,⟨(R u90 Z1323 90),Z6754,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u114 (R u113 Z2576 113) 114),Z7841,(R u114 (R u113 Z2576 113) 114),(R u114 (R u113 Z2576 113) 114)⟩,Z3706⟩,⟨⟨(R u76 Z496 76),(R Z5863 u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1737 u38 38) u50 50),(R (R Z7086 u24 24) u88 88),(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,(R (R Z2910 u88 88) u104 104),Z4768⟩,⟨⟨(R u15 Z727 15),Z6184,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2024 u104 104),Z7357,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3200,Z5125⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5310,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z6548,Z1023,Z1023⟩,⟨Z2328,(R Z7656 u92 92),Z2328,Z2328⟩,Z3495⟩,⟨⟨(R u15 Z305 15),Z5662,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1392 u92 92),(R (R Z6804 u24 24) u88 88),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2691,Z3762⟩,⟨⟨(R u76 Z595 76),Z5979,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u36 Z1824 36),Z7171,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u114 (R u90 Z3009 90) 114),Z4798⟩,⟨⟨(R u79 Z749 79),Z6227,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2083,(R (R (R Z7503 u24 24) u88 88) u92 92),Z2083,Z2083⟩,(R u63 Z3241 63),(R Z5175 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5369 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1085,Z6595,Z1085,Z1085⟩,⟨Z2367,(R Z7686 u92 92),Z2367,Z2367⟩,Z3589⟩,⟨⟨(R Z376 u24 24),(R Z5748 u112 112),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1496 u94 94),Z6875,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u114 Z2792 114),Z3829⟩,⟨⟨(R u79 Z646 79),Z6023,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1844 36),(R Z7229 u92 92),(R u36 Z1844 36),(R u36 Z1844 36)⟩,Z3092,(R Z4886 u106 106)⟩,⟨⟨(R u79 Z787 79),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2142,(R (R (R Z7519 u24 24) u88 88) u94 94),Z2142,Z2142⟩,(R u127 Z3260 127),(R Z5201 u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5409,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1154 u24 24),Z6667,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2476,(R Z7751 u104 104),Z2476,Z2476⟩,Z3642⟩,⟨⟨(R u65 Z437 65),(R (R Z5843 u106 106) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6976 u92 92),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z2841 127),Z3879⟩,⟨⟨Z695,(R (R Z6115 u24 24) u88 88),Z695,Z695⟩,⟨(R u102 Z1967 102),Z7262,(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R Z3122 u92 92),Z5071⟩,⟨⟨Z917,(R (R Z6379 u24 24) u88 88),Z917,Z917⟩,⟨Z2211,(R (R Z7537 u24 24) u88 88),Z2211,Z2211⟩,(R u127 Z3294 127),Z5244⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5294 u106 106) u112 112),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z986,(R (R Z6466 u92 92) u104 104),Z986,Z986⟩,⟨Z2254,(R (R Z7564 u24 24) u88 88),Z2254,Z2254⟩,Z3418⟩,⟨⟨(R u102 Z283 102),(R Z5604 u112 112),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),Z6774,(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,(R u49 Z2598 49),Z3719⟩,⟨⟨(R u15 Z524 15),(R Z5869 u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1791,(R (R Z7090 u24 24) u88 88),Z1791,Z1791⟩,(R u49 Z2932 49),(R Z4777 u106 106)⟩,⟨⟨(R u15 Z732 15),Z6199,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2029,Z7392,Z2029,Z2029⟩,Z3224,Z5135⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5340,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1051,Z6563,Z1051,Z1051⟩,⟨Z2345,(R Z7666 u92 92),Z2345,Z2345⟩,Z3510⟩,⟨⟨(R u79 Z328 79),(R Z5694 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1403,Z6839,Z1403,Z1403⟩,(R u49 Z2706 49),Z3769⟩,⟨⟨(R u76 Z606 76),Z5992,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u36 Z1828 36),Z7199,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u63 Z3031 63),Z4848⟩,⟨⟨(R u79 Z753 79),Z6276,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2108,(R (R (R Z7507 u24 24) u88 88) u92 92),Z2108,Z2108⟩,(R u127 Z3248 127),(R Z5183 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5390 u106 106),Z141,Z141⟩,⟨Z1095,Z6611,Z1095,Z1095⟩,⟨(R u102 Z2383 102),(R (R Z7714 u94 94) u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3614⟩,⟨⟨Z380,(R Z5820 u106 106),Z380,Z380⟩,⟨Z1504,(R Z6905 u92 92),Z1504,Z1504⟩,(R u114 (R u102 Z2796 102) 114),Z3847⟩,⟨⟨(R u79 Z657 79),(R (R Z6046 u24 24) u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1896 u38 38),(R Z7234 u92 92),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3096,(R Z4898 u112 112)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6362 u24 24) u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2146,(R (R Z7523 u24 24) u88 88),Z2146,Z2146⟩,(R u63 Z3265 63),Z5205⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5414 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1179 u88 88),Z6680,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2514 49),Z7761,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3665⟩,⟨⟨(R u65 Z447 65),(R (R Z5847 u106 106) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1606,(R Z6983 u94 94),Z1606,Z1606⟩,Z2871,Z4127⟩,⟨⟨Z704,Z6136,Z704,Z704⟩,⟨(R (R u102 Z1971 102) u104 104),Z7286,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R u63 Z3127 63),Z5076⟩,⟨⟨Z951,(R (R Z6388 u24 24) u88 88),Z951,Z951⟩,⟨Z2219,(R (R (R Z7546 u24 24) u88 88) u104 104),Z2219,Z2219⟩,(R Z3316 u112 112),(R Z5251 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5261 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z967 u81 81) u115 115),(R (R Z6396 u24 24) u88 88),(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,⟨Z2238,(R (R (R Z7551 u24 24) u88 88) u104 104),Z2238,Z2238⟩,Z3326⟩,⟨⟨(R u65 Z239 65),(R Z5457 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1259 u26 26),Z6696,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u114 (R u113 Z2569 113) 114),(R Z7779 u104 104),(R u114 (R u113 Z2569 113) 114),(R u114 (R u113 Z2569 113) 114)⟩,Z3683⟩,⟨⟨Z459,(R Z5852 u106 106),Z459,Z459⟩,⟨(R (R Z1655 u92 92) u94 94),Z7058,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,(R Z2885 u24 24),Z4752⟩,⟨⟨(R Z718 u94 94),Z6151,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1977,(R (R (R Z7313 u24 24) u88 88) u104 104),Z1977,Z1977⟩,(R u127 Z3166 127),Z5083⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5300,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1006,(R Z6528 u94 94),Z1006,Z1006⟩,⟨Z2295,(R (R Z7640 u92 92) u94 94),Z2295,Z2295⟩,Z3456⟩,⟨⟨Z290,(R Z5643 u112 112),Z290,Z290⟩,⟨Z1343,(R (R Z6797 u24 24) u88 88),Z1343,Z1343⟩,Z2665,Z3746⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5935,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R (R Z1815 u97 97) u100 100) u115 115),(R Z7108 u92 92),(R (R (R Z1815 u97 97) u100 100) u115 115),(R (R (R Z1815 u97 97) u100 100) u115 115)⟩,(R (R Z2987 u26 26) u50 50),Z4787⟩,⟨⟨(R u79 Z742 79),Z6212,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2039,(R (R Z7406 u24 24) u88 88),Z2039,Z2039⟩,(R Z3229 u94 94),Z5145⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5350,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1074 u81 81) u117 117),(R Z6576 u104 104),(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,⟨Z2352,(R Z7675 u92 92),Z2352,Z2352⟩,Z3538⟩,⟨⟨(R u79 Z341 79),Z5729,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1452,(R Z6849 u104 104),Z1452,Z1452⟩,Z2768,Z3813⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z6004 u104 104),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R u36 Z1833 36),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u127 Z3063 127),Z4858⟩,⟨⟨(R u15 Z761 15),Z6311,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R Z2133 u97 97) u106 106) u121 121),(R (R (R Z7512 u24 24) u88 88) u94 94),(R (R (R Z2133 u97 97) u106 106) u121 121),(R (R (R Z2133 u97 97) u106 106) u121 121)⟩,(R u127 Z3253 127),Z5190⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z5400 u106 106),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z6635 u104 104),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7727 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3619⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z5833 u112 112),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1515,(R (R Z6950 u24 24) u88 88),Z1515,Z1515⟩,(R u63 Z2808 63),Z3859⟩,⟨⟨Z671,Z6079,Z671,Z671⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7244 u94 94),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z3109,Z5057⟩,⟨⟨(R (R Z886 u26 26) u50 50),(R (R Z6370 u24 24) u88 88),(R (R Z886 u26 26) u50 50),(R (R Z886 u26 26) u50 50)⟩,⟨Z2152,(R (R Z7528 u24 24) u88 88),Z2152,Z2152⟩,(R u63 Z3270 63),Z5214⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5266,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,Z6412,Z973,Z973⟩,⟨Z2243,(R (R Z7557 u24 24) u88 88),Z2243,Z2243⟩,Z3375⟩,⟨⟨(R Z269 u38 38),(R (R Z5490 u106 106) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 Z1267 90),(R (R Z6717 u24 24) u88 88),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u114 (R u113 Z2573 113) 114),(R Z7824 u104 104),(R u114 (R u113 Z2573 113) 114),(R u114 (R u113 Z2573 113) 114)⟩,Z3697⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z5858 u112 112),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2907 u88 88),(R Z4764 u112 112)⟩,⟨⟨(R Z722 u94 94),Z6176,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z2015,(R Z7334 u92 92),Z2015,Z2015⟩,Z3196,Z5087⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5307 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1020 u92 92),Z6539,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2318,(R Z7647 u92 92),Z2318,Z2318⟩,Z3489⟩,⟨⟨Z294,(R Z5659 u112 112),Z294,Z294⟩,⟨(R Z1388 u92 92),(R (R Z6801 u24 24) u88 88),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u114 Z2684 114),Z3759⟩,⟨⟨(R u79 Z556 79),Z5964,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u36 Z1821 36),Z7134,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u114 Z3002 114),(R Z4795 u112 112)⟩,⟨⟨(R u79 Z746 79),Z6220,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z2049 36),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u63 Z3237 63),(R Z5168 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5361,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1082,Z6584,Z1082,Z1082⟩,⟨Z2360,(R Z7683 u92 92),Z2360,Z2360⟩,Z3575⟩,⟨⟨Z349,(R Z5737 u106 106),Z349,Z349⟩,⟨Z1490,(R Z6865 u104 104),Z1490,Z1490⟩,(R (R Z2779 u38 38) u50 50),Z3823⟩,⟨⟨(R u15 Z622 15),Z6012,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1837 36),(R (R Z7212 u24 24) u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z3086,Z4881⟩,⟨⟨(R u15 Z768 15),Z6344,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2138,(R (R (R Z7516 u24 24) u88 88) u94 94),Z2138,Z2138⟩,(R u127 Z3257 127),Z5196⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5405,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1128 u88 88) u94 94),Z6656,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7736,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3637⟩,⟨⟨(R u1 Z415 1),(R (R Z5839 u106 106) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6956 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z2824 63),Z3866⟩,⟨⟨Z692,Z6103,Z692,Z692⟩,⟨(R u102 Z1958 102),Z7252,(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R Z3119 u92 92),(R Z5066 u106 106)⟩,⟨⟨(R u90 Z901 90),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z2156,(R (R Z7534 u24 24) u88 88),Z2156,Z2156⟩,(R u63 Z3274 63),Z5236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5289,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,(R Z6455 u92 92),Z980,Z980⟩,⟨Z2248,(R (R Z7561 u24 24) u88 88),Z2248,Z2248⟩,Z3397⟩,⟨⟨(R u102 Z277 102),(R Z5499 u112 112),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u90 Z1324 90),(R Z6757 u104 104),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u114 (R u113 Z2577 113) 114),Z7850,(R u114 (R u113 Z2577 113) 114),(R u114 (R u113 Z2577 113) 114)⟩,Z3708⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z5864 u112 112),(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u114 (R u102 Z1757 102) 114),(R (R Z7087 u24 24) u88 88),(R u114 (R u102 Z1757 102) 114),(R u114 (R u102 Z1757 102) 114)⟩,(R (R Z2911 u88 88) u104 104),Z4771⟩,⟨⟨(R u15 Z728 15),(R Z6186 u92 92),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2025 u104 104),Z7361,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3201,Z5127⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5311,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z6551,Z1025,Z1025⟩,⟨Z2338,(R Z7658 u92 92),Z2338,Z2338⟩,Z3496⟩,⟨⟨(R u15 Z308 15),(R (R Z5689 u106 106) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,(R (R Z6805 u24 24) u88 88),Z1393,Z1393⟩,(R (R Z2698 u100 100) u115 115),Z3763⟩,⟨⟨(R u76 Z600 76),(R Z5982 u92 92),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u36 Z1825 36),(R (R Z7174 u24 24) u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z3018,(R Z4806 u106 106)⟩,⟨⟨(R u79 Z750 79),Z6232,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2084,(R (R (R Z7504 u24 24) u88 88) u92 92),Z2084,Z2084⟩,(R u63 Z3242 63),(R Z5176 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5370,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1086,Z6596,Z1086,Z1086⟩,⟨(R Z2369 u38 38),(R Z7687 u92 92),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3591⟩,⟨⟨(R Z377 u24 24),(R Z5749 u112 112),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1497 u94 94),Z6876,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u102 Z2793 102),Z3830⟩,⟨⟨(R u79 Z647 79),Z6024,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1871,(R (R Z7231 u92 92) u104 104),Z1871,Z1871⟩,Z3093,(R Z4887 u106 106)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2143,(R (R (R Z7520 u24 24) u88 88) u94 94),Z2143,Z2143⟩,(R u127 Z3261 127),Z5202⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5410,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,Z6672,Z1167,Z1167⟩,⟨Z2477,(R Z7752 u104 104),Z2477,Z2477⟩,Z3654⟩,⟨⟨(R u65 Z440 65),(R Z5844 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6978 u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2852 127),Z3880⟩,⟨⟨Z696,(R (R Z6116 u24 24) u88 88),Z696,Z696⟩,⟨(R u102 Z1968 102),(R Z7273 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R Z3123 u92 92),Z5072⟩,⟨⟨Z922,(R (R Z6380 u24 24) u88 88),Z922,Z922⟩,⟨Z2212,(R (R (R Z7539 u24 24) u88 88) u104 104),Z2212,Z2212⟩,(R u127 Z3295 127),Z5245⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5295 u106 106),Z35,Z35⟩,⟨Z990,(R Z6482 u92 92),Z990,Z990⟩,⟨(R u36 Z2256 36),(R (R Z7565 u24 24) u88 88),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3420⟩,⟨⟨Z285,(R Z5625 u106 106),Z285,Z285⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R Z6779 u24 24) u88 88),(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,(R u49 Z2610 49),Z3721⟩,⟨⟨(R u15 Z531 15),(R Z5870 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1809,(R (R Z7091 u24 24) u88 88),Z1809,Z1809⟩,Z2965,(R Z4780 u112 112)⟩,⟨⟨(R u15 Z734 15),Z6200,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z2035 36),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R Z3225 u94 94),Z5136⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5341,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1052,Z6564,Z1052,Z1052⟩,⟨Z2347,(R (R Z7668 u92 92) u104 104),Z2347,Z2347⟩,Z3517⟩,⟨⟨(R u79 Z331 79),Z5696,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1412,(R Z6841 u104 104),Z1412,Z1412⟩,(R u49 Z2707 49),Z3771⟩,⟨⟨(R u76 Z609 76),Z5995,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u36 Z1829 36),(R (R (R Z7203 u24 24) u88 88) u92 92),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u63 Z3036 63),Z4851⟩,⟨⟨(R u79 Z754 79),(R (R Z6294 u24 24) u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2109,(R (R (R Z7508 u24 24) u88 88) u92 92),Z2109,Z2109⟩,(R u127 Z3249 127),Z5186⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z5393 u112 112),(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z1096,Z6612,Z1096,Z1096⟩,⟨(R u102 Z2394 102),(R (R Z7715 u94 94) u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3615⟩,⟨⟨Z390,(R Z5822 u106 106),Z390,Z390⟩,⟨Z1508,(R (R Z6932 u24 24) u88 88),Z1508,Z1508⟩,(R u114 Z2797 114),Z3848⟩,⟨⟨(R u79 Z658 79),(R (R Z6048 u24 24) u88 88),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1899 102),(R Z7235 u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3097,(R Z4899 u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6363 u24 24) u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2148,(R (R (R Z7524 u24 24) u88 88) u104 104),Z2148,Z2148⟩,(R u63 Z3266 63),Z5206⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5415,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),Z6683,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2515 49),Z7763,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3666⟩,⟨⟨(R u65 Z449 65),(R (R Z5848 u106 106) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1629,(R Z6984 u94 94),Z1629,Z1629⟩,Z2873,Z4241⟩,⟨⟨Z706,Z6139,Z706,Z706⟩,⟨(R (R u102 Z1972 102) u104 104),Z7287,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R u63 Z3128 63),Z5077⟩,⟨⟨Z960,(R (R Z6390 u24 24) u88 88),Z960,Z960⟩,⟨Z2223,(R (R (R Z7547 u24 24) u88 88) u104 104),Z2223,Z2223⟩,Z3318,Z5255⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5262,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z969 u81 81) u115 115),(R (R Z6398 u24 24) u88 88),(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,⟨Z2240,(R (R Z7553 u24 24) u88 88),Z2240,Z2240⟩,Z3328⟩,⟨⟨Z244,(R Z5481 u106 106),Z244,Z244⟩,⟨(R Z1260 u26 26),Z6700,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u114 (R u113 Z2570 113) 114),Z7788,(R u114 (R u113 Z2570 113) 114),(R u114 (R u113 Z2570 113) 114)⟩,Z3684⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z5853 u112 112),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R (R Z1656 u88 88) u94 94),Z7062,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,Z2886,Z4756⟩,⟨⟨Z719,Z6159,Z719,Z719⟩,⟨Z1978,(R (R Z7315 u24 24) u88 88),Z1978,Z1978⟩,Z3177,(R Z5084 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5301,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1012,(R Z6532 u94 94),Z1012,Z1012⟩,⟨Z2300,(R (R Z7641 u92 92) u94 94),Z2300,Z2300⟩,Z3458⟩,⟨⟨(R u102 Z291 102),(R Z5648 u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1350,(R (R Z6798 u24 24) u88 88),Z1350,Z1350⟩,(R u36 Z2666 36),Z3747⟩,⟨⟨(R u79 Z550 79),Z5955,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z7112 u92 92),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,(R (R Z2989 u26 26) u50 50),Z4788⟩,⟨⟨(R u79 Z743 79),Z6215,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2040,(R (R Z7408 u24 24) u88 88),Z2040,Z2040⟩,(R u63 Z3233 63),Z5146⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5352,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1075 u81 81) u117 117),Z6579,(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,⟨Z2354,(R Z7676 u92 92),Z2354,Z2354⟩,Z3553⟩,⟨⟨(R u79 Z343 79),(R (R Z5734 u106 106) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1456,Z6851,Z1456,Z1456⟩,(R (R Z2774 u38 38) u50 50),Z3814⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z6007,(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨(R u36 Z1834 36),(R (R Z7209 u24 24) u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z3071,(R Z4876 u106 106)⟩,⟨⟨(R u15 Z762 15),Z6312,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R Z2134 u97 97) u106 106) u121 121),(R (R (R Z7513 u24 24) u88 88) u94 94),(R (R (R Z2134 u97 97) u106 106) u121 121),(R (R (R Z2134 u97 97) u106 106) u121 121)⟩,(R u127 Z3254 127),Z5192⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5401 u106 106),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1125 u88 88),(R Z6636 u104 104),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7730 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3620⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5834 u112 112),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1516,(R (R (R Z6952 u24 24) u88 88) u104 104),Z1516,Z1516⟩,(R u63 Z2811 63),Z3860⟩,⟨⟨Z688,Z6083,Z688,Z688⟩,⟨(R u102 Z1955 102),(R Z7245 u94 94),(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3111,Z5060⟩,⟨⟨(R Z887 u50 50),(R (R Z6372 u24 24) u88 88),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z2153,(R (R Z7529 u24 24) u88 88),Z2153,Z2153⟩,(R u63 Z3271 63),(R Z5215 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5267,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z974,Z6416,Z974,Z974⟩,⟨(R u36 Z2244 36),(R (R Z7558 u24 24) u88 88),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3378⟩,⟨⟨(R Z270 u38 38),(R Z5491 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1287 u81 81) u121 121),(R (R Z6734 u24 24) u88 88),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,⟨(R u114 (R u113 Z2574 113) 114),(R Z7825 u104 104),(R u114 (R u113 Z2574 113) 114),(R u114 (R u113 Z2574 113) 114)⟩,Z3701⟩,⟨⟨(R u76 Z486 76),(R Z5859 u112 112),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2908 u88 88) u104 104),Z4765⟩,⟨⟨(R Z723 u94 94),(R (R Z6178 u24 24) u88 88),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z2016,(R Z7339 u92 92),Z2016,Z2016⟩,Z3197,(R Z5095 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5308 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z6544 u104 104),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2326,(R Z7651 u92 92),Z2326,Z2326⟩,Z3491⟩,⟨⟨Z300,Z5660,Z300,Z300⟩,⟨(R Z1389 u92 92),(R (R Z6802 u24 24) u88 88),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u114 Z2686 114),Z3760⟩,⟨⟨(R u79 Z557 79),(R (R Z5974 u24 24) u88 88),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u36 Z1822 36),Z7160,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u90 Z3004 90),Z4796⟩,⟨⟨(R u79 Z747 79),Z6222,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2050,(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),Z2050,Z2050⟩,(R u63 Z3238 63),(R Z5173 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5362,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1083,Z6587,Z1083,Z1083⟩,⟨Z2361,(R Z7684 u92 92),Z2361,Z2361⟩,Z3585⟩,⟨⟨Z353,(R Z5743 u112 112),Z353,Z353⟩,⟨(R Z1494 u94 94),(R Z6866 u104 104),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u114 Z2790 114),Z3826⟩,⟨⟨(R u15 Z634 15),Z6015,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1838 36),(R (R Z7213 u24 24) u88 88),(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z3087,Z4882⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z6348,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2139,(R (R (R Z7517 u24 24) u88 88) u94 94),Z2139,Z2139⟩,(R u127 Z3258 127),Z5197⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5406,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1150 u24 24),Z6659,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7738,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3639⟩,⟨⟨(R u1 Z426 1),(R Z5840 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6957 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z2826 63),Z3874⟩,⟨⟨Z693,Z6104,Z693,Z693⟩,⟨(R u102 Z1959 102),Z7254,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R Z3120 u92 92),(R Z5069 u112 112)⟩,⟨⟨(R u114 (R u90 Z905 90) 114),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u114 (R u90 Z905 90) 114),(R u114 (R u90 Z905 90) 114)⟩,⟨Z2162,(R (R Z7535 u24 24) u88 88),Z2162,Z2162⟩,(R u127 Z3291 127),(R Z5240 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5290,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z984,(R Z6456 u92 92),Z984,Z984⟩,⟨(R u36 Z2250 36),(R (R Z7562 u24 24) u88 88),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3399⟩,⟨⟨Z281,Z5597,Z281,Z281⟩,⟨(R u90 Z1334 90),Z6759,(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R u114 Z2593 114),Z3716⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z5865 u112 112),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1765,(R (R (R Z7088 u24 24) u88 88) u104 104),Z1765,Z1765⟩,(R u49 Z2920 49),Z4773⟩,⟨⟨(R u15 Z730 15),Z6195,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2027 u104 104),(R Z7378 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3214,(R Z5131 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5312,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,Z6552,Z1046,Z1046⟩,⟨Z2342,(R Z7659 u92 92),Z2342,Z2342⟩,Z3498⟩,⟨⟨(R u15 Z309 15),(R Z5690 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1399,(R Z6824 u92 92),Z1399,Z1399⟩,(R u49 Z2701 49),Z3764⟩,⟨⟨(R u76 Z602 76),(R Z5984 u92 92),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u36 Z1826 36),Z7184,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u63 Z3024 63),(R Z4831 u106 106)⟩,⟨⟨(R u79 Z751 79),(R (R Z6238 u24 24) u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2095,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),Z2095,Z2095⟩,(R u63 Z3244 63),(R Z5177 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5371,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1093,Z6600,Z1093,Z1093⟩,⟨(R Z2373 u38 38),(R Z7692 u94 94),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3595⟩,⟨⟨(R Z378 u24 24),Z5750,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1502,(R (R Z6887 u24 24) u88 88),Z1502,Z1502⟩,Z2794,Z3831⟩,⟨⟨(R u79 Z648 79),Z6028,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1892 u38 38),(R Z7232 u92 92),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3094,(R Z4888 u106 106)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2144,(R (R (R Z7521 u24 24) u88 88) u94 94),Z2144,Z2144⟩,(R u127 Z3263 127),Z5203⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5412 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1168,Z6675,Z1168,Z1168⟩,⟨Z2478,Z7756,Z2478,Z2478⟩,Z3656⟩,⟨⟨(R u65 Z441 65),(R Z5845 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6979 u92 92),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R Z2855 u115 115) u117 117),Z3881⟩,⟨⟨Z697,Z6131,Z697,Z697⟩,⟨(R u102 Z1969 102),(R Z7275 u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3124,Z5073⟩,⟨⟨Z941,(R (R Z6382 u24 24) u88 88),Z941,Z941⟩,⟨Z2214,(R (R Z7542 u24 24) u88 88),Z2214,Z2214⟩,(R u127 Z3297 127),Z5246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5296 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z995 u24 24),(R Z6515 u94 94),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u36 Z2259 36),(R (R Z7566 u24 24) u88 88),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3451⟩,⟨⟨(R u102 Z286 102),(R (R Z5634 u106 106) u112 112),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R (R Z6794 u24 24) u88 88) u92 92),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,Z2647,Z3733⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5871 u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R Z7092 u24 24) u88 88),(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R (R Z1812 u97 97) u100 100) u115 115)⟩,Z2966,Z4781⟩,⟨⟨(R u15 Z735 15),Z6203,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z2036 36),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R Z3226 u94 94),Z5137⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5345 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1070 u81 81),Z6568,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2348,(R (R Z7671 u92 92) u104 104),Z2348,Z2348⟩,Z3521⟩,⟨⟨(R u79 Z334 79),(R Z5698 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1415 u12 12) u26 26),Z6843,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,(R u49 Z2719 49),Z3773⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z5996,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨(R u36 Z1830 36),(R (R (R Z7204 u24 24) u88 88) u94 94),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u63 Z3037 63),(R Z4852 u106 106)⟩,⟨⟨(R u79 Z755 79),(R (R Z6296 u24 24) u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2122,(R (R (R Z7509 u24 24) u88 88) u92 92),Z2122,Z2122⟩,(R u127 Z3250 127),(R Z5187 u112 112)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5394,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1108,Z6615,Z1108,Z1108⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z7716 u94 94) u104 104),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3616⟩,⟨⟨(R Z400 u88 88),(R Z5828 u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1509,(R (R (R Z6947 u24 24) u88 88) u92 92),Z1509,Z1509⟩,(R u114 (R u102 Z2798 102) 114),Z3849⟩,⟨⟨(R u79 Z659 79),(R Z6056 u92 92),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1901 102),(R Z7236 u92 92),(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z3099,(R Z4900 u112 112)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6364 u24 24) u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2149,(R (R Z7525 u24 24) u88 88),Z2149,Z2149⟩,(R u63 Z3267 63),Z5207⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5416,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1181,Z6684,Z1181,Z1181⟩,⟨(R u49 Z2518 49),Z7767,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3668⟩,⟨⟨(R u65 Z450 65),(R (R Z5849 u106 106) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1630 u24 24),(R (R Z6985 u94 94) u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R Z2882 u24 24),Z4243⟩,⟨⟨Z708,(R Z6144 u104 104),Z708,Z708⟩,⟨(R (R u102 Z1973 102) u104 104),Z7291,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,(R u63 Z3140 63),Z5080⟩,⟨⟨(R Z964 u81 81),(R (R Z6392 u24 24) u88 88),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2224,(R (R (R Z7548 u24 24) u88 88) u104 104),Z2224,Z2224⟩,Z3320,Z5256⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19862 ok19862)
