import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s30905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473689) (lf 7231952430489609371686) (lf 57349)) (node (lf 6509830173) (lf 14228414548) (lf 6509830173) (lf 6509830173)) (node (lf 1630403) (lf 8855392014166615818286) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1062960569982378058) (lf 7315693637) (lf 7315693637))) (node (node (lf 9739988966106397196292) (lf 3260743) (lf 936859778536783920) (lf 9739988966106397196292)) (node (lf 129204361715851) (lf 963849490866176016) (lf 129204361715851) (lf 129204361715851)) (node (lf 113813078204559) (lf 119861129461846) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 6936777487219280986120) (lf 7584211023) (lf 7584211023))) (node (node (lf 82209907429036952849055752) (lf 3187075) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7852154917) (lf 864791188308672536) (lf 7852154917) (lf 7852154917)) (node (lf 64327135043605) (lf 860285394758287372) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 7231862348601457147924) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361555) (lf 927831143905607708) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665770) (lf 10469965852) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057693) (lf 1062942977796333610) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007711) (lf 6789149506826970382372) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1204363) (lf 3309861) (lf 846770192460939306) (lf 1204363)) (node (lf 319523) (lf 1008919579315667022) (lf 319523) (lf 319523)) (node (lf 12027664488512300269574) (lf 8265006138411358617658) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7986798631) (lf 6567671468958578475016) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624254603) (lf 3162451) (lf 9002839868166017318962) (lf 13624254603)) (node (lf 129754989936780) (lf 837748703581650960) (lf 129754989936780) (lf 129754989936780)) (node (lf 15101206735) (lf 8043735292514105196622) (lf 15101206735) (lf 15101206735)) (node (lf 62129722499121) (lf 8707754990291166740488) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3422740499) (lf 107212047581200) (lf 3422740499) (lf 3422740499)) (node (lf 31339772796967) (lf 16107044888) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653250196) (lf 860285395295158292) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980599019) (lf 6936741465019331723284) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237020685) (lf 1597480) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026781) (lf 864786790262095912) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232520916) (lf 120952655151152) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445859000902036996286) (lf 1062939679261065252) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630814725) (lf 3178801) (lf 846774590507466800) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 119859854639194) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630345) (lf 119859653066816) (lf 1630345) (lf 1630345)) (node (lf 7315742795) (lf 7748299118475156291592) (lf 7315742795) (lf 7315742795))) (node (node (lf 86321394720901) (lf 3318163) (lf 7231970454783723536440) (lf 86321394720901)) (node (lf 8781505959233624260750) (lf 8265096187314162008080) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020455122562727954) (lf 1008922872817385556) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 7231862344203410636812) (lf 7852679219) (lf 7852679219))) (node (node (lf 5704458261) (lf 107212048367632) (lf 5704458261) (lf 5704458261)) (node (lf 9076653869361651925158) (lf 1135030259721961496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272537) (lf 860280998322323492) (lf 6510272537) (lf 6510272537)) (node (lf 68727329235005) (lf 7305712375291212873748) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572181645) (lf 954870335600754742) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980123837) (lf 13825065000) (lf 16980123837) (lf 16980123837)) (node (lf 106390194929471084095471648) (lf 1062950674377728056) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248952513) (lf 8117396144929766834212) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 882808885621522480) (lf 4765048839)) (node (lf 26940786647049) (lf 9663873040) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314768011) (lf 9298167925027583557696) (lf 129207314768011) (lf 129207314768011)) (node (lf 13429788193594314408036) (lf 7674593206973476683784) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892706439) (lf 3342701) (lf 9002893916859104002108) (lf 13892706439)) (node (lf 133603213631667) (lf 95660598951960) (lf 133603213631667) (lf 133603213631667)) (node (lf 5704933397) (lf 74773166424072) (lf 5704933397) (lf 5704933397)) (node (lf 68727597867093) (lf 7231952416195958210572) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159239) (lf 117658683621400) (lf 12282159239) (lf 12282159239)) (node (lf 8120639513) (lf 8855274910680699322396) (lf 8120639513) (lf 8120639513)) (node (lf 121510733439131) (lf 1062939679261450276) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224653533) (lf 8707709960891962720276) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86441664369572614215221262) (lf 1080966176089964602) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 7084369475098456277038) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925349) (lf 990899676537126980) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 9003074047650059616292) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155655) (lf 3440925) (lf 8707691956389057855526) (lf 155655)) (node (lf 4362346513) (lf 14631067738) (lf 4362346513) (lf 4362346513)) (node (lf 1459221260487139394) (lf 8855446057362144362542) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 6778560549) (lf 1062963868517261392) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731907719) (lf 3195211) (lf 990906273405468720) (lf 9731907719)) (node (lf 11476967565) (lf 6715398548333900709904) (lf 11476967565) (lf 11476967565)) (node (lf 8781650092566125297806) (lf 138552827412566) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 7231952413996934955016) (lf 7449731119) (lf 7449731119))) (node (node (lf 114908697043081) (lf 3416479) (lf 114908697043081) (lf 114908697043081)) (node (lf 7852236857) (lf 102262634922008) (lf 7852236857) (lf 7852236857)) (node (lf 134704470319301) (lf 882782499154460684) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 7748371182666264117268) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 981874339434151964) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648923) (lf 7896161312436369653788) (lf 103916399648923) (lf 103916399648923)) (node (lf 105181121531399715726983196) (lf 105015306240048) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 115457138689183988937637950) (lf 765702099828031524) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597587) (lf 3227943) (lf 1062942977795948586) (lf 1597587)) (node (lf 1368227) (lf 1135020368882270286) (lf 1368227) (lf 1368227)) (node (lf 14430101703) (lf 116560715481146) (lf 14430101703) (lf 14430101703)) (node (lf 1892551) (lf 7305541231908302716936) (lf 1892551) (lf 1892551))) (node (node (lf 13624369291) (lf 3293523) (lf 9002857882564526833714) (lf 13624369291)) (node (lf 26941189349415) (lf 8265006115321614434320) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085573265) (lf 8043744299713359953998) (lf 123709085573265) (lf 123709085573265)) (node (lf 111225898279995991998988336) (lf 8707809033486695284744) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12013707411) (lf 837759150552727568) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 1008919572671741976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7986667591) (lf 846758100181942292) (lf 7986667591) (lf 7986667591)) (node (lf 16846315707) (lf 828743699055116308) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280084) (lf 13087211560) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 1080959575597105192) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232471708) (lf 134153237332016) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658067553) (lf 7231925407792333471780) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221568645) (lf 3391797) (lf 990889780730806320) (lf 13221568645)) (node (lf 819750800901554310) (lf 123156242038880) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1712265) (lf 138551351017536) (lf 1712265) (lf 1712265)) (node (lf 16846266603) (lf 6125057697579801018376) (lf 16846266603) (lf 16846266603))) (node (node (lf 702640716170477700) (lf 3473761) (lf 8707709980683172020280) (lf 702640716170477700)) (node (lf 35737416622097) (lf 8855401004873196158992) (lf 35737416622097) (lf 35737416622097)) (node (lf 118211795902611) (lf 1008923972329013334) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662547) (lf 801717702841729036) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670547) (lf 107214061027352) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515577) (lf 864776894657396764) (lf 1515577) (lf 1515577)) (node (lf 8120868889) (lf 860288694903832612) (lf 8120868889) (lf 8120868889)) (node (lf 114852675792889672658288700) (lf 9002812830075578630164) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117288054694580748428) (lf 1080963977066709046) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 532543) (lf 15033172008) (lf 532543) (lf 532543)) (node (lf 1013431976714698912) (lf 891816086688284732) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3187075) (lf 8117414159328276348964) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 990895278289027120) (lf 13355786375)) (node (lf 10920724719606218145800) (lf 1080943082922508304) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1053962173196812426) (lf 117661569302606) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1639378441399517284) (lf 8707628889501600137224) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9346855575561) (lf 3457393) (lf 9003002003250161090620) (lf 9346855575561)) (node (lf 1089973376620322978) (lf 116553870016536) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135158341) (lf 891787499385962504) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389566549) (lf 8707709956493916209164) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677910025) (lf 123158389325848) (lf 1677910025) (lf 1677910025)) (node (lf 66524279021593) (lf 7822284264148849655836) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675210) (lf 882796792805621798) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664395965) (lf 8707745989688981749780) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564833) (lf 1135014320964337722) (lf 1564833) (lf 1564833)) (node (lf 141300197728441) (lf 7822284274044454305838) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925351) (lf 1098986069003329604) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 846767993437683750) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 8707745999584586399782) (lf 1138821)) (node (lf 12953329821) (lf 16107462768) (lf 12953329821) (lf 12953329821)) (node (lf 11953940565910645915652) (lf 8855301946572114755638) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876133) (lf 1062970471157170268) (lf 1876133) (lf 1876133))) (node (node (lf 1006739467) (lf 3359055) (lf 1062964968028782640) (lf 1006739467)) (node (lf 15906201741) (lf 7895990169053459496976) (lf 15906201741) (lf 15906201741)) (node (lf 62128917192783) (lf 138553095848026) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 9002839845076273135624) (lf 16175194287) (lf 16175194287))) (node (node (lf 936828446616682632) (lf 3359103) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4093943829) (lf 1008911876090232856) (lf 4093943829) (lf 4093943829)) (node (lf 121510330671253) (lf 990868890211549196) (lf 121510330671253) (lf 121510330671253)) (node (lf 8658034805) (lf 747678905225494548) (lf 8658034805) (lf 8658034805))) (node (node (lf 14698373275) (lf 107212853674012) (lf 14698373275) (lf 14698373275)) (node (lf 138001260109995) (lf 8043744272225569259548) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890977949) (lf 103360468844592) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105535) (lf 828752495148138532) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 7674647268860702900266) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 116561319755860) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14430036103) (lf 138550948364346) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 9002641686692668473352) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887580933094851559428) (lf 3277145) (lf 9002902918560800620594) (lf 9887580933094851559428)) (node (lf 91277957943850287122169870) (lf 113259361976336) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16174948497) (lf 9298122896727891165262) (lf 16174948497) (lf 16174948497)) (node (lf 16175194321) (lf 666609713886167052) (lf 16175194321) (lf 16175194321))) (node (node (lf 12013756563) (lf 927831143100301328) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 116556286296088) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917328870719638) (lf 909808494965243924) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298289549712696230074) (lf 909808493555744788) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86322065875085) (lf 13087653934) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389107741) (lf 864793387331960872) (lf 8389107741) (lf 8389107741)) (node (lf 778327) (lf 882810542271004722) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 8117369123332002562084) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 882806686598234160) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 131954482544752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081278475) (lf 8265096213702441074752) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 6936714436824497684488) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 3162467) (lf 8707746009480191049784) (lf 5301985295)) (node (lf 62126769446953) (lf 1080943083460100112) (lf 62126769446953) (lf 62126769446953)) (node (lf 120410953375891) (lf 1080987063925211232) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 891789696731316236) (lf 16846315731) (lf 16846315731))) (node (node (lf 116558702747794) (lf 107214866432024) (lf 116558702747794) (lf 116558702747794)) (node (lf 8120639543) (lf 6862972507520915324956) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 891802892548751396) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 7748461254658811691028) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117414157133615890572) (lf 1135014320695902262) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581247) (lf 1008922871206674472) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 1062952873400983612) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 8707745998485074772004) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 936856480001851440) (lf 13355901063)) (node (lf 10994736881380318601250) (lf 7822122127965194256400) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 61028197556239) (lf 13825409102) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980484331) (lf 882780298319101960) (lf 16980484331) (lf 16980484331))) (node (node (lf 26939175837705) (lf 3277173) (lf 8707809066472044118084) (lf 26939175837705)) (node (lf 4094107699) (lf 8053391384) (lf 4094107699) (lf 4094107699)) (node (lf 7852499029) (lf 990866691188293640) (lf 7852499029) (lf 7852499029)) (node (lf 1135041812513980628) (lf 9002947933666353479692) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3825410057) (lf 89620666974236) (lf 3825410057) (lf 3825410057)) (node (lf 1515702) (lf 864776898415689756) (lf 1515702) (lf 1515702)) (node (lf 9224371956382669815962) (lf 860290894329774122) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345000124) (lf 9002947938064399990804) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826971) (lf 963875884313002048) (lf 1826971) (lf 1826971)) (node (lf 1153027620231151776) (lf 864786794020339758) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990891) (lf 990900776048754758) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 936839987327270950) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 9002956955159259398182) (lf 1138823)) (node (lf 15101075617) (lf 16912769148) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 12214796342) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1099008059235991647) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033517067) (lf 3178833) (lf 1099008059235991600) (lf 5033517067)) (node (lf 15906349197) (lf 7084369458605781860368) (lf 15906349197) (lf 15906349197)) (node (lf 1513271053890756686) (lf 16107110512) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16040911023) (lf 9002857859474782650376) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 11363716799950966112276) (lf 14227767320) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 990909030104334484) (lf 860277698713649172) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389615707) (lf 7748380189865518874644) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237069845) (lf 100066497314856) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227824150619963546) (lf 9298167905236374257692) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218709) (lf 111063492804656) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023663) (lf 909817289648767012) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483134469) (lf 3359023) (lf 9002839863767970807850) (lf 2483134469)) (node (lf 56628003282983) (lf 117658683899990) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630405) (lf 9298167921729048674362) (lf 1630405) (lf 1630405)) (node (lf 16108011748) (lf 6567707497755597504520) (lf 16108011748) (lf 16108011748))) (node (node (lf 1206980094371930116) (lf 3490139) (lf 9002956961756329164850) (lf 1206980094371930116)) (node (lf 855780147877691534) (lf 123154966773776) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 50033618214931) (lf 963886876543598676) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248952529) (lf 9002677717688710758412) (lf 17248952529) (lf 17248952529))) (node (node (lf 15944596496403) (lf 1008895936393117712) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802102669479) (lf 117655797940248) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510272597) (lf 990873288258060308) (lf 6510272597) (lf 6510272597)) (node (lf 70926889558125) (lf 1098959680723877908) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88521223348365) (lf 864791194952532022) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685107357) (lf 963875879145439272) (lf 12685107357) (lf 12685107357)) (node (lf 1827031) (lf 990896933328093234) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 7231952429390097743908) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1105927) (lf 3391803) (lf 945857082320945200) (lf 1105927)) (node (lf 31339370061863) (lf 79167521751056) (lf 31339370061863) (lf 31339370061863)) (node (lf 12175328519691862294538) (lf 8855401031261475225664) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9224444023324234301610) (lf 9002749773083725561864) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892722831) (lf 3195245) (lf 9002947957855609290808) (lf 13892722831)) (node (lf 11216124826914795094032) (lf 954848888546885656) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1744981) (lf 666607518017028104) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 1098955282677366796) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 548888) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 100066027552796) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608357357961242) (lf 945846088077295652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067049149) (lf 7453331363877431509012) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 221207) (lf 927843788759089210) (lf 221207) (lf 221207)) (node (lf 1581121) (lf 1008923970718318632) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 909834883244310596) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 9002947946860493013028) (lf 3227913) (lf 3227913)))) (node (node (node (lf 22541129293831) (lf 3342661) (lf 1098986069003108400) (lf 22541129293831)) (node (lf 11745452171) (lf 819734300642836496) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967755) (lf 123159530176596) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135039063399416036) (lf 990866690986606600) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 82208726765350394861289480) (lf 3424633) (lf 9003002015344788996178) (lf 82208726765350394861289480)) (node (lf 4094058533) (lf 963865983540641816) (lf 4094058533) (lf 4094058533)) (node (lf 7852433429) (lf 666609717040283660) (lf 7852433429) (lf 7852433429)) (node (lf 1135041812513980628) (lf 738671705970737172) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3959644179) (lf 878304192388087836) (lf 3959644179) (lf 3959644179)) (node (lf 33539064487979) (lf 117658213859356) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294557) (lf 909832139498405930) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056879) (lf 9003001981259928535060) (lf 1056879) (lf 1056879))) (node (node (lf 8191210140627507527822) (lf 105564055994432) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 581699) (lf 123156980039726) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 945866978798223434) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 6789203551122010554406) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3490073) (lf 7453313359374526644262) (lf 90117)) (node (lf 2214797329) (lf 14228676692) (lf 2214797329) (lf 2214797329)) (node (lf 1663171) (lf 8265105211006091182126) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1098989372571549770) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740061023700435124228) (lf 3293511) (lf 1062960569982206000) (lf 9740061023700435124228)) (node (lf 129205167022219) (lf 1008885487810969616) (lf 129205167022219) (lf 129205167022219)) (node (lf 131405532717199) (lf 123159664394326) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584210991) (lf 8707664918298619166728) (lf 7584210991) (lf 7584210991))) (node (node (lf 79724190736521) (lf 3219847) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852154901) (lf 12214255640) (lf 7852154901) (lf 7852154901)) (node (lf 121510330785989) (lf 860288693293219852) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880279) (lf 7305649324896429572116) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361547) (lf 954870333855924252) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 138548935098396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 1098983323848310826) (lf 68725718556701) (lf 68725718556701)) (node (lf 974959) (lf 7231871364596804927524) (lf 974959) (lf 974959)))) (node (node (node (lf 1335435) (lf 3326245) (lf 882798990016774186) (lf 1335435)) (node (lf 352291) (lf 1080977171206242382) (lf 352291) (lf 352291)) (node (lf 12027736546106338197510) (lf 8855301948771138011194) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6912794663) (lf 6789032397843495747592) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3195219) (lf 7674692309255023198258) (lf 11476787339)) (node (lf 1062952877562298508) (lf 105562780467216) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 16174948559) (lf 8265096221399022469198) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161132323242064) (lf 8117504215927661133832) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5570453523) (lf 734172510832263184) (lf 5570453523) (lf 5570453523)) (node (lf 30239992635415) (lf 983064) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 860288693830090772) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 8707628896098669903892) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569877) (lf 117660831105064) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311931) (lf 11677319208) (lf 68723839311931) (lf 68723839311931)) (node (lf 1008927827197329564) (lf 129755190755376) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105473) (lf 1098968476816900132) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9463472261) (lf 3211569) (lf 882803388063301680) (lf 9463472261)) (node (lf 100617059360903) (lf 1135026963804553306) (lf 100617059360903) (lf 100617059360903)) (node (lf 1712325) (lf 123158187999296) (lf 1712325) (lf 1712325)) (node (lf 7315742763) (lf 8117233999950018412552) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940485) (lf 3375457) (lf 7305757431078695960632) (lf 9731940485)) (node (lf 35737416622121) (lf 8855391997673941401616) (lf 35737416622121) (lf 35737416622121)) (node (lf 102158438020456222074355730) (lf 9298167936022699835476) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 9002749775282748817420) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946329093) (lf 1134996725959720976) (lf 1946329093) (lf 1946329093)) (node (lf 9076653869361651925142) (lf 131949449314328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120885273) (lf 105014366699556) (lf 8120885273) (lf 8120885273)) (node (lf 68726792364093) (lf 7674647256766074994708) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719730837) (lf 981884785264377910) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472861) (lf 14227767336) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345474257) (lf 1098983324787834936) (lf 141302345474257) (lf 141302345474257)) (node (lf 17248821441) (lf 8707691955289546227748) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 891816085010481200) (lf 9597689991)) (node (lf 31338833158153) (lf 954842291477086224) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053962173398212802) (lf 1080969471739166784) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429788193594314408036) (lf 8117315064743311228936) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892968591) (lf 3285391) (lf 8707800054874742849596) (lf 13892968591)) (node (lf 133602945163411) (lf 100059182333976) (lf 133602945163411) (lf 133602945163411)) (node (lf 51132995625029) (lf 860288693024784392) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389599349) (lf 7674674273965792755724) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642887) (lf 117660831105048) (lf 14429642887) (lf 14429642887)) (node (lf 35737953443865) (lf 9297996768450533867548) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003542139083) (lf 1098983323445657636) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224653501) (lf 9002857866071852417044) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1319067) (lf 102265521111098) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268288176160) (lf 8855256906177794457646) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990885) (lf 1062957277017636932) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 8707628905994274553894) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155659) (lf 3473693) (lf 9002839861568947552294) (lf 155659)) (node (lf 6509830161) (lf 14631329882) (lf 6509830161) (lf 6509830161)) (node (lf 1459212463387459588) (lf 1008901982096457774) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1941733) (lf 990907373118521426) (lf 1941733) (lf 1941733))) (node (node (lf 9731907717) (lf 3244363) (lf 1062963868517138480) (lf 9731907717)) (node (lf 15906201765) (lf 7084333429808762830864) (lf 15906201765) (lf 15906201765)) (node (lf 8781650092566125265038) (lf 123159932829786) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194347) (lf 7453313342881852227592) (lf 16175194347) (lf 16175194347))) (node (node (lf 114909770817677) (lf 3441021) (lf 114909770817677) (lf 114909770817677)) (node (lf 3825508373) (lf 12885426200) (lf 3825508373) (lf 3825508373)) (node (lf 117112149942421) (lf 891789698409218060) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 8117306064141126238228) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 1008895937198424092) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393267) (lf 8855392004271011168284) (lf 138001394393267) (lf 138001394393267)) (node (lf 12839492374438441811996) (lf 105015708942384) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2105595) (lf 6789167521225479897124) (lf 2105595) (lf 2105595)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 1098971775351783466) (lf 7158066364012550996100)) (node (lf 1400995) (lf 963886881576763476) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 123157785346106) (lf 15503843527) (lf 15503843527)) (node (lf 1892519) (lf 7748263089678137262088) (lf 1892519) (lf 1892519))) (node (node (lf 13624500363) (lf 3342675) (lf 8707746006181656166450) (lf 13624500363)) (node (lf 25841409253391) (lf 8855301925681393827856) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178595473) (lf 8265105228598277226574) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577380161132323012656) (lf 9002956938666584981512) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14161191059) (lf 864780748316999696) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 113257751363608) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164807) (lf 882810540257738772) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 846758097833033748) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280076) (lf 138549404860456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575901) (lf 95665565057064) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 134148203995184) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 7305712384087305895972) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000375941) (lf 3424565) (lf 1062947375842476080) (lf 10000375941)) (node (lf 1035927981531652258) (lf 123158389522528) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114362498449544) (lf 7896134310629814681664) (lf 114362498449544) (lf 114362498449544)) (node (lf 15906726091) (lf 738665108900970504) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 3490145) (lf 9002857885863061717048) (lf 1171471)) (node (lf 62126769446959) (lf 963849493148254224) (lf 62126769446959) (lf 62126769446959)) (node (lf 133605361361107) (lf 9298167937122211463254) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662515) (lf 828739301008605196) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525670533) (lf 100066497314840) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543159) (lf 10469310492) (lf 4362543159) (lf 4362543159)) (node (lf 8120967193) (lf 860290893927120932) (lf 8120967193) (lf 8120967193)) (node (lf 114852675792889672121417788) (lf 6936804515414115024916) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414157133615939732) (lf 1080971125167358006) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516155) (lf 16107044904) (lf 516155) (lf 516155)) (node (lf 1153045214564941984) (lf 936852082962071612) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3219847) (lf 9002857874867945439268) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 1062952873400696880) (lf 11208351879)) (node (lf 1400875) (lf 79172890460176) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 119860592590926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639378441600868452) (lf 801715503818473480) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 26939175854093) (lf 3482023) (lf 9003074060844199149628) (lf 26939175854093)) (node (lf 1089971177395601554) (lf 119852807553048) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 46734814781461) (lf 909801897895477256) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582389332) (lf 9002857861673805905932) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 31337759285257) (lf 10939727896) (lf 31337759285257) (lf 31337759285257)) (node (lf 12886417590) (lf 7896071240443822080028) (lf 12886417590) (lf 12886417590)) (node (lf 8191345281055680184474) (lf 105014769352746) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104127525053) (lf 9002893894868871446548) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1269911) (lf 12886237248) (lf 1269911) (lf 1269911)) (node (lf 869299194305118368) (lf 7896071250339426730030) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990887) (lf 909835982755938374) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 882796790993518630) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 9002893904764476096550) (lf 1204357)) (node (lf 15100813469) (lf 16107724912) (lf 15100813469) (lf 15100813469)) (node (lf 15369674949) (lf 864791192066850870) (lf 15369674949) (lf 15369674949)) (node (lf 16443613413) (lf 1062970465587028060) (lf 16443613413) (lf 16443613413))) (node (node (lf 1812045835) (lf 3408207) (lf 1098993765584617520) (lf 1812045835)) (node (lf 12684927117) (lf 8264925050528321617936) (lf 12684927117) (lf 12684927117)) (node (lf 53331750412305) (lf 131956428636256) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943823) (lf 7674692286165279014920) (lf 16040943823) (lf 16040943823))) (node (node (lf 936836693155233932) (lf 3383707) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 7852236837) (lf 1080969471201902616) (lf 7852236837) (lf 7852236837)) (node (lf 134705007206549) (lf 1062926485121916940) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131065) (lf 6789149498030877360148) (lf 8121131065) (lf 8121131065))) (node (node (lf 8043618171440365453450) (lf 1134996726765027356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 8265105201110486532124) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766869) (lf 107764957872176) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056439) (lf 846766893926055972) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 8707664936990316838954) (lf 2483101701)) (node (lf 125355399856260) (lf 1135023667417153620) (lf 125355399856260) (lf 125355399856260)) (node (lf 127008023109831) (lf 8855392020763685584954) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 6051198663690790535176) (lf 15503777959) (lf 15503777959))) (node (node (lf 1206973497100812292) (lf 3359067) (lf 8707800049377184710706) (lf 1206973497100812292)) (node (lf 91277957943850287122137102) (lf 116557896908816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1080987069898670224) (lf 8265123242996786741326) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17248952557) (lf 6936642381429482881036) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161240211) (lf 954852740864573456) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 1135023662652096536) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 936830092729516052) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072701) (lf 936830091722620948) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186389) (lf 107214061633582) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559227) (lf 12482723880) (lf 12953559227) (lf 12953559227)) (node (lf 778319) (lf 882803389875388466) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 8707664933691781955620) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221666949) (lf 3506487) (lf 891813885987192880) (lf 13221666949)) (node (lf 26940786663461) (lf 1135039060579942512) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175328519692063694914) (lf 8855392024062220468288) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250187) (lf 7231862342004387381256) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956875) (lf 3309923) (lf 9002893914660080746552) (lf 9731956875)) (node (lf 62125695639569) (lf 85764591550488) (lf 62125695639569) (lf 62125695639569)) (node (lf 8929188018558074372242) (lf 1135030259722158176) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315699) (lf 936825693676109836) (lf 16846315699) (lf 16846315699))) (node (node (lf 116558232961156) (lf 105564055535640) (lf 116558232961156) (lf 116558232961156)) (node (lf 35737953558569) (lf 7084333436405832597532) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398278219) (lf 909832139095752740) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 9002839851673342902292) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270363) (lf 864793393975787578) (lf 270363) (lf 270363)) (node (lf 1564859) (lf 1080980466318344232) (lf 1564859) (lf 1564859)) (node (lf 876645) (lf 891820491177246788) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 9002893903664964468772) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 945863679390810160) (lf 13356032135)) (node (lf 10994736874783047434250) (lf 702640714760290320) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100949364644900102929465358) (lf 138552290541646) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 891787497708060680) (lf 16175177957) (lf 16175177957))) (node (node (lf 44531361882121) (lf 3309941) (lf 9002956971651933814852) (lf 44531361882121)) (node (lf 3825623077) (lf 138546786926616) (lf 3825623077) (lf 3825623077)) (node (lf 6241820693) (lf 1062954524547579912) (lf 6241820693) (lf 6241820693)) (node (lf 138554908754148) (lf 8707854071681992327180) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 84626873552489231146975240) (lf 819744752848519196) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12886417590) (lf 9298023790048298139676) (lf 12886417590) (lf 12886417590)) (node (lf 1810525) (lf 882810541734133802) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 8117513229723985657876) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1237135) (lf 981890282822516800) (lf 1237135) (lf 1237135)) (node (lf 1153027620231119008) (lf 113261375242286) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925315) (lf 1062958370959122502) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 990883183661023270) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 9003074048749571244070) (lf 1204359)) (node (lf 1008911880453062800) (lf 16913031292) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 56630687948871) (lf 105565599039546) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443547813) (lf 5460866824533992112136) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 3211601) (lf 6936804531906789441586) (lf 9597722763)) (node (lf 103365502861452) (lf 8855256889685120040976) (lf 103365502861452) (lf 103365502861452)) (node (lf 1513262256791076880) (lf 138554572243056) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16040714415) (lf 7748515291257270468616) (lf 16040714415) (lf 16040714415))) (node (node (lf 1543675923) (lf 3539327) (lf 1543675923) (lf 1543675923)) (node (lf 11363716799950563344404) (lf 14362001432) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 1098999269653364884) (lf 738671709124853780) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615675) (lf 8707610881700160389140) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143888187405) (lf 102265520603176) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227823600260169882) (lf 1134992876326813724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890928797) (lf 114354578513968) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023615) (lf 936838887815643172) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630618117) (lf 3408175) (lf 8707746001783609655338) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 117660831383638) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13356277897) (lf 113262583201856) (lf 13356277897) (lf 13356277897)) (node (lf 1925227) (lf 6789068426640514777096) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720907) (lf 3178845) (lf 8707854092572713254962) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 131951059927056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020456222141603906) (lf 9298122900026426048596) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153054011731837136) (lf 738667307924226060) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1946329107) (lf 1008913528579162128) (lf 1946329107) (lf 1946329107)) (node (lf 100617327796375) (lf 1135024762163740696) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120885333) (lf 1062954525352886292) (lf 8120885333) (lf 8120885333)) (node (lf 70926889492573) (lf 6789203541226405904404) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 103914654638229) (lf 12215148598) (lf 103914654638229) (lf 103914654638229)) (node (lf 16980091067) (lf 1080969471201902632) (lf 16980091067) (lf 16980091067)) (node (lf 1827023) (lf 860290895269298232) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 7305739405685070168100) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1543577607) (lf 3506491) (lf 990893079265738800) (lf 1543577607)) (node (lf 26940786663433) (lf 783705503086870544) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 963875881427320896) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 747672308155727880) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 3244397) (lf 9002956965054864048184) (lf 11745222795)) (node (lf 1466419) (lf 963856087935844376) (lf 1466419) (lf 1466419)) (node (lf 6241820755) (lf 860277697908342792) (lf 6241820755) (lf 6241820755)) (node (lf 68727597867123) (lf 6789203536828359393292) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3691192343) (lf 1597464) (lf 3691192343) (lf 3691192343)) (node (lf 8120705081) (lf 7084387479601361141788) (lf 8120705081) (lf 8120705081)) (node (lf 104576584825608357357895706) (lf 990896932388569124) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719085) (lf 7674692292762348781588) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221199) (lf 954870335869190202) (lf 221199) (lf 221199)) (node (lf 35738222010417) (lf 123153356161064) (lf 35738222010417) (lf 35738222010417)) (node (lf 942187) (lf 936856481008582724) (lf 942187) (lf 942187)) (node (lf 3260681) (lf 8117513238520078680100) (lf 3260681) (lf 3260681)))) (node (node (node (lf 22541129293829) (lf 3162439) (lf 936857579513495600) (lf 22541129293829)) (node (lf 15772016811) (lf 864770297587630096) (lf 15772016811) (lf 15772016811)) (node (lf 114912858300559) (lf 131955623329876) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 1062924286098276360) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429028706310520840) (lf 3449251) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 4094058517) (lf 1008901980485435416) (lf 4094058517) (lf 4094058517)) (node (lf 64327672045637) (lf 860277698176778252) (lf 64327672045637) (lf 64327672045637)) (node (lf 138554908639444) (lf 6567779561946705330196) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 6107127827) (lf 864780749122306076) (lf 6107127827) (lf 6107127827)) (node (lf 32439015923739) (lf 119857237147676) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605853) (lf 936842187357421610) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 9003074038853966594068) (lf 1056863) (lf 1056863))) (node (node (lf 2214830105) (lf 1135012670153392192) (lf 2214830105) (lf 2214830105)) (node (lf 614467) (lf 131953073193006) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 990902981514461258) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 6936777503711955402790) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 7674674288259443916838) (lf 155653)) (node (lf 4362346521) (lf 14362632278) (lf 4362346521) (lf 4362346521)) (node (lf 1728707) (lf 8855401021365870575662) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 945870277333106768) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740061028098481635332) (lf 3342663) (lf 1098989367538040880) (lf 9740061028098481635332)) (node (lf 8633913991695749628042) (lf 1080943082922639376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125297862) (lf 131955757547606) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960495) (lf 9002812823478508863496) (lf 7449960495) (lf 7449960495))) (node (node (lf 114908697059469) (lf 3375485) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094107685) (lf 100063611633688) (lf 4094107685) (lf 4094107685)) (node (lf 134705007206611) (lf 846753702135431180) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880247) (lf 7453223277486374420500) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550643867) (lf 963859940924637212) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 8043708243428550230044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492374438441861204) (lf 1098971775352168490) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 974943) (lf 7674593222366639472676) (lf 974943) (lf 974943)))) (node (node (node (lf 1597579) (lf 3162407) (lf 936842186350526506) (lf 1597579)) (node (lf 417827) (lf 113262784872526) (lf 417827) (lf 417827)) (node (lf 12027736550504384708614) (lf 864793391090106426) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1958119) (lf 6936606350433440595976) (lf 1958119) (lf 1958119))) (node (node (lf 13624270987) (lf 3227987) (lf 8117414167024857743410) (lf 13624270987)) (node (lf 129754989887628) (lf 7822284257551779889168) (lf 129754989887628) (lf 129754989887628)) (node (lf 14027448465) (lf 8855392031758801862734) (lf 14027448465) (lf 14027448465)) (node (lf 13577380161132323242032) (lf 8707800026287440527368) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10134659219) (lf 89619861667856) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258023) (lf 16912449560) (lf 65424633258023) (lf 65424633258023)) (node (lf 5839151175) (lf 846758098034458644) (lf 5839151175) (lf 5839151175)) (node (lf 16980598971) (lf 9002776801278559600660) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569869) (lf 119857706909736) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094124061) (lf 954858784151683112) (lf 4094124061) (lf 4094124061)) (node (lf 1135030266232520860) (lf 129749620613168) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067577) (lf 6789203550022498926628) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000343173) (lf 3244337) (lf 909824986230177840) (lf 10000343173)) (node (lf 127005875364007) (lf 1135026965952036954) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027366537) (lf 131954281152576) (lf 14027366537) (lf 14027366537)) (node (lf 7181262891) (lf 8707529810309797806088) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537279629) (lf 3408225) (lf 7674692312553558081592) (lf 10537279629)) (node (lf 26941189333009) (lf 954842293893496848) (lf 26941189333009) (lf 26941189333009)) (node (lf 120410953392339) (lf 8265123247394833252438) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 747674507178983436) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704491029) (lf 89620666875928) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651826838) (lf 138546787581976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967253) (lf 90166329212964) (lf 8120967253) (lf 8120967253)) (node (lf 114852675792889672658419804) (lf 7748434233061047418900) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121508719730829) (lf 1008906383028650038) (lf 121508719730829) (lf 121508719730829)) (node (lf 16980091037) (lf 14362001448) (lf 16980091037) (lf 16980091037)) (node (lf 123709890896033) (lf 882810542942093372) (lf 123709890896033) (lf 123709890896033)) (node (lf 1157563658807279808) (lf 9002839860469435924516) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 909830483788398640) (lf 10134560903)) (node (lf 31339370061833) (lf 963849490866044944) (lf 31339370061833) (lf 31339370061833)) (node (lf 981897982089117834) (lf 9298239982621621616704) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1639371844329750628) (lf 8707610875103090622472) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 7600842263877932630150) (lf 3375473) (lf 9002947960054632546364) (lf 7600842263877932630150)) (node (lf 133603213598867) (lf 105557411561496) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045651) (lf 882810539452432392) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121131093) (lf 9002839847275296391180) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429905047) (lf 119859854393368) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023593) (lf 105563585773596) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003407855819) (lf 1098968476817285156) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664527069) (lf 7748515297854340235284) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319063) (lf 107214866939962) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268019740704) (lf 102266258800686) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1876163) (lf 1062957271447494724) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 801731996492890150) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 8707709970787567370278) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 15033720928) (lf 6510092321) (lf 6510092321)) (node (lf 1459221259480481796) (lf 1080959576134516782) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2007269) (lf 1062964968028889170) (lf 2007269) (lf 2007269))) (node (node (lf 79174032212100) (lf 3293515) (lf 1098992666072973360) (lf 79174032212100)) (node (lf 12684976269) (lf 95667175669776) (lf 12684976269) (lf 12684976269)) (node (lf 8781650092016033906830) (lf 131956025983066) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 7674674271766769500168) (lf 16175194343) (lf 16175194343))) (node (node (lf 720655664502898824) (lf 3506557) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852204069) (lf 954868679756480536) (lf 7852204069) (lf 7852204069)) (node (lf 134704470319253) (lf 936825694683004940) (lf 134704470319253) (lf 134704470319253)) (node (lf 1112522164304265398) (lf 8707601874500905631764) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12550627467) (lf 1008913529384468508) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393259) (lf 954848890963263516) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890978005) (lf 103358321360944) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105591) (lf 7453250307880231714852) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1089541) (lf 3375401) (lf 6789203553321033809962) (lf 1089541)) (node (lf 1466531) (lf 1008922875703066708) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 131953878499386) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 8117197971152999383048) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 3178841) (lf 9002893911361545863218) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 864770301345923088) (lf 61026049810471) (lf 61026049810471)) (node (lf 16175079633) (lf 8855401038958056620110) (lf 16175079633) (lf 16175079633)) (node (lf 13577380161132188794928) (lf 9003074032256896827400) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 12013723795) (lf 10939924496) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 963886874261880856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 882786897200971796) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 882786895388868628) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663780156267462668) (lf 138551552344104) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 864791188308672552) (lf 8389140541) (lf 8389140541)) (node (lf 794719) (lf 860288695843356722) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 7453286336677250744356) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 1098976173398310960) (lf 11074117765)) (node (lf 1035923583015338118) (lf 1135030262339436640) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 9298086860234290741312) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 6567779555349635563528) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154255887) (lf 3514795) (lf 7305793459875714990136) (lf 3154255887)) (node (lf 62125695688721) (lf 8855446040869469945872) (lf 62125695688721) (lf 62125695688721)) (node (lf 120410819158163) (lf 1080981566367072342) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880275) (lf 846753699786522636) (lf 16577880275) (lf 16577880275))) (node (node (lf 85771907383428) (lf 107214597963800) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825655849) (lf 954848888546983964) (lf 3825655849) (lf 3825655849)) (node (lf 1549304248956272724) (lf 882810541331480612) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 114852675792886373586534460) (lf 7231952420594004721684) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117414157133615939724) (lf 107214598504502) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516151) (lf 983080) (lf 516151) (lf 516151)) (node (lf 9445746397716005126304) (lf 990895278490615868) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3285391) (lf 7748515306650433257508) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 1098981670956531760) (lf 13355835527)) (node (lf 32438747488267) (lf 7084252365015470014480) (lf 32438747488267) (lf 32438747488267)) (node (lf 1695823) (lf 123159127523406) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 828737101985349640) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 26939175854089) (lf 3506545) (lf 8707800059272789360708) (lf 26939175854089)) (node (lf 1089973376418857106) (lf 123151745089560) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135158293) (lf 936823495659749384) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576213) (lf 8707745985290935238668) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1677893641) (lf 13087211544) (lf 1677893641) (lf 1677893641)) (node (lf 12886417590) (lf 8265006121918684200988) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956933029675162) (lf 860285396771553322) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131228) (lf 9002902902068126203924) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269903) (lf 13087801408) (lf 1269903) (lf 1269903)) (node (lf 1153027620231151800) (lf 8265006131814288850990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 936857580520210502) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 891803990382477350) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 8707755006783841157158) (lf 1335429)) (node (lf 12953329809) (lf 1335416) (lf 12953329809) (lf 12953329809)) (node (lf 14295801989) (lf 116560447045686) (lf 14295801989) (lf 14295801989)) (node (lf 15906676933) (lf 1098999268176199772) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885787659) (lf 3457359) (lf 1062970465587003440) (lf 2885787659)) (node (lf 15906349221) (lf 8855220860888101011472) (lf 15906349221) (lf 15906349221)) (node (lf 62127843434513) (lf 15033368672) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943791) (lf 8117414143935113560072) (lf 16040943791) (lf 16040943791))) (node (node (lf 936836693155233928) (lf 3441023) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 7852236821) (lf 105561169854488) (lf 7852236821) (lf 7852236821)) (node (lf 134704470204565) (lf 1098983321835044876) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528070710259515448) (lf 6936723450620822208532) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1286173) (lf 1135014318951071772) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029098) (lf 8265123215508996046876) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733455517) (lf 107758515421232) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056431) (lf 882795691481890852) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630585349) (lf 3309867) (lf 9002812842170206535722) (lf 4630585349)) (node (lf 1368103) (lf 1008923975214694486) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 8265105217603160948794) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974503) (lf 6124985639985762959368) (lf 1974503) (lf 1974503))) (node (node (lf 1206980094371930122) (lf 3391835) (lf 9002947954557074407474) (lf 1206980094371930122)) (node (lf 96218744414351) (lf 117657408552976) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 1008919574282502222) (lf 1728595) (lf 1728595)) (node (lf 16175177937) (lf 7674512144379207122956) (lf 16175177937) (lf 16175177937))) (node (node (lf 14161436819) (lf 963859940119330832) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 1008923970718318616) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553853078) (lf 945860935041040404) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727732084845) (lf 990873288056373268) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506572230797) (lf 837769597188259894) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187741) (lf 12885426216) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843423) (lf 891810589130145842) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 9002812838871671652388) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221798021) (lf 3522871) (lf 909828284765110320) (lf 13221798021)) (node (lf 31338833174565) (lf 138551552344184) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175256455500754599946) (lf 954868682172563520) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250155) (lf 7674584199774221926408) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956871) (lf 3342691) (lf 9002902921859335503928) (lf 9731956871)) (node (lf 62126769446929) (lf 864776894657298456) (lf 62126769446929) (lf 62126769446929)) (node (lf 8929206032956583854226) (lf 860264503768612872) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16309182643) (lf 990868890009862156) (lf 16309182643) (lf 16309182643))) (node (node (lf 954848892909928580) (lf 286744) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772715033) (lf 7600842270470639566876) (lf 31339772715033) (lf 31339772715033)) (node (lf 67626206978131) (lf 909817291058266148) (lf 67626206978131) (lf 67626206978131)) (node (lf 139105067180253) (lf 7231970434992514236436) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270351) (lf 12483584058) (lf 270351) (lf 270351)) (node (lf 1564855) (lf 116556286296104) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 891820484734795844) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 9002902910864219226148) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 990899676335603760) (lf 7305658333200028598407)) (node (lf 10994736881380117200906) (lf 9297861653864642740240) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644900102929432590) (lf 117661971955796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980517101) (lf 909801896485978120) (lf 16980517101) (lf 16980517101))) (node (node (lf 44533509398541) (lf 3252619) (lf 9003002007648207601732) (lf 44533509398541)) (node (lf 3825623061) (lf 864786790262095896) (lf 3825623061) (lf 3825623061)) (node (lf 7852433477) (lf 1062924286098661384) (lf 7852433477) (lf 7852433477)) (node (lf 138554908754132) (lf 9003074034455920082956) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 3959660571) (lf 878301993364799516) (lf 3959660571) (lf 3959660571)) (node (lf 1573049) (lf 113260167282716) (lf 1573049) (lf 1573049)) (node (lf 68725987057755) (lf 882798991828877354) (lf 68725987057755) (lf 68725987057755)) (node (lf 9335178535360133824700) (lf 8707809040083765051412) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1564823) (lf 1008911880586788928) (lf 1564823) (lf 1564823)) (node (lf 1597507) (lf 116559910174766) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 1098987168514957382) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 1062940778772693030) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 801734195516145706) (lf 1335431)) (node (lf 1335331) (lf 981897979403911246) (lf 1335331) (lf 1335331)) (node (lf 47834057990151) (lf 7600923351756606799930) (lf 47834057990151) (lf 47834057990151)) (node (lf 15369543845) (lf 6051162634893771505672) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403029131) (lf 3244369) (lf 7231952437086679138354) (lf 10403029131)) (node (lf 129754989936804) (lf 102264245534736) (lf 129754989936804) (lf 129754989936804)) (node (lf 1513271052884099088) (lf 16912449656) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8855513644349823500462) (lf 8707745983091911983112) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422724115) (lf 105564055560256) (lf 3422724115) (lf 3422724115)) (node (lf 11363716799950965997588) (lf 14630469656) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1098995421161226388) (lf 105013292957716) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8255135803) (lf 9002758786880050085908) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129505521685) (lf 105564055535656) (lf 51129505521685) (lf 51129505521685)) (node (lf 1548349) (lf 819750793317302312) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 114362027737136) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958111) (lf 945846087204601892) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483200005) (lf 3457327) (lf 9003074050948594499626) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 1135024766928781398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712327) (lf 116561118134336) (lf 1712327) (lf 1712327)) (node (lf 7449976939) (lf 6936642379230459625480) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731940491) (lf 3244381) (lf 9003001997752602951730) (lf 9731940491)) (node (lf 1071961176664260750) (lf 9664659472) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102157552558725185994768402) (lf 8265123246295321624660) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990771) (lf 6567779557548658819084) (lf 1990771) (lf 1990771))) (node (node (lf 1946361877) (lf 1080953530431176720) (lf 1946361877) (lf 1946361877)) (node (lf 135801968418983) (lf 1080987063388209176) (lf 135801968418983) (lf 135801968418983)) (node (lf 5839167513) (lf 1062930883168428052) (lf 5839167513) (lf 5839167513)) (node (lf 68727329366109) (lf 6936777493816350752788) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506840682637) (lf 13087719478) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021021) (lf 105561169854504) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843297) (lf 882806688410271800) (lf 1843297) (lf 1843297)) (node (lf 17249050817) (lf 7453313358275015016484) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 1062950674377408560) (lf 2617319431)) (node (lf 31338833174537) (lf 837748699420622864) (lf 31338833174537) (lf 31338833174537)) (node (lf 129207314800843) (lf 8855446067257749012544) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930667) (lf 6789149491433807593480) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892706443) (lf 3260781) (lf 9003002001051137835064) (lf 13892706443)) (node (lf 3959873587) (lf 1008892084880637976) (lf 3959873587) (lf 3959873587)) (node (lf 5704933445) (lf 738665112055087112) (lf 5704933445) (lf 5704933445)) (node (lf 8389566579) (lf 8707664920497642422284) (lf 8389566579) (lf 8389566579))) (node (node (lf 12282159251) (lf 113262784528408) (lf 12282159251) (lf 12282159251)) (node (lf 3825541145) (lf 102265050841116) (lf 3825541145) (lf 3825541145)) (node (lf 121510733439179) (lf 990882084351082532) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719069) (lf 7748479269057321205780) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778267) (lf 1008908582051905594) (lf 778267) (lf 778267)) (node (lf 96716463925156082222497824) (lf 131949449314344) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 106994141370981130044981282) (lf 945863686705791044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 9002956954059747770404) (lf 3293449) (lf 3293449)))) (node (node (node (lf 22541666230281) (lf 3211591) (lf 1062958370958917680) (lf 22541666230281)) (node (lf 12550758539) (lf 9664004112) (lf 12550758539) (lf 12550758539)) (node (lf 114912858267791) (lf 14228062292) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211051) (lf 1098953083654111240) (lf 7584211051) (lf 7584211051))) (node (node (lf 82209907429036952849072140) (lf 3506553) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7852236851) (lf 1080959575597105176) (lf 7852236851) (lf 7852236851)) (node (lf 51132995510293) (lf 738667311078342668) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 6789140490831622602772) (lf 2023543) (lf 2023543))) (node (node (lf 3959644171) (lf 10940022812) (lf 3959644171) (lf 3959644171)) (node (lf 67623924949035) (lf 123155772080156) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057749) (lf 945849386612178986) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007735) (lf 747687701318516772) (lf 1007735) (lf 1007735))) (node (node (lf 2214830097) (lf 13825761358) (lf 2214830097) (lf 2214830097)) (node (lf 680003) (lf 11677925422) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 990902975072010314) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 9002812839971183280166) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 90119) (lf 3391773) (lf 7748461264554416341030) (lf 90119)) (node (lf 6509830169) (lf 14362894422) (lf 6509830169) (lf 6509830169)) (node (lf 1613893) (lf 963865985822670894) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 990906273606893648) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740061028098951421956) (lf 3162443) (lf 945870276460675120) (lf 9740061028098951421956)) (node (lf 12684976293) (lf 79172890591248) (lf 12684976293) (lf 12684976293)) (node (lf 8191291231262545068174) (lf 14362280022) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927727) (lf 6936804508817045258248) (lf 7449927727) (lf 7449927727))) (node (node (lf 88520417976457) (lf 3391869) (lf 88520417976457) (lf 88520417976457)) (node (lf 4094107669) (lf 12482723864) (lf 4094107669) (lf 4094107669)) (node (lf 121510330785941) (lf 882810539720867852) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781975) (lf 7674584206371291693076) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 963877533110681628) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648939) (lf 8265069172313467502620) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839366271999406669852) (lf 97860763140144) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 909407) (lf 8117315080136474017828) (lf 909407) (lf 909407)))) (node (node (node (lf 1335443) (lf 3211559) (lf 990885382684278826) (lf 1335443)) (node (lf 1351843) (lf 1135020366734786638) (lf 1351843) (lf 1351843)) (node (lf 98531217821735768159698950) (lf 9298023806540972556346) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023655) (lf 7231754255613330292744) (lf 2023655) (lf 2023655))) (node (node (lf 11476885643) (lf 3277139) (lf 8707709977384637136946) (lf 11476885643)) (node (lf 1433647) (lf 7896071233846752313360) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 9298113889528636407886) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510795824) (lf 9002947931467330224136) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403094675) (lf 819744752043212816) (lf 10403094675) (lf 10403094675)) (node (lf 65424633159703) (lf 963883575726948376) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986667603) (lf 860290892853379092) (lf 7986667603) (lf 7986667603)) (node (lf 16846315739) (lf 801722100888240148) (lf 16846315739) (lf 16846315739))) (node (node (lf 85835946946058649289785356) (lf 123156241842216) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107771) (lf 963865983540641832) (lf 8389107771) (lf 8389107771)) (node (lf 1135028616763703452) (lf 134148203733040) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067569) (lf 6936777502612443775012) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11074084997) (lf 3162419) (lf 936846584397054000) (lf 11074084997)) (node (lf 127005875298439) (lf 1080987066810892384) (lf 127005875298439) (lf 127005875298439)) (node (lf 1613961) (lf 12885884992) (lf 1613961) (lf 1613961)) (node (lf 16040960235) (lf 9002677715489687502856) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246853) (lf 3440993) (lf 7748479288848530505784) (lf 10537246853)) (node (lf 62125695688745) (lf 8265105194513416765456) (lf 62125695688745) (lf 62125695688745)) (node (lf 133605092925651) (lf 8855446079352376918102) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846332147) (lf 8707610877302113878028) (lf 16846332147) (lf 16846332147))) (node (node (lf 83418980732527781374738436) (lf 107212852920344) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 783712100156768284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510256153) (lf 860285396368900132) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792889672658419772) (lf 8707664924895688933396) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6936696433977169445004) (lf 1008913531129298998) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1135012671898730652) (lf 14630469672) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1153045214564942032) (lf 882808887433527356) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162371) (lf 7674692301558441803812) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 936852081955274800) (lf 11208302727)) (node (lf 10920724719606218145828) (lf 1008885487810838544) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1053955576127045770) (lf 116562057658446) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1639378441600868458) (lf 9002758780282980319240) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1187857) (lf 3408241) (lf 8707854098070271393852) (lf 1187857)) (node (lf 837769598262853778) (lf 327704) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995624981) (lf 882780300131205128) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389566565) (lf 7674692288364302270476) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910037) (lf 123156241842200) (lf 1677910037) (lf 1677910037)) (node (lf 66524816023577) (lf 7600923335263932383260) (lf 66524816023577) (lf 66524816023577)) (node (lf 120410684874907) (lf 860288695038050342) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664527037) (lf 8117450179329202356244) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319055) (lf 1135009371618508858) (lf 1319055) (lf 1319055)) (node (lf 106115557171361) (lf 105564793733166) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876131) (lf 1098986074036666436) (lf 1876131) (lf 1876131)) (node (lf 3260685) (lf 828753594659766310) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 7748515307749944885286) (lf 1106053)) (node (lf 10805813393) (lf 15033983072) (lf 10805813393) (lf 10805813393)) (node (lf 11953940565910645915652) (lf 105565330604086) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876165) (lf 1098993770618060882) (lf 1876165) (lf 1876165))) (node (node (lf 1138699) (lf 3342667) (lf 990907372917112880) (lf 1138699)) (node (lf 15906349227) (lf 7822203192758487072784) (lf 15906349227) (lf 15906349227)) (node (lf 1712209) (lf 14630715482) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 8707691939896383438856) (lf 16175194319) (lf 16175194319))) (node (node (lf 7674566190327676371080) (lf 3539325) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7852204053) (lf 963875879145439256) (lf 7852204053) (lf 7852204053)) (node (lf 134705007206597) (lf 945832893937762316) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147509) (lf 9002749779680795328532) (lf 8121147509) (lf 8121147509))) (node (node (lf 14698111115) (lf 89620667629596) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393243) (lf 9298113862040845713436) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218715) (lf 105015977410608) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 801730896981262372) (lf 2105583) (lf 2105583)))) (node (node (node (lf 872488965) (lf 3424553) (lf 6936777505910978658346) (lf 872488965)) (node (lf 1351717) (lf 1008922877850550356) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 12483231802) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 8707493781512778776584) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3211609) (lf 8707755013380910923826) (lf 1155085)) (node (lf 91276186993368266130636814) (lf 9298023783451228373008) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15101206673) (lf 963883578008715342) (lf 15101206673) (lf 15101206673)) (node (lf 16175194349) (lf 6051198665889813790732) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161207443) (lf 13087408144) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 1008922871206674456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951430) (lf 891794096455729172) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846119099) (lf 891794094777827348) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736230924) (lf 11678277678) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723839311901) (lf 100063611633704) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 860290894866645042) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 7674647265562168016932) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221601413) (lf 3408183) (lf 846777889042399280) (lf 13221601413)) (node (lf 1035927981061849222) (lf 1135030264486920288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979639883) (lf 7896161332227578953792) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 6789140484234552836104) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 3539297) (lf 7748515317645549535288) (lf 5301739535)) (node (lf 35737416572945) (lf 1008885489422041104) (lf 35737416572945) (lf 35737416572945)) (node (lf 133605361377491) (lf 1135024762164019286) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 882782497342357516) (lf 16577880243) (lf 16577880243))) (node (node (lf 954848892909928580) (lf 102265520603160) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825655833) (lf 1080949679992406044) (lf 3825655833) (lf 3825655833)) (node (lf 1549291054145634328) (lf 882795693293994020) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 139105067245805) (lf 7674674278363839266836) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8117414155484147122316) (lf 1135007172595253302) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516143) (lf 16912449576) (lf 516143) (lf 516143)) (node (lf 1153045214564843680) (lf 1062954528037240892) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293443) (lf 8117450188125295378468) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 909834881834975280) (lf 11208417415)) (node (lf 10994520702000933650442) (lf 85771570872336) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535523139655) (lf 131955220676686) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175177963) (lf 846751500763267080) (lf 16175177963) (lf 16175177963))) (node (node (lf 18143082815497) (lf 3539313) (lf 8117513256112264724548) (lf 18143082815497)) (node (lf 8929061901273685835922) (lf 131948911853592) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241820741) (lf 945830694914506760) (lf 6241820741) (lf 6241820741)) (node (lf 139104664461525) (lf 8117504218126684389388) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3825410069) (lf 138551552344088) (lf 3825410069) (lf 3825410069)) (node (lf 12886417590) (lf 8855301932278463594524) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956933029609626) (lf 860288695306485802) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345131196) (lf 9002920916466635718676) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564827) (lf 927847087293972544) (lf 1564827) (lf 1564827)) (node (lf 9445602264933595545760) (lf 8855301942174068244526) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892515) (lf 945864779774967878) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 909818389160394790) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 8707800042780114944038) (lf 1597573)) (node (lf 15100813457) (lf 1597560) (lf 15100813457) (lf 15100813457)) (node (lf 1026937276495052932) (lf 123157516910646) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676901) (lf 1099008064269221996) (lf 15906676901) (lf 15906676901))) (node (node (lf 5033271307) (lf 3490127) (lf 1098999263142838320) (lf 5033271307)) (node (lf 15906152589) (lf 783705508053106704) (lf 15906152589) (lf 15906152589)) (node (lf 62128917192721) (lf 138553498501216) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 8707709954294892953608) (lf 16040911055) (lf 16040911055))) (node (node (lf 936836693155217544) (lf 3473791) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7852040213) (lf 13825064984) (lf 7852040213) (lf 7852040213)) (node (lf 1098999269653364932) (lf 1098955282677751820) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056315) (lf 7231871355800711905300) (lf 2056315) (lf 2056315))) (node (node (lf 15944730714125) (lf 95668450738216) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 1008892086491807772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 108858027065392) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 891802890870849572) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1409392645) (lf 3326251) (lf 6936804527508742930474) (lf 1409392645)) (node (lf 30239724216359) (lf 1008923977362178134) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027382981) (lf 981886981401952314) (lf 14027382981) (lf 14027382981)) (node (lf 1974501) (lf 666607514862911496) (lf 1974501) (lf 1974501))) (node (node (lf 1206980094170578948) (lf 3473755) (lf 8707809056576439468082) (lf 1206980094170578948)) (node (lf 131403384971431) (lf 119856431841296) (lf 131403384971431) (lf 131403384971431)) (node (lf 63228026216531) (lf 8265105231896812109908) (lf 63228026216531) (lf 63228026216531)) (node (lf 141303419347153) (lf 8707529812508821061644) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1220629) (lf 981874338628845584) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 1080981565829988376) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 945837291984273428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019293) (lf 1062930883168043028) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121508719730843) (lf 878304194132918326) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472891) (lf 954868679756480552) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827035) (lf 936846585403932722) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 6936804524210208047140) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7231862348606289805445) (lf 3359035) (lf 936849882931986480) (lf 7231862348606289805445)) (node (lf 22542605918217) (lf 702640708586242064) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175328513094792527882) (lf 8265105220901695832128) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15772246187) (lf 8117306057544056471560) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745239183) (lf 3178861) (lf 9002920936257845018680) (lf 11745239183)) (node (lf 11215908654132681310224) (lf 10469212184) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8929206034056095482002) (lf 630578720997998600) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 1062926485121531916) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 116558702747780) (lf 1335320) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524279136281) (lf 8855220867485170778140) (lf 66524279136281) (lf 66524279136281)) (node (lf 67626206978123) (lf 936838888822538276) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067180221) (lf 7305757411287486660628) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778273) (lf 13087752250) (lf 778273) (lf 778273)) (node (lf 1564847) (lf 1135023662652096552) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 909834889686761540) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 9002920925262728740900) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3293509) (lf 1062957271447273520) (lf 1122313)) (node (lf 12550791339) (lf 783705503087001616) (lf 12550791339) (lf 12550791339)) (node (lf 114912858300615) (lf 119860995244116) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484325) (lf 936823494652854280) (lf 16980484325) (lf 16980484325))) (node (node (lf 44533509398537) (lf 3375481) (lf 9003074065242245660740) (lf 44533509398537)) (node (lf 7852204083) (lf 11677319192) (lf 7852204083) (lf 7852204083)) (node (lf 5704818709) (lf 1098953083654496264) (lf 5704818709) (lf 5704818709)) (node (lf 134706416615636) (lf 6125057704176870785044) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 6107144219) (lf 837759151358033948) (lf 6107144219) (lf 6107144219)) (node (lf 1531963) (lf 116558702215196) (lf 1531963) (lf 1531963)) (node (lf 53332555816989) (lf 891806191083634730) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872510601273245884) (lf 9002956945263654748180) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1564815) (lf 1080969474624847936) (lf 1564815) (lf 1564815)) (node (lf 565315) (lf 117659421818926) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 936859779543466058) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 1098969576328527910) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 828755793683021866) (lf 1597575)) (node (lf 303139) (lf 1008919577168183374) (lf 303139) (lf 303139)) (node (lf 12027736550504854511682) (lf 7822284280641524072506) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986798663) (lf 630578717843881992) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476770955) (lf 3342673) (lf 8117396152626348228658) (lf 11476770955)) (node (lf 129753781928076) (lf 7822257235954015617040) (lf 129753781928076) (lf 129753781928076)) (node (lf 1513271053890756624) (lf 7896161339924160348238) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1974385) (lf 9002893888271801679880) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 89619861536784) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 15033171992) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 81370236190740) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599027) (lf 765693303735009300) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537050976269) (lf 1335336) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575931) (lf 837765192095219752) (lf 4362575931) (lf 4362575931)) (node (lf 139103053717661) (lf 114355585286192) (lf 139103053717661) (lf 139103053717661)) (node (lf 1958079) (lf 990882084149395492) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630683653) (lf 3522863) (lf 828760191729549360) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 1008926174237950042) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027382921) (lf 117660629778496) (lf 14027382921) (lf 14027382921)) (node (lf 8255283307) (lf 7231790284410349322248) (lf 8255283307) (lf 8255283307))) (node (node (lf 10537246859) (lf 3277149) (lf 9003074055346641010738) (lf 10537246859)) (node (lf 1071961176664227982) (lf 138548129792016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438002440724053245970) (lf 8855446078252865290324) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 6789140486433576091660) (lf 7852679251) (lf 7852679251))) (node (node (lf 46731190542357) (lf 89619862323216) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 123153356161048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967255) (lf 1098983322371915796) (lf 8120967255) (lf 8120967255)) (node (lf 68727329366077) (lf 7231925398996240449556) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386137229) (lf 927841589735833654) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 1135012667535654952) (lf 12953559197) (lf 12953559197)) (node (lf 6510321745) (lf 1062954527768805432) (lf 6510321745) (lf 6510321745)) (node (lf 17248952545) (lf 7674674287159932289060) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 1098979471933243440) (lf 4764803079)) (node (lf 31339370061861) (lf 864770297587499024) (lf 31339370061861) (lf 31339370061861)) (node (lf 120410416439435) (lf 1008911877701107776) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930661) (lf 7231871349203642138632) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11745222791) (lf 3309933) (lf 8707746011679214305340) (lf 11745222791)) (node (lf 92487031319406406267060242) (lf 85769960259608) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 7852433491) (lf 105012487651336) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867109) (lf 9002812825677532119052) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14429642899) (lf 116561319460888) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 8264979100320919928860) (lf 8120639529) (lf 8120639529)) (node (lf 138003542139091) (lf 1062954526426628132) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719037) (lf 8117414150532183326740) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 778255) (lf 1008913531397734458) (lf 778255) (lf 778255)) (node (lf 96718788228421268288241712) (lf 138546787581992) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892581) (lf 945863680263340100) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 9003001990056021557284) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79790579942186610048679940) (lf 3227975) (lf 1098987168514752560) (lf 79790579942186610048679940)) (node (lf 15772115115) (lf 954842291477217296) (lf 15772115115) (lf 15772115115)) (node (lf 131405532717255) (lf 138552693194836) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211047) (lf 6789203534629336137736) (lf 7584211047) (lf 7584211047))) (node (node (lf 82209907429036952849072136) (lf 3539321) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3422855189) (lf 95665565057048) (lf 3422855189) (lf 3422855189)) (node (lf 64327672045589) (lf 76972189679628) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 6936714443421567451156) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107389979) (lf 13087506460) (lf 6107389979) (lf 6107389979)) (node (lf 67623924883483) (lf 131951865233436) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332555767837) (lf 1062954526829281322) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007727) (lf 6567788577942053109796) (lf 1007727) (lf 1007727))) (node (node (lf 4362346525) (lf 13826023502) (lf 4362346525) (lf 4362346525)) (node (lf 1614019) (lf 9298086850338686091310) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 1062960575552520266) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 6936804525309719674918) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p30905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc291ac06b245a0932919c615082d48c60c78156a45f01cc3198434a45b037c06d802a881f0fdc207522b8b32172a807cf3520d2067c76a4f1989be13e427a8f649e2f3c5c78c8501201d3c5e27684e91e2d48a61eb80d72275489e0ff83a1244b05d40d4522389da43ba7e7c201119e06a4407c86d101d3f3639283949e133c247e68f0109ce3f3a59ac5490a8a14ec59a52218d1a1a2c2fd48f991f623e274ac0c5039d390e74a8e430346069470d4e439c86067c716521f8c5618e274ace3d1c4a068474a521d80ce486e022808ca4333dac27090f2a1f33de487a84eb21f1485e3c687930ed9485620283ff0a39484e3dc86750edd40662dc8707085e14d2809cf1d203213ac8095211a0f23ce42759092935326a44b6807d1281483e3dc9183240217ea1cbc3d3072d48360238067011920de42f8836a417015420b520982561352903c017003e0232902c01b0119480e033824ea40318c431787a09fb70b345f844d3880a04ac2694f0b8e4a0e5a784cfdb1e12138c7854fdb89fa13ac7ed51838f72460a8ffc7bd07dd47f620284d28fbb23043ee51fb845218ac12551f9819a0aca1ccc3d3073147de1e98725073147d60c281cca3e71e943718748a3e3083c0628112857f0f5c15f51ef87a208441f542418442017412051ed857647ae34c86950bf5102e1fb840aa3d3088c04a82748b9f12b43df85ce87e71f0c1f951e78c86088c04a91bb04ea44ac3f051e5a3ca39b40798ecaa3cb03d407b8e22a3c73ca40b68e6ca3c301440a647d187f619143e891dca3bf00ec20851dd8446026413a51db8dea1b2428c44118c021042418c6010c860fdc1118095007609d4418841090ef230443b42338c3a015411951d98c361bca8ebc8790ff7217c3fd4b398c662ce28eac1450351474e3de8772a3a3125c3d986831192473e47588e90d5547363e191cb84320fc28e4c9071212239a8e3c0d7022547161e191c38f7a0fc28e0c5ad0f66125c2e051bf842a0fc23bbc0c5017e1ddc035802aa37b0fdc300840ca37702548ae51b98bfe1cfc33451b58f8646d2423c09904e5045e48088468223045c0f38110a36f089c028823295170b1c1688a8aa36b16d410c85ce9fa33f44303860321ed3f467e885ff1fa53e0e130825b1f053fae7ca82571fd546ce09a84d6865b0f3419651b1806a103404091af8fae21c28c3c3c9230d46b601a840ca357100403680e3086946a61988b38a34f028423251a5830e060c2324ab1892e12445584839922620e28d1cef904ae3c42472c909100d224635588e511211c7e390871f0bf5468610a919f81ae0452126c229049946760508466967308a459c519b87a20fca8ccc60d0c71465e10a8116a32b05dc2ad44898b76038c2445193814211a28c8c727099615b28c7c597078a1dd28c6c5ad041a461c2e0918b90d2232e46688caa313085408a5187841a0f928c2c3d30e5a460e34587a0a30316d42cd85caa2ff08cc02a80510a4145f636a813505d545ee06b9179842a04320e8c6c50ded073e0e781e303a145de3118061084945d612b91738462020c40e87d792061f5a8b8c6910d7545be025814ca2db04a48b4516b842e1f0c2579138a2d3012c0df814ca2cf1c943d051658f721db28b1c2310cce458646d881ea2bf1cf4334515d805e03cc059515b8f9221ba8acc6410cc9455e3218664a2ab1cfc3335153881a4546334914d90e6236e47a88da90634534418514f8e1605941a14887910e4536480886ea297181401f85010821452635986af0f41451e369872f05d9451638581650a65450e07f890712121fba3fcc8e30ff1450605b913f910e24043f0513d8d1e1aea89dc691057d055e391856c82a3055c0098150a27316d42e75135880644d2335c62b066e01bc12746678cd6174c3335137a266053289ac6570156119a899c127024a07e2244c69b09110af61eb82bca20f16ec34d848c8eef06c40dc80bf03f2049488347758eea1e2c3bb51078452032401581b10372441a88bc22d222d44c62dd8488910723044415129a25220c2897c7890d562444472c91311c921ee48088868f931f2443d512d844e08ca446c3ff11193e3632186411f1944ae4808830914f1f2c444487d8c8644aa3e6c7cd114d1f2e3e5887ca257235c33447d188ae1f4441a51299202235a893c7a70d55209e4818826a24b3b3414a8ed6911b186428a841685730f5c15c47d18fa22232891c827120620ca412c90110491fce46488eb0fe544860af81630055447e0b0815d005544762db80d901aa00ac266856d0ad6194c23343f187a20fc288dc723030e15b288cc0cd059203fa609c60b0d752ce6039824e920b215c489890487c70f241f146fb82520baa37ac6fb0bc61bd2580cb3918260d841a88b0098272ce4609834f16292ce61ad834b06b22c1229cc5470a8a14e459c511782521b2c175511583ca07ac0e65113964632542a08c86a223060c0c38468a21b079c0f681cc8463087c1185109a21a44248888fcb05e642a2886d10d06120bc41828fb4a217442c18483051f45444617b830d1f4d443e7c9830120814426884910da21a0bf41898fa4a21b3f1417c90a0a2173e44189905ea2133edc84d83012195441e03781f8a20b0b2c16a8a96a207013c20b51018096055287fc4dd09de3dca87ec3f709ee102a87dc20d07c1) (ReplayFast.packedGroup 6 0x15c295dc6730bf54ae606180bd00554ade24b82d524e54ad616480cd24fd4ace02580c8a4ff0f8c93f80fc85cb1ca417252b181aa0452172c18905ca0e6a957c4ad23694ab606b92ab84ee0af2487c74b101f203c48752a981b20452953c17f0e3a0e12952c285053d4a8e06b91f0a54310ac2fd529f80ce093294ec48b0882045292ed25d0b814a6e25687bf24d94a66109859d0b994a5e1099138a52b061c2b752938d0211ca948c1ed021d4a3e0bb857b0e32156a946c7670a414a2e8b08668a5130644397856ea50f10a42435285827e06a23bcc42909161ab63cc85348d4f1ab43bc86a6a50707fc940c7b507c549fe3fa8868a4fb035c15e527b8b3a49aa93cc7b707c549de023912ca4eb035c93252738f6e0f8c8c5d18b0b8123be43588eea4e3085c2e5526f895e49b610b9138a4d7084c2e552698d021aaa933c0d704ee499634882bca4c71a6c15e52618d120aca908cf1924211fde07f87f70d55497e3e68874a4bb1d2c92dc8f111890fce1e883f2903320dc40c525980a24632923d05d203e41444188eca80cb018c03281f88f9f1f3c40b52398c1618e246ac1e111a948d607e86a90fef1fdc477522b8d1e122a90cc0190119483e305921ea3f310e429a51ed885214d28d8c0cf01fd46b67ca86051f454656023918d8c2244b28c1c691057545fe42e88cea2eb04d436a82eca2bf003c00d8154a2a708a4907477780961dda88ec0d3223944661fb9152a1fb08a492350fb87ae47b27f5c3f723613e0e01991749517089c8bf491b845248d248ccf192431245e7c18fea922b17fc8af491387924632484c3d32471241e2da922a92071c848c147d181321f42480c3cf23f123ee1698a8a88230fdc20848f587ee46b2423c645108d23ae3e086ba919b16bc8ca43e587920f92158c3cf056109c6111827084eb088c13a4273844609ca22dc3fb08b5230610491188b8316b42e0441f87f2107a212c3f908490cbe1e6832e847f088411f423d844208f211dc22104750ace1e782b2855f0f3c157445787f6115a195c3cd06550ca61e6832887030f2c1c0426f844609ba16fc22505bd22e61e490fa87c30f241f043df87920f7a1eec3c907b910361fb840c90db00fc87e440987ee102225fc3fd097d10861fc842088470fe4211442787f2109a25dc3fd0975130e1fe84c2897b0ff425e455b8b5e156a239c5b308e5204e436881290d721b4435485d90da217242ac86d10a920fe436883e8fef21b43fb41e1919a0782406c8cd1019225e466889690bf233445c47f5919a1fd2401c8cd1005003642f800c9047217c41147eb90be1faa3efc85f0fbd1f3e46087ce8fd323043f448a9918222a2474c8eb11d122564758894907b23ac41e484b91f6212a478c909120d22d648488b490b3242442c484992122122468c91311a11f4e48987d29167244c45948579226215a426c9131099238e47188f0917f238c45f48b191c622c245ec8f51179227647a889c911723d4445484591ea21123f2c8f50fc922be48188ae9137240c44d48439206210a2eec9010bb91f1e48087c6914324044504789922e1e22488c91b0f11235648c878891a724543c448d192221e222eec8d10bb9206646a85dc902f234c2ee41e1902e078240ac81503c1204e40c81e09023204c0f047d390220782006c7d300191f3e3e7800c8f8f1f1c0064807840216b42e088c51212201c0ba81a9120e1c6c3a488c31226215c92bc303070549560298511082d0e0e1e58382870b0f2c1c245598b5e156223ac5b308e911561fd845488b30fec22c445387f6114a260c3fd098143fe27b90fea4670ffc91952318b6e48c27e6c3d31f99055e2db81568b9f16d42e751ff87a247fa1f9c21907e5480e1149202a2070ffc881520b87fe482a785c3d31e1548262029208a35318cc8d451c1841647028c3c7b7230d477632291dca38f08548e351a5880646928d3c403234d46ce36a91b2a327100c8c9514b87ee452a8c0c2132301451e1169146a33b100c8ce517787f245da8c8c5b7232144ee1eb913aa237165c88d42bb87ae0aea160c3d7058112362dd848ca4a7100c88145698b6e15a220bc3ff082d11ae201846a88cb100c23244638806118a37dc22d0df5121e2dd8486890b16ec242448b8b76122a1a0c3d506810d161ea8344868f0f541a3439b87a60e6a1cac3d307290e4e1e98392849f08a4127424b8452092a128c22904a10b9e11682e685d708b417544d7880a135a124c229049114de2dc85368a6b16e429a45338b7214ca19fc3d5067d0d0e1ea834285df08b417742e9845a0ba2176c22d05d90a161158284886b100421a44678806119a234c40308d1135620284d48a5f16e429745318b7214c21f6c3d107d90fbe1e883ee87d70f441f545cb8b6a172a2b8c5b70ae115b62db856c8ad716dc2b5456f8b6e15ba888c403222117262da85c88b8f16d42e345cd8b6a1732917c401245d494630d91b68467089c11951c5842247128a2c5b9228945f6116917ca29f0f548a7466b845219aa927c0531119493602292050299492e30686f2a4930454035824c8fff23ec3ff52478c56093a922c8050351490e0958154a48318ac126523f8c1a48f631c923b8bd61bca417c8fb105d214647d8850a47309dc1c95013833e38ba479c87711e53c5e78b9012905b20e441652378422)) (q (ReplayFast.packedGroup 6 0x19a29eec8772295352e6b18d19062a352a70bc8250479370e69a8dc30c0a17fc6a68d07052e378a6e1cd3507a60f54a20860127aa358c68a82971c2d34d616d8d350c12181ca064d35a88650fc69a93b3062e370a9d3c013004203226e1c3d307aa0c2c6e14d3f881e45343324d35a7ba34d49fc8d3f09d234740208d6704a64e9a6e1d3d51b85511e1ea83d1288b0dac6c55443a87e0b6c69583172819510616d940ca87f0f4c1ea9350a87b0aa41ed82d6a877190c48a54398aa61162a1bd1610cc9335666a8035005e341a66acce500763352a1ac8df0fd2501a453c8a708ad50ce16682d515e950c636491fc9acf359c1ea83d723f550be0b89416a85b46bc207542b812a025c6b994051bad50a601a840f235e020aa13c2a50536193414254259c2e13ec708542390a22042a10c5e90cf1507e0e1814ea83b0b541668be8a837192c8ce54198c261d94378541780be0212a0ac0f10105504e2f886f2a8231b24095850d23f9503e007801b02a550361e983d51bce4f546d8540b813e0a12a04c1c50539501e04a80b2a5974b2c206540587a60f5ca01c65701560a12a00d11319064e0458d53ffa2262c6c2a58c82a7fb191422b53fb801e105a889c523222614fc2a18b1ea7f30f4c1ea93d48bb310942ec84bea7ef12fc567c7cd11012b1e2a1854b158d2b2e5658a6b0a822b3a9fac5b301a2078240ec0850faf1f5c40e8230a7e705b404253f18c96464a9f7c01901914fb698681a8a7d7183c92a53e9812e20843f480b6a7cf15748c953e58132191422c53e3812e02da9efc61927bd4f8636486f0a7bf143c88153dd87a60f5409a86d505dd4f6e3258678a7b3183c88153d7a79602ca9eac6cb05d14f4e04a80b6a7a3144c0e08150a79f00840a953cd86f247a632191e8a7971f9440f4d67a766359a9e4c6c9278f183437b53c5838244029e1c76b078d4f0602f8424a77f1b0c09184be9acf359c9dec3d507a22c029ddc50d277304ac0a953b787a60f5417482e70bc6004c89653b58d9248229d9c3d527630f441b553af808e186c8965307894e4c1a915c4ab24554eb61e5871b11a14eae3da820905aa49fa9d4c041274f1024965d2cb04614e96115822905751b3e36986ce8e971c6c3a553a39e9e436418b8fbea66b00ac9169334a7431e3429a447381a211ca92dc5750e321ea410092db0762496a9cfd1af08154e760c8872f0ad94e6e06980d500554e660ba871b07054d0610c9340a72f1c241a353958f5215d42e05393877e0fc2985c20b09264c2a0d5c58103554e462c0890ea71f1824207490f8752243a667c54b0a82333a9c6cc730922326a9c5d1210a69202e474880aa7131c0419753878a86152465b538582ca14da9c1c71924b94e062a59112825f04cc09781f895b714fc56d537f898a14ba9becb250b022b5a9bcc20526f14dee109859b0b914de61d687ab06b20f82988c0e10d1e4c429bbc18507314dd63c587290e5a304c2fd5373892231c29b8c69b01c6122a479c8f30dd54dbe9a89108a6db0e149b483e2a6d70e149b4c85910c54bf61de92fca4f3083493c51d5a3aa2af2984c1851e15475664a8497193115e60bb857923a94bfe3f980fc9013061497f48058f66082c98441a781be090c15f40ed898a14ca075c175079607f407681a701d603c43ffc8110ffe05ca076c809100a1ffc3e980ed02e54d9e30986f2a6931a6c9a45365857207cc1a353638f86172a9b0c3bf23994d7e47486a2a6bb04f40fd81a8a6b71c643a55339a67206a29acc3011cf94d5e64a858117014d5644a88c8a6a706040a481c89dd741b477580f11d314d4609482e6a69f059429a525ba4b61d2292ec7a924b94d3615f824306e14d2e20284030ad54d2607182bea68f006c0a653458dd205147bc5343831607e29a0c7c30b994cfe3c5878f0ade07b4898533d8e361c6461b533b901e06aa99cc80d10b5243e0ba871b121e06aa99bc80f0e91201e2c08806a66b09e415e533385b60d0a998c1ed0add4cbe2629144a5af0ecc96b526381c6498a996c0b326571fac43c5327839e44340e69327021d4ca63cb8772a5a3084c9685327808a02240c15325809e48ca991c72d04fe0e62979c3d325e54c86022806500554c7e022931d80ca023298dc1ed02294c6633a86baa4e7083493953178252054a98ac2170f7644e2989c5e10be21bda988c42d091522d645a88c4a61f0f8c0d5930d901a21a2985c0cf01f94c2634080cf24694a663dd9298a60f1efc89c530583ce44e2981c7b90cea45c296bd2d904ee0fc40f181e725ad4c063e091bea4f71eec93d52ff84ee47da969c17525a5060e0c0818300554b4e1d492d2a38708548e14893916a224a97ec18523ed4bee0c0814903954be63c687930ee54bde33487eb11c14bd638187a088e71a2423952f38e520e5c367c6cf0f414bc610892ef8f820fc2976c68905614bae47486a6a5d31e3c15f52e78e46163c3b952e5819a1a0c91a52e384ee4aac0f691f6a5c30ebc3d583e2a5bf18dc38f52dd819a0b2407e52db8b021ea42e052d984ee1e2c3c7839903da4aaa8e8c2cd23a14b5e95592d58f2a0e62969c71b07094b463df85cca59f1eac1f1874b259b23c443151f181b247c2965c82310f14b2641c87eca58f12b48b852c58f7649ba961d11f06894b060688474a57f123c2e352bd8e5e) (ReplayFast.packedGroup 6 0x55762cb9294aab72ae4aacc54b14c1555e5fc849317e555562898150aaa32134aa8555383863d0aaa8c85706520aa41c0554f82ca0d1aa82c5bd2a0955362a18a809f9f3f3c2e04f439e863f6478383031f5d39660d78e58aa97078c2b645bb841e16eaaa4c5990a41551e0af84d4aa8b07ac1a3518b82b653da7a0c7b7231622e2781cf411e051f5e01987d6aa8710a434e44278c46109a0c4c19103121352aa0c1650689385e70b881aa5970104965546f8c4651baa9fc1e522710e260988388a79700e405a93cb046138e60bb933b26b506be1178e391c8e0bfc74241ad835a074c0d7553d8dc604f47b148078f52201aa9dd22f23560ae2a9cc00108193f566688b43199b15046664fab80de093a724c26504b23922781cfd51e060c0c7d555378b1a4d8aa9ad175068d54ce264802aaa632c5462f854718a954be0c8839aaa5b01cc1264087a35e021a72cce391cb10e261c482ecaa574d3c1b855298e02056c46a4f7f86063dfa891c90702a108f6891823c905720ac4419176aa4f1f2421255258062394aa91c1c302a154860f9810caa3f08548cd551d88f244d205cc7e928b502d605c80030169546e01a80832a3346bc47a535f81ae0ae2464d35f1191545e371835b219554560f181ed0219544e10781c6aa23190488c5381801602da3bbc2290eed44760f6911ca66b4e9499a53758f2a4dd29a6c5bd2701037e06f934ca5cb0b34972527f841249fa88cc601223152ee2ff94baaa1f00ec20653838aea4e0a9d4c6092751201624a8804835708040d552b584124ad29a2c5832689201e1d38806aa1b13d4a7e54df8c4a537a0f8c13103e114e659a8538a5ff082c97f550b807208c28b3c3d322cd542601d840ea7eb0f3c9fa52dd84124b7295bc20b256d541e3049506a76b1f048cd52918d1e4a42713c0411c4d4e661d4939890130eec40452e183fe4b8296dc20125b5241e3dd8906908f088c42348b98f6e22e2988c50d276948ae06c922aa237128c98845b78b6e446aa83c0410819279ea83950913ce0e844c9550987460ebc4bb550793a627ec1d4897aaa0b2f042498bc8aa070254a80c64304e553fe27b840ea9fb181420754fb8aba11a2a0fc051283d4c9e1079326a69f1c2c9a754f98c4a189c3d0539384224e4aa76c59529d953de380832ca9eb0ee4a79c27728e553c62c892d0a9df027c04d82bca6ab17049aa8474a9db1314a7454eb8042004c08581bd019153a60c3856ca9cf084c2e454e586160c3c72c54e38f321e5436b9220a9c307ac0f281c8a9bf191c30585faa9bb01b40fc4f439e860bfc18b90b49e873dc41808f429e833d0418082ff1ed93d067a083172161536e6b3825704a6337a0f8c1f103de258e36782ec8b7716ec06c81f892c325844b185faa9b307fc104820514ad535e45e88a4947328e42a08a48999316b42d88cc8a9ab53540a2813d1619535656a814116d114e629c8b3f0a7214f4664431985ba0c62a69c3c12385534634985faa99f1e5489852ff859a033424b92ff2381244e3db8912a99b033c24a868108e94d8e10c9362a9971e3c3ca876ca68716dc9a143ef84220fbaa64c2010351531e29293bea98b1b2426b546d8d961bca652cca5197e124c5614e4d8aa651b472654c38002103aa60c619220552fe11182a9108d52f60df9100a9771cf437551df87ee13eca1d914d23bd52e60108154a96f00840a64f8380ba3e0aa5ac87929671faca0354b182520532905c61d241552be2379494a95b103ca55d32b016d52a6022920502a5529e3b486f8a94b2e042bb8c94a467014c91954a38aa65032a50c6cb293f04a4176549d8662445aa4dc6cb28a952660ca814ca92f4f4c9958410a70f152c9c3549580c2188c21154939116514aa48c61524a9523e2f884d6a91b1ccc379548b8156195c23554898d960bb2a43c4911641520647186eaa59b0b54a404747a59a1d1a976c0d125d952161a282e8a3af475c0a354838a9e22be4578870a9031ed43408209092a473e1f291cf10cd51fe96687488faf1f5c043547d855208f2a3dc617236d51e609491e0a36710148d954778c2e49daa3ac64b08c51d363d4874ca8e71cbc0c88398a8e317442074d3f8c82180469f52918946122a8b3c7b922cd2b2e0f19290958f2b1c565546f80c208f2a1cc62b28a1393604b94389c7338e418083031c6538e671c83171c9951b62ed84c08fcf1fe43f3546b870e0cc417354698e4615a2a33c5eb049d51963258466a8c72c642a58c78a8c317a4126545f8cae11a2a2ec3c50549516e04b80b2a8b316840c385a8a8af061c2b85455870e0bb2a29c0970c82115aa28c331049d513e19882eaa70b1c2c9c24e27807200cc71342d9847a0b644228828a89b18240208230a897497c20754498aba4822a21c041271d50f66a581c52879510697087d310c14c3e0ff930ea87b50f4a208d20a81b048ca06544187aa0f44179836d1a4550f617f83d507a20c2c1b68daca81b1b0c26053b7838a370e17c8db091ff21ac47f4d638f620f926a5d3bd276635226a0c477014215742324d358bc217c437841c59a6a370c9db81c519f5346612c943c838b35341e983d507ae0f44173935105d2008468c85f10d960a146b18d411a9651041e381c5053250346ad873d1abd51066b18d4d1a321ccca06c2991abe190c9eed3dd11be))) (q (q (ReplayFast.packedGroup 6 0x3d465738bcd06ce2ed2755cf4d1ea613a47a84e9f84c6396a74dc607213118be317824c9c8346b4303860920f113b6276850109d6436a276d0d309da433a71fce9b1c7e39042748e469d373a6c28084eb1d553a6e74f84ed1d353f762758fdcac2b41e427c8f2cac1b012c283924288af221c22b55d1858e2bd2730d5d12c1a398472a560d84ba098c7c255d1a00a3efc12b8e8c9cc30954730408791ea00d4043501580be017480a4fed80be01747f64bed8daa2fb2ad6c03d1c7d4bde321809525ee02caa98c6011fa12b56b068ad498a356b464a4b0daa6231445864ad595aa5742ad6d5ad163d584e10289669ee73dcc2748f66a70f1ed41f24cb98c124b2a586cb0d16211aa63da86a8961b15145864b3582da3d2a598ccb90a822cc2596d387166a2cb4597561183ca07cc087560f84f202f414f560d95aa08140ff8adcac1704d428e5609815e0a6ab03c71902ee15ec2ac5605880a005c1ff80292c03053428c517fa5b645fc969554381da16927d9c18b1f650b6631182d8a6e74dcc64c462d8c5a550aaa8ce9101e23b927eac86110ae5804aa8485d8c9e11e423146518f3e1e7432882851faa028c0fc485587961c041a882dd1222215442e9603a9ee58060ec8382abff152c6214ee39dc603c474655fd8de61472afdc22b044e0a6a557c3b1155d57e68ba9384abef018411f52858b064a12afac1e50b9557ce2cc87709533152c5904a8995322a225b9c3a5074e2dcaaf8c591252957be02180c8ab370ec4acd4c39876230e2487c65b121d558625685c6a8670c447b8541d8b321dca9aad41d18a60b246005105827a558286acaa515860b2c54746478c8e19e262ec54b162d31667a5909b05fe3eda553c6770bf52a6654c82d5154d30461b08a5a98134e9c8b74c0588524d3a548c54315212fb609a84d497d7163c3b64a9b88de435254ccbeb1821109e030842695132a645448a9a97d70b345f04be38f524d52566c59b25a129d61d683ab14e92b2649e82cb12552a9e1648be295130b2c5444a939fb62a4c2a58a5a95232b245538a9095272b345494ac995920b341648c58959b302416a8bec95932fac16a8c0495272a4c5664aa7954e0b2c5644c0998ba0b246044fdba8663f6c63182c918193f6e8828fdaa86757bc5684a5babe250cc52f82cb14b52fb61668becabe32c4c53482c915f92a4e54982cb155157be8828aacab0f1e64ac394d0980f300c6058541180d300e2a58543180557b60958516abd7005401180c8abd310b403a55d5a33607941a253ef801e4fbaac6c7950f1e5632ab3c7950f32559aae4d0d91e9e0c54862556185ba4ce2612c3a518490b6603082d8a6af184c33c50a3a91255827eac0a72bb933363d883e098c32db461083a918c1331e9ab8c9c98bf42d417c8fd898af3f1c851830121c92cf621e8534966f3f5462b8b371679315e2a58543198d2d0eae48b4318ae2cdcaea4b43ab92317c6668b42ab93572462b95d50a7e2c3c1658af898af152c2a18c56ab93317c5a185412b91578631684349f6757842b84f0d9e1a0c0c7d955e78d960baa611c0d9090d2d865b08c23074a2dba3e8c3790fa157961808f46abc718247c155e18ade13342d443978f2a0a341cb95dcabbf00d42758d3ea2e700cc8b94c6596c2319256ac20d0402081c56a55dd8ca20a12aebc20f018a0432a90c1e52a412d0eaeb8b42abb70bec8504c6598ca2dbc1d48c22abb3432c7a583032135575e58a82cb15fd575659e8b1105962bea9c5d58127150b8e11685fb05c64ae25b1c39f07560eb45b1559783ca565aae9c39f18720ec45af55d1962207ec5b655cf8d9656daae6c22b044e0a7aae5c2970221572660382cb18b5315e62b8c02ab8f0a841cb8284ab470eecad155c5988a310c2488c3a986f05dc0ba8c36ab871bbca6555c18c02546aa8bc3ad2a2d2d861d5839f16c13346327846698bf334462f82cb1815315e66382cb18ad476636591d8ab7f027404d81f8aa0b541453e4b2d8a7e2cb2adec53f12c14c6e0f1931aab77146429086c90de556e620283ff0a2d56deabe851caa671014a9955b583da0e6a628c54b18a156ce115822d13e654bc4e955b1aad60dc2acac1e52b2956be0ac8346ab371c642bd81772b3556b62a48c78ab57152461e4c518a923142ad4c59926c5569e0558466ab4b47144a34b378a7e2cdaad1c593032524862a58920ab4315cc28f5365845608a411693648af30eac2bc559f8ece1be234ec5eb0be21a72acec1e50b9d566e0d4880f901e47caac7c1e50a65454e3cf87950f3a1e649109153045608b4ac7559986860d040b0824cab2f07cc08a559583e6044aac7d58f068d03ae1d280eaab27131c299559183c60fc2ab1c5832ac5055e0f58156ab1f07ac1cd558d8dda1db2ac5c229045a0d02ac4d175228918963128638a6734e641d481752671561e214956ea9a31a5ca6855858dca3d4aac1cf7509ba3da2ac0c405080214baabfc165068e4514abec22d080a1b542fd557b83ca1ab2abcc43500e20d1aabbc71d02fe1562abac22b04524d7aab9c6c90ded55c63b486f4aadf131c297556d8bf655ae263914497af1b943718bd6aa8f14d4aa3852eaad31b9464e55678ae207ac29b4b4d82822d32ab2c71902ee558e3a4880f03514a7e2a58bcca4934a7c9245561a2ea1472aafc13f0359) (ReplayFast.packedGroup 6 0x103268dc5b30b5e0264322845a9a2f16cc2d785b10b5a33142148cb299bb002c05848af8f76171a44fc4532cda599a44dc89b11111266307849891333834b068d3c8bfb1644a73449b8626371a24cc60b115e17f444e85b30b5a379424d889f113259dc24c489f8bc221ec45084531bb24f9cb3c8dde893717f468485fd113a178c2d985ad19ba126c44f87eb0c22353c01c8317280e0c4c1808d2d1aea371c6d9812928a933762fe967c915f17f444e860b1bca378439e8d950b6616b4350962509311156457840e800721fc3e4888b10de1154001840c915f22bc2a648718b6616bcb3945fd913a178c68b860b0c2235944378d4510f617f467a8cdd08a601046fa8ceb19de157490d831719b117f6438889b10de21ec2f085fd0b6616b401a96851a36114c24d80f3259633f46ac93e71aa94b2e2fe88751162512403e92caa89313d42d885ad0a9d35962fe88f519ea337402091bc9a8b21d445f8d4519ea33c427d96669a8b13d443a88bf0bfa346cb33967f01ee368268dd6811aca03dc6d248d990ea22c446c4d17913a5a242f185fd0b6616c46a2805900d213d4204886f10ea1f2443d88a1117e108422996832cce37bc6f58df11a36345a90dc50724113516b43921b1a2d346e28394489a2f5a2430885b30b5a345c68d914b10e2226c24c86a11a89599e2d785ad2ccd345eb448d170d420c5c68f5689ad0e5a04a83886f0f92182cb44921b062e34f2b44c5b30b62016403484211be55a162749684ad0f13d407385fd2cfd5a16207925f2d0716bc2d886bf09755a0630586111ac159fe2d985ad0936592420456798d7e16bc2d89678acfb03d46ca54d78b5e16c435f84e52cfa535c25d567d8b5e16b439e84e50b0959ee050802aacf3137c25d56778d4236526fac5af0b6213a435f8df50821599e39e85849beb497c25d4de98f92108267bc5b10b5a05b4270854f2cde228445644538b6616bc320845291b305b42a7489dacee33dc2d985ad11b221fc44e966709352366b3b8cf711b237a42d985b11be959de46c84471bd159d6458854eace7025c22a5671807e13ac205925f2cdf16bc2d8811f097959b643d88ba9beb10e46fa566b8c1e105ab34c12b005559363df85c69beb37d470cc05f084136163e4886f11e935962d985ad2a0e592424d48d99b5623646b286090b6616b4a838d1710e2226c24d82d32595345e2d985ad2c992366b348d171b5616cc2d68289052e361470c86430d42180433288d9093159a66d580f5007616cc2d6849b113e226c3f58871237a386414594071b09599e07b8daaaccb03dc7c156638f7a0fb2b30c64108b1597e0178082acbb16041d792b69033088c40c4f41841a3d02b2dc235057d4aee33792baa8bf02aca2f56578f1e122a79fd657062e0c0479f56598e0e14d2b2bcf0106063ea2519d65714661b9452a56578dd21b8c518565580fa3962b29c6d10d9a1e82b28c7030f421b4429b564f98fe1b8c63e40db81b60af2b26d5072c921262b25c1fb03fa2982482c7a50e364b4c4828748893f127cb24c89d10e5591e36386c50f41591630d86f8ac871cb432b8398a4c305240a5922c81a3034493056418d1208dc4804aa78ce22a9ab1fc70b10b158f610b87c3233558ee2cc85c6a6ab10a48f681f309154356a2d913f28a53abe16a938697bf10a49b84bbb9d5e0c0c75e4ba9804611a2542c509082d0b2e1658ba9150a0b245dd4bd7a12e13bc83c4ba1a6aa435253dcbd717bd29de0798ed8859729ec16a82cb14ed29ee5d082cd14f558a69d2802b245a019c15f4bdf97aa1ba45ef55d3977a2a1c16a8bdcab1308a416054c58a42531428c553584120f8a9d5d62920ea425c2808f34a6db12549d552df875a1eaca3f9378a503167c3ba4c4d8c6a4b7a60ed589229d21660b2934f228a4c24a9a483b8f2a1e2c35d42b186ea0d020e9c7b50d06074c15881d503b64db20e9c83b10722164430838503a64a025a7c60b0bd218e25a4c2612ab92d1e5a38b4f05962d220d2c1a1034a3caa5dfc6150cf12d9e5b38c1d075231325d8cb49177e0ea45d84c61aba63182a7fc03129fd58e6300950eac1b0704b0655318cb654c2ac9c7032b25462e1ab918aaadf1c0cab752c18d124b02a86c0352a195576301950aaa831c8caae552d8e165502984c6332a590ef61de9308ab7b0b441658ba295332a6464c4f519ea22cc6ade8b31188d56f61b28369161552d68a6840891b3226c46c54a5a96a103254cca9919253306a528c8e96630d8c5914a39966233024b5d5bd147225aaaded5bd12ce150c51a55bd8a9656f2b0ad61509ea13dc79c563784d258d641788649e33193c2314bd997b62f642a18aec9233246478c84f72c6713747bb563185862fea317c0670c5d58be3ca87990a6e58b60f5856cac57161445ec8bd10e502a6054856703253f767ee8f0eac37586c5e55629ac523ce427d8f2cac5313fc27e907898030b0c1688c00ac4f12c4088562591362364333562381ae0432b10c549163d20663228819108d587e5778ae505962b82464c7b311921702b0ec53915d22f542a58bd0ac372f242488bc091df23bc940561989f6103a477c8ef0d514ff604c93fca46348c4a32561780c21f3aaefcc7b18f2401e2488c669e27096c8048f132002400caef9006a35b2e945db82cb17a5436e5e2854115cd)) (q (ReplayFast.packedGroup 6 0x115e22b9506946b28d47a484e91e8928d628084eb217123de30a93da909b013c06446f1812a08f637885d30ba208f413946f184621bc440d87858bae44ac13946f19c2e08c22fec35105ba1c0438d87a50dc617f447b87148bfb213442b96028acb07948cd4537841e03140e644999c4238c41808e1c88bf2dac30c85c903c61e140eec6c90a121bc20e8d689091e15948da81d108be1b643c085b303ba075c3bd8b6b0a6e2c9c0f185fd0f0a12642628a348bfb15940e8845f0db21e042d981dd03ae1dec2fe4b278a6e117c247856516d646d40e886d90f0216cc0ee81d70ef617242fec58d146914de24781d10b6615942fe8b748933123c2b28b6b236a074422f86d90f0216cc0ee81d70ef616c46258cb1164e0ebc24c8c9f0b1a171c65787bf06ce14dc6564b6b8f76163c2e34a35987631cc58b849918cd1e162b6878b0b8d063e2d985ad0f09062e0c7818a945b010cb3d4785996a15246514747877e4bba2b2c5b30b5a07446364483a6761d220e8c1d11aca59fc2b281d10f861eec3df85b109061e146428c3f19121d1c2c68a0518e91d1e22f86d90f02075c3bd85b1091e539c58d8b7906ce0ebc29bc5370e8e33323c2c4830b62321a2d5c21507d51596241968c8a6f117c36c878503ae1dec3508cc8890735940e84433842e17220e8c45f091e46440e886c9086610a4b4241d188be18340e84433891e14dc2418b6b2321074624791910a6e159451a81d10b5616b42198a2d098a35522b2c40508061004ab34433a9a210ccb4987270bf6117489881f70aca1e8229bc483232228d40e8845f0b5e16b42478c811979120e51a96872322123c24184292661120e8c88a3503a216b495f81ed090614dc3c992a10ad94afe2479191146a07442d68429091658bc950c4c518f14a160f393b4a32359fc51ad2bf232228d42c6968c946b46440e88a34a323123c89c81e503ce1de2640c5051aa92dae2ae8d54940b152458d45679c1a13ac6f241d18b62159c2d681d11905159e0e885af0b62123c8da85c7252e32042b981d10b62163c5028b1b03a2117c36c878103ba075c3bd85b10ace4b7c5b545678db20ec42b34499875e159a0e8c49903e6136422f860d03a247b2664c3e511ff23fc38a45658f2614acb48453783ee07cc2d5848f0f4210a429b85650909159e2c193372509126622f848f0932159c66486c91aab10a4b474cc98f32136421495468acf123c2b3489d8806184c6aa4499891e12642b3c4290915126622f860d08be123c2b386c90f3256043498697093217ea2b3c7992d1e14cc23f94ce893316b4247849903ca44e450644998f3247b222fc48f113a1264b44845f0ace464489c81e725424cfc6649286a67f4a8422f848f232244e40f481e703ca5a242e3858d0ace12642d58a03140210cc99f879929a2133c299533f8e4e1e84898870308ba17ea950c45f2d12123c8c885c70b1a16cc633845f091e4644b4485c70b1e4cfa8c8c48f2d12117c2b3878d254246442d98c6708be46443dd933f913a16cca2a52a18b1a03b40f285c8a323159c6b2c48f1ab31e3c3c69354886717ac2f784332d25159e2d88567190d28162d88c888acf117cb448499113a16cc2d8848f0ace28143708d590b8e44e42c781e7196233248984d59913a2814370845f0b621eec6444cc99ab25a62502c5b30b6231a42b3845f2d1212642d8848f146a1634adc85c70b924cfc0f181e708ba46442458a05254128d62d88c748acf117cb44889d0b62123c3c785c70b1e1634b3e44cbaa82054222fd695099610a422f889d0dca3322265c48f2d2a2274b448d6508be5a64b4e445fad2a16c42d6969f08be123cb4a85ad0b625a8222fcd652d2a5a2424c85ab0b6216b424784052d4e112cb528a35196e133426594d1090a122c22f85670aba079c0fb93210a415a9eb4a96a38b6216b4b4fc42919053596b4a9689093216c42d6848f07fe5a7cb518d65085210b451a8cb7099a132c20a802b29a2117c06e91309acb0ffc2d885ad2d4a28d465b84cd0996105428194d12662122c22f8d64ad4b133c2628a2d2d255a8e2d885ad091e5a5421c96a1ad1e320ab4fc89d09325a24b4a8d59091e10e4b4ec485090e1e640f991ed2cfd356626c841700a613c46ac855d09f2137c69b569b80a6105a0c5c18b00555a5eb4b8b28ad3313d427884df1bc215746ef54b7802252dab4bc54919695a562d985ad18d91186262956f26fe14c43c9870703d644842fd84610ae15a4ea688485091611740f996590bf5533e0f581f3299e15c2b48c1ed090215c2b47c5310a5e07cc3cc848aad1716ccb4543e1a61a0f825d4cba90bf55a26b44968d8b5e16c4640563b8f7658eab44c5b3091e5a1cb4484292d1716bc63556898b6616bcb4491390f1a1e3cb458534ad1316cc2d781e503ce14d43cc9688ad1707ccb44c48b18d55a1e2d685af19155a1624284870f3207cc29b568183da15c2b3fc5b10b5a320a998c485090e1e5499852bd83224af2b3ecc8719121b8463a5679ac1a37e2ab3d56709091c9e393872b0bf559de06c848aace71814b42566d802a009c0a754b9802252e2b12c6270e0617eaa2acc730dc231c2a24c04f01420322965c04d2259000e2d985af0005486e2788de09acb03840154caf8b6616c46574d5989f234e26aac64b0bf5351601d8871110e) (q (ReplayFast.packedGroup 6 0x29a45774aed95da2f6c2a48bd0ad672ba42a58bd4ad63122437856af8382539ab52d34919a25a92b56c2d1059e2aeab3acaa32cea2ed2a09c5e128255aaeaa796a9826a4512b53c1e70f1e0af2b52d135057529a653482cf16255a8652c8ae505aa2bbab4fc3c705495a7606482a4aba71b2426a4c63877e47ba629c21702252a467ed8a9114b52f4eae98bd305a60b445564bd395a20b3c6314ac39586314c5e950e1a1c23d5427a8f62a1c313dc27c90e0ad274d2489a4c53859e314ab48c2d305aa2eda613c3b1184d436e264851c97b3436c5ec568d97560b34543568997925a1e94f8ae6ad0b1c2c1b8567d9ed613c47b34a899512296a600c55d0b492fa66008be9058e314a547ca8f058a0b0c5524a8f97d20b3c547567b8b521694ab6c55d0a393ece7d985a4955700ec07a9406952b1004217956c91f723ec5558a94aceb0b4c6225669859e0b0c5465661988614fc61f4bef83ce0afa555c2c505862aaa54aca95059e2fbab27c0d901a6119aac7c78d2b1d58c6364889cac5f02fca5c5617854a027c14e56038cea0a72afcc03b012a02cc3f087eb225621e413985d3081957869848b3924c6453c91755bd8eca4d5aadcc68f2bc1562606b82be8b8308042bb85c08d4b1d148e486a4aa9f1c2caa75583a09a0bfc79c4cbb99763f4aab4c55d17d9559e21484a52ced1cb613f872d07351bc6378922ea8571414a15546188d2533ca3045638ca6158c23454cfa8be498c2325487acea220223dc0a508f61192a37c59102a1515612791fb00d60af2455c3fd00be149400688ab097d50ae36494238aba1352a0ac30106260c5c79e53c3a7860bfc18890a8a7873d8c17c8f48a3bb056ca11918aa25319a489491dc9c7315ec71c53b7abf2453a023c0110086011c95251dba3b61bca9b6c2a92a054dae0e593df038d2d6e5b18b7316b54d5627d9508a67f070c9e1533b8aba4c4299bc28928794bd61e083f0918f16e497a4381a5a605d48bf885b091e20340898329815e06aa0ecc2dd118e230c428885707060e040ec826b065208d415d53318bc619e23a3c2110e8d4cb629094fb0a394b7e1ba914ea57f143c950c619082d075610781ca82030114b3440fb81f607540804813879a056c409528389e613c479c5191997e328c24a8ac0a1e32c7c7a2d487162d1b7e6b38cdb04b6350a32fc6df0cbe1d12755c7ab02ee15ec9874e9f819e4db2710c705116b0dd41a2455b8b8222d42ad4e1787424a0c0ba936a9bcf1f041f64de38d964f1a6eec72523a5375e1e096629ba70c0c7d14dc5a32a0a7a6e1c7c12a3d17f61d385fc9b630b3c1b291869b27095412b8e6c9ae73a7c7f3479d8f2a1e743c794f9233113b62768eaa9acb0d741b08bcc9aab593c37495689a9b27b44f5802a92b7256c4ab802a9a570d6c1ac8b229a0f1e64317834499cb192c2344cd599aa2ed45f382c718893356ade96311795333647095cc997708bc79f90ad05fe3daa643c60b199219e2599cb330a76152459d4b339976150c5994a05999a2814643853d1645281629d8a04999b2c6463a854318f933262f485e10c71115e2378456973f17bc2f3863891c317d42f38678906717cc2f28678904f08acac446f1a28a2ce2138d34f261254b211dc3d70f7e1a443d040b9894e4b42030cd6707a60f5c6c980b91ae633243788d07038a36c44138ce504b620cc6c98d67104e339412d805d0de207146d880611bc602e46b986431992353430180330462206c895882504e20b7411d4827904e364c05c8cc907a60f5c5cf80b90de207146d88d9319920f541eb82dd173920ce1498dc506f22e7a413cd931ace094c47046f1817201846c98d67015e0a7c378825b232a3392378c0b91ae601846f18d931992540c41a87dd015e359c3788ce519aa0174a0a46f1817235cc0308de31b263324a818833104e33346b3423d81e202ca05ccd93047a341c05c80f119ca23846c9823d1a0e02e40788ce51a561bc40308de31ace557440d8825199b51bc66640b9817234ae6c98d6704b6094c4708ce48de3364c6b383d507a21bc41618237181d1bc611e8d071b2602e416680f10de233925a8c037033e02da378c0611bc608f468383d707a6500c6eb86410de223868ca8d4c8de3180ca1b955c817308f468383d707a6500c6eb80611bc61bc46a6955d007202e441046f187ae0f4ca018dd700c2378c11e8d070c820a1c6e28d551b62465466a86f128b6379c3f588e123711bc61eb83d32806375c0308de3047a341ca1583fb1ace08846728cd500ba516c3f0887b0f8e5984091811d0aa237749888d2a847b0a246a6828d047a3712030c0611b261bc414582971ae633245a88db11aab4fe4a1f8de7062a34aa5a8cd07073a0f4c0f481ef07ae0de492c8d2b038e067c5a846f19a9a01841e983d70de235cc32682850042370c1e983d505cd1bc66a6839d04d60a6c11ec0af276d01866c98d671b8a0a3c6b98cc900c2339402e825b05320a546838cd50de23532030cd931b8a0a3c6b38299052a341c6a6942b007208f40308ccd8882374a11ecd731ace3324129823c9993359c1548d72997b560c27b84e121e132d6102820914cd32c63218668834b069475881a31d9932be5bb8c7f0b0231e2656d32b0815327e11180950f8d2a261a78a8899030884b0b4c4b892a31b2593d32d11e9) (ReplayFast.packedGroup 6 0x285a4d8c54512d926b61d7935d261a4de24d4d2bd0b492316462853d1405268e2a188c4932b150c4b4495fad92257a4c8d3ed2a6926365038541118925fe462898d0b3625fa4c6c5491405248620084051241260e2a48a1692f3095c1298e6a835307fc0bb81a892eb1c643d5874892df0104304944b2945251e237950f110e514a261c5b10b5e130a4a0c0330c0650dc11849058a3a1da428c48cf8c0223d2462c029003e009400b895a90331814a1448138d061a044d896cf13fd1e8e8ad840e8dd31804332914d11e91956a8c80848907188cafb43f58f261dba1c0c1c30a39076624b86aa81d703ac0ec848313da00a400b8401080a4b5c0a686e9239a0e044c8898d0caa4e1429f8986870308541f8878f24fa09ac2fb85e50de61e8c8e6930125ae0fd41c08a4f149654f44b443f587620e944f44381a5ae0e044f2854b12a10e0610085f70bca1bcc10a80d72d9e0ffc2028175070228a452a896f14a612441fa813d2b423f3a374c017005205342fb92d705da1ba44c8896d027a17dc2f286f307fe005c8968cbb242a17dc2f286f3080a28ccb198a308dd30e7400b8029029a204c1fa89830a92251a1faca330bee179437992d707ea276c2a4895087eb17dc01492d705da0fd43748e4312dd1ba60ba81fb027a3d2416e89c113a21c6c3d286e887eb17dc01492d705da5b3c15385e5002e10042029385225a0fd459981fb02ea1c6c3d286e90a8628aa1fac3ff1976100478185f70bca17cc1fa85ed080610144b7895d163225842c18145146a3f7420d89051eee3dbc36186091031204e2fb85e50de6005c014814d242919564bc89950bfa25d2241c0eb29a60f2e014801f004a005c6a641d981d6083c062962308924a8a075c9ed0caa03ac24188c5119e0c7c49785732d9e100c202936125ae318c8e2939306921e2c3c794570796204c5288a4b13ca4cf48e083a703b1204e2fe881312a124eea0a93c2919f17dc01485e507fe005c2028991128e05342a58549131a260c2cc95fc918b4abc3a3898d128e152c4c847f78f5a1fda241c0eb13da120c32a47f7819e125434082d30fed120e49785730906233c462894686730ce412748c5a5ae4d843a38969118a24ec4e548c5a3822314478893b13a226dc4e6871b074e47ca49dc5f70bca17cc2f68401080a4e144b0853f12d9233ead284838906233c8e28990919f120c200840512764e148e288ce927747144ba4483a5ae120c4bc89e526c2204e2a589de890717dc2f2802925ae0bb43798017225a481c241899114aa26a41df83a71d323a041808e50890717dc2f2802925ae0bb449784830de6005c8969207080210149c288130a8628f2409c3a70dc6204c467c543130d204e1df8fcb1dd607049e1448392ea4d844e3854b139903ae4f68655125e15cc2fb8029002e06540fe881325ae120c07582ed029a233c49d89b7074e04f40ba871b0352203448691f3139924ee2fb85e5080210149c292070de624ec03e89a90a86268a49dc5e5002e44b40ca8029029a17dc1768e58919f17dc2f28017240e26b489686f32ca903ae24192d7125e5b3c07542ef8a962892075c0290bee0c7c1778195119e28a44f485b301d5233e4eb81fd0ae64412241d2d7125e15cc903895102ea25bc1d4871b03fa06542fb80290bca005c176814d225a25b437987a50dc6396424180f12b063e8a3f9c7f32381204e4f681950bca009400b83c1102619d4896969c902727b432a92d70df224bc2b996cf03fa00a400f8025002e10042028a1313fe283c4eb895b0b66033c8e081750a82233c503881312434e144de46f98782473232ac9ed0caa25049b18921127519564f68655238a1be2721c5fd12991be637c8a458bee17941ff84050de6145a1e1c211078647fa1e5ca5313d228a45228a5512de274434087ad079605fc2d980cf0e3a080ca9446f9a69600a41ff8017080a0efc8e68a03238a1be40a98a3321f2283c50d8575141519564f68025002e032432a49a19fbe3ec417b8fc09067412484b83011f3d1956ab1865b2d9e27fc4bf89a11066286c96b92af13ae283c38d83a9092619524d0c97f134200a400f8025002e0f04903895b029a01f47215563ad9e27fc4bf95911426125496b956313ae286c4039363141d564695787c122e2283c24792d713ae558c4038a1aaac7179400b83c1225a0a92075c2dd132a00a400b896f029a056c09e834f01d63c9a466c7bd076e56447854893a526224c46646e9828a1ba4ab156cf8d36100420180e309195b360f581e503951be62fb85e50df15b2e3478484aac31efcab0534b830e4d2a964d30b25924bb2b64c54b1461441e0719106ad8f2ce49a456c58f820dd2b61cab9059e310ab60cfd321a60c2c7b556b7ad6e2f2ab5fd6bf06264f0ab5fd6bf1e1e0bf477d56bf85f60c547da56bd8ec21d543d05543aa8616a2b24d64909395aeeb348be7058a2a8ab5cd65309a94976b5c8a7c8e9708042bb8fce8e630e8c3a546558b02080492e438d8caa0e34142455f8abe1cc279fcbc3179e4d145a54cbb9e7e32eab5ccbb505922e8a4cbc99d124a0b244cb4bef97de0fc2a10c5df28415ade34f967505aa29f2abfc42f0e1655fab5ac54b15715a86b5082d305a2297aaa6d54d14b15ace1688aa497b74514abe92de97a31514b594aef957a2acc2a28ab894d3))))) (q (q (q (ReplayFast.packedGroup 6 0x1eba398d2e110c623c43d58175044e08ac398893d261d0dae1b589ab12ce273c116822b072606144c98325046e21544fd82c304520eac7f4436b845a08ac1c9818510aa0dac4bf83ad12f526669f88fee9303173c2d2497f90aa0dac1d789ea92db005c2fc85e70bea17bc5d4436b90aa0c944b6836b046e25fa4b6c22d04560e4c0c283950e2e259c4248325044e26e44e1899912e60b0c0ff857b12d90dae114896710aa25fc1a6836b1ffd25fe116822b07260614424899d134a25c43d581ff138125b6755893d259d25ae16181ff259d21564bf885492cf08b4114822b072a0e4c3c9954490ab08ac42a822712d9254e113822b12d924f632d80af0545235600e8015011921563e093930f5d0c964d7822904564d7c1924827845a08a4aa788058bf2179c2fa85ef12d50dfe2948934864b0c944d789cb138e27a42594325935e0dfc192957513b6215424989e912790c964d783252aea24b2192c9af06fe0c9440289530a9627e2402d3a5045608a415c81e70f1e0fc43c785f9045a009c11385e7002a4e4c1e0814d0de63d0a192c37f0b5a26bc4e5822904561edc40288d505aa259c93c8827274a0ae43cc867b01964d9419289be92cf26bc40288d505aa08b4115904706f2409246ac9e9142120164d7837f100a08b4114822b274a460c15c87952b6a278242ac9cb045208ac8c18a22900b1edc4e5822d05aa20149399279104e27644248a1d0aee15d44c083bd144d209e43388e905aa49a2402c9cb044e08ac1ce882713b257ec14e80af0cb620121bfc9c7135e272c50f89e9148e1a042d9822d045208acaba93a5057224e44ed87990f1e1e5406581ed03ce4d941cd89c513ba0f3419289f507e20e744b38a4904061eb442a82dd20620dfc8ee4325879a08b4114822b05aa1ed41049047204a3fc41bd832386fa0c8c19288d493d308a4115918293cb27d44efc9530a8227c24edc9c7135e272c4ef89db1271277e4e389af1396125c24a8a1e93b7124449849d7840a0d8c25c4827845a08ac1c9839503da1e5441349d18bf2179c37949cd8f1649aa4e5c0e30d36209a4e3c22b045226bc15c93a503ce1e3c8c19575138e57ac2e589cb0b3233324e5c9af2aea08a41159183274a1e3c15c81e7138e172caf589cb0b1e33324e5c9af2aea08a41159183274a1e3c15c81e7138e172caf585a72b9a089c115876b0535271e3c7926b0b3a23846668227045650224e0c22704560a7414d865b015e38e24dec8e510c60f724dbc675136757acae649b1a1d23f2418090a4934708b411583bb1f9925a609b830312d125d62bd8974932b0314afd498d8782261e113822b2c05260e113822b12fe57ac14d456586820cfc3c6856492ff089c11594d3260225b6470829c92d308b411393c31f9521260c8884892a30b444a849658426166c0e44961a6e632524afca87150214fc541495d8c56480a4a8c20d0922253634084b8925f0704484c0a12565234e01f88d291f74a0c79a48d3a3ae103a1efc7ab28fe0f7a462c3ad1705214e887906c8c47188c640484f806a44620d2c1a5201d2126116822b0e5e0e6a3d7d5eb2bf50b2e47d82ca8e3b15c42b587230b51195656196912d6629fa2fbd6752d5a5ada2f2d4d907b912e63da91ce88375a8453444058c1619e2201c20b0803125c97243ffa55607b448443cb9b2635ca1abc7950ee10cb61e4817728810c6601a865485df1c941dd921282ff1e4c3b8414f86ce081475740eb883612e43e740298f7a547a012c20f018a588a00fc3a92449005e01483ff002e101400f835701d6257c28c8137029a101400f83ff06ae03ac4af8519004a2912075c92f06ad00960a78401080a4e1400f85f700520ffc00b815305d6145c1de86d9004a0d241e18b00804b0d5c2008405029e14c40f2801f2b021e342e58799080607cc24682ef0f2615a40ac86fd270a00944b689cd14822794103817f05ba0cb4429884f27ea21244d98319073e03aa012c357080210140a7853103ca007cac0878d0b961e6420181f3091a0bbc2d987930ad2056437e93850a961ebc4a6896512a20f3438e82dd29ee213c428884911a60c64344839f00490d5e2008405029e14c40f2801f2b021e342e58159270a00a41ff801712d2292c4e3854906ae26f428b85190db204dc88b85e5149e05341de89df05ba53dc427884906320e7c8e283ca8bcb007c20283ff029e100429881e52b021e342e58969149615244de85170bee1794a4645f38f7a4bd22f6d0ff1ece1384877414f803e17dc2f285f30bda26344628961146e053c93d8a4514761524515414f803e00a41ff8017080a58044c688c5130e17cc2f685e50bee258400f802907fe005c2028a2b029e04fc87f8f671243136c7b248c5803e2484b0288c49243007c490927b148a2312177ca2105de25724a4cf9119724142497c547136124864ca8a4a90270a9414f83b3050900960758948803f007c4d18a16803f281c00f89b712fe285a00fc4012b02100c202853103d61e4c2b8819513061694014801f004a005c4ad892103f61004ac087990806101429881f3091a07ac3c98571079a07943c68a17141627fc50d85af02ee1e9438c85cf24de284c4978813019e54a24c1c029003e009400b89b70b32256c4c18a02936f00a400f8025002e26dc4ad49bdad9228ba4dbca0f0a96) (ReplayFast.packedGroup 6 0x4f9444788890fbe1f2ca0b854122ed0d2e05c88b90772274a16ec8d501720c944e282dd059227d41dc83c513a627ec1a589b9117317f44fc434b845a08a4aa789de85bb02e41168229127224ac1dc83c51252250c38d82dd124e553c49a853f127d0b7605c839d064a0d2c16e8fd5117123565088a510046005452a88d4932f294c4cb82c31255295633a80c92b99235652888d494a70c9415382c5132d23562fc85e70de608b411388d5095a3d0a528c0b9078a274450884ad017208b4113955325a128e6309959e8a732cb429c8a3880e301c4a6e4a4f93e20722525cfcb06063e9a523c0e1005529163b486c903123c2a0abc4c501da164c0ab455b82ee08042ad4a418a1a4f22381c52f269e1c0c17545ef8bde18ac314807500550e3e1c783c6947f049c0d8814c947b1c8c3b74a3b8b1a172c0f280ec946f0f140e7482b80a604ac2858152890720ac2414a338d9214248fe4a3180624fca00bc017154d040600b8100945b005c5164727802e1c9a230c01708c128be00b96248317005c0c54a2b802e58a2514c01724c1060e00b8182944b005c9614a23802e3132510c0172575287600b958685c7005c1714a1b802e534250bc01722a5284e00b94e2941f005c9934a0b802e537a503c0172669280e00b939a93ff005c8f549f7802e4dd24f8c017264127b600b92b89237005c48d49e9802e48824f3c01721f51dde00b87768e3f005c38f49e1802e447a4edc0172239276600b91208057005c01545fb802e17ea06dd135299e3c6406d49cf97763b0a4e5c73d0ccd27261df814c938f374c7c749c5877e02e24e1c0b913460f144bb49c1845a089c11483171efd26fe3008fea936b102c23696488af3178c2bc4975875e25d24a8c36512a125be271896e928f18044a349af87764b8a4d5c39d2d7d269e01d840a934b0ebc755499d84a6364a3cec79f0f39266e1629640872f027c1cb46dfa9b61b7a4ccc60526a926563e091709313083465a423b8b6a08ea4c3c1d11a65260e0e88d9e92ff07446ed497183a233b24b6c1d11c0d25ae0e88db692d307446bd496783a2355a4a9c1d11a1924f60e88e08921b07446fb482783a238123d7c1d11bd91d3600b82a7064a48b2354c2651e2519861008fce8af317acae744018af655921bec39f16e50dee07095e886b707fc2bc4323a4c654ea156c3cb1efa3e4412e8e4a85570f1405c41ad8c02198205cc74d121a1ebc05c91c5035a0c9415582c9059a27da155cac9064906b6113822b053a196c14d892d0f5e02e40d6820b0412209a0d6c22906b63fa41159021035a364405787af01720aac15687b30f6a209a156c7af017227dc3db927b148d0aae19282ab0d520df4156837b06b61ebc05c83cf064610044fb89c9256a1cc42479299148d10063d780b9064a100491a848f253228321adc35b121b26543d7435b8e9a0d6a1b5c07d01f10d6e3d780b9238a1ebc05c927b121a0e7c486822d045602e47e68325125227844ee82c904121a0c24b836b270e0d6c4f1490d8f5e08ac05c8325044e24ac4fb95fb053a02bc32d927b13ea100e3d98402904f49ec4fa47af904e1eba46ac027002a0532413c0b9258a209a42ac7bb25cd209e4c18827045a08ac05c8fcd10aa25ec1d289d290ab209c116822b01723f3442a839f12ed21561d58827904e26ec35482dd03591d364c380b88e6316b419283cf045a08a43db927910d221840f0890d11a11aa6116822b01723f344ea45f58d5216042fa46a9931215d44c545f58af628fa22bc57b26b90dae43388e910d21fd4192822704561aa449e92dc86531c5c38c871b2b650c9e430883910d20f3c066820912020c9c0f042b38f7e46020d6c325045a08a4115902f20820aa47fd41ab83a2372a05cc329133e02e41b5832505861d34113822b04523fa47c9902104ae191404c8e6f0892111c220906720c2115c83140b986d621540d581ad017225ec42a899d064a265449582c5044e08a411585f481732154113822904560acc05c89e70e6226542fad5fb053a254c46a86b529e225b44cc8f9904ae39d205cc8550566089c01185f5045602e410b829d20ca119c98388e0817321541598227045657ec14e906528364fc4af588e10b2202e2486c6fd2b5d06b61b581ad06521d3650c83a313a91cc64d583a3133506b60d6832990aa27aa0d6ca1910aa06ac1598325044e08a43d581ad10d21fd44cf95fb015e25f406283291272033410480f91fd2095c7c94329864a009c00e8023002a083449680cd01f201f44ad42b3864a0a9c16189972bf603144b841ad87c649e4b0941ab86d62154192819513ce28644b381ab03b605d44e9899b13ba0ca4161858110d22184431880d107223c40d6877f056608dc41389b4835b1eac192822d044e08ac4b587490cb61b6415180af035a04dc4b441ab90aa0dac0ca89e71432259c0138227002a06ac42d8869121a0ca44e989f50e364e643d485810e920c0c180897e86530c94113822b0f5607fc97082c32bf60a744cd89a7015e196c9c841ab901a21541b5819513ce28644b3822704560ca44fa960903550ca6406822d044e08ac19492e110c623c439889dd0b0206aca6480af026e0a8c32d874d0db225a6a0a89691f4d1cc6406873106530c9416195fb0652269a398c7310b0228324bfc14d1dfd259e4a981952536)) (q (ReplayFast.packedGroup 6 0x1e843b683d3078d290e1308cb8810f05ac1328086944f182c9ed4a1f8b92171c0f293a0927724ec5258efe93fb09a4b1a918693f728bc9c5445d88ba1cacb40848c93f30e1c8ba49f58b1a03b43c685ca93e701bc03581f893e307b48d291110d26122a09ac1350daa513a2dcc0350b7127be9cb815d09ad279630c8a8493c7144c9e249df8a66057c0a949dd93ba277c7bb84fb1ec9277e27184e51ed527767b98f7893ab1c941db877093a7029c0fc485983f2060c4bb418d8e16059442c96ab0056280c0c681f88b6b16d40b8816d1df916d6727816f1c65008e24988e9004515062da854080e316d403849c98b6a4c722f3c5b50bcd27162da8a4e938716d4b5c49c18b6a5af24dec5b52ca1258e2da8962937316d4adf49b78b6a594a4d9c5b52c8d26b62da94f8934716d48b346cf8b6a1b3a097c5b5025d265e2da89f0932716d498f498f8b6a4bca032c5b500c9240e2da8902931b16d490047778b6a1dda4c2c5b5229125ee2da918492ef16d489b49738b6a44ca3d0c5b50f4107e62da81f887c307fc1d083e1244d0d6e0ff83ab137a0d6a4a7c5b5036244da45cc6a1117102ce00580050165019e033924092970ebc7a0494598e22af42498c94928752bc237949310fd2506225893f8c5218e249cc5e30c7124de43a886c926b1f7c518446b8be211aa499c5eb0ded24c61df8374925b00cc44288231257095c118408580664e3c8d7803300ba095c042491d8252070c48e4929a35e28c2493ca5b02822e82492ca6714ca14fc535492384c24ea248fc00f268d2476288815491ab21ec4508e4c918718a421a48c18a4a222456793be917309844a048ad808a0532444c52522ed16e60798b268b6b16d42dc940090fb081458f474b8aea325c645857b16f915d63a58b830aea2dea435cb250aea2c723a5c5770b023242398c0d9094a4a72381c7b92631187e78683172bc917e600892188bcf010c98e45d995da2f445ea854715e115061e887c12ca511ce984934e879f14940b6811f0a9e22b43e488a10bb10ca6285923285631c0c0af853085571834a3641d990ce23a43d3868303b10036158800d173e1a3c15580b9003a005425186bb011a15042fc84730652249407982990bcd0ca619480b9045a009c113801504ba095c1e78fa31f1e0dd418189c91df1150600e8015011a00345cf84a3055602e41168027044e08a439883bf0c3e05347a180f7124a247c491825b04c204f477b42b1973e0aac11682290f1a1f0439882b10a811cc619282a7132d187e15580b9045a009c1138015139239621e7c325045a089c11483cf0c3e0aa47c0900b06023fe2373cebf1dca0c0476d4689862e3cea30fc22d044e08ac8168f8b060240e21efc7190af60f7a22bc17708ad17e611682270beb411c84683011f35179e11682270ab73aec76483011db115061b68b01079d0ca6116822704520ca2239c22d044e0d2a1e7c22d044e0dfe82f8f91060240fa193c4a322790aae2fc85e70de602e43b382ab13650b7610580fc80471ecc355400d801a24b416e8023064d0d2e72593591cd50ca67f28f7d06023fda011c023091e009c00e8015236a353216ec2dd14220ca449683250592003424780b90bf2009c2f38015078a0c9c56694f125a2274420b8a0109aa070c9084329925a0034193892d12fa00341948a010f7e123c013801d004600544ad963b0b8e28642b9858d135a05dc5044329864a0b24013801509b205140aa85f9045a089c77c8f2706024f1cac1432793fa124c50642dd801a24b424a89fc843b13142984143a7ca21ec43e400d828600320bdcf391e4e0c0477c41438d3e2e7a006c8d5001a05ec10e8a0d01720b7419381430766278c2a5894e8287082c2d68325019a02e41ce83cf123a27bc4e986891092268c4f989fb02ee15dc96d87a90652050c9c1432781720e7419282c924e616042bb89d51092268c52142dd81720e741928977138621241d9899312f617d4164927282872f8c92d88c30ab61d2c32088d10dce050a10ec17b001a23544918939043a24a20a1c6dd138211440a1813b0c3e320210ec849126e15dc0bb80b9073a0ecc4d1892b12861edc7a0925b061e1d2a0bdc00d14220b7419383d9131a05ec10e432786ee003405c83c7001a26dc50842dd91aa283210ec22d045225ec4c68993131e25142fe854312e6553c4c2417b900e2862006c0b9077e0b7446a80b9073a0c940068931127224ac2d986890f6e49e4939886910c215cc44b84732582113415589430afa15d44998937030e21242b58929098a0dfc9d6400d81720d2c444800d078a2932006c0b9001a0f14513400d864a02e41ce87b7256a49e443487f5118200bc4308839112e49cc0ca868908e64b0497680d1012e00342ab8540801b017c1fd80b9073a49e443588610f6e082c2d68325019a0f3c10e89110a5245dc442887f001a222c9f2817b0fa61cc419381691295222605c83c513f50d2e1a58a0d111226e4114822d2a9e2792444c7a9032a02e41ce832524f249cc95a886910c215d43fa8897107223044fe8541805e0c9423992ed013245049f2434b81720e74192834b13ea287c3d585b30d1254d44308541077227722a0d3ad0e0229221a5c32501720e743d4834b24f249cc95a886910c215d43fa88971072230401789fd08e64b0497680d11336) (ReplayFast.packedGroup 6 0xb621a9c3531f6d0b6616c9229206e49d41488ba7167255d406180bd08634e2ca004353a09e098474342d986e2370c580968905b21abc4f542d985b20dc46e18b0085b312c41a989bb05b22e9c81b80c3017a02e450c959717b217649c58533086254ca50cc44127162f621a9d03705b20d4a4f5d03706a7030c8c6835293770b6481b82932d120d4e8fd903706e239740848ba706e240dc03b80c3017a03146e1844115aa50049c58325137627ac50c82c306a546be8048fc304a6417216cc3711b862c0416c51a5826207e216cc371206e469414c8291052e47ec06180bd018a02e435986b50c6a288416c8dd305cb26cc367910885b302e46e1869f01ce0b6404482e5176146961b88dc316020dc481b829723f60a6405c86730cde030c05e8e5d0882337e4fd940084bb359c12e825919bd461e6b38d8b04b6338a81bd0372c4d2b065608bcea30b2c7c5838b2522fe2b5a8b3c27b24e92a9e0918aa684ab359c12a82591a851946aca86510d753e167c28d66a06f40dc8b0c4b108822e9caca900e93fb0b0c4fe50378d6a2eecaca86730d661abc3378441280226f450a89571843152c5064ac99592414260bc08913d90b6681b8fff209e0b6422090c296db2db41d583a518412db65b6839f16bd17f664b8c170bfa30aa8a9cadd16824d145974c278f4a1b8c38a437d86fa309a8a4c9d90a653e2e4f48f8aa283081c58550f9970232744038c2e814f029c1424e579cae39e47f982571f3d28d687c8a35244627727c0c5bd1f0144de28c812f29892ec65b18bb09f0332bc2be857f17050b6615482d8918f231c3d049c7826e271a72ec3cb1f22393c12d8f80933b1ee43b943cb87962674130825f1cb93e166c582531a912b267dc825320012a065648a812149398e31b85fa818302ec060802a9caf3e1473182531cad0e2e1c58962a2673eac5d38534a25307fc1f2512193664f1a88fc7230f4144763ca8772a22350d48ab4f0d8f263c320c6c3d50319336e6b3911104ba095466d51138c0252d433251119ace338c12b8d48a20b570c882498d9ace2632882d58d13d143eeaa79309270911ce239954ea1eb062c2b550efa93e146a7c3c3d513c200ac0fc8131068d06de290851d036e15842d249bd937a59642fd45a182be3e1a1c0c5a5070216825e2cbcd15ce150c5e2462f8d2218ba874d05120aa416c81f905912de3e42872d14528014356573854b17913fbe7cc8fef04aa4152852cf9b1fe2095482b50399f2a41e41809042a0630f4c0fc502f922e39c2579d01f20ae3f9c82a864520a52bae5698af315ca2694575502d92e604bc28e5021a8c631f224fc49f2a1d226e9a79400893b11bc24e889b27f9403e29a9400a01727644f08182a00b444c8bb4fbd886200aa453c21524911916322809908de229ca57462387aa17ec38286cf2b310fe61fc8622947b3afc7dd8fbd1f72251c7e1470d947a16a20c1c6270e1901d603a81829ff73cac18b906c9ff353ec9084feb9616311c2a18c3e9fbb00fc77c4c1386863f543c6879918253a6e3018e9a9a6705bc0b88e3696e734cc5b9830d1ee13f5638283429f9f07cc33582be9f9b11049a7895c9f9707cc9324fc984224ed27c5c6590bf53e1e26485309f0b098412d8f869eff26b48cc4c0b81124ac257dcafb1806302a78bc25b1e2d3de630286092a623f827bbc60d13661bca7b9c7091ef13d9e02b8a029ecb26cc4db851c85cb0b940154f43ad52453a704c3d30f4225ee4bd8e089e271e6c0fa85349e1b196451747298e520e6a784c7930cb21c12781c9d903f13bae397952e9dcf04f4acd4eaf83d207dc0864eab93e6092274cce811372064a749c20f03913a06085810503f1394638287a09c9b01ac1274d7b803235ea721cae7027a2d2a71ccfc51f4a0c0c77e440188022f1a560cb4b22fe2eca158d17d056113f627e89dc946b277428090f88a3f147c5608cbb1e12277417f8a349c131ca42fd4d7b801e35ea463c8c70e0e17ea703c4931875381658595ff188d37de1038a5e958b152c5624b9ba4fa1e3ca8f4b97825e47f2563cb9b0afa2e5a531ca63158a152c560470989ee13e427990f48e0b1c2438285fa924b2b1c49246538ca61e826f6c64d0bf5376e3ab87630f41374e0f481f70229372e1f583ed03ce4ba26dbd5152a25364e6c98ee69b3f02e43dc8a230edd364e07a80f11d250ce63188338966b2cd4743471d8e3a168a6c8c9e103f135ee00d8a2a9ae707b46abc1e7039535360de81b503f124d627b816d29fe234c43c8009126934ce5b98f069a1b432c18b8f4a94d329a48724ced8f7a2fba65ac75b13650e6605c8398990338841b9498f8c1602e431a87c10d5e263a089c215022527de1878fca873327dc1cc498f931e17ea626c12900552cce39e874320d9271e59989c683bb18640ee4be38e3e1db25e8c30b061e3e8a5ddc1e903ee044a5d4c7270ad12e9e3c687990d752dce185830f1fb12cce18b9582965b45844e54aed8c06181c7bd4acfa73a500a566c9d90a612b267df905704a64012561c2c9174d2a9ea038c9f0fc12a0612c825f1f0929a618b8f5a94cf1b3c1754a658c8644a21a9c2370f560d4cb1b83e493fb0d4c11b89fc94ab1c9c2b74a53a2ea4a248d94a518a4a047c35f93f71111293e23790d4949b0f443e089ac94970c441898f389493))) (q (q (ReplayFast.packedGroup 6 0x586a901d371226946b61688c7a97d32fa48d64b6f957231b424a8c9296af2d5c5b74a97ad122a5c8e7955aa40314d4297815f28551b5e3cc87950dae286a8ffd06d1e561404830515ba2b6525249cc5eb12712f7663c8ab3092e31ea5ebcbdd17ad28ae2fc8fef14560b2a606cc9305a2310a5eec4f509e241d247dd28311f613e484b4ad183d2071a54bcbdd15a20b1c1698a9695a330341628ad097bb5a345ee51f19436122a8f5c9ff057d477676780371e59475e5e58a7d092e2f228e7c2c505a62fea8d7cb7f16ea12445be5187834e281a5abcb4705862d5a5a9cb47058e2d4a8b3c54318e9270691c86270c1618946439401138210ca8b0c03b2949091612285faa1e71c1450a50d7993a311c1d78b80a06f2dfc64d83af188940162f89330956b298455e854315693fbe009920486474c2431983229fab11240344fbf8c82444a7d8c6cf06813e2e23385e124ed3e160f281c683b30b540ec432d83fe0cb27b9c603196129162828a449dcf00eca4b45798be215e24f3ce0713cd097612e918684ab09547c2445d8d2611724eac7bd13a9381eaba800c9b8b157428185e108d200842f184d4931b08d44c6499183fa2642352c7a70d492c9e01a8b26865b16bc1964d7b8c861ba2665c7ad24d13176abf934e8cbf1eb432f4a0f8172283a601cf291f220c5c82f4bf189124c22598cb31092631746384b3194c2152c55e4a9b9546381c6214993aa0a2f22172c89b06e1029e0de899280d3029c33782d90bf20b94021808d00d20324339800d0d6627ec94b9400932706d42f342e5814e51dc0538a9b236a0b9497781e30f820f4433782d90bf21abc4c7942717de4874598895c85cb029c16c82e515360dc41e8874707ce264c8da87c116630b6400686af0c6a11042238a21269e300a54dc37505c9264e456812713250b9622380a705ca1f048cd81e5236a0f4416c86730cde00343578441137a5002172c0a728ee0b92311c62316010b96053866f05b217e466584671ea219d400686b30d5e18d42208a211536019c5db8bf11b160a3c1724a9b87ae35ec4d989b7011a01147b284ed1aaa319c86b8a9b21b12ba65988ae89997029c16c911b011a011434786730cde003435986350882288494881e703e607dc2e789bd18073d9429c4bf195e62edeb5d925c974b0c441898f52814f46540534a3d89de28f25b9cc7918ce124c55947098e1259f24a3cecb20ae4144829905d128e4152322cf971f323df47cd86451f112bd67968f9505fe410a564c2d9001a3e2a547d661188d28f627a8f72814f029c1b88a3d11d61a2c3e0939316e60b646f383b3008e023400c828515e928f616c8a3d0086023454787bf252e4fba547c44105b2003451e8043174e023400c8430947b029c580837316e6019c2238441174e1a7c14f8a8f0f7e173c89e86bb03ca1a2c29a95a7178a28145408ac9235e136451e80411a7e3fbc1299002951f1104223806706e62c0416c8a8f174a139e5ec8925059e0b142734ba580ce11045d382d90a6a07cc94883732d122edc5404a8f9fce41447c890532a0e21bc3e49004814f2dcc0338637174e0b640068a8f0f824e4c47589e92baa029c14f804327de0232053c68b07aa0b6405392ef054a078c1cb82e12815029e1d983e7008e029c4e44a8f96e60dd45d24805951e20125dbd6692d86381c5514ba588824d3c0338ba7068a07942e7940096e711045d3883b04762dcc89d81f3201d2dce44d895c95eb4fbc14f4ac1a0f23e5418b8f2c900b20145db48a796e64e8a402ca7f05922e92398cac117910b6694d82d889631c9c4c2447383f63b9a171c31305fa3ec216cc4b105b240dc1718731052249d423994008e6340dc402930105b2030c05e8730900b40dc05e80c305c60b6414c828d24ea11cc40284b113c22e9c31a88a70c5d1cc61718ba70e61229e1a388a706e92936624858116c91cc61ba862f8686562c4f0433f9faa08a419f44fd8ae215bc28185a889cf2bd46018bf089570a7c5ea82848667139c27e90f285c7332c16c862f095648ac3478ba711d60ccc398930924ce18bc91582d90d1e332c2558ba711d60ccc398930922ce01cc31482e30c5e12ac8f88ccb0d1e23ac3818dc502211cc61a281e50e610cce1988333116918be16c8ccb0c5e293405e822d018627842588ba7068a4584933930911353a3674682611f7d458652682d90c5e02f411680c313c2332c2588ba7068a45d437893b7280129362588375042a18bc8b082d9199620ec08a88eb149a035434582e38c6e0b8a8b0c2d906620cd405e822d0186041c084810318163e1a6e1c01904992f5614f8387054918be258862e8ca344d414f462f8ca2370c66582d92b2a04445d383450c5e019c381926725463712574cbd5176e0d9c5744dc5a32a5a7a328cccb05b20cc491483750f8208548df83b3096204443288dc49d0f1abc359862b0c45337e280840926562aaa665c2d9045a0f5435786b30d9e308631a8a20944b16a42d285610a3928662a18cca942b562c51249bb8ae2140c52a4905877645d4482495b936e14ca16cc3711b862c0416c895b09624c0a4add1fb12b626ec1b880c30c6e44b44f5ce5d2d11256e4dd80bd018618dc04489eb004e256c6108a1493d726ec05e810905b21c0c34584410186337a4ddd62705b219d48b042d98962) (ReplayFast.packedGroup 6 0x1a45cf40438116018c0218107020625cc60b404380c6022c02191c70119018e044808b008611042fc8063020e040c60b812f159a029c306844900d224e490f86f30dee47aca69963b168502268ca808b008617e403181070206305c8d28089014e1124034860d127218e490f86f30c4e3e1ca6983712459018e0458043011a018c7f780a70c1a17e422480690882111c664893913f647c40da86f30dee4fbc0de84672a8253120dac08b089201a449c8043011a018c306844713921bdc9f781b5030e44da053c08b0086029c083808d0bce06e49f745e78116010c0538107011a3fbc22480691272111c91d85e7145647f448c8a350ca928ae2f3808b0086041c046844900d217e4220938b0f3228ac51ac21127dd179e0458043020e02342248069199217e422084470bce28d429c45e7ac2a079c0f289fb0ef218448ea8a35194a401c8c840a7811617e402185e7014e25cc60b91c70055029e04585e7089201a449c8cc90bf21104021923b014e48848da91390b921e343c5878f0f764e2c2458a2b172e467404480c5246a169a910d23b0116179c2fc84410086488460b812f159a14e2910c08b0086029c91d844900d217e42208539269e4e2c3c6837123363f5a053c08b0086463405345f9817a17e2053c08b0bce48ec2248069199211040219221227217243c5878f0f76122c8ce80a70112031460b85a7025e48d60c58570814f022c22485c90086029c04652218116179c91d8441008614e491a80bd2442305a91ac08b0882010c2fc9235159948ee04580432476041c04691c70116010c083808d088e14840de93eea477022c22380430bce40b460b808d139248ec0d893eea477022c02184470bce40b460b808d0a42029e05393eea46b50049a7917d02f5489e05c81bf2cd9179e0f681030bcd488eb589308a44304bc5664f098f323c2290ec5df247548162369494a14b0bb434e8962a063258481850419e5641b4181904098a73ccc18a908c9627314c77c4afdac3e429457e82c31625469609691a4a38f4fbc02181b10372272251ac21327dd022e224808a93bb25cc0a94333946a277427f8332a2b71eec37a50a585a25742842cd6515cd211642282d6a0ff04f43304fd788362f4c2a4865497df0a7c5f782a49f5b0f041524f059e0a3f5c1818faca06343e464a4fd58c9e118a7d7d4fb0be2508a797cf2f1f5e41fa7c5c51d0a424cb42ae948e9a0f54ac29c4131826204b481882e897a33d446c54bbba39a0dd25d7cbd118052d5e2b084d6960b45d428b434d869a2c121a7c35d069e2eba505cf2920be0c0c81f42e586220b924e0cf971f3a531c7c74765964232142a18c988ca356f43b2941285cb0bfc820411389de13dc79a408b888e1944045811301a642941728f8b1416022c32891c705ca2704089465185ca022c50585f9232a1104328922694170b94325808b16ae17e4006947701163f54305921f14152dbe12f8cb88ca34dc432849c181a6489a045c9c11faa2dbc90e92211382022c8c6959508da11049b8967700ce341c580915a96df110484249c193824654902922105ca3f545b7960f19a927067ea92212b2a2eec91c90191381481691080e7243a0b947a890511d9600ec902905d237a21e43f590511d9600ec0739222a40b3b2c01d94771f224814a835223a26a501c80f5221a43a3f548ca922108da488c220937100ce3d448ad522d960248a2915d05109ee3ca28add0511f22414c7f3915b2a0d48a67c88f2905fe40fa913c29f0cae204a88fc7bd223d488617291350bf248842335225aada1482911c44126e20b2a910d4650bc249dc14f46538766500a327c64f0ca54876220837506e24d3c8eed1b52801429606c811296df44d4a32829e95632ac45b75085a6e23352831c049257d4116797907f062a418a7fdd1dd007e00ec7584c6fa8264d5a558cab11576124c6374fcd97822f2c24a8a7c97a32f4477c830d1e713ebe18b8f9698a70c547d148ad85fa0c4c7d742e59faa0b944568c53236a035c66a88ad236a0dd47e6844724393f3645682e524da1eec7ea8c8697df09dc1e34a979ff63e4a4decf99208a0c0484248ada32a0b9445684411faa3f34611959528025a2454c934f0a6a0b441b8878d1502547cae248ada32a111c45649478252582a0c6c18d045a553a456c2e51faa11044568c232b2a5004b44934f0a6a59641b8878d24724294a8f8363128d22b67ea844100ce487c8e3860b06ea3d444a342e5a32a22b47ea82e5236a17da172cfd5232a22b42208fcd05ca4dc454b42e59faa465422082e52d122a644de8a8094170f4466489392472321c50587bd078226b414d8bef0e4a0a127e6cfcd280125765ea82ec915b111c456895d236a0dd490ecf510882251a8eacf9b18973ccc18b908c92bb22b47ea844128025a249a7837112ba251c852835f23a922b67ea8c4b115a182c8da8939243a4d9cb1d86f6915b3fbca54937b115948761ba8f511805125e5308b21092e2c7a4e3c59f0a2d05ee4e3817a989700347ea84411272182c505921f090a2a64a009689137a4d3c1b890a4937b2cc46258ab88d5b1ab44de52199e26231a728c3d51ca14856aa3853896af593c0894b53ad8e4dc25a3cb5716a60b445a352078b2e073a8d6d1ad1879091613d8244a40b44d443c94b3203d0d8e87895c506c6)) (q (ReplayFast.packedGroup 6 0xfcc30586af0f7e18d458083d505b200343378a210e0a3ec21aec0690d6a0d7477186350c460fcc35787bf0b7a0b64006869f0b9e28840f381e9227626cc5db849e86bb188c0348aaf0c6a0fcc30586af0d6a1efc16c800d0b9e0a6494b87030cde0a440f181e503d20e645d8918312b60d74827449fa0a2415c82f8ecb0c0a127a5cbc2d9176d2d4e4f486ba81cb006c07291a4968b352417c8dac968341b4835873d20d12cee73282a91cd106b60d68410962b3ac40798f32961f0f445e84aaf852e397253ac1c1256529b653a8aaf14d92a9e8a6840c949f3594842835f164527ae17e83151e7501c60a481b100e200aa266c4cd29d10d3e7a682ff21390806105820114ad0d361a6834e835b45340d6462380d227ac16c800d0d5e182c3598635149e19bc15682950516379c8c1862293d727ac0348b0f05b2003431a8a210d6a1acc35782970516460c5db90511b1639b47f390571d96407c1fb89b70d9e00d402e91e520b22a9c81f4b0f8cde1acc30586af05b200341e88de7276a0a540f28e5d12b62f62584c76b25192b9659d8b410a7e2d122a3d02118a2151c2a28b229587310c2a58b0a949f2f646528b1489cf1bb437785fa879f26e4064406980d20fcc7a88b090872183c03487bf05b2173c256863503ca084c5d391710d7614d434583cf049a47ec00c834304664fbc25543cf8f7e44f435d91710b8e0fcc16c83cf2206105c9058011055a33441ae8a4e879f0fcc2de84d90a22140c5db83ce86bb2b94273835d0a862b0c5dc43cf9cda414c82c8f291fda0f3a584cb0900d20fcc7a84b0980d212b431b80690f7e1aec89c81e5227a45c45d3929707e60b6400689e908962c3c502853302a22c22587c3f32b26230c55a8bb727de3fba584c6c90daa282c7c3880492b740642fd8a2f12b52bc674883171c752b96aa68a8695c71a448c34ae19f520bdc7e94a6ba13a3ee418090d28d532ecc5a58bcf100e2f22273cae505922b821aecbbd05922eaa034c0690c6a18dc16c8b0f1ea22bc46eb8de70f82318c1d9835d168a2c2459f8adf100e123c89e8a6a8797097c1328e5480d318d427385390bb201a421c844304660f2a034c4e70bb2097429c86350c6e0b64006806902a246dc3a382ad161a09245a98691087a1ae4354406989ce176412e85390c6a18dc16c800d0d3e01a422586b10d721aa48038e8f200218ec2f893c7189e444a034c4e70bb214e416c843d08522b8c800902100d213dc7a74ae3887a14e42ec82d9049226545718b0c96a714e4225842915de01a4167905695c7408457782cf2455139e27396888cc701348c6452b9dd61692273c4e70d721ac421e8443094618d431b82d9001a097429586a9280114ae12e84d90c6a18dc16c800d0d3e0ab47479001236e46343008c551a7e3d94008840f0a5617ec4398465244a18ec46d866324951aa6803934f049209ec686452ba0aa400c12d8e8a89cf5a2431b825d09ce1aa4225852b26122ce48db9401132a55ac96f8f4312ba1ddc8b746a989ce2e9c5cb452ba80218dc2259309260656ec4ca9171167228d496f816522ea141496c83b90a55139e5d384d90c6a18dc16c800d0d3e0ab474791b7231a08cc0078011005a01342259001222634fc31d85fb0af20d0435488c32b7223ac6ce8b5309cd1aa634f8ae3098e119c82a86a91d152e5e31a843928024d3c5cb4a078042281a747ce8f2012096c82e5001a0a23a2412d90008cc71ccc3314b2d8c062cb411850078bf628bc4db852e9fdf479482b41938036064a527d05d1cda415c8298f911d9641548f28033149d3f1e5908a61092a2c5a699cd3323c52e262a18b889393442c4b989c920d93eae87e82ac81c3122c07092409c933e6c73b826320ad0f2e156934f22650ab61568e5d07963922771d1e51dc6415a7c3cc4f1e9a13e48694f85935a17ea34dc60f243d0b0658087050689038e34d80e3058114ae28e85210a56550a6cec6bb0f822c047f38ecb1cda414482b91e320ba017407989be9a1b18aca2a4b2b80fa2ae2535ca6b16562cfa652d52d22764a1458041938032064c4f94c5b806a020262ac035007e38ea627c4f509ee3d4a60bd30908952fc603e82030fed286650c8cd2972f3eac29a4b5797e248ba5aac611243d206602f88189657124c5954b1597b209c41a74b0f8c6e18d41af8af19ea21f0416c800d17b20d3c138870b228a453c3488e0922e92b8e16c800d22361a3c214848b0b42112c06e841500550d462528bde869f0d3c578835115c50d3e1b0834e94d327cc9204a3d80f21f1a51ad145167214bc29886311f55092613882492612092c0b1965894570bdc7c749fb9a1a3eda4e4c30d1f2526ae8d282ec92e7442c827434d86ba0d7c1a64921943612122f6d0ff0bda13cc4904709947a1c22241c525090524ee1899432918b29a47e345f9956a06f43b292cd1fd5179e9668b168a7b555c546453b8bce14f429d8543163114f658a853d18a9179e62d8b0f0a92313a1b1c7c9292906f66388c690a862c5a0dac6830d022d52083c14502822b5a081d369254d029e4d5893a811b023462483b116c902361d588c48117517c244408983d63e12034d0211662588464a40638a422d5c28e404388921104034804307a20f5c0f4879103ee1e7c89c848b19aa0f541e88d9d06c65112021c0430892) (q (ReplayFast.packedGroup 6 0x54a092c18908360a5c092920b0b3e34fc0bf91150a163fb2092c41b05160a5c0c483c30cee19c4323805115260f0c09292fd078606542cf89c7222a231419f8b00824b054c0948125067e2c041d048c5a0b6407c765905f20a2266404a8859807652aa323c3c30d2e34fc46288588837062493d818907862aba0c4cc87083606243238dd6924f10f4246441b86ea106c30b828b28f61b9416586968dcb487c49c89e68837321c1ba89730cee06241ba86e51ea2010c56c91d7124e09dc4e48f5117a6106c4fd854b16d92b6690f82ac8dcb0dd44b986e50c2a4954777837500a64424094874d230e4aac9b746e586ea1b944b9c2cb1ea225ca372cf5103120dd44b98bd31812493420d829b0a9609dc5b683531f6e432c86086e527512abe54989c8914f12cc55888a6924f498c25993a28d2f249c34b4a8b86160c141868f6294e312cc55895c8831306246434a57955e576229dc78d2be906263dd91cb06ea19dc3dd800d1ea206247a695f30b3217ac3928a8b221245d4877418986ea054429d8697051608cc0c486548743413c82f82fd207d06260a8891921c206241d0453b86ea44244e486770ce200340a889fb10b22e241d0827723ee0a6c0f59325154213b429d43a18742295c56c8b66874329c41d08b6895b305443728a5729aa3d4a29dc53b07562b62171c2e3229d249e4938f39060e41b2493c309061e3caa462cc111fb521667ed8ba1124e561234bd04f20be0c547944647814608cc1ba85f303ca079c323848f1d462ac2323c6470146110c462462d8c5a14ba323c375001a028c30a949100a65a6c19493630d2e0efc0a491c511ee191c33c90051e2e19243268fa926ee2ac442c8297272644543c68fed8a66500242cc3bf10b11a5e1ba86970782321a7efc42f0a5d1a5e05180530d2e4e9c0a6469781461854029814d024a1a5c33c864d24b20a6a34bc0a306ea52449b18329001a185433887bd15425002215c42b0d2e12127ecc3171c9538c607b80f51c3a386c18b8e30935326a41e34d73a9de0af46b980c8856f0adc9204fb18886028a7d4c0dd143644c25b0c3171f35295e5b082d514ad3e1e78883171ef93e067a78503143d3d3e29785310f1a54fa7a6c7bb0e3e57ca76ace7901e63b5279dc437269d3c5e0068437186330c42594f07ac76500253bce7d14ee4232777c3570c8d028e02180a29dd7004c6b2d44f0bd65142368c6d10a5d30ce06e848a980f03742594b8b87a60b9a5afc2790571258e4b18925059a2cda1c7c3c707a60e3a57fc00d274e28b23e2c3e90f892bee019807e95f34ab413b92d4871f07e41c787a0955b145c74584d694e714149f040a38146321a52fc5d12a4e1f5252ecfa31fee095c73e40a381461be41ba43a185aa2e2c1d08c3294af295c52f85491559295e539854914ae0e8452e4ad996be2b62038c1b900e1028e0518c8692c72bec6038af915fd188e4b186228b0716a40a886f51f0232bc2c1854922a53396385940081470dd41e087bd07e2028c8e181e707a2182c91c86250c52189c225911f1aca12ca051c3750f7a0f4405189d58e9e3dfa051c3751dd61ef41e08bb90c520fc41e8860b06ae483c0bf911f13aa079c8e1844b0966028c2468e2519c93bae1ba87bd07a21d545de4ea38ef25002747cdd317793a2eaf685209cbb01849d48d4a9aaf1ab4a0049f1891627c46ab4e3fa482003c8c640a3a6920a6ca138c390145334e214940098735a4ca0140a381461232563d2111e2e38fa15cc74d05712a9e55383a51871160e563857f0b06334a652cbfd0a962bda523ca47194939568448eef01e23a8a712c01122592be629f854b15f13886abd913889cb41cc83c84e520e9383e931945f220d27be2f591b313dd367601a803f1c65364e2a590f09acb4fc42464d49817e031c0154d4785f60b947c74c1fa2de049e6048125024e3a025b4cc1f074a2da269fc59f146d314e6299066984b07b40f381c697ff136c8394b719f3e32e483a40a5814a51925b3cc2516e12d8e54f815313c204a41a349c7a2ea52844e394b096b70f441e9837c836b1a043418b67036a0ebc5ff437d96b62d8c1be4ca597060e9c5ae4c5f96722a549174c3181ba12325ccc6051731291e1d883a51861037606e8a4698af2d941d28c1a90b32314a4f88ac86af1e3c1ab42478172073c88a910d02964e5c123885882ff1e340bf4c5583ca3882552d23128e92a86550853291e753f430288f2915b22b462b42e385c6451254fc011279d157e3aa86d10abd29c65528a7107422a7a628c0ad13b1313e27a84dd1c1d2ef64d69238977302e433b871f0ee11b4e9a886fb0da64dda5ccc0950b712e3600d9450918f451ca7443958f1a231a1c9d1450a710626a398bed072a0e4c36881889363061c2b548c78f261e6446342e397da51cc8ba413385c626c2054c13301512e265f694f322e92d7e5c48b8c954f2e641d38b5e915b22b462f42e385c63f7c17c90bc95431e4c3cc879b118d04c609882ea9277038c59c9106918b231449d8fd9062a3c1a539caa1074229ca332caa70cc92ece17883051a8d2ec63938570975703c48264aaf955e0c3c17b8f3c955f3d8c17a90a893a71c7c3b749639b2603d407b8e248c473b3483380f31cdd16f65808d8a893f288c90943998146274a1aec12912c501a61ae862300d2) (ReplayFast.packedGroup 6 0x28a599c74116664262609d0950e7e425a608c19f1dd91c3638685a297b724e49e34bd3a02a2c123b7c78f0f2a1dba5d9c603251655725d2c7250f761dba5d0c601164d2e761688b6497330174582461f8c3e42fc7f082ff1ef52e2e7bc8fd09267177c49947e78fce051a5c4cead062a39125b4cb691ed12db63c8932896d30c5487b4b678bfe4f725a2c035273e316a582cc5b006a50b2562d5a30a552aa63039172942733248ce49a393da54824c4c28d2a4126060d0858a928f26244c08203155112ae84c904b06063cda24fc33513450e2e1ba849f1426251c5a282e3158a1f04a1f838b22d252dc8f08371066a1e84345869109552b160e183b51609284e1ba82e3001a1f045b386bb227a18dc5628a1296cf2d141f385cf06e210f444d4b5b84fe0a725a2c375168a3a2c24f82e30f8248dc60491e105492d1624f8b45038230225a2c49f05c649641524b119cf2425483a8d7b204d2bfe0338c16893f0dd417187c1093e147400686bb227a18d431b868b2afa2b164f484c706e2010c225922f0e51127e1ba800d158a0f0424f4ac58a3a1d1c29084ad0b4a1314a004981931226045884201ac9608045be4917a05e245c72982531cbd257e07b895e950f40ec04a8eec950700ec70d4a67804213248a442b1a69e0ac24eac2f91e4d263e71b8fd91cf926167588ed906063b22490c429124126061058df685cb3cac1728f928eaf2e2c53344e389f6138c84942bba4ca393415d47298f32553c1a381612b711b4e83884f71e651b461df81508a5714ac1e346b3a1a60c0484e4673945e1b4490c44b18b5a16c42d98caa85c7049414782e3096219d41e086710ec61d5c305800d0dca18945de82cb1ca216f2258c043096119be72483cb87963a32258c67305c6049400684b107e6321c14786b30d5e30842e7929703c607a41e386cf0e5112c6339860b05c6049414c828f052a0034643866f0c6a1acc35785fb0da612c400683d1276a1b3c0f28c1312b60d34771895e8da71abc359860b04aa0ab43678d0d1d0e1c147e583428ce71ad464344b1808600342588ee3131e2c022a0c581157d0b8e1718125190e147e1e0837485c719bc33a82e30c2a049414c800d06e20f5438289310c6a1ad435986af130a10e47048727269e147c8da83c68a3f010c2d2874b168912c652c8a870a962a0a199cea71de203c484642e385c6028c33786750ce604940218299052a003437a837106ea0f5438283bf0f820f9c0a886350d6a1abc4c28a210e4e150436789810666173458c8caf0b3a2b1428f42e381460dd4006866f0cea12c431a86af05c628842a08516896304941ba83e7077e003405186730cde0dc438283d50cea12c44c041258da627541eb81250eb61d3c33a8bbc95bf012c0a949d58da62754b3181250eb61d3c33a82cb161e2ef256dcf9b20ce0c4479949d58da619d4092875b06e20f544ea4aa78a2a48ca369c6d318de049254ad32524160a6a369ca951bce04940068aa7249e18d435986af144226cc0f781e926d61b4a553c00d024a2a540218069046a359c31a8a210d8a1b1c4c24a958cde049400682e28c274514abc42e38c26492c35986af0d8e3ddc72893b0824b0b8c33a8124931f2f642ec8a95269d0e8656e8adb15bd0b261648b9c85c7010c00681250ce619bc1d08de706e21c148e692f107a20b8c4c786350d5e261451087270a82169428d498f801a0494339866f0742379c1b8870525de07940f187c1239a4bc41e88c090c6a1ad4357898f12b6261439389250b4a188c2ce8575154d0e8602183a08da70f545ad8b011b750e861d0837515fe0a5c604818887432d9c1488297024a0b8c3378673001a0dd40c480bf018e0e8487986d322112d9e0218aff9ea20dd409286b51dc62bfa5a2c59d12490e860a483a095ff2a8c55e9517157d18ce0788eb48b3b39542ce8ed4896318d425842e385c60dd48e6812525de079400687c107a219bc33986af12b614e2171c1250ce6010c319828b241644b4034800f21fa0b8c19186b5089518ce092863324660622319c6b50086379c337867300d2112c59c863317b62812557d08f09d2425a549c8c30895216642c950e8eef1ddc298467f83de19fa545d36f031129c69f78afe946f2ecc5a2438b8f160e2a383c7071fbd157e324855e899b16542664a1187a2447a4fdc5132ae127de1168c4c93cf08ac6f649c7801a0b6450840eb87fa03aa011c681004526ee0858e9892e7181466f494f8f323c32462c727137519fe0f1894e87171e541c5467d8cfa19fc2ee48a783121bec884442d885a30ca404c3ed2d4e0faa3bbc1eb03e631423a6c78d246d191e0a581490055135e0e58181030e135a2cec0f701ea38b2071d0511d96407c736905f1732415a045c08b01c5081e7c38ff68403081c100441b85fa3e3a03ad10d222a01d40e643c38e9a27fc15e41a7834e090c3cc8a14824b049464343a1846a359c3bb418983122a2c1d089f71dfd0e8618483071e1d06264fd8ba51f8a0c5477e4125831204948e28374824b04941d0828b24c60a5c0c483c31ea251ec0e7859d14e10e861d08189024a20248848939293d0e860928189074216741ab8a370522031c6b943a1831204944049109114e45d42db92631c1e0a442148d3f0a7104960c4841b052e0494109859d120e073451b818100a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21063b0875500860b64051844305b23a3a414c2d90c5248e23f1c16d17311ef66088f68886b14cc21a478580724f5caae476f827a2d3219ac78d066a1d5a390c4a12c7616de7248a04873f315c1d5839f16b90e561ca852e86cb251454d83651325135e1309172885703ccaf1432981ee45ca043d04d010e3ed41948edf00863a141308721215a10ac410955d0b6e42fa215d04d06523b7c0218e8501e2021c7da82610fba135c390843921590ca62158329209a1e14858805f010e3ed41308299217e180c8b980f7216a110c3b74785810e3ed4826826108721dbe65c90ac8ccb0a3415e4329810e029c215876f217e4134194866521590ca60438fb504c200cc2218329216a10e485c80f721621dce292805f22e6297c041476fa15241340438fb50c061c848568443088e183c92a90b51d0a42f4350803304c21d0c8b1472188561996826808714863ed22dbc443099b04441714087810e0a541498287217e3b7c8269035232a3a1401780f1280e1f84895936d099a540a043c0870cc63b7a043c087232a3a12215c0431d090b5e1ed826500ba346415488290f0a2102043c42b21420b5c14590bf209a03c411990ad0c0249640438f4889af597c02f90b085af40d40178bab280e1f8c42190a908564284826826507b6346416b84cd9ffa0a9c71f442b885608cc246cb8d014510ae92c80431d0a42fc21590a905263b7c1438233206a4134856809501e22e82215c6631e92010c74290bf1dbe067c11990ad0c0223d443c87eb175602d21dec55d28bd0dee300866485bb2a5c5258b12857f103447a8a82838f27acaed8f5283030e4c1b741258a6a14e207ec9272261031e07e82dd128d02265338fbc80eb0f140e380c5024a071c05f80c7018a01d404483c5017249ec1de860d0e4206040e081b9036237b466486390c520afc4cb837b0a1a16dc4a0919318610dee0448bdb07790afe0a48bda83030f140448075038e031406383bd0e42183405f80b924f6332449c86250c72487c0f886270c525b3415f8449096606041bd81cb0056079c24691930e4613345ed42bf818a0f1493d84d708562ac415f44d793e2467215fc0c7078a02e405f938b24f61cccaa082bf09ae146490a42bf818a079c10882bf059641c48458f33210200fca8847218c1a02bc5b681c1259650f21fac78d07e90ef61de81c7078a1226331829c877b071c1e287750382463c94080c5011249ec144945f238a0ef439084891fae2ac48ea4721896610f470743bd838e471414483c50eea07048c79281018a01d404482cb238a3324a0583bd17da484457483751805071e1e281c70c16184415241cd85c60a920e3c3c5038e0a940448625127233240e38075078a02e46578125039a1d54ade87611ca2229a0e6c043039911a63908284838f465492c8089231a004449f81c683df07bc56841c7878a30949038075011249ec664862508d212344a08db7096501d6119860f01120f1405c927b00ea1dbc2cf81c7018a031c05f8443024a111c21c928125f237b4284938b0b6e332490f8469090a2ac47308bd8838f167c1e28d3f0a2a111c3ba81c705c507c63ae875113663e120e3c443141e4fac0e340758c1e02241e28639243e111c21c86250ede167c20a8075018a049494085152d9a0dd41b887bd042237749cb81f126d501d603a821106e91dbe22184470c1e0f143b7877305c648cc0e347738c1e51743b7c0c7082d02261e280b90f7219d451187732426167c04493df067f482c1524089811219d43b74089917a0f1405c8a23242618dc31a874713a617ec365918d0cc649dc007808906ea0cfc127806893a70f1405c8a2324261ee433a87730b3e4c4a45ec7b90cea0f1405c8a230ee6484c0e092510549207674e825b202117be02e8257103906060f681810bdd1dbe3b7874706e91dbe45e83c50ede1a2c6f6859f0d220a74b0b82851bc60ef245ec747078a22f42cf86370f7202e451186352426448498983d50f7202e44e985fb22422c043658a371b7522f63dc83c50172288c3b944e5917a103a271c4e509c62aba03ac0b900e9395601c93e92a152e3616c82e28d5f178c2ef8b8d289d19b63dc860d0e9e19b43578cb51f0939267248e5487170b641c549799f1e25e47f24e55894210a46ac93050915392625084291c431e3c7104e2d87724a926c8c043022102ee1df80b902a6010c6c880bb01a6035406b8a0313ee04ac71640bb842a0f4408680bb03623c0a6c8c215077e473402180b902a639245018e1b021a364429c4e49877e47340a485389c5b43ec1b84e1b808604526c9c1c1183d043e021810e8cff041433f8e809b230f4465580b9008636441b84c17a4f6448a0a9c153008a012c8bd805100220b64664881282a7014c60b4027802a009c0a94d918292052c10a83d11406043433f80bb1b2121f66c9896084eb190c13a420d841a21f4621420d841a4502704c6070c12434a6fbc29f2c2e09f41e34ded8f1e4472676c3c119d935ce02192a89a1b04bca154a3b8b1a131451d85cb0f26552a40ec0331039337e412947c995f19d4051455f8a42157c28e4cab837e307a0e6c20f2a2a0732422c3bf054920a6a3e82a9108a20a2637d32f28012b2e26885a68953085c06c84a90229071e1078acb038d314630a80a2989b3d142a593729843140c20b4c1785b2) (ReplayFast.packedGroup 6 0x13541ba8ad889ab19dc14880432a422f642ec90192b26279a266cc510cf1127617194d306ea0b8c03a94d30cea19dc7a886390c4a487c313958919aa362c6ed904f073e1c945de875b02fe054434b446fa96e27da206c40d0f6a1eac64d440d988a1e9c62442d7806e103443c87fb05ae2162194c03716a2067c16bc00b028d0afe15f80431c8e3ce416b846f1e1e096c5aa8f1c85af010c7238f3906523dac16b8f7b0c02127475c80f110b912760218e4708de198c787446f9e720ca45218f6a88474f9c2ae85f108f61354a75812e85af0afc19480a31ea6108c7b582d71e1e182417180e70086391c0b887d688470b5c7878f3904c2210a16bc2bf0652028c0218e470c2e3ce415f8f53052e3ae4078828b052a3c947b1809505ae487c78e4329903612740218e4708723db402f84431ee23ce407b88bd1e1e00cc19480830ba21f543e4842308da11bc7b7941b099922f622195cb05c5206e24e84391eda110c7b880431c8e3ce440d82331e1d206e02f8aed065112760218e47093a3c3c1308f38893b10e47b684431ee2010c72382bf10363ae414482971e723c947bd825b01ee1a8478e849d1c7e3dbc9318a129037110c02180af103613347bd481b88863dc402180af1e72044435084431ee2010c72380f3057e2aea1b1c03304623e0c40d849506c50afe0218e471e7222f47b582bf14863c3a42ed51b000e2c9a15fc8bd0d3e2e347bd8f3910ba3ae40218e47005e03c47b588c11e4a0a1c7b1885d1d722e347bd86010086391c79c80f10d3e0afc43c88730fd6236c05a83b10ccd23063009110917b3ce45c6885d1d72010c72382331e1e2bb407884391eda229e02f84d690bb3ce40218e470d3e217478788a71ede22f42218f7101ee23047b6849d05123c92460c439117b2e347bd88a71ede19040218e470d3e1ba47b548a790ba3c3c4538b8d1ef63dac0218e470d3e0a246bd8f24914f217478786110142013479c8b8d0086391c16c800d2892110c21c92531ee22e9c9c5937b01ee249242ecf39171a010c72382d9001a098442e8f6b009e229c7b780a12892183c2218439082e3dc45d3938b26f6257a453c0431c8e3ce41308b8d15da00cc118881f11b63dec34f915890bb3ce40218a431c8d210e0218e4690830bcc04346b781e645ca2f1c64b0aba53ec42e802109aa270c2f187610d6e4f6a035c2351ace4fbc035806f1a9920a614a828b10110d0e0f983431c99206692080688ec71cf47b945e987d6563c1f645cb96822ccc60945bd89de2ffa1c7cf51209d0de605f94b684ab0dc48f741e9a1363ffc86388c1218504ce05783d107ae09542f485bd00c207140f48d4b05120a4c099838f125e0a5c1658d8f1b5236246b58da31b3218141bc873f14c90e3e3b1879124dd07a69d9825507a60f541178a8b03d21e443b181bf03ea1e7c0fb879b07a2172c1c789072a451d8e05785bd038a095440c82931a961d8c2de88190526352c6b382530266018412a960d189e4ea240cc1330bd207d43cd83d707a22064b0685331685206605785bd038a20646c482fd1b1d206612a8da88ec736a41808d88826704cc0df82550f2e1e7c3c8879b07a20a64524413384aa1d8c92c85bd015e071409947638b7a01843b192590ee313bc72e4763a4b21b7e02186de8b7b4ecc0fa879103d21e6c22191390b7a47e429c45bd83ea07a42218791227217a41ea879b07ae0f442858533168616f22f4cb8d24b2010c36f82d904aa1e7c3c886bb088601846a58b8b289a206c40f912b11b61d8c3b885730bd11dc616c869f1ace1dc48ac8e111b4629d404f94bf1afd1dc66b38dff1bf6366453a808f013e35e415495008ec72424a0281bf053917a66a58061289a207c46d825517161a7c2f494251cb917a68ac89cb22ae380ca028d8284ab494412a436d87aa0f5c1e88dbb1512363a12ac3d507a20db412a804301ce359c92780611a96578c9de8ce284ab1d8c2208f13276609543c881e9089244e42f4961c8ec74ecc3c881e919b61d8c28a93df0b9617623b1cd67046a0f5c1e8806905962f422f4c4d90a2a39722efc5e90bbe0b8c16c86788cff00eca56442581ae386a1c4d0431e5a0c0c83c43579d7e388c1308eca869f110c21e84a50086039c1ab834f20a10d5e212804301ce10f426c83570ec6336c08582ad04520414221902d13da27cc03780c3095e178c1c4867f03110e2606280c3017a0414085902d051a25dc1c48521036e534c56244258086039c21e84d906ae10943b1d3a91c9e3eec40c8fc486af010c21e82d901ce0d5a212c2d915b10d5e3068ad909b24ea47278fbb006a017c9cf8082869f3ee474490cd04c200cc02f91730106174470486030faa43443e4941b084a148c29290cf28221414529834e85833a441808e7e82ff097403a817f05320b0405c84431d16148448f89ec858309740bf82990ec60a441ab927d01720a5c33894d32c76010cacb860b05b220a41608ad92cee586c66a90568ec7534c1ba417f84ba010c3b1817f0ee21eec0889521087a403a3b8c25d0ec60d5c05c86710c162ee43b885eb0f2e1c8c02181112a42110c4ad8aac8ec701d4338860b04ba010c3b181111d5e5484937843d08862c24745814d002a355a160c60b05b2483c160425d8ec21d5426c884100860b645de8dd304ba3abc22182971cb9)) (q (ReplayFast.packedGroup 6 0x51e11986630162018404181a3231a004c92c861121be09bc11f90770456051a137cb6921bd08fe33182a0828f0bec85540b1a32a198c0588e2f0106068c8c6802d001e184473d823f050e39a404a826f028e4f4c33f87e10ba644ac13982a724822cea137d1950cc602c4717823f050e39a404a808303463ab430285010cfd08fe8ca80b124b23a5c5c48663054202c48ca8e971cf633cc04181a3231a004c92c861104560bec741422b866a522415581cf04ee0e441db899d168d051e26c84eb0dee1b2475440b18106068c8c6802d24b208ac0a3823f04de02c407884aa84df251c1ba925927661844119918d0022198c150826f056e020c0d192f1239a0dc4aa7816d074109be8ed8ded06ea474c67688cd08d108fe0a38083034646340168013047e09bc84c881d02da13dc83589a710f21fec3f58328847f051c04181a3047d09be07880b0847f1404302816d05ad051e11580830346463401680130cc63b1c3f1805d09ee05b451889350faa1f6c2e88605104a1fe477a823f028e0c7c08e95e71db908ae041918d001e198ca1c822b1dba0c0c77a82fb128e3ba2058c16d09ee09bc040800700121f9c058426f8fb61f643fc87e519ba051a115d18d005a068c041816d09ee21b443c87fb0fd64e040a3408383464634016800f0cc608cc92c8611232a39147b48eb701063c6c87e924104de08ac79b80f1016a1fac43c950d08160afc3648cbc84df4634007925901063c6c92082a70cc63adc1198f69232a39147918f3701e257e2041d19524b2391402e86631d6e08cc8c6802d0c223cdc07880828347198c92c91950346391475b826f01e23cda15bc611044e0ada137d259034608cc8ca8e45231a00b43088f3704de3c6c02e808384b63da4041951b0fbe181443c82bf08161364ab98cbc84df184492c8233231a003c0d186631d6e09bc7b0837d1e463da487e943924820c7c7a3822b0d7a0ffc7ba8cbd0246269c4378117074a0b7a1ffc6c905fb0bf415f437d8cc609bc13582a084df198c92c81a31d6e08cc7b491951c8a463400782871e6e3c8c07895f9054e0aa49208f1a834709bc18186630f7a068c3a842b7a47e1e7466481f0834746340079259005a4ecc13791950cc6265c0d182db032a08cc30882270542274c4b990fd056e490490f822b07fe09ec34f86c9136607c465e91450f821ae41be90e30c462a4c4da90de93a741ac0cf8ed6932f404c74b497382da25cc0cf80f1201a437c02e84f7168925ce17d8ee88f7b09bc16d86630f7a251c77a47bd850e09bc16d9195231a00b40078233128e3ab487b9099207a03c43de9241054e57e24a3c51f050e18448ca93b304661bcc91f86c90eba112c45596c51eee1ca41b848ab946a0c8a3aec6b90d623dda137d18d005a198c1198611232a09bc3ae80871d0642ac76e899709ee068414390bb209640cc3b495710446025437985050d7a42dc08f88ab215e10f48598cad15551d768ca93b3231a00b4009800f0cc608cc3088d650eba0a1c40e8ef50f7a3ab240ed48907760aaa3dec16d21ee406c84c903d09ee0174078825b173202042e88cdf0fa91d760d183350ea343ac0cf8ef4866b0cd436582ab2bce52243ae87510f42285c7bf426fa31a004c0078663046649648ca826f073a067c3de89971c5e54346b288791d8e1f7c02e8a310fc7096c76b426fa31a004c00786630466465413784f9132e3a5c86f8ee9128e35940b6900d173203c4835426f8cc608cc8ca828704de13e474190ab1dba412c819816d0c0a03c44b98b052166017c21e90ae84df0a1c8ca918d0026003c33182331aca1f8c74e8e2f1cf639a47328b3b012a452c4b9886f1d4a44ac3e4843d04de3a841bb888922ea3aa23f1d18d001e004c6b2828709f200b43318233232a05b43f1881d13a6025403f481d81e241dc8148ff522960fdc02e886f0276327a3f1d1251dda3b1ca86805d04b624a203fc16d09f2274c4f387e300fe207476349e7a0ee20747fa49d3a0763f8c40ec60517311f8e0b684f900fe18143f18bd280ff404440e805d055201fc3ea912b104a09cc2eb947c8fc713e43028973087a1f8a4e1c38b09650cce19980f301ee3b620d1c9c30346067c77949c39dd206848734997a14e067c76e47e39d4a43b43f190168b97073c0d285cb11f62e3a4afc25b2b81251e2ff860521bd25160b68e6e83ff07fc6b1493f976e44ec2fb49278f821932460cff9275522f690291348f6703cc01787df0fd60204003915c847b00bc11e46838c2225021bdc7b302ea41fa1aac355046e09a218ec7ad0d550c6e18e831b06924cca0cdc3d50e16240a0cbc0950c0216e41fb86430336065c017911906f623d459387a710de03a489595030d061aac47681e10236016c64f485d8d96529a421cdc50a06105c00880131f5d049e0e0812713c5206e3c58fb3140519e60998d92885b004c533401d803a10b220ec7bb0cf10cd63cc8334876f0edc6ee428b85b20a2a075c41d01d501c602580708faf08a462f4027804e2d8a356cf130d5910b6007842c8787381c1e147ab8266307a122c39d1a8d08ae11582448f4b3afc65c8ee08f130b64152828b053519e63918bea8c9b2e3435d44d5879a1e943808788879f012c0df83ce880b014c28592428517010c14584af05220442145c64d080a010ca6986770516) (ReplayFast.packedGroup 6 0x1f0424382c7040245c421e8371269e4ffa2e6c487040243542e682d9090e5b0caac82008b9b0b3c2438ac3040113ae2c0894a89570dd4034448785b20b1c3df846985c64b1a1ebc3d718910c861ed83b7064216041eb43b7876e2d2a1edcc0d17910f5e64d82d1179d0c865268c4284030b1c5e6820100ea0c845c082d90d2219d455e89af059e30bc6238b23078201d41d2813d0122302492c8fac84032f34163820105b2035c0218c992bae0b4462391a125ae12bc2529030840332741638abd05a60b3c64c8c47255e1f0496b8747192a331c6178b8104021ea487c848f01ea243c8b843b7973a2dfa190cc99179a0b441698c4729a62af2163c2c70642152c1db432187ae2b9a163c32107b608642e782c687ff29bc1d084732a6e2ada1e8c3a108e60f421edc2c705b22ae45e482c517f10f5e16382d915ee0b1453043b7858e0b6455e8bcd058a2ff2163c3b7058e2aec8e78bca87ab1be454c42c7858e0edc54682d317450b366528bf8858f0edc16682c714f90f4e2a58b7c876f0edc1e983d507ae4a7c5e443d7858e2a621eacbf90a962ff21e9d16b06410f46a9b8bc6876f2c8457b82c715cd0e860ca815107221bd46aa82be8723065409e810716310df62168acb0a650db6ad58c4686432e5c66a431b80c226b2178c68f0c990b7e767819f20c10b5e27a84f7057d0b26357912c84df2e3432840e18252278a059c68f26e20382048c0911eaa110c7ad81d51ec202cc7ac8641022e3bfc2238e3d11723caa059c26f01223d5405984431eb6183c12c94490142494c223937b1c7a0b247af806b0b2a5182164c5bf163e0aa65958bc884df3c5479580911eaa110c7ad81d51ec2045c77f860304de599471e426f8122111c7aa40b381223d5475980b3088e38f2059c1171dfe07547b080b316923caa059c8210fd207547b080b31eb6045c77f915d000e180c35b81171dfe09847954117812208cc7aa40b384de024615482c91dfe1844795803503aa3d843008d251a5202e447a886f10f221cc08b87df0fd6236c1788eb301e208f405980b528b6501c16b8007012602447ac8f211e2a570462d86570c5609940fd85fb1e961af4335918d001e43f4a1c8339063e3cf416f81690fa6491440881e11096216c18d83850c7e2452178c2c90cc63bfa16bc05d12bd0b265218f2a84b33cac12c82a9808638f212cc2a904b23d545218efe8553010c71e861103aa3d8412c8f5505b2039c90f8f1500ba257c795425984663bfc0218e3d03aa3d8430180e708723d5c4538f2a83ab07547ad825904df110c7aa425983aa3d6c35a840705c6028c2d58f511e9507560ea8f55091e3cac17182d901463d2c5b782a91dfd075624782e303aa3cac073828b152a010c2818e3d02223d7414b8eff04c2096421c8f5683ab02e47af826f0592185417182d900864c6c08881d5264a12742ef88f7118a10cc3a542c985c63d54795848d1e962dbc77f826f0553010cae5426f9ebe3cac05c84431eaa12347a58b6f1dfe185c17182d9008612bc24e8e95052e177c9ed874b2a2a295212cc0330ee508fe14b818883ef0c1417883071df507d62bd871910c623c48f941efa2b617320e2d6172bde0a92099c76f16320514569406180c2110c3cf87910c9a018421c813303ea1e6c1eb83d1088e374c29a8a9082674ef4a23406180c209bc0f781c503ee02bc099933683ef0df46b3823503ee0f4449f41c59ae2071414d837d05420964a1f823e838b0f4c1e880af038a0964062839e83df09bc0308d6b1b1e07bca1f82a883df363c1e983d1073e07bc057933684df0c8416b82c904de4ecc11f8d3b060e36fa11fc3d3052e08fa190c2d704de01846e793b3052e0df45c6836c85af0b2413580612c1250f2164c061059204cc13582a102660f5c1e8837d07210b26a1f8d8f055336249d982f11b1509be13580610cb609bc09982a084df4ecc32d826b00c22c3c13780af038a0aa46938dbb05ea36ba154cd6705520b2469182fb1b590b266b383d507ae0f441ed830717c20c84690426f854201860308d67046a09bc16b82c90c224ecc149837d052a0a1c1d0927700d109669d98d6d04b235ba1d0d3b307aa0f5c1e88a5b1512340c6918d6f1b7e050409e8ee687232e3416542c987ae50f4057837d07a22eda12ccd6707aa0f5c1e8825906422eb41648a7885af09bc68e82d727f236a4187944685af362468e93b305ea362a137c06104de49646a186df197109be92c8133287e01843cb83d30f3e1e443cd83d707a21b7c13782d70ae60e845c68b8b1492065414f9403072213bc9d4867f012e354a1d0c13306fa0f441eb82ca85af09bc099943f05ae0e466808cfb060234521bec0431d5d0b5e137943f05ae0df46ad8e15060236e21bec3d307a24cfa16bc061007609bc36f813307a60f5c1e88b8b05ae070c1e3829f0e66500c1be8d5f2a22354a1bed3a909b2548a16bc79707a61e7c3c8879b07ae0f445248d5b032a395414f94031bf509be36f806113f609bc65c8d5a856f2e349ed426f80c21b7c3b8423f87a20e740f7839e84571ed4894414781ba121a058c5150de9020e96582a080ff46548c682330cc6003c009802d010602c474e8eed028e0a1c83b8a8701e208ac87b823f2156359403f423f846602c411590f70606020a115c14703474634009881d128d))) (q (q (ReplayFast.packedGroup 6 0x17c46ba93cd29f6371c0e194b8826b16c42d6854d2d06153c3898ddf02da36f469692591a9e542c12b83011ad204d46d9479f887a1b7c2ff85af0b5a00ec3cf91bd1a8a21d445f87bd1bd613d43d29667094237c42ae8c8a8f7b00ec8de887311b621bc3e486df0bfe35143cf84490b6616c4210841f0dca001c2eb8ceb10b2446448a84f5032a1ccc67887a5094230023d4c6e519e91e962d985af0b6231a463584c518cd1e8627a86de8f3f1b7c01d96730e4638348de886f0f921e6c3cec43d1bdd1e6e3728797889233ba000c5b30b62343c27496732d06000401a88a319ae1f2c21f84211a151e466ba8d1b1bb11dce0c58d948ee3062c4c1475d92a625fc30284f50eb91dbe2d785ad133213ecb15476d9b220b8a3aec871110e54223a8ca2f26fd1c8e0c5872305c51cc6ab4896a8e47260c2d985ad095e129463646f98d9e506a372c5b30b62386236fc18b1b551b3e25282e28d6f16cc61d85ad188616c47248c3e8d2b110c21e89490f4a1a5407886b71f723eec7e1805f2b811ade65c90d1219a180c45346959d1232e472743b58d2a1bd20e5c185076a072a32acbe90caa0a9c06f46a981460a9234ec4a70d1e1efc32642d182be27b206fc2d918f62f0c06f80d70086575c58c815107b20b441ba8d328ba70ea439185d281bf037c5fa43258cf60114025810c81bf30f406b8215064a010c08680df17360a342d540df842a035c086919f06e2037c4f6812f095e0e4a34cc7b111fe07fa34acbdb0f72188a344ce390d120afc17f80868d130c04344438382ea0e0a093c13d01210186030812688470184211433580c20cd233fc0610eb90f3e03083ce8bc701842f145bb80c216ea33dc06113b907c603081f08cdb0184336439580c20e52330c061195519460308d0c80e30184038424780c2091a327c06112b5188e03091208c2b018453445fd80c226aa0c9c061032517de030902c8bbf018432745d380c23f522e6c0611ec915fe0308f7689d70184740448780c23aaa239c061196910b603089c487ff01844dc43db80c226da1ebc06113650f4603086ce825f0184097406580c201921e5c06112050ede0308976875301843d041f980c207e21d3c0ed098a58b21ccc06105b200348b2890309cd0da68c68233001e20621aec0610d3a26da1abc30d057d039603090a5004203921a9c06107320a12190c9ff24f90bf617d82fc858f1e4c4bd42b7961601f45da428f8c2a0ada100c011040109661c8815104b1090e348892680af105402b420180422d7a0c5c04304860b1c0c5820125ae0d5a0c5c18b051e0b1c0128c630bed0806190826b06a6123c121818b04020d746eb9185087a50042a5934f0bf90d7612183579c0a0a3c1218a9905a25a22190c353091e0c84021824303160a3c1638e0724c612cc06b95d7173649f41db83db1ea25a243c787950d321a541ab849d06ba15cc2bf876d09ce46b21aecf411c090d5e7a8828f04860f6c1db83d709d638121a9c0430486062c1478201058e0d4c63192d71bae46841ab92631562293c354835d0dc648fc86c435780860b1c1a991a104860a3c100835715622f7c9ff4357851e090c0c5835318c60b1c96b8dd7008646841358357064208041e59185050e0da48624357a3ae1cc21a9c3210086062c14785f71ea236441ab90c5074e0a2c14490c906a61a845e543a79ea20a3c2fb83210086090c0c582c726be5a245aa835286af0a3c2fb8d9100860b1c12183db03160a4c14692632d12313433743218086062c14782c7073a0c841d385f706ae4c6c57c43a7873a0c84121818b051e080416385ab2cc647bc96b83a723ae2ac41e8835d17be0ea41eacb790a862b5a1d3c2c7073a062c404826b25ae47bcb3183210086090c398866f10520a241ea4321891e0e74021824303160a3c16383a70cb60b8c24e80d70b56575c1ab92ad064240dc1ed820d0cf623221d3c39d00860a3c16383a704ee0a7430886e4874f0e740c5828f074d0f561ce804303160a3c16382a104ee0e9e1ab85f72cc647bc5234357873a0b1c06b85ab2bae0e7a121c18b051e0b1c1f985f7042e12bc212418b86ea090c0c58201058e4b5c58383d50a9630aa121c06100860b1c1ab917b042a035c1008371051e381c59094d32bae030c05e80df19362dfc4f0802b08e64d0c646418b80c2062c10087ad06ee010c16383572342123c8bd821501ae0dc470394d32bae030c05e80df164a291c5c189e113da0f5409e81752686325c3a5866083171c6c10087ad06ee010c1ab8371074e0f5403082c7234245ec10a80d70692381caeb80c3017a27840fc80df03160ffc2a340df842a037c121878f26be0a341f843ff80c21b8c399874b137647cc48588f90e2a500437e842c87ab010c1638357095e46821abc20106ae0a3c1ea8a61090e0d742a58ab926c20ffa243c6f92d690f56147835706e20b4c24383d51935121e1478b2104021ccc2a18c8502ca2a649b0821916fe11cc1d089f519190f4661682d315390d7655f82d319350d5e1ba8ae704020d5c37c9361179e0f445a54357a1aa0802147c4872d1201842e680430f82121c163869105b2174c6f3919b03ce0844932826b051a4b5c6eb8287051e3ddc527835722e2123c1ae80f115722afc537917f15390d767278e9100c20c5c71d830106ba39fa2e9cb8d0b9a) (ReplayFast.packedGroup 6 0x16bc2d68c8b0b2a31e42708ddf08c215746ec41df8a1618740ef84290092067c09a8473028a34b42d68de129c214c4279854c83bf5a540cfc13508e60124285861d028a16cc2d78e490b0a31aa0a2cd2d0b6616bc0cf8e4916ea31ac0d08de10b1a0514633419f8b6616b463680010db207443c081d703be1dec2d684a50852375455c818b16fa06840cf8de11b8e1da42d48c9709b21d2408091428c3b01242c8d67f0b1316cc2d884a118d116162c8818704260722285c443009111e669a839488c321c489f93e288bf33dc6f741dd998a1284654404988e625fc4c3847903ba04d44b681a1000216cc2d7804908c2117c5c24461826a25b40d080010b5e16c4724845f172101260d080010c3216cc2d785b10b5a2e1c4c58b95172610a456e8461009205b44b8446188c2105a0eec0010a1e18644c392bf00260054024897119ee209c36488432ba628cc490969516d6077223cc987000216bc2d6847912da142c4b88cf7104e210c0ee954124f6322a285d063000111e623c84e5888e25c223cc57329ce261c27980010b5a05b467b88270a122cba239c00108e611e2261c0510a26171433d4473826a10f400084730937493c6ea4473800211cc23cd24f12fd11ce000849b0c1a13d4442882309ca379426186b51bb2192c9ed95bd0e9e1d9c3ad80b9063658c444e8aa508f211ca27ac6e50086339a272c49b0f52126c0008d95169249446a744c390fe222c438449ba49e0002213c6c30246130a1dec42709421e9209ac18b19fd000600084430ee1042621b8d2e820316c42d6816d290e1b92032d60d1be1000636f800100ca486c3d0806580ca042400086df020200d43cf813524b20ef427a84e509361c8c36f8909037e0c4c6e844f58002040403280350f3e042409a9259077a1c8c36f8e1309d237f448481bf0626373224dc6df0c0a103c43a88bf10de21ec39185af0b5a13942c28e010e82346c6e8828d1b0104d6000810100ca00d436f850b02690ef639186df1aba13946b041358e461b7c69c84e51a7904060848001026a1c8c36f85af0b5a34246f28de10e7a227c6ec80a1020222ec2c4819512120324696804d0edd040636f87231bca00046f0889f1bb204d468481090202496448481bf0935040636f87c90ee21c8c6f280011bc2227c6ec873d00ca16cc2d785ad0dca375423b85211946328420e8ca680cb042400680010ee204d439186df0b5e16b427a8d091bca3784673873d0c3a227c6ec843f14e237540ca80650b1234b445d87c9077a0c5c6b4920d1a9d01962d785ad032a06c40dc858900ca22ec43d88a10e265a0c0808dde8c3b13d400087bc89eb1b7c27a80010c3a13fc678461d8ee21c8c30e844919e9187636f86052cce22fc43a840882131cc430e81090ee1187609a861c8e631e440008771026a01dc3988d091a5a042c082804b2bae0eda24dc49b1a9d1ef690d86de8e631ef439844e58c0a13923dec6df09ea1dc436f950d10de21d43e488bf0dca599c21e8df08e631c8c36f8da52a1a1cc443c81711046370403f8d6104c25132084c1090eb91e7e36f8605026a1c8c6898d1109cb1394b334791826e00043b885b30b5a1c2429084af094a328a389c0a1013e1e42000c0010e261e7c69686790ee11e7e36f8713062a1e7c6e347a98892339a3cfc71300021b7c18b82931a9d1dbe18b8d4e8e2713fc00087710e2619e43b786df0f521e7c675850b1a611ea601a803f19b11e7e16c86df2ce61e7c2858d3719924f9a389c4ff00021dbc3898ceb125e1e7e66c86df007e1dc4b398cef0aba4f9c8d384a319911c4e3b886df006a5434285886f2ce61f2437287130f3e34c46a08d368f3f24bcb3c476f8dbe13d4391875d006a142c274967311311d760c58ce08e6313d42d885ad29065432389cdeb125e34ba000c1350dbe34240008cf90a16187627f8cd68a1714042d885ad11b25432274c453110e1042000c13509d233f409a80011a1e141c36f83132a46341227fc4490ee1000609a87710dbe12d400044e9826a1b7c27f8d0f09d25a0c3e68875232a543466b44ff8a0e1ea436f81350e46344c682873f0b5e16b43d08c7718fe215463c4405809e183c61041ab8b6216b43cf87a4826b04d436f8723127a1c4c413840512da1cf43b7897f0356261c285873112ce1874b4d41ab8e62259c39e85ad09fe260445f88dd287625a418a828703551cc6389882709e2599c45f88dd062650ec18081ab12d227e44b54405826a1b7c391893d0bfe10144bf803b09ea103c43a88b10e621ef44b34731880a02bc3ae890d0e26209c18b89870602141c39847bd89ea16c42d6854f232a49644b8816d130d101638988271086243420287bc8f5304aca0f44058b66514c44787eb0e26209c01c831727c610144c347138e2625fca6b896d0f5214444c383170f7b08cc4b347a98e2625fca6b896d2416259c18b8313130e548c0d5479f98f2392463a4713807637d22a6c42718f1137e2d985ad0962131465144278b5e16c42d68c83098a322a202c19508090ef62d985b1084d04d639181350886379401d843d1be61c8c36f84f529fa21bc22487c90f5104d622186df0bfe16cc2d88449087a1e7c6738dd500be1084442888110fe20dc41187cd1162222ca298dd9026a136427c84df09e25a646968ddf1bc22fb490483bd1b66)) (q (ReplayFast.packedGroup 6 0x1b242698061001a04aca07802a818300dc000850d0d92134c02580030b66028404f931707fe14b46da8d770fa237aa036c2132485019601b80010a1a04ac03280c103724402032c0370002143436484d300c2003409593110096000c04d80dd0056137c03684ef00c9030601b80010a1a1b2426980610096030404e81b10191030601b80010a1a1b242698061001a012c0fc962f13b10186095804b2486489c0d881b90182280c0b181f88017002400180370002261c697800b0216041409784af00c213640e894312ba6158429684ea80c3129426f8d168017261c0048001001633641718d3d020215cc2828061026904064c38101094200240e887a4820316cc2d68c6d00065a8c6974061919e221c229400b800634bc21f8986801300240018d2f087a261a004c003020218240cf8061288621bc450800b01ce04643ce80030b5e16c425e800909ae10f46cb41198002000c01b85af0b62209c3d784bd084e4f4408c896b086645bc4638d1680170404030944310de228443d80010c1a00dc02580030b6616bc2d8800d0342209c3d784bd0976109c314800b0232176c35e896b147e45a422d85fb2942590c48641a18202000ca21886f11421e742d785b1097a12ec08c86bd006e00048b780752495067e3ae8003033e11043d7419f88921d720c7c5b10b5a520ca214101820249644b341018006496421e8d5080c300dc00084dd09de4f44705400380c2106400180058086112a001c00500060184224818f19ea37940cf8d3d09ee04020cfca410001063e00285b30b5e16b417186cf095e12c46598b29098a063a002c003000a00dc4138e0d033e33bc372887f111606846fc8d1b052235f20d0c6f9006d067e0028449104d000e0218002826b00dc69884231a71000e0308005000204d400184d9033e377c673850d020234b20cfc4d9026a0014300840910de1f241de879a826b01844bf819f12e1000e00180610ee5000e0028003033e33bc09a84ef0355067e3008d850dc904d601b8cef19e2108c67540ed806624aa070c297006d000e2d985b10c02114c001887b084221bca9c4061806e013c000800500c211144f2882680c3000430c8005006e493c88184d90a1234dc0808cee800b001401b8001026a136426d84e101da067c21380e1249e01846f04135800a04d40cf81a112fe34b408087a88343110c09a819f130e0404272419f91461f2c0028001249e13d209ac0050b5e16c4b378427097a046409a819f1a5a110c4c3419f800214544bf8db3222e0774a504135806e2b7c076c0370002530469640058b6616bc2d884dd01da12f425d8005034103b62d985b111461f343e58875083e10842e894c281c300dc000896b01c225b201bc0ed08e60a8c09a8037007616cc2d785b109ba067c25e84bb034300242ea87a30841067e01b8473054603b426e8135007616cc2d888a30f9a1f2c43a9471083d03b623982a300021dc40d081d7033e171420380ed006e34dc27b81010f2d101e2ae847b0ca10a8e01b80ed1a5e13dc3b8819f094211246748cf70f4a37ba0ebc1d70342067c3b885b30b62128463387a50a1631a20ebc0ed03a200da0d0c0ed006e075c0d081d189ee13bc69c41a1826a0684438887b10de269c01b41a183ae03b401b81350b5e16b46fe8d3103a206842c388bf126d075e0cf81d70b1e16342b980ed006e0a8c0c5840709ee347a203c135006e062c0cf87710076000436c87870f0216cc2748c6718fe1a942538c7a8547067c0eb858d0ee216cc0e884a118cd075e0cf87710b6616bc2508c6a83a303b401b84f71a61067e2d785ad1916067c00081d10a0a06ac2d68b1f0b5a152464a41d18b5a2c7c64a854918f216c42d68c830b6631b4214845d141a00043068750833f067c09a85ad03162df40e881a11b4107460c580ed1a3d067eb4a80ed0ee207443c385af03ae1dec2d6819f039e0e74645818b030e072410886b707c6219c47484a30d56324a0cfd6950ee21b3c2d785ad19165a543b884a30ae6065400086d90f0e1e042d885ad0b2e0a8c641818b1926325c21486a5026a00dc01d85b30b6218048de8d4510de21640cf8dea8547165c2ca96950ee2128c2b9819501da04d401b803b0b6616c423b855d054618048de886f0f92216400384211a5e59c46f742a381da00dc20380010db207443c387810ef616b469e8567197e330c35191c90e8903b600080ed0dea14ec07682a3099503b629d8461054600042d885ad0a2614342b4856b0f2607ac0768c828a7716bc2d68c8b08c31dc4250800108c2144c2d985b12d160124634446185461dc42d985af094231ac23085b30b5e51bc635446182a22734af842a38a76118415180010a9b456c93581508a77151c230c2a30ee200042d785ad0a1a1184285853b08ee14bc298879303d615b4645453b8ee20a8c000850d08c25a54285c5b30b5e130c23b8c6b009328ec3c68048898714bc29d853088c316443b842a38ee20a8c25080010a26151a151c0010a260a8c2d685b32d2e328a151c0010a264cec239877108c244d490085310d8a50644fd81f309860a8a239c43d0ee111863b885890961077600085b30b5e16c42d685130a1a4e748a281dc83bf14343648a38833f001c6f4414598720a7a024c78b074d00de09a850b08e634b4024861d028a067c0ef8195006e) (q (ReplayFast.packedGroup 6 0x18ac225807316721ee43c58b8d05b2003407182a324ca498c19188ab2bc207cc7a186370daa3524564954301b60e9c2a342a3808601a415180ca81c7010c03480cb0f721f0435c878d171a038c151c27b0f7e1ae42a394010c6e35643eb844a81c7010c034862b24ca0a7c1a191d91ea2062c07140cb971a45c4224843d088612b403480cb001e226c87e40cba31a032c5c691710d220b64006843d0c6e18d415d827b0bf60a8c256940085770b64932829f053a079c0f983ce81970cbc06582bb03ce4ed47a8868885772e348b8833d01961124348926504f60aec9da8f510316300a15dc0690c560b6400681e5087a18dc25686ad0bf6173429c40cb971a45c4224869107ae183419e832f171a45c424782d9001a01a431584ad0bf609ec93282bb053e0a7406581e7229e02bc1ce93b5068e249454782cf24fe34cc3db87b1167d0d1e16c8b8d22e21834256869107ae0034034862b0bf609ec19782bb229e2f6219ecb8d088645c2197cb8d22e21a44197833d0eae006c87e844300d10cf65c6844922e10cbe5c6917108921a441e88b8d22e20b64006843d0c6e18d422184ad269e17ec034827b067a0a7c14e83a9079645b4a368727236614741c9432b933620b41aa42c79f1647f2080c83f02010abe04a86090b71080610096a4839708440e5427f83163ca2136c49f119908de11b89010f060cba134c3130835099613082651df900ee01d803500823872133c267035a2bc2133ce4f29ca38ca11ac2131c66094c71a4175a36a2ac2090c3491f923d42068cc0527fd02ce25687bf01664a5c1e940b38f7e12b416c82e322e22bdc0c58a6104120f647a88d6310c220e4434885f10ca23e4428882f0f6202cc13f8b0702ea06541ec839f03160b6453082091ea2358c43088571072219447c882f15ce1ec41e4895912aa0334084815901a208dc58181210dfa1df41a382db070504860c582d914c208246b1886110ae219447c87b1095a1c54ab0857307c20c0c27c9399163258ec59240d1819a09a41338901055e01ec03c87830efe1a14343826d0e2a0e0c30386c102421f3a059caf7031608d498480b301a22c5a13fcf5115ce062c13f8b030e0208dc38a832b0602099a13fc7bf05b2003431a8637058e0b8c256959d116a1e64385870504fe28141f286592c7616342268b25251e2c721f2d56128010f56251868f124d0f4e5c083d515ae2e041e98ad707ca4abc5bf8427081229ba1f2c427170225f40c58b6529b21ec456b836707ca2194434885110be10fc3df85cf095a55840f181e50ae610ec9a78e211e9e2d6425a918b05b615245bb8a3b16f655dc31b864f0e5a2d7221dc043084e2d945c08ad706ce062c3d8843b087e53641f28865105e2d2c21c8269046a12aa21dc43b087f2d942138b8115ae0d9c5378e4916ea4b345bf442795ae2e041e98ad705b22dfc93792c50f862e0c2138b6488772d2c16c8a6f00fa2b5a213c4271701107e021926f042e12bc20f4427840a062c1b3938710ce23a4399897d0a862de47248b750d024b348938a6f091e010c9378217083f10cc60581112b2e1e341bec37d13d910265a58b810a862fc45bc8e4916e9101e2098be287ff04a4a35415580a2591403a8154877b4d041ba4379a49618343dc866d16a50c960a8820f06490b46a90816305a10d5e08984f31e590b960c58b7085972f541e342a38be219ca148c0332b59096e58a80f70c6509165378541157106b618583568343019457a81ad034108b6302961884372fb4522421384c2096c77b41ef859609dc14e41e18f765072072c0e507764f52072cde303c20eec8ba91450ebe1da40729271280107861dd94a1120903960f086cb077618643af8075045a07bc4ff8a1b01ca110c3af87690b8e0f0410d41ef8d960eec1749175228a1d7c31184431e0d078636583bb05d218643b4822d13d20304ab08ce483bb263412641d799723e820e8c2d9001a27a20d5ca23133906868258fa105fe3cda000c00109a9065e0008196833f0004897418f80021ffa09ac001102104be0008814823300040f0410980021f4a080c0011221038600088d081831d7c3a983a880db1ac4259406580ca3f747ca4065808200f4796406185ca09144ea8ef8806f27dc317400b82f60cc45d74009a1ba3f04180909e800718341eb85fa8003002c0018001087a259a000c19f0002002401f84f70b6216b40b6854f116221d42078601006e000c21e82971279002e00184ff001610f44b8400b8012000427b816d031d000e001800b19d211243d7400b8006002400084f7007e16c42d6816d031e153c6a888b110ea103c30080e11be500060048003006e00040058dd50f5e013c22292a119d2142422f400b801610f44bf400b801200dc0008619009e10dc21d897119ee2a144134009800600240058987021234b2005c009001600dc0dc8001249e0192005c009006e0de4005803700960004030806d00ca4f7c30c84370a2a494c2e48d17244e457c87a406d8a1a490a032c97f0f5600da030c00b006e012c00085b30b5a06fc0d881c1017201c49dd867b00c2377c4bf8de108fa136c2a68ca280c300dc0008619086e494c0f7856b1a2d002e001849b00010026001803700020024364800b00961434269806500da01841ff80c10a5a37240df924280c300dc02580010a1a) (ReplayFast.packedGroup 6 0x5274076421f90de22841fe828f208e1b0c9df940d0a4e15442aa821f29464094a2f9080843f21cc46d886f20e2182410f8d9b05360a0484591571ee619f439d819e85371ccc3b38f732115019e7cd81df20e2019c33793a880cf415c125860d02fe421c7cd804505e60c14823906702521b2c88b949b07860c7c03384411fe22a04241907a8497010c8468f9b04960c04823424b9f3642340bf908703be41c473b950d10ea238c189906710e6236c35f85730a2e366c125908b0e7a52ec42789cb0e1e1c4431f863d033d092e09494bd0ed9077e0bf90871f36077c5c68aa7211a111c3038e77241e3fc421c907b125a22220efc05303be223484641df9f36422c30186d9088e39dc186905703be208418990670bea092c076c0ed1fe1092e09480530c560cc41ff869b1236499412541df82fe421c7cd84471cee0c3482b86bf110622a421c907b00be531c2928889208e12ec2108ff1025250e42a8855308da513c00c846b210105fe0bf829b1f362904846882b2112422c39e84f120e2510c43988db06260c047b99067208e27e4812417f83be2904095828100ea0b8c021811102fe44020efd0571f360c34846830503be419a14dc29b0a0e3e6c84683132a46419a14dcf9b0572493c14d907085731b24283941885374cec840908b0c824c442a8950710de21ec22c80972c1a3b4a0aac12b0d92055214bcf9b026e312c7cd813715b60bfc823828f81ca0aaa145c4d9275648242714283a98e497ca21428185c60b645a784cc84df0544a6a827e84cb3e84180904a84bb0d2402c89a0849f0c2418382be847f27b4b0841ff92c60fcc54841e180e649020aec15d2aa203c476d83011d7d05761608e4e821b466c1f5878f0cc9037e0cb8ee680df0784117862b00de093c19d815d0cd607cc0f282290086037c0ff827f24520bfc73f8261021a3524099410d808639fc0868edb01e229fc0a08a5883ff054403a86f481bf18ac02181e1045e01bc127833b02ba19ac0f981e522120dfc34482c122d2548c33d815104c20024029819514d6382406f84fb2aa24f2c77241e1845e18ac037824f06760574920866b09b2078434481ff0d66183c02980730c4a461a0ffc62b00864964037824f067619ac0f0837f12460b020f0c06f248219ac315860d00e618e206fc06f248219ac0a88c6300e60a9c06f865524b224e45ed837f13920b8c09494bd12b907565858b2114c23a7c58b41678082367201ec03f007a54920acc167087a172428991b526f605620b3d56f01c6492a0accf510a0a4514071808d07a61b640248159027a059a0acc18b16162c941ef8b1c81c7241c2cc81e52ac24064071919902b1038e0c5890703ca4064ac992c5001a1664ad4927b0092392407194b708ca075437d81ff0dde143492784e70e3e14cc0f087990cb20a1c7a8836f21d107fe48381e52c761664071921716790756b1d843d269d059e580836f04fd0566962800d0b321eec07184072a9104e61b381ff10c623c4434885f101a1ec40fd852309b20ebc0ea81770af6581c4ba81a9251e26949ad8167096a1b6436d813702721134057851b0a3a12fc2e188a51116514c937886110ae21a400684370826105429883950eee2b340ac826b05060a049fa92d317c907560248e4918d632341b381d5259a2ada0eac04914121ccc0ca841e82cf136429191b52c76103402481d50db60d9c0ff886311e221a442f880d10c20f24b0381a9251e269438c935b027212fc452888b28a6059c387832d08e203820eac195188e327486b92e110d2203422b8c8e8093163402441b5862e399a0d3c4f914a105be006923528ae4fba073c56929d25122056c9932d96475a052c31106260afa02cc30d1081015e24e8c86805705744d1401785c60aec00b802b04ba0542015c2e30086005c07182bb0b52141c2d2942111c2182c5138bb10cf2545200bc26f005602e407182e30086129402b86770ec2097433880170bc6506ca908aa10a71005e02b802b01720b8c02187610eaa0a2c12e831b002e0aec0718677094a3ec411f95150e3a0d7490f935e80af110c07182bb0b4a16a419782e3051600aca3980b9008612947d880a501ce15cc2478a252cf63ecc02b84eb01860a5c4f6806f00b20ae41324057a00a02e40718ad50516010c32d829b0c2e0c8405681d500ae41b4187904e815b318463281b51191015e57e816f166900ae15d80e305321dac6669005284200ac44e828f2cf500ae3b580e3057616942d4832f05c6010c14a829900ae333419184a51f62029414580e71f6615c45018505015a00ac02c833d073645f40d38265975e099c57e8b4704ca16d409e8aa9057d09960b68264867b0b8c02180e305761dac2528fb1014a0f1a197c6490e5e4d5c5df855e814b534c2d5821523361694470829505320c8c3c59179014a3ecc27e8f6686470a64a8a42bb80ea321a151c16d04cd038e0718b8d0f76321a071d26f05c5036e02780c905c6585a059c0b31645032e3b281bd092a2ad203cca8f166e0b5449240398c86180c01c866917664bdc46b8079193d01ce06587c10f7e1ae43c6869105b201cc21c80db01c6010c16c8f511dc6105457740e381c6006450340e3808600349c589251ea23b8a06dc0cb00e610e43df878d0d220b6400694ef009e10c2039c04300d2032c3c686b90f7e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f7c1b98b0323f62bdc08c806900ee27f2059c0b31615046608c818b0886021208cc48f02321efc8da964d252e3d449f583d304fe0e449f5827f088e10e47c08feb053605b4059411988720b642238a4f0c1e123c34f89c7031650042a3841503be2cc458f82a91cd9040e206820d03162c8458f8b2514c22c2c57b83ad03b20f8a049c39104fd01be0d283d280af062c0d281cf07a5011628295d2804716f484784dd20e9005e0f08068802b0c1c022804b00a6014400b80150022003c3238057039a06ec0e181b303160a7c1df8f5112923e4401182ad00de0c8202bc3070692012c02881cd002e06ec0e181b307720efc03a80150022003c323804500a60e740c58013053e008cb1180930dea015a049c9f905ce4514502405780a6062c5eb804b002a00440078647008a01440ca8e41187a2c6455983c9040a0f7481c834b0ab603a4434885902d2024c08c4023853e09ac1dc83bf00ea0e74716838d280617c469a856f051630f46148b1918ee081408183dc802f012c0c5804500a6054401185130a0e015c04281110896005c1c580a3085245140ba836e814747741ba401782a2008c02580170316014414f851300260044196895d17aa17c414280730145054e4bc830114b9015e02580510046054400b829f039a004400780570ac644d4a2f951d0942128c2c981530f8a0ea419c8c3907660dd20a9c04b0046054400b851300a2062c19680a380a2012c009893912b9015e0c580530096008c0a880170a0e01440e6804500ae1ccc1e085991ea2028c07ed05d1cda414482a8641109d028e872836e80af062c025802302a2005c0288513039a015c16580a280af008c0a88053008a012c028851300ae03f40c581530b1a0e2c1e9964b002e004c09b8251156a0b8c5e2807d127225741a542e3964a2c8cacd8b1c84a310f4a95415393865004602837081fb012c028802302a2005c289818b00260cb41f9895d087a55bca004057809601440118151002e0a7c2838513039a062c0228053005a545425284af226a015c1c089a90ae2054c3c5951e80af1ccc1e08f5106ea4174828951120a9005e171876d05b2005a011c151009601440c5804500a6008c02b8307053e073428b89f9089603f41968349071609449b184af09420dbc9a785f884a35004262874b106503f614f81cd0a2e27e41e080a386ea0cb202bc02302a20114029844b01461ad402b40a3808a014c306844b0a1a012c02881cd002a003c14f80a328be0b94a00956f269e14bc3838531072a492c3cc81f32a4209ec1e080fd04a20dbc03484b285cb0114029844b095a4d8c25784a109863d442fc40a3853e028c09cc60d175251a490e40a38c1a112c32b91350ea21284a00402382a2012c028818b008a014c00a8307053e008c286843d0222183431480a3273a2ea432b91352806139c21491dd17dd028ea2f80a3027258ec91f4139810a334c55840a38c522e9c41d964d24460e643a58e5705c9008e0a8804b00a20734029829f0046025e4fc8516804701440c5832d012e012c0288023031601142ad834b1066028c09c8245a6c60dd209cc18b008a012c21e8085022203cc12240a3883a500204bc0530096014414f818b1c820114a2f855b069640e44de80970b7210f4033402382a2012c02881cd0316014c00a8013085e10a428b84c5098e04e414f895d04d6522c1e98023065a0e2c05183c10776038c41989bd0aee155c6218c931c2e30aa051c0510316014c022832d07160d241e98517098a10a4720804b0ab60d2c81c8833137a1d2c2bd809726c631cc64d8b27259a3122011c15100a6062c02880450096008c051832c8273288402b40a382a2014c28b84c7098a148c0c580511c821364025802d00260e2c051895d07a62c746489039106615d43a5845526c604e462040238a2e131472081cd073a0f041dd80e3093a45d414f948b18d6310464589bd065a156c1a5903924f2025c1c58867164e008c646432d86fe01645158fa2839b1e240e64323866e0c8615a81f886170b6402b430985ee3af2183cb8d00ad0b0631a8e62828f308c0068146857700ec7138e53005e3b0215cc6910d1a1a3c6e18cd084bb0e44048400984ba002214dc18b1cd90a5e308831b0c71045e1e981510722045a140c4d9254223ea125c72729d908a69bd8416843f1c6c407801e83bf5a3c50e84c9186505fe242814702521b5a08ec1e72cad03b60c5808481bf024462c830b05ea3e9a042c08501da3ccc1198296810b021407682971e6502168ca80df211a021408e90470d96089c1bc8682823b41c404286631da603b47998e7702da1b4c6cd811d02fe415c246908b0c02234c17d819720ce0a1c812417f81da0bd4799408581da3ccc73b816d0da641c406f908d1f36021417f8ff1208e1b2c114860d06f2487a06fc0ed1e662d84119919520e203b479984f90db2366c73b918d009a3b4c6298287052a409406f908a81db4964033c17f210e019c26e84db03be41c2033cf9b00ce42240769057061a0bcc182908d208e419c306851310b903b610f804300ce42240bf844b01da092c8d485130be903b68388f9b288621e4411860901da39da125ca350de246a45ab847f076a17d210fc06703bf4fac84440678086092c0338f9b03be41c4304817f210e39dca2188791046087c83382f9208e) (ReplayFast.packedGroup 6 0x552083c16d01d5016602c86b2820718340f840eb8426468a070c2f7061e3bea068c2bf010e0bd434440c78f161932045d3711672022a05dc1e503e617f205bc6e700b20c2476140b3894258ea022c7bf05b211a201fc4ad2c7500be48f801508dd0006000818b163e0114017937d01762c2c59283d3075e255c01f8b212cba2984939848f1e8a5004055c04301b21de40af8163047d00be0228b2501762c2c1d6802f01762c2c0008b1f007e2c840c592b724e629847a2820f01b20314087402f816609ac05d8b0b0792000458f803f1642011459287a7031615cc435857d163200bc2368681092244d494a89b125121c5c2628b0716360e8c93c886910c2225c42b80e1070a14a40ed8474805f01145928001163e21ac059826b032a02ec1068b0b007e25544ac818b01a21d0c39b927910d221843fa88570156031c5308497020653d4583838503b605f40bc80ff005e02dc5738a3d0fc1031e05580af008a2c9401f8b2101a21cdc3a18b1700022c7c2be8b1910d6061c2b980b304d602ec58589570316083c2dd853726a626241dc842d160e09e40e98af68157011459280d10e7a1cdc3a18b1700022c7c2be8b1910d6061c2b980b312ae062c063820f0b76031429b81c926a626240a58ed9085a4eec05589b0818f062c05d8b0b00022c7c93c886110ae21a43fa80b304d60114592803f1642298424b80c703b2076c0838af681a30344000803f01d6125c58f80bb16162c840c5927925d6219a083c38529ea2c1a075c20f020e062c05d8b0b00022c7c0ab927910ce23a401f86a7164103460228b2501760eb458540b3800200fc0c580eb21e202cc01f800101d643c40228b2501a202ec5858b1f12ae062c02195d703da034c06a83ad24e615cc2be8e930c8e2c62075c0d1031603ac10780d9021e1294042410f891e043a075c045164a02ec58583ad000200fc5308045164a2c8405d8b0b163e062c93c81d9022d034605d8b0b000200fc5908045164a1e9c05780d1018a298424b80eb03664ad408b41b3815e03440228b25007e2c8406280eb14c2000458f874325fe045a075ca610176000458f8045164a00fc590818b162e075498587430fe5034600080bb041a2c2c01f8b210316034458b90f10d02055c47740d1815e000458f803f1642498c57b8403018a298205dc0d1042a041c05d83d300022c7c0228b2501d6201c1d98b06820f000458f803f091e35cc7a240eb808a2c9405d83d30762000458f937d01a2062c2d590690376041a05dc0d1077e03146318043017636da068c0d100022c7c530820b007e125c0228b2516424b5c57b91d125b64e548e083d3163a15f43978b1929da5002068cb0701d601145928001163e00fc24b880707a60efc12a80d1164503ae000803f092e062c059c4b301090006000834907e63d44000407b81660f4a000c1b307a6011400084d90741000659181b307a62c6400091b501d601ec58b8e49031601145928b0b25c22c8c58d86ff10ca23e461340eb83660f4c0228b25163246d458583af03164b8421981f50b1a2c7203dcb0b007e2c849668a60800306cc1e98045164a00fc59089550316123c25784a114c2592c58b8681019e4b3458593630ae6163458e871902ee224c228844f15ce1fdc665807b11da239c474885f112e23c4000855908ea197c5818419269e2c6c25b80ea836700fc5909361161606cc58c937b095e12847a885e714c106ce26c803f1642073c10281b30d0216dc58b420589b2123c10280c51b21081601f85b71f8d073e9b08f50836701140d984d90dea4d8458581cf04122984257837521b1073e9b08b0b007e2c840c584b88367011459286e11645055e02283ad1649045e9318af6808b0114585803f1642062c5738b231ea2055c36c811700ea2c7c1e989510d322c5c38080d11605055e01f8b2115ce2c8c0228b0b093a045c58f8951162e055ca00804301b21294ab3835108524a1c3cc94cb0d2618b4421844a82af045c58f804506ea1274585803f16423d440c5807507a608ac43488cb0756024c3da8a61092e4adc2e094010ae62c7490b8156822f01147a8837500ea024c01f8b2116161eec937963b022e2982049c3d302a2024a08bc4a10bcd011601f818b1646534c1e085f3239a079458f84970a7e1514042849d16362c64259842923da168410e853125f201141fa410784b20f4a059c15104b900fe05981b3078206cc059895725de4bc40f183d3007e0e9458393230e4a2334177867523a61b2c0838fad0c3627a40f8410781664bbc0f181b325e20f4c01f83a5160e47dc13592d715ee0bbc46691cd163e379c16c8a61031602bc9d392c92bce2c5c347826c807f02cc97881b30e660b6434f818b0cea41ac33388df10ee00fc7d681c51f26302406d8e6f006602448308107082100fe0c5906b022e13641199061082200fc92c8090836706cc59280b30316379c8e692f1163e0f4c9be83b120d216a40ddc5a518de0dc20d9c0b303664abc58f41b3964a02cc16c8a61077e0ecc1e98b07100e124c1ea8b1682d31a3c251864c816702cc5858b1f0f6e2b9c16c8a6112ae062c5918f511b62219447c86350c6e05a458b8493122650042a38573171a06ec3dc81b2837721ac125937c836718dc31a8a2317c60e6436c86fd0e2905a62518b23163e2b9c585940101a2)) (q (ReplayFast.packedGroup 6 0x18ac0f08638831f014c48e401fa24e202c00f4159860e0a7a0a2c01513ed04762e3811d0b9104e632a82d9100a01142ec8b0d059e298a099c2d71e0213e47e9412794160c3c17b8f268207062cb0a40e78a3a0382041c08305390396013916e81472ebc8b6832c804324e42b283b305da004c0108a150f1a547c9d3407b82a204ca025d203009501c677c93a91e59018625792c5095249b421982170896565c3c68a73181610d201fc60d243e332462e86390c4e189403880b900c248fc5ed810314221eac4f78518800b01c4030800107a6001421e803f0a8e03848da8549188e0eac03d403f800a10f401f80a280fb46d41ba403f807e56c4925403f800a10f431480710172183438f84e72c76500431c8071060e18344ce819b06e1001603083d300e20d24002807d2a565004962803f2b521c842fc407d800207ec18383490a8e038450292c510aa1c842a4813f269e31c46478abd183205dc06783cd02b6063c03e8bcc800b01c405c860d000a4f8423c8a04800b0014306921d249655bca0095610c7100163068005280255bc37940058a1e144c00285c502b2039c0728c9c81cf00042a18c8901cb01c40008061024e0f4a038c1a30c1a0dd41e0921d00e20b6431c407183920dd41d9837107d20f042bf86912c7e010c1f386f50c1a48742e7867f0de61b1c36489d101ca0184183807101ce2bfc15c850f0271039e394844b0a1e039a038c6910b4a1d2c0388e5717b1039e5d480e7028907261ba860d078248f20e3c015076d01860308375038e2f6cab892f0838f167c3a3923e80c324c403041c1a6f65002030c3750c1a0184978863880c30844315893306e2018497d9489272e091c01396cc8337066c539914483771a044489292807b00f478041b9855a586a0c9c203032506c621c8a1e83570b649f78016834312940554193819a0daa099ca7b02660afa093c3b1024d060e042898f04b603cc19983171d75060610c919a82eb150c000415f892a46c2070c15f01c2062c0428155895a151a070c15f02aa123c16c8ab30302319c0ba8bc30002062c03e864d0d222fd43458a010c6e0b041958c15255e44e40708c54830305540af869d02eb123c16c82f116e5057e8108155178631f40008c7b0a8631d40af8e4918cd057e5f8926f156505562a3817502be31ec5e1818b0f8630f400089d70d020554633417582be1e3c3c68c7d091e05d43dd80430002150c63a8c7b178628047248c6717e22acc2198d91042e565c60580c506f905d62478bdd2bbe59dc000842922cd057e3df854682ab128404241238a960002089c11306ae41d2037c94f1e12060a033c09f03162bca030c2110396009c8fa4039971a2eec01c806f053a585c152806105b200341ba83710f820fc447581e32bba019c1cb40398c6a01bcb0b82a500c2000c16c86b90cfe110c224838b00721c342c193ef049a395c9598f3e80df01840019259231a08cc308866300222e34037867f0716048c01c85a88247062c2e5406f971a20ec150837506e21f041f888eb03c61a2caee81d105c2571a030c06f0d721ad4030869105b2003409182a52c2e0a7413d82c102aa009c959415587a2029a091c06f0946018422182d9138618dc35c86b50d223f3c0068663054209ec327853880df090c1ba406180061a44b62857e80070b6403086751b3e01d415280db0005018633a8d9f0466000e0c5800280734bc41ba4003860e008c001866300ea555430682d9274e0cd40304003860e055403780030549008e16c800d0355000e03787330d3e18343b480e5004605d4001863b0341000e3b4802302ea1ee43a9831b05b2003400184e70d621a3c04283bd16e5008e30687b90ed203940378a410086008c15d803920ee412c7d090952122102c361812312de057c437908320fa228421e84c10d7644f42a88f18807301bc0218a410ed2183407287330d3e0aec011866711ae237c4508877081641d47ca8ecf208641cc73883fd0d86048c46a84c1007241bc2a8945f204501be28f806e82eb13649e485ec80df49647fd807f0f7201d439982d9001a183415081750d620f5c03786270bf618ec88c83d305be3cb2037c07505b200341e5810300dd05d68c6801105b20034381930306f2577436588cd06e9055618382ab249619fc90e86c90d8a05549d7844b02ca1bc4309837082cb5b1489e4155860e19fc92586f528260dc4ab58375132a204c1ea804300322a4a070d24127f62bfa06ec2c9001e3baa068c68901a20c3407040bf82aa295a038c19303b9019e1708b5b0581012e567945e804f03140338443091a0dc402580bf037e02e4033837525e248dc3c681c126c649640d881b913c207e401392fb180d009e013861506460a72033c37500ce06040df80b902ca012c0dc81c125f6280c06e92ef02e9019e0df80b9009606e40e0818125f605945018a29013601c492c81bb2d5e22b415892f112c6019a0b2c1b903625abc0fc837102ca50020ddc1b9036206fc02581bb03f202e41b880bf13c106ee0c08515008606fc05c809b00e2112a0c0c04b27725abc0c096af0a7206fc025874d13bd06ce18a8f26830f0bf4820417d853a06fc14f4041806a0104725417984d2443a0b1c3b108ad057e26e828282af141410d4155849e071a072c0e528d9045e0208290803b006c00e410f8a1a) (ReplayFast.packedGroup 6 0x23601080c88113008453e406380422a32030c021157900de01084b280570084551402580422ada006c00d004300840218111018a00dc1ba802100860854954808d0112009401580210086468410a918903da198c30a8e5680570b64a698025005633248ce80b9004a018402180210186462440d91be80570094a6980610b52169401582d9235e02340108043234208541ce931b1816185406183b305b200ac878813d03f600dc4b083710a96150c031818d043e30d2046d4d3014602340308582814701843a5408d80c202342b98a0d004a010c01080c313b64622046c02100860854a6992a900c200ac16c91af0b024e32044c2d900c200acb0d899f03422f62030c021236a0dd401b4041808208b2026c0a3139100de030804d0056010c01082d90b5608548d0918907820efc8cb829902164c6c8cd80d301b20354061878d21e246bc09e8089006e09fc1b0896081130134015804305b2121c0dc406180c2009406280890216062c046838e81133d440c58025018a018416c808d209e48fc05140678c2218e2030cf51009a01d456a804300420b640c5800107a6024c09e827f153238149c38869101a018428a86ef1281018603a83d307560c2c026806701721dd403080d080cf01d4033800107a604f413f818b02160eec60e93510659019e026940080c30004015802105b24d34055887c809b010c01081110112010c010844b00ce02240268227042e010c0108433262a49b43c686290c220184acb81150952302c50192591526436c29984d1018a169a044c23300cd01b60a080e080cf019c10b804300424c6c212861480cf01b40338bcd0a920002033c0892c7a2c04937878d2b16019a044c025004201b402180890c1e10cc92a93df04fe0a8c573408981c20094010806d00860b6406180bd173e49bc225878d01122f12036c0430559019e021802106820d140b0812d047d011e21481de8047062c73740178046005c001c3c10006375a011c07500460c1c16c8769008e4ebc0e24047804600149ef80750355005e03a80230f720b6400680170b324fbc9ec80451446077402184aa802f198c1838d9f00ea0b649f780230f720c1c3ac828d008e1a448b891830752110c2248339002d011e3dc802300ea0bbc3ac82d927de4904146804700da03041ba806681831ee40b4406785b2030422095ef0892019c1b280ec81830b6403482ad0886264c076406f94ba263c18b80ea80db0b649f793a7001a5124516838b00d1011e16c831b274e0c1c9e293d90c6e011c2f8868b05da2b2435d8423123220140bd4047860e011c050832708cd011e9ec82d90b464fbc920831b060e2b24036816f0e3a011c03481eb190101b692082d9099e0f6cadc868f00da03b429e899306ca2a6c1ba82c315e5008e18380230a3e010c16c800d060e01d49f7828d023601a4027944903220b6400683072542186488286ed00de030208dc7b9032e1d4c08d81dc832f0b6400683070323288c8b2411b800a01ca085c02100860a4c0884095812a18040cb885880b7016c08d87c6820b0b5c9d440fd860e1efc8b840dfa32a0da2063c795018d035e06f81f704fe0c4417d8fa480570084076402580860444010c02105b22e7c21e81cf036e14c2010c0250cc603f401586cd2496035c0128105018a042c0e380bd0186008425782d91ea22e7c805834f09d651640e840d780420dd2012c02b0d9a1e6407e80210616010cae6819101ae00945f782bd2b1209ec31886110bf50646010837500561e4c3c680210616010c16c8f51052e1a541568249039d00ae015843d039504c62f5862b290900ae0e9828d004203f406283c7020a042c0e38443095e010c0d485a50b5214ac0c8884909d600ac2bc8130835306a406281050216071c00281d18042110c16c85210e1219540e841a9818a041408581c7008606a20e9c0c501fa00840468105018a042c0e380430122062c4a2800083a3110c08980e081fb03f400280211ea201d407e80930dde00847a884af00860b640d1968904fe46dc56c41b780860b42086c16d000103f607e80211ea103f6252810d00420c2c221848f05b203f489a81b70eea0a742b9837500ea07242ae859302a209bc27686551225072623184650bc238920dbc10d073a0f141dd81c90042123c16c8001036e0f4a0e4c3c501fa0434010830b0ae6532c90b85d30f160dd42b984af0002024c0e483a7280107262a58cc081fb00841ba80fc836f062c4898c4506f6306a07ec7330616110c021818b01f906a60c581259a660002086c021095e01d456a848f05b21294636818b18862534649402b82c200aa068c57300020f4c049813d0352164c6454063a65e072201fc035081d00a679b8e372b823cb2010c043087a0084a90802906e2547c3c68535039d00a621e934f039d0086068844305b20494010803f005248fa010c2d9087a0344092934f020a2e7c49c8215088617dc01080e500c613ac0b089ec80430344092810505b2085422184af0b5600a433081b718c6043430a8020824b198c1b8834d069d034616c843d17b604940828663064a07449a782b106e203420e8c4af0a71049621e84af0086548468384af2a3e1e3409241cf895e50020a0c1410001072e25780432802548429a41c995ca333c50c41a3800204f41e940d3817a034c8bc8df68337))) (q (q (ReplayFast.packedGroup 6 0x98c0288fa0808f003401c92591f42016c82e8263008d016e01c80d9001a41dc04280391dae016c82e807f000a3e8484c82af08560c4c8148ff520d60ffc132405b80a23e84186830505e64264835828f2095014692c8038801b00e430792550006110c0428439212a00340d8811d0195003622184390072183c4158003010a16fc83e803900a6424426d852500a203240068c8280a3000c65b968f2bbd00e601c807f1f42013679b8039000a0c5c84c403980863cdc73d905d02d6000200ed077003a4264302805f063205b479b9259008d007602f8035000a41740b8942f06321f543ef85d10c121f2443c93c11f4221b42928f37021e424200cc00500fe42647d0804706260c5c12b906b1e6e09941ff8ff4802f062cb0a80e08007000c1ba8003002e0c1c95796892802006411982a506e201f479d824280334abc0018547000a0e2a001c1190316010c0018a4f060e1a7c14d905520a2417432086e8800700740019135002e0562001c03900860724119913503164634008801300a2334423385f10e5601343e080030e8e249c2ef94132d0a12b41c5967b058e0062026c375007301cc06f4019860e1a7ca748098802f010c00b80650071005e02d8017024206aa00bc3070316417402d90510c020a6c00c84d90d3e00fc43988db002e0a248ab901e802f016c034818b00e6005c026867f15fd016e0c5801900d60acc02d940080d7006408a809f0136499404e80ab0172005c05784430c6a183c920801d01da0314a5b80df1a660ab457583f301a500669ec815500d2031c05680a30f7e08ec0ee800f0032023403592d08147016c29c40998b062c42045c31704fd01c630a8a1480931ed44c84045800a2462015cc47005605d461f402b80020db40388e05228a12d49a784191c9230ec04583d3005601240718c411892581c45b8895299a3114ab080450a0a140c1c5827081170004623808b00e238149a7843d26f5022e2a480e080e3303c702802b176a046c0248c4100020264580820302b604b408f807101462f9c04587f10fda21440668857189231041e9810904d609dc9698c1a819b46044b28c470f1e07b4b2d9388811700045da8b010056303c0ad8e050236012404c82031882028c5f3818b0116123c8d88e491875022e702802b0316022c61d815f01fa3112051c3cd0316033406780ff091e4dec1e98177025e04d441e8851014501c6607800102b62c045da802b015e01c45f38117019f1fc43f688511072028a038c0af025a3124015800104060264702811b009231045da818b019e1fc43f787f511f223944768070819f00ac0c580f901f6033c247808b187504260bb8c0f079a00ac4598109251e033c226893b1875047e0ad811e825b3814071811a823f00ac101813702e6312440188fd100223a43fe88e51c0a0124620818b00e3058c1e982b326f63114623848f00e1046e07080010a92311a08bc2c50325009e013815082270c1c42240d9804e036203fc30700fd02b61838ba681470b1411b40a184ae0d8a04cc2b7005500de06480370109023e8f3902a80fb010c1d9963f06e2092406f82ac803b128c00e401b85ce0ba400d946680b7010c0398249023201a200ec05b023218dc347801d0086066c034407186be0c743c18c26807b059c08b803c80cb24c4018405b860e0592023c1d720ed00c60c58031008e02e421c8443010a01f405640478062011c06c8293000a0c1c74d80650462208443b961528862b02023c03100860364149828d01563be40028fa3008e016c08d8f7c80b73e54725805d000a3e8c494914a808f028c05580b90872110c089864480630a4c0388031000a3e8a018c293060e01c47d085ff0db2010c72580d91df200c41468f890c86011c055811b1efa026404780a11f32016c7ce812d023e1afc21c83f91f2d016e1fd8e4b1efa017477c8031044610147ca805b02750266149804300e2392c0558047051a3e2406c8ef902363df402e86d900620c1c7d08223014604547ca805b07ee04b40a08f99013204ee20883d310de04ec3e34141a7ce17c4664838b284504b67ca83f70db2392c02d8f7d060e3e842ff864304463e7435f812d106a205c11c88471f32080428e8bf4825b3e547258877007d046ea1c83031f1d044e027924121fa2b8c34d407181560a4c06c804300e1016e07589170a022972023c04301b20a4c14680ab073a062c0238113017204540478071060e3e847cf8e4b1f123be47cc8f8d044600c41fd83d3033a06640028fa30bfe1cf40a186690aae235c895887b00b609d413993fd27ea216c92b41138226001429080e080e30014037943902f5011e0c580d90526011c0898e4300e1011e0c5804301b20a4c146830701720454027809d0502011c1e98bc3023614242b58bc70aee09145e4411b8236392c0868ef88237263c74d80330462207c46d810d1e6e0afc3b18f1e808f03640c580430526028c05583071e6a3e7c84a8e790c060bfc0b690491aca17bc7f9400d801a011a010c02103fd01e60108078822b00844264111801a05fa06dc02101b5032e01080ca815b0084056410b804207ba035c02100d503660108c0881ab008453640d38042264a068c0211f9903260108ab0818b003446240c380422ad2060c021124902f601085e481730084a2440ab80424fba051c021274d) (ReplayFast.packedGroup 6 0x6e9b180018112005c5e7800100562f34043814f10ce23a416a802900de006c5e04029ad1239245e24017802e5a22012c2cd17462ff4000802900c6150c5f88bf71c922fca004c30724b20094004817c804b01d403440098012052c26c9259032a0c1c0018b8b005a44240128043037e00ec20780b710f20efc3f5832d1ea2057405a402da4b2017ca4f86fb070e00b403f89c8805b06141f782110f1a09dc13e8070801349640018077153e503c0a29109004a070c1df8009065a13bc09c401b8d02449a00cc00300222eba001c019060e10e4221860f088e01340c58085001a000c0158d2b04660a6c7c890531fce01cc30180a1010d000e307818b00be00b400180191bae0ecc119921d00920cb2001c04709b200cc183801b054a01f402a8045003210e4221860f088e00dc415924f0a22012c3ba8111000651e47a881e91dc60352001c3f31b9617a400140378032111c183801b054a01f421c844300b23d441f983ed07d6372c3c6878f03ca079c29a848b0007000c01b404780360c1c19f4033860e006c152920b0032318c221830700360a9402a860f0452011421c8033008e20ac2888149009644540a3853100f200da023c0bf0d2e0ac403c4033a57e145402b401b803210e4221860f0cc6006c027910903120ac498b81c101b5006e331801b016251b406b401b8cc60c1c0234019888603b411980050872110c00c80d90036019405380db0562070200dd3d90033006c029801b1056110c21c80050c1e08cc183829f2cd61444025801900ce3d3c040401b888e110c21c80050c1e0134119801b060e0a7c152818b046600141838439088e0034005898f1e5e05ec10385ff13f23e0c030401b860e0a9414f806d1056006c0068a770bfe01ac0798ebb1da23b142ad80330142095c0c78b2d0b3901ae1a5806b031e012a00dc06d10560c1c07b80f51c5212647178e2b05621a84292801a80db38c40c1406b9c3e39cc72d89431ce901867ce81a71df1016614d810d04fd012631380bb02610096535805915c1008604387ad03fa1b8c1d881a30801007600b86f500f5005e00b80250b8a305c0108017088600740028102803b0074070404589120a82012d36306ea008600e927b01261eec0c08f50803b56a47a895a901c602cc01581bd01864b3403540178f7649ec8da963b16d622bc89c857303c6005c01086190ed21bdc3658f0b00390086b1d927b02a222bc2b98b6b236a010c18383d3031600ac0708021000200940228ba5003900960c5802506b20d6a022c085073a15cc71b80f302e2557c98680bc802f0114b1d927b02a2005a022d63b24f60544457857316d646d47a8801d01c2024c0ab8044803b038400083d3027e062c015839f0a9200740308c370091011eb0b80468043166403640038006008203cc00300f1021e0018bca8107000c35440818006032a03fc003021501f60018b5480ef000c5ed407380062b62037c00301a101ae001876480d3000c91f40678006032202fc003127101760018cc880b7000c59b404d8006487a016c0030c7100a60018bfa803b000c64c401b80063212009c3170015004600e80110d2e0a1c149918d052a004c00d9615001600a41bb90a301c100a6923830f1e5a3ac44188f1e80235854073801d060e18440148083002245d41dc81a28053002c0088315231a004c00e80dd00fe09ac14390611fd247fc1fb914b10de21e43e48029005a444c7df80e10c76419402688bd2089013630886292b6d00b600586dd00fe1cd439c8221062a198c7669195004636342ff865d0cfa1774310819f128a1eca014c0030016452c43988db10ea238c43788250f92465418a80231b1a17fc5b386670bae176c31f863d0dd61eb449c806705d618a418f9045048252548bb92ed0dfe0402008c00b00fe17fc8c6802d0022007406e8663060e0b6c8ca8f2d1c6e3ac4788963900ba21bc43c887510e61f243ef87eb11c6236c00f8f1f050e02448aa91b90e7e175c2ed863b0c823cc40268029010202d40d2805b11e61364ab48ac680b7000c8ca8e370a86019c9e08629208901367988eb1001603cc074825b087a230482286eb292a1eb40dd401fac7221cc46d88790fd621bc89585ff23be45848f493d3196203bc99c401da32a002c00e8389024e0a4c14383f70c0a01fc7fd89852c7221bc43c887322561fac46d804d1c6e3c9c78f8d7b044a1b048ef916123d24f4c65891bb0cfa03bc00f404d860639ac6c380952039002e0218e7d0006002cb0a804d1f462ebc0bd907900ee4ea4037862b0d5e18e2026c00b20f2369c15f8611232a39f49658ed9003658e404a8879205658543fd87eb050e05b4194906c8037003403f82950d2d002e119844705ba2ebc7d18307009a110c042800b00ca3b62005c3071f463a6c16e817b1cfa0afc079805b00de002c00d8377070e023a02dd55d0f0a4f2c4108007027a1f7457d405197aa00e2023c075022900d652e8917081e00d443a85db290100e6198801a806f000c01b40358c024544208401da082061c0d980868033051c0958110801f08bc0bc885305f2021a006c00d008639ea006c00d0072011c21e907d003a014482e80d91dae003483b8047087a41f400e805120ba00e403f8fa12a0e21e400290990fd6095c7fa803500320994814812928724f4c007949880a3)) (q (ReplayFast.packedGroup 4 0x62c16e400b801604ca012c323004900b60058f048057002c4e04029854e194a011c00b139d00868d58024803f002c7ca401d8016392a00bc00b1f21004e0058f88801f002c7cc400d854e0a12005c307000200340058043045e004c1568017065900360c58001001608bc006800501b2003c00e829f00ba19ac1ba811307ce0ecc1a982b5038d00760058043045e054a006c0050016010c117817b04c206ba005c003001a0014006800b045e000400e8043045e029416e82610045007609480e501050036005822f031600744e4400b8016003402f86fa801b002c183822f004200145c583310086062c006801f032a06fc0e180011c4e2f5c72b891714ba010439e8875006a22fc091858a8043002c017800b002a4c5c183822f038605f400e8096803f00bc005401d808608bc00082ad002f1834026400b851e002c032801c8027010c010400b845e010c01e801d005204140058261002e00aa005c30705b6010c117800d0026002c4c78eb1003e03ac78f8387007100ae021822f131e094c0da8234805308bc0c58ac0803b0074021822f020a099c1308bae8043098412f829a803b08bc0d6808b2d81006e06c81cc802f0c1c0284011800a000c92c801080035a1c5e48017179a006c000859b0b1a0f4c0448021179d000600093610039) (q (ReplayFast.packedGroup 3 0x5347d58f4301820b4c02d400580860012003c00303160062002c18b000a49640018f51002d00160c581250007010c00880070006001401381cc800b001c00186d106e9000e003801b03160dd41d9800700be527c02e83e7077e136400a8003060e00145c5801d003e00fc437887b1142071ca5b8371123e05340959145005618a401088c309020034236800f27fa004a003c007000a000c00580e0800f00140198375077e136400280030a3a00c40018307000a2e2c1ba83b322ea32ec72c803f10f21fac30f817b07ce0efc01e829f004603c411e945b000e00b44df9429005202a4083802506e100460c580108067) (ReplayFast.packedGroup 1 0x86000c00280011bae01a2000c007000600240178007002a000c00283f3001249641968001123e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30905 : (runProg 6 (evenMask 217) (s30905,get4 s30905 0) p30905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h26 h38 h44 h76 h84 h86 h88 h90 h100 h102 h108 h116 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3436,Z7333,(R u1 Z3 1)⟩,⟨(R u15 Z762 15),(R (R Z4594 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5491,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),Z6623,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z163 u36 36),Z3647,(R Z7539 u88 88),(R Z163 u36 36)⟩,⟨Z1065,(R Z4778 u84 84),Z1065,Z1065⟩,⟨Z2016,(R (R Z5802 u38 38) u102 102),Z2016,Z2016⟩,⟨(R u63 Z2814 63),Z6807,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z379,Z3866,Z379,Z379⟩,⟨(R u26 Z1297 26),(R Z4980 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2156,Z6050,Z2156,Z2156⟩,⟨(R u63 Z3025 63),Z7043,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4158,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1469,(R (R (R Z5163 u38 38) u102 102) u124 124),Z1469,Z1469⟩,⟨Z2364,Z6343,Z2364,Z2364⟩,⟨(R u63 Z3239 63),Z7176,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R Z7400 u88 88),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4636,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1787 u36 36),Z5659,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2609 49),Z6718,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3697,Z7577,(R u65 Z227 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z4847 u124 124),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u100 Z2061 100),Z5818,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2875,Z6854,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z420 1),(R Z3976 u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1343,(R (R (R Z5026 u38 38) u76 76) u102 102),Z1343,Z1343⟩,⟨(R Z2188 u108 108),Z6118,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3152 127),Z7071,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z689,(R (R (R Z4220 u38 38) u84 84) u102 102),Z689,Z689⟩,⟨Z1503,(R Z5211 u84 84),Z1503,Z1503⟩,⟨(R Z2395 u102 102),(R Z6387 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3263 127),(R Z7213 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,(R Z7490 u88 88),(R u1 Z45 1)⟩,⟨Z943,(R Z4704 u124 124),Z943,Z943⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5720 u38 38) u102 102),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u49 Z2706 49),Z6742,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z284,Z3756,Z7633,Z284⟩,⟨Z1181,Z4885,Z1181,Z1181⟩,⟨Z2108,(R Z5848 u124 124),Z2108,Z2108⟩,⟨(R u49 Z2921 49),Z6907,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4044 u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1389,(R Z5053 u76 76),Z1389,Z1389⟩,⟨(R u44 Z2249 44),Z6174,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3196,Z7098,Z3196,Z3196⟩⟩,⟨⟨Z715,Z4444,Z715,Z715⟩,⟨(R u86 Z1541 86),(R (R (R Z5277 u38 38) u84 84) u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2478,Z6487,Z2478,Z2478⟩,⟨(R u127 Z3299 127),Z7234,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R Z7512 u88 88),(R u1 Z104 1)⟩,⟨Z982,(R (R (R Z4742 u38 38) u76 76) u102 102),Z982,Z982⟩,⟨Z1917,Z5749,Z1917,Z1917⟩,⟨(R Z2774 u38 38),Z6772,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3817,Z7696,(R u79 Z344 79)⟩,⟨Z1274,(R (R Z4922 u76 76) u84 84),Z1274,Z1274⟩,⟨(R u44 Z2140 44),(R Z5975 u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2977,Z6972,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z555 79),(R Z4098 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1410 26),Z5135,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2328,Z6227,Z2328,Z2328⟩,⟨Z3217,Z7126,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z741 15),Z4502,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1629,Z5432,Z1629,Z1629⟩,⟨(R u113 Z2526 113),Z6555,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,Z7292,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3454,Z7341,(R u1 Z9 1)⟩,⟨(R u15 Z766 15),(R (R Z4602 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5503,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2551 49),Z6647,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3663,(R Z7548 u88 88),(R u100 Z174 100)⟩,⟨(R u86 Z1108 86),Z4800,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2027,(R (R Z5806 u38 38) u102 102),Z2027,Z2027⟩,⟨(R u63 Z2826 63),Z6819,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z392,Z3875,Z392,Z392⟩,⟨(R u26 Z1301 26),(R (R Z5000 u76 76) u124 124),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2170,Z6063,Z2170,Z2170⟩,⟨(R u127 Z3062 127),Z7047,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4170,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1479,Z5172,Z1479,Z1479⟩,⟨Z2371,(R Z6350 u88 88),Z2371,Z2371⟩,⟨(R u63 Z3247 63),(R Z7188 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R Z7409 u88 88),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4648,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1796 100),(R (R Z5673 u38 38) u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6722,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u65 Z238 65),Z3704,Z7587,(R u65 Z238 65)⟩,⟨Z1130,Z4855,Z1130,Z1130⟩,⟨Z2065,Z5823,Z2065,Z2065⟩,⟨Z2883,Z6872,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z440 65),Z4002,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R Z5032 u76 76),Z1362,Z1362⟩,⟨(R u44 Z2197 44),Z6127,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3163 127),(R Z7083 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z694,(R (R Z4248 u84 84) u124 124),Z694,Z694⟩,⟨Z1510,(R Z5219 u84 84),Z1510,Z1510⟩,⟨(R Z2400 u102 102),(R Z6398 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3267 63),Z7217,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3564,(R Z7497 u88 88),(R u65 Z65 65)⟩,⟨(R Z964 u84 84),(R Z4714 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5724 u38 38) u102 102),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u113 Z2731 113),Z6748,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3761,Z7641,(R Z295 u102 102)⟩,⟨Z1190,Z4891,Z1190,Z1190⟩,⟨Z2113,(R Z5858 u124 124),Z2113,Z2113⟩,⟨(R u113 Z2946 113),(R Z6946 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z492,(R Z4064 u76 76),Z492,Z492⟩,⟨Z1394,(R Z5062 u84 84),Z1394,Z1394⟩,⟨(R u44 Z2258 44),Z6186,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3200,Z7106,Z3200,Z3200⟩⟩,⟨⟨Z719,Z4458,Z719,Z719⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5281 u38 38) u84 84) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2502 u108 108),Z6499,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3318,Z7244,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,(R Z7518 u88 88),(R u65 Z118 65)⟩,⟨(R Z995 u52 52),(R Z4748 u76 76),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R Z1922 u102 102),(R (R Z5790 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6791,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z354,Z3829,Z7729,Z354⟩,⟨(R Z1283 u90 90),(R (R Z4930 u76 76) u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2144,Z5995,Z2144,Z2144⟩,⟨(R u26 Z2984 26),Z6990,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4108 u76 76),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1414,Z5141,Z1414,Z1414⟩,⟨Z2342,Z6255,Z2342,Z2342⟩,⟨Z3222,Z7135,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z745 79),Z4512,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1645,Z5457,Z1645,Z1645⟩,⟨(R u113 Z2530 113),Z6567,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3378,(R Z7309 u88 88),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,Z7360,(R u65 Z20 65)⟩,⟨(R u79 Z787 79),(R (R Z4610 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1737 u38 38),Z5605,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6694,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R u1 Z195 1),Z3680,(R Z7555 u88 88),(R u1 Z195 1)⟩,⟨(R u86 Z1112 86),Z4807,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2038,(R (R Z5810 u38 38) u102 102),Z2038,Z2038⟩,⟨(R u127 Z2841 127),Z6828,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z402 u88 88),Z3880,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1305 26),(R Z5008 u76 76),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2180,Z6087,Z2180,Z2180⟩,⟨(R u44 Z3083 44),(R Z7054 u88 88),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4184 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1491,Z5178,Z1491,Z1491⟩,⟨Z2378,(R Z6359 u88 88),Z2378,Z2378⟩,⟨(R u127 Z3252 127),(R Z7203 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,Z7416,(R u1 Z37 1)⟩,⟨(R Z887 u22 22),(R Z4668 u124 124),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u100 Z1800 100),(R (R Z5679 u38 38) u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2635 113),Z6730,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3729,Z7604,(R Z268 u22 22)⟩,⟨Z1153,(R (R Z4868 u38 38) u102 102),Z1153,Z1153⟩,⟨(R u100 Z2075 100),Z5827,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u116 Z2891 116),(R Z6887 u88 88),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u65 Z449 65),Z4018,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,(R (R Z5040 u76 76) u124 124),Z1369,Z1369⟩,⟨(R Z2237 u108 108),Z6139,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3175,(R Z7087 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z702,(R (R Z4336 u38 38) u102 102),Z702,Z702⟩,⟨(R u26 Z1519 26),(R Z5247 u84 84),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6410,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),Z7223,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R Z7502 u88 88),(R u65 Z69 65)⟩,⟨Z969,(R Z4724 u124 124),Z969,Z969⟩,⟨Z1886,Z5734,Z1886,Z1886⟩,⟨(R u113 Z2739 113),Z6753,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3765,Z7650,(R u15 Z320 15)⟩,⟨Z1200,(R Z4901 u124 124),Z1200,Z1200⟩,⟨Z2122,(R Z5869 u124 124),Z2122,Z2122⟩,⟨(R u113 Z2955 113),(R Z6950 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4076 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1398 26),Z5090,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2295,Z6199,Z2295,Z2295⟩,⟨Z3209,Z7112,Z3209,Z3209⟩⟩,⟨⟨Z723,Z4468,Z723,Z723⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5294 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2509 49),Z6527,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,Z7255,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,(R Z7524 u88 88),(R u65 Z129 65)⟩,⟨(R Z1045 u22 22),Z4761,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1993,(R (R (R Z5794 u38 38) u102 102) u124 124),Z1993,Z1993⟩,⟨(R u86 Z2788 86),(R Z6796 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z365,Z3847,Z7757,Z365⟩,⟨(R u26 Z1289 26),(R (R (R Z4935 u76 76) u84 84) u124 124),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u44 Z2148 44),Z6015,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3012 u124 124),Z7021,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4122 u84 84),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z5146 u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2347,Z6306,Z2347,Z2347⟩,⟨Z3226,Z7157,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z750 79),Z4530,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1656 u88 88),(R Z5462 u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2534 113),Z6587,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3394,(R Z7313 u88 88),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,Z7387,(R u65 Z24 65)⟩,⟨(R u79 Z794 79),(R (R Z4618 u38 38) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1765,(R (R (R Z5623 u38 38) u102 102) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2575 113),Z6711,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3689,(R Z7566 u88 88),(R u1 Z213 1)⟩,⟨(R u86 Z1122 86),Z4827,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5814 u38 38) u102 102) u124 124),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2850 127),Z6838,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z406,Z3885,Z406,Z406⟩,⟨(R u26 Z1311 26),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2184 u108 108),Z6102,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3127 63),Z7062,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z678,(R Z4202 u84 84),Z678,Z678⟩,⟨Z1497,Z5189,Z1497,Z1497⟩,⟨Z2386,(R Z6370 u88 88),Z2386,Z2386⟩,⟨(R u127 Z3257 127),(R Z7207 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3536,Z7433,(R u1 Z41 1)⟩,⟨Z924,(R Z4686 u124 124),Z924,Z924⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5704,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u124 124),Z6735,(R (R u116 (R Z2695 u84 84) 116) u124 124),(R (R u116 (R Z2695 u84 84) 116) u124 124)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3739,Z7622,(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1176 u88 88),(R (R Z4872 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2096,(R Z5841 u124 124),Z2096,Z2096⟩,⟨(R u116 Z2902 116),Z6900,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z460,Z4034,Z460,Z460⟩,⟨Z1376,(R (R Z5045 u76 76) u124 124),Z1376,Z1376⟩,⟨(R u44 Z2243 44),Z6155,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3188,(R Z7094 u88 88),Z3188,Z3188⟩⟩,⟨⟨Z708,Z4426,Z708,Z708⟩,⟨(R u86 Z1534 86),(R Z5262 u84 84),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6434,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),Z7228,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z88,Z3591,(R Z7506 u88 88),Z88⟩,⟨Z975,(R (R Z4734 u76 76) u84 84),Z975,Z975⟩,⟨(R Z1896 u38 38),Z5740,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2750,Z6763,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z335 79),Z3811,Z7672,(R u79 Z335 79)⟩,⟨(R Z1205 u22 22),(R Z4914 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2136,Z5959,Z2136,Z2136⟩,⟨Z2965,(R Z6958 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z512,(R (R (R Z4087 u38 38) u76 76) u102 102),Z512,Z512⟩,⟨(R u26 Z1406 26),(R (R Z5118 u38 38) u102 102),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2318,Z6211,Z2318,Z2318⟩,⟨Z3213,Z7120,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z731 15),Z4482,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1606,(R Z5299 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2515 49),Z6539,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3353,Z7277,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z147,Z3641,(R Z7530 u88 88),Z147⟩,⟨(R u86 Z1052 86),(R Z4771 u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2006,(R (R Z5798 u38 38) u102 102),Z2006,Z2006⟩,⟨(R Z2800 u102 102),(R Z6802 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z374,Z3860,Z7839,Z374⟩,⟨(R u26 Z1293 26),(R Z4960 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u44 Z2152 44),Z6031,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3016 u90 90),(R Z7039 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z630 15),Z4144,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1452,(R (R Z5159 u38 38) u102 102),Z1452,Z1452⟩,⟨Z2355,Z6318,Z2355,Z2355⟩,⟨(R u63 Z3234 63),Z7169,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4546 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5477 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),Z6607,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,Z7320,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,Z7335,(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R (R Z4596 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5495,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2548 49),Z6626,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z164 u36 36),Z3649,(R Z7544 u88 88),(R Z164 u36 36)⟩,⟨Z1069,(R Z4780 u84 84),Z1069,Z1069⟩,⟨Z2019,(R (R Z5803 u38 38) u102 102),Z2019,Z2019⟩,⟨(R u63 Z2815 63),Z6816,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z380,Z3868,Z380,Z380⟩,⟨(R u26 Z1298 26),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2167,Z6054,Z2167,Z2167⟩,⟨(R u127 Z3056 127),Z7044,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4164,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1470,(R (R Z5164 u38 38) u102 102),Z1470,Z1470⟩,⟨Z2367,Z6346,Z2367,Z2367⟩,⟨(R u63 Z3241 63),Z7178,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,(R Z7401 u88 88),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4638,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1788 u36 36),Z5660,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2610 49),Z6719,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3699,Z7581,(R u65 Z232 65)⟩,⟨(R u86 Z1127 86),(R (R Z4850 u38 38) u102 102),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u100 Z2062 100),Z5819,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2880 u52 52),Z6865,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u1 Z426 1),Z3978,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1355,(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),Z1355,Z1355⟩,⟨Z2189,Z6122,Z2189,Z2189⟩,⟨(R u127 Z3153 127),Z7080,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z690,(R Z4232 u84 84),Z690,Z690⟩,⟨Z1504,(R (R (R Z5213 u38 38) u84 84) u102 102),Z1504,Z1504⟩,⟨(R Z2396 u102 102),(R Z6394 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3264,(R Z7214 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3546,(R Z7491 u88 88),(R u65 Z62 65)⟩,⟨Z960,Z4706,Z960,Z960⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5721 u38 38) u102 102),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u49 Z2707 49),Z6744,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3758,Z7634,(R u86 Z285 86)⟩,⟨Z1187,Z4886,Z1187,Z1187⟩,⟨Z2109,Z5849,Z2109,Z2109⟩,⟨(R u49 Z2932 49),Z6916,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u26 Z476 26),Z4046,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1390,(R (R Z5054 u76 76) u124 124),Z1390,Z1390⟩,⟨(R u44 Z2252 44),(R Z6178 u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3197,Z7100,Z3197,Z3197⟩⟩,⟨⟨Z716,Z4450,Z716,Z716⟩,⟨Z1542,(R (R (R Z5278 u38 38) u84 84) u102 102),Z1542,Z1542⟩,⟨Z2494,Z6490,Z2494,Z2494⟩,⟨(R u127 Z3300 127),Z7236,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R Z7513 u88 88),(R u65 Z115 65)⟩,⟨Z984,(R Z4744 u76 76),Z984,Z984⟩,⟨(R Z1918 u102 102),(R Z5750 u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2775 u22 22),Z6775,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z346 79),Z3823,Z7716,(R u79 Z346 79)⟩,⟨Z1277,(R (R Z4924 u76 76) u84 84),Z1277,Z1277⟩,⟨Z2141,Z5982,Z2141,Z2141⟩,⟨(R u26 Z2978 26),Z6975,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4100 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1411,Z5137,Z1411,Z1411⟩,⟨Z2329,Z6230,Z2329,Z2329⟩,⟨Z3218,Z7127,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z742 79),(R Z4506 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1630,Z5440,Z1630,Z1630⟩,⟨(R u113 Z2527 113),Z6562,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3373,Z7305,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3455,Z7342,(R u1 Z12 1)⟩,⟨(R u15 Z767 15),(R (R Z4604 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5504 u124 124),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6659,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R u100 Z180 100),Z3665,(R Z7550 u88 88),(R u100 Z180 100)⟩,⟨(R u86 Z1109 86),Z4802,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2028,(R (R Z5807 u38 38) u102 102),Z2028,Z2028⟩,⟨(R u127 Z2834 127),Z6821,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z394,Z3876,Z394,Z394⟩,⟨(R u26 Z1302 26),(R (R (R Z5003 u38 38) u76 76) u102 102),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2171,Z6067,Z2171,Z2171⟩,⟨(R u127 Z3063 127),Z7049,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4174,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1480,Z5175,Z1480,Z1480⟩,⟨(R Z2374 u38 38),(R Z6354 u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3248 127),Z7190,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R Z7410 u88 88),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4652,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1797 100),(R (R Z5676 u38 38) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6725,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3706,Z7595,(R u65 Z239 65)⟩,⟨Z1141,Z4856,Z1141,Z1141⟩,⟨Z2066,Z5824,Z2066,Z2066⟩,⟨(R Z2884 u52 52),Z6873,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u65 Z441 65),Z4006,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1363,(R (R Z5034 u76 76) u124 124),Z1363,Z1363⟩,⟨Z2229,Z6130,Z2229,Z2229⟩,⟨(R u127 Z3164 127),(R Z7084 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z695,(R Z4250 u84 84),Z695,Z695⟩,⟨(R u26 Z1512 26),(R (R Z5220 u84 84) u124 124),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2401,(R Z6399 u88 88),Z2401,Z2401⟩,⟨(R u63 Z3268 63),Z7218,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R Z7499 u88 88),(R u65 Z66 65)⟩,⟨(R Z965 u84 84),(R Z4716 u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5726,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u113 Z2732 113),(R Z6750 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z300,Z3762,Z7642,Z300⟩,⟨Z1191,(R Z4892 u124 124),Z1191,Z1191⟩,⟨Z2115,Z5859,Z2115,Z2115⟩,⟨(R u113 Z2947 113),(R Z6947 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z503,(R Z4070 u76 76),Z503,Z503⟩,⟨(R u26 Z1395 26),(R (R (R Z5064 u38 38) u84 84) u102 102),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u44 Z2261 44),Z6190,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3201,Z7107,Z3201,Z3201⟩⟩,⟨⟨Z720,Z4460,Z720,Z720⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5282 u38 38) u84 84) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2503 u108 108),Z6507,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3320,Z7247,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R Z7520 u88 88),(R u65 Z126 65)⟩,⟨Z1023,(R (R Z4749 u76 76) u124 124),Z1023,Z1023⟩,⟨Z1923,(R (R Z5791 u38 38) u102 102),Z1923,Z1923⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6793 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z356,Z3830,Z7732,Z356⟩,⟨(R Z1285 u90 90),(R (R Z4932 u76 76) u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2145,Z5999,Z2145,Z2145⟩,⟨Z2986,Z6991,Z2986,Z2986⟩⟩,⟨⟨Z579,(R (R Z4114 u76 76) u124 124),Z579,Z579⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5142,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2343,(R Z6294 u88 88),Z2343,Z2343⟩,⟨Z3223,Z7136,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4518 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1653 u88 88),Z5458,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2531 113),Z6571,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3380,(R Z7310 u88 88),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,Z7361,(R u65 Z21 65)⟩,⟨(R u79 Z788 79),(R (R Z4612 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1752 100),(R Z5606 u124 124),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2572 113),Z6695,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3682,(R Z7556 u88 88),(R u1 Z199 1)⟩,⟨(R u86 Z1119 86),Z4809,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2039,(R (R Z5811 u38 38) u102 102),Z2039,Z2039⟩,⟨(R u127 Z2846 127),Z6832,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z403 u88 88),Z3881,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1306 26),(R Z5009 u76 76),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2181,Z6095,Z2181,Z2181⟩,⟨(R u44 Z3087 44),Z7056,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z669,Z4186,Z669,Z669⟩,⟨Z1494,Z5179,Z1494,Z1494⟩,⟨Z2380,(R Z6362 u88 88),Z2380,Z2380⟩,⟨(R u127 Z3253 127),(R Z7204 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,Z7421,(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4672,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1808,Z5690,Z1808,Z1808⟩,⟨(R u113 Z2636 113),Z6731,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3733,Z7616,(R (R Z270 u22 22) u38 38)⟩,⟨Z1154,(R (R Z4869 u38 38) u102 102),Z1154,Z1154⟩,⟨(R Z2080 u102 102),Z5828,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u116 Z2896 116),Z6890,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4022,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,(R Z5041 u76 76),Z1370,Z1370⟩,⟨(R Z2238 u108 108),Z6143,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3177,(R Z7088 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z703,(R Z4364 u124 124),Z703,Z703⟩,⟨(R u86 Z1528 86),(R (R (R Z5249 u38 38) u84 84) u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6411,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),Z7225,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,(R Z7503 u88 88),(R u65 Z70 65)⟩,⟨Z971,Z4728,Z971,Z971⟩,⟨(R Z1892 u38 38),Z5735,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2743 113),Z6754,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3773,Z7651,(R u79 Z328 79)⟩,⟨Z1201,(R (R Z4904 u76 76) u84 84),Z1201,Z1201⟩,⟨Z2133,(R Z5871 u124 124),Z2133,Z2133⟩,⟨(R u113 Z2956 113),(R Z6952 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4078 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1399,Z5091,Z1399,Z1399⟩,⟨Z2300,Z6202,Z2300,Z2300⟩,⟨Z3210,Z7117,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z726 15),Z4470,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5295 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2510 49),Z6534,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3327,Z7256,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R Z7525 u88 88),(R u65 Z130 65)⟩,⟨(R Z1046 u22 22),(R Z4766 u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2001,(R (R Z5795 u38 38) u102 102),Z2001,Z2001⟩,⟨(R u86 Z2792 86),(R Z6797 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z366,Z3848,Z7758,Z366⟩,⟨(R u26 Z1290 26),(R (R Z4936 u76 76) u84 84),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u44 Z2149 44),Z6022,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R Z3013 u90 90) u124 124),Z7032,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z586,Z4138,Z586,Z586⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5147,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2348,Z6310,Z2348,Z2348⟩,⟨Z3227,Z7159,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z751 79),Z4534,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1657 u88 88),(R (R Z5473 u38 38) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2535 113),Z6595,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,(R Z7316 u88 88),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,Z7397,(R u65 Z25 65)⟩,⟨(R Z810 u76 76),(R (R Z4620 u38 38) u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1782,(R (R Z5654 u38 38) u102 102),Z1782,Z1782⟩,⟨(R u113 Z2576 113),Z6713,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3690,Z7567,(R u65 Z221 65)⟩,⟨(R (R u86 Z1123 86) u88 88),Z4835,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5815 u38 38) u102 102),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2852 127),Z6842,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3886,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1313 26),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2185 u108 108),Z6103,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3128 63),Z7066,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z682,(R Z4206 u84 84),Z682,Z682⟩,⟨Z1499,(R Z5192 u124 124),Z1499,Z1499⟩,⟨Z2387,(R Z6373 u88 88),Z2387,Z2387⟩,⟨(R u127 Z3259 127),(R Z7208 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3538,Z7451,(R u1 Z42 1)⟩,⟨Z938,(R Z4688 u124 124),Z938,Z938⟩,⟨(R u100 Z1848 100),(R (R Z5717 u38 38) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2700,Z6736,Z2700,Z2700⟩⟩,⟨⟨Z275,Z3742,Z7628,Z275⟩,⟨(R Z1177 u88 88),(R (R Z4873 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2104,Z5842,Z2104,Z2104⟩,⟨(R Z2909 u88 88),(R Z6903 u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u26 Z465 26),Z4036,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1381,(R Z5046 u76 76),Z1381,Z1381⟩,⟨(R u44 Z2245 44),Z6162,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3191,Z7095,Z3191,Z3191⟩⟩,⟨⟨Z709,(R (R Z4434 u38 38) u102 102),Z709,Z709⟩,⟨(R u86 Z1535 86),(R Z5265 u84 84),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6450,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),Z7229,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3595,(R Z7508 u88 88),(R u1 Z90 1)⟩,⟨Z976,(R Z4736 u76 76),Z976,Z976⟩,⟨Z1897,(R Z5741 u124 124),Z1897,Z1897⟩,⟨Z2753,(R Z6765 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z340 79),Z3813,Z7677,(R u79 Z340 79)⟩,⟨Z1235,(R Z4915 u76 76),Z1235,Z1235⟩,⟨(R u44 Z2137 44),Z5962,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2966,Z6959,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1407 26),Z5127,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2319,Z6218,Z2319,Z2319⟩,⟨Z3214,Z7121,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z732 15),Z4488,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1617,(R (R Z5308 u84 84) u124 124),Z1617,Z1617⟩,⟨(R u49 Z2518 49),Z6543,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3355,Z7279,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z153,Z3642,(R Z7532 u88 88),Z153⟩,⟨(R u86 Z1053 86),(R Z4773 u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2007,(R (R Z5799 u38 38) u102 102),Z2007,Z2007⟩,⟨Z2806,(R Z6804 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z376,Z3861,Z376,Z376⟩,⟨(R u26 Z1294 26),(R Z4962 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2153,Z6034,Z2153,Z2153⟩,⟨(R (R Z3017 u90 90) u124 124),Z7040,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z631 15),Z4146,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1464,(R (R Z5160 u38 38) u102 102),Z1464,Z1464⟩,⟨Z2358,Z6323,Z2358,Z2358⟩,⟨(R u63 Z3235 63),Z7172,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4550,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5478 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2540 113),Z6614,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,Z7321,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,Z7336,(R u1 Z5 1)⟩,⟨(R u15 Z764 15),(R (R Z4598 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5496,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),Z6631,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3651,(R Z7545 u88 88),(R Z165 u36 36)⟩,⟨Z1075,(R Z4781 u84 84),Z1075,Z1075⟩,⟨Z2024,(R (R Z5804 u38 38) u102 102),Z2024,Z2024⟩,⟨(R u63 Z2821 63),Z6817,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z383,Z3873,Z383,Z383⟩,⟨(R u26 Z1299 26),(R (R Z4989 u76 76) u124 124),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2168,Z6059,Z2168,Z2168⟩,⟨(R u127 Z3057 127),Z7045,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4166,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1471,Z5167,Z1471,Z1471⟩,⟨(R Z2369 u38 38),Z6347,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3242 63),Z7181,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R Z7404 u88 88),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4644 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1789 u36 36),(R Z5661 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6720,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3701,Z7584,(R u65 Z233 65)⟩,⟨(R (R u86 Z1128 86) u88 88),Z4852,(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨(R u100 Z2063 100),Z5820,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R Z2881 u52 52),Z6867,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3982 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1356,Z1356⟩,⟨(R u44 Z2191 44),Z6125,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3154 127),Z7081,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z691,(R Z4234 u84 84),Z691,Z691⟩,⟨(R u26 Z1506 26),(R Z5215 u84 84),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2398 u102 102),(R Z6395 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3265 63),Z7215,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3547,(R Z7493 u88 88),(R u65 Z63 65)⟩,⟨Z961,Z4708,Z961,Z961⟩,⟨(R u100 Z1857 100),(R (R Z5722 u38 38) u102 102),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2719 49),Z6746,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3759,Z7636,(R u86 Z287 86)⟩,⟨Z1188,(R Z4887 u124 124),Z1188,Z1188⟩,⟨Z2110,Z5853,Z2110,Z2110⟩,⟨(R u113 Z2940 113),(R Z6918 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4050 u76 76),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1392,(R (R Z5056 u76 76) u124 124),Z1392,Z1392⟩,⟨(R u44 Z2254 44),(R Z6179 u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3198,Z7101,Z3198,Z3198⟩⟩,⟨⟨Z717,Z4454,Z717,Z717⟩,⟨(R u86 Z1546 86),(R (R (R Z5279 u38 38) u84 84) u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2495,Z6494,Z2495,Z2495⟩,⟨(R Z3316 u124 124),Z7237,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R Z7514 u88 88),(R u65 Z116 65)⟩,⟨Z987,(R Z4745 u76 76),Z987,Z987⟩,⟨(R Z1919 u102 102),Z5751,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6777,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z349,Z3826,Z7717,Z349⟩,⟨Z1280,(R (R Z4926 u76 76) u84 84),Z1280,Z1280⟩,⟨Z2142,Z5990,Z2142,Z2142⟩,⟨(R u26 Z2981 26),Z6981,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4104 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1412,(R (R Z5139 u38 38) u102 102),Z1412,Z1412⟩,⟨Z2338,Z6231,Z2338,Z2338⟩,⟨Z3220,Z7131,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z743 79),(R Z4508 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1631,(R (R Z5445 u38 38) u102 102),Z1631,Z1631⟩,⟨(R u113 Z2528 113),Z6563,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,(R Z7307 u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,Z7351,(R u1 Z18 1)⟩,⟨(R u15 Z768 15),(R (R Z4606 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5506 u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6667,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3668,(R Z7551 u88 88),(R (R Z188 u76 76) u84 84)⟩,⟨(R u86 Z1110 86),(R (R Z4804 u38 38) u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2029,(R (R Z5808 u38 38) u102 102),Z2029,Z2029⟩,⟨(R u127 Z2837 127),Z6822,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3878,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1303 26),(R Z5005 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2172,Z6075,Z2172,Z2172⟩,⟨(R Z3068 u124 124),Z7051,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z658 79),Z4176,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1482,(R Z5176 u124 124),Z1482,Z1482⟩,⟨Z2375,(R Z6357 u88 88),Z2375,Z2375⟩,⟨(R u127 Z3249 127),Z7194,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z35,Z3508,Z7411,Z35⟩,⟨(R u113 (R u65 Z857 65) 113),Z4658,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1798 100),(R (R Z5677 u38 38) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2632 113),Z6727,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z244,Z3725,Z7596,Z244⟩,⟨Z1142,(R Z4857 u124 124),Z1142,Z1142⟩,⟨(R u100 Z2073 100),Z5825,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2885 u52 52),Z6883,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4014 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,(R Z5036 u76 76),Z1364,Z1364⟩,⟨Z2230,Z6131,Z2230,Z2230⟩,⟨(R u127 Z3165 127),(R Z7085 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z696,(R Z4252 u84 84),Z696,Z696⟩,⟨(R u26 Z1513 26),(R Z5236 u84 84),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6402,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),Z7219,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,(R Z7500 u88 88),(R u65 Z67 65)⟩,⟨(R Z966 u84 84),Z4718,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,Z5731,Z1871,Z1871⟩,⟨(R u113 Z2733 113),Z6751,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3763,Z7643,(R u15 Z308 15)⟩,⟨Z1192,Z4898,Z1192,Z1192⟩,⟨Z2116,(R Z5860 u124 124),Z2116,Z2116⟩,⟨(R u113 Z2952 113),(R Z6948 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4072 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1396 26),(R Z5066 u84 84),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6194,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3203,Z7108,Z3203,Z3203⟩⟩,⟨⟨Z721,(R Z4464 u124 124),Z721,Z721⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R (R Z5283 u38 38) u84 84) u102 102) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2504,Z6519,Z2504,Z2504⟩,⟨Z3324,Z7251,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R Z7521 u88 88),(R u65 Z127 65)⟩,⟨Z1037,Z4757,Z1037,Z1037⟩,⟨Z1977,(R (R Z5792 u38 38) u102 102),Z1977,Z1977⟩,⟨Z2781,(R Z6794 u88 88),Z2781,Z2781⟩⟩,⟨⟨Z359,Z3831,Z7752,Z359⟩,⟨(R Z1286 u90 90),(R (R Z4933 u76 76) u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2146,Z6003,Z2146,Z2146⟩,⟨Z2997,Z6999,Z2997,Z2997⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4116 u76 76) u124 124),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z5144,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2344,Z6298,Z2344,Z2344⟩,⟨Z3224,Z7144,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4520 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1654 u88 88),Z5460,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2532 113),Z6575,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,(R Z7311 u88 88),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,Z7368,(R u65 Z22 65)⟩,⟨(R u79 Z792 79),(R (R (R Z4614 u38 38) u102 102) u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1753 100),(R (R Z5618 u38 38) u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2573 113),Z6698,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3684,(R Z7562 u88 88),(R u1 Z200 1)⟩,⟨(R u86 Z1120 86),Z4810,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2040,(R (R (R Z5812 u38 38) u102 102) u124 124),Z2040,Z2040⟩,⟨(R u127 Z2847 127),Z6835,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3883,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1307 26),(R (R Z5010 u76 76) u124 124),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2182,Z6098,Z2182,Z2182⟩,⟨(R Z3093 u52 52),Z7057,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z671,Z4188,Z671,Z671⟩,⟨Z1495,Z5183,Z1495,Z1495⟩,⟨Z2381,(R Z6363 u88 88),Z2381,Z2381⟩,⟨(R u127 Z3254 127),(R Z7205 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,Z7422,(R u1 Z39 1)⟩,⟨Z917,Z4678,Z917,Z917⟩,⟨Z1817,Z5694,Z1817,Z1817⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6732,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3735,Z7617,(R (R Z271 u22 22) u38 38)⟩,⟨Z1167,(R (R Z4870 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2083,(R Z5833 u124 124),Z2083,Z2083⟩,⟨(R u116 Z2897 116),Z6894,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u65 Z452 65),Z4026,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,(R Z5043 u76 76),Z1371,Z1371⟩,⟨(R Z2240 u108 108),Z6146,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3182,(R Z7091 u88 88),Z3182,Z3182⟩⟩,⟨⟨Z706,Z4422,Z706,Z706⟩,⟨Z1529,(R (R (R Z5259 u38 38) u84 84) u102 102),Z1529,Z1529⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6415,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),Z7226,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3579,(R Z7504 u88 88),(R u65 Z71 65)⟩,⟨Z972,(R Z4732 u124 124),Z972,Z972⟩,⟨(R Z1893 u38 38),(R Z5736 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2744 113),Z6757,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3774,Z7659,(R u79 Z331 79)⟩,⟨Z1202,(R Z4910 u76 76),Z1202,Z1202⟩,⟨Z2134,Z5954,Z2134,Z2134⟩,⟨(R u113 Z2958 113),(R Z6955 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4085 u38 38) u76 76) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1402,Z5094,Z1402,Z1402⟩,⟨Z2301,Z6203,Z2301,Z2301⟩,⟨Z3211,Z7118,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4478 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5296 u84 84) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2511 49),Z6535,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,Z7264,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z139,Z3637,(R Z7527 u88 88),Z139⟩,⟨(R Z1048 u22 22),Z4767,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2002,(R (R Z5796 u38 38) u102 102),Z2002,Z2002⟩,⟨(R u86 Z2794 86),(R Z6798 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z369,Z3854,Z7765,Z369⟩,⟨(R u26 Z1291 26),(R Z4955 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u44 Z2150 44),Z6023,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z3014 u90 90) u124 124),Z7036,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z621 15),Z4140,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R Z5157 u38 38) u102 102),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2351,Z6311,Z2351,Z2351⟩,⟨Z3228,Z7161,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z752 79),Z4538,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1659,(R (R Z5474 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2536 113),Z6599,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,(R Z7318 u88 88),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R Z7398 u88 88),(R u65 Z26 65)⟩,⟨Z811,Z4630,Z811,Z811⟩,⟨Z1783,Z5655,Z1783,Z1783⟩,⟨(R u113 Z2577 113),Z6714,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3691,Z7568,(R u65 Z225 65)⟩,⟨(R (R u86 Z1124 86) u88 88),(R (R Z4840 u38 38) u102 102),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z5816 u38 38) u102 102) u124 124),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2855,Z6846,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z414 1),Z3931,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1314 26),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2186 u108 108),(R Z6114 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3140 63),Z7067,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z684,(R Z4210 u84 84),Z684,Z684⟩,⟨Z1500,(R Z5209 u84 84),Z1500,Z1500⟩,⟨Z2390,(R Z6374 u88 88),Z2390,Z2390⟩,⟨(R u127 Z3260 127),(R Z7209 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3540,Z7488,(R u1 Z43 1)⟩,⟨Z940,Z4692,Z940,Z940⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5718 u38 38) u102 102),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u49 Z2701 49),Z6737,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3745,Z7629,(R u86 Z276 86)⟩,⟨(R Z1179 u88 88),(R (R (R Z4874 u38 38) u102 102) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2105,Z5843,Z2105,Z2105⟩,⟨Z2912,Z6904,Z2912,Z2912⟩⟩,⟨⟨(R u26 Z471 26),Z4038,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1382,(R Z5051 u76 76),Z1382,Z1382⟩,⟨(R u44 Z2246 44),Z6163,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3194,Z7096,Z3194,Z3194⟩⟩,⟨⟨Z712,(R (R Z4436 u38 38) u102 102),Z712,Z712⟩,⟨Z1536,(R (R Z5266 u84 84) u124 124),Z1536,Z1536⟩,⟨Z2454,Z6455,Z2454,Z2454⟩,⟨(R u127 Z3294 127),Z7230,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,(R Z7510 u88 88),(R u1 Z91 1)⟩,⟨Z978,(R Z4739 u76 76),Z978,Z978⟩,⟨Z1911,Z5747,Z1911,Z1911⟩,⟨Z2755,Z6767,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z341 79),Z3814,Z7684,(R u79 Z341 79)⟩,⟨(R u26 Z1236 26),(R Z4917 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u44 Z2138 44),Z5963,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u26 Z2972 26),Z6969,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4092 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1408 26),(R (R Z5129 u38 38) u102 102),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2326,Z6219,Z2326,Z2326⟩,⟨Z3215,Z7122,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z734 15),Z4498,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1627,(R (R Z5310 u84 84) u124 124),Z1627,Z1627⟩,⟨(R u49 Z2524 49),Z6546,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,Z7282,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z158,Z3644,(R Z7537 u88 88),Z158⟩,⟨(R u86 Z1057 86),(R (R (R Z4775 u38 38) u84 84) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2010,(R (R (R Z5800 u38 38) u102 102) u124 124),Z2010,Z2010⟩,⟨(R u63 Z2808 63),(R Z6805 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z377,Z3863,Z377,Z377⟩,⟨(R u26 Z1295 26),(R Z4963 u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2154,Z6035,Z2154,Z2154⟩,⟨Z3018,Z7041,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4154 u38 38) u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1465,(R (R Z5161 u38 38) u102 102),Z1465,Z1465⟩,⟨Z2360,Z6327,Z2360,Z2360⟩,⟨(R u63 Z3237 63),(R Z7174 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4590 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5479 u38 38) u102 102) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2541,Z6615,Z2541,Z2541⟩,⟨Z3433,Z7331,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3452,Z7337,(R u1 Z8 1)⟩,⟨(R u15 Z765 15),(R (R Z4600 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1712,(R Z5497 u124 124),Z1712,Z1712⟩,⟨(R u49 Z2550 49),Z6639,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3661,(R Z7546 u88 88),(R Z167 u36 36)⟩,⟨(R u86 Z1107 86),(R (R Z4782 u84 84) u124 124),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2025,(R (R (R Z5805 u38 38) u102 102) u124 124),Z2025,Z2025⟩,⟨(R u63 Z2824 63),Z6818,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z390,Z3874,Z390,Z390⟩,⟨(R u26 Z1300 26),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2169,Z6062,Z2169,Z2169⟩,⟨(R u127 Z3061 127),Z7046,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4168,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1478,Z5168,Z1478,Z1478⟩,⟨(R Z2370 u38 38),(R Z6349 u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3244 63),Z7184,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R Z7407 u88 88),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4646,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1791,Z5662,Z1791,Z1791⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6721,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3703,Z7586,(R u65 Z237 65)⟩,⟨Z1129,Z4853,Z1129,Z1129⟩,⟨Z2064,Z5822,Z2064,Z2064⟩,⟨(R Z2882 u52 52),Z6868,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3998,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1361,(R Z5030 u76 76),Z1361,Z1361⟩,⟨(R u44 Z2192 44),Z6126,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3162 127),(R Z7082 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z692,(R Z4238 u84 84),Z692,Z692⟩,⟨(R u26 Z1507 26),(R Z5216 u84 84),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2399 u102 102),(R Z6397 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3266 63),Z7216,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3553,(R Z7494 u88 88),(R u65 Z64 65)⟩,⟨Z963,Z4710,Z963,Z963⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R (R Z5723 u38 38) u102 102) u124 124),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u113 Z2727 113),Z6747,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3760,Z7637,(R u86 Z290 86)⟩,⟨Z1189,Z4890,Z1189,Z1189⟩,⟨Z2112,Z5857,Z2112,Z2112⟩,⟨(R u113 Z2943 113),Z6930,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z481,(R Z4052 u76 76),Z481,Z481⟩,⟨Z1393,(R Z5058 u84 84),Z1393,Z1393⟩,⟨(R u44 Z2255 44),Z6182,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3199,Z7105,Z3199,Z3199⟩⟩,⟨⟨Z718,Z4456,Z718,Z718⟩,⟨(R Z1549 u90 90),(R (R (R Z5280 u38 38) u84 84) u102 102),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2501 u108 108),Z6495,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3317,Z7241,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,(R Z7515 u88 88),(R u65 Z117 65)⟩,⟨(R Z992 u52 52),(R Z4747 u76 76),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R Z1920 u102 102),(R (R Z5789 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6778,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z353,Z3827,Z7728,Z353⟩,⟨(R Z1282 u90 90),(R (R (R (R Z4928 u38 38) u76 76) u84 84) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2143,Z5991,Z2143,Z2143⟩,⟨(R u26 Z2983 26),Z6985,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4106 u76 76),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1413,Z5140,Z1413,Z1413⟩,⟨Z2339,Z6246,Z2339,Z2339⟩,⟨Z3221,Z7133,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z744 79),Z4510,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1644,(R (R Z5455 u38 38) u102 102),Z1644,Z1644⟩,⟨(R u113 Z2529 113),Z6566,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3376,(R Z7308 u88 88),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,Z7356,(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R (R Z4608 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1736 u36 36),(R (R Z5599 u38 38) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6670,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨Z194,Z3670,(R Z7553 u88 88),Z194⟩,⟨(R u86 Z1111 86),Z4806,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2030,(R (R (R Z5809 u38 38) u102 102) u124 124),Z2030,Z2030⟩,⟨(R u127 Z2840 127),Z6827,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z401,Z3879,Z401,Z401⟩,⟨(R u26 Z1304 26),(R Z5006 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2179,Z6079,Z2179,Z2179⟩,⟨(R u44 Z3074 44),Z7052,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4182 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1483,Z5177,Z1483,Z1483⟩,⟨Z2377,(R Z6358 u88 88),Z2377,Z2377⟩,⟨(R u127 Z3250 127),(R Z7202 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3510,Z7412,(R u1 Z36 1)⟩,⟨Z864,Z4660,Z864,Z864⟩,⟨(R u100 Z1799 100),(R (R (R Z5678 u38 38) u102 102) u124 124),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2633 113),Z6729,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z247,Z3726,Z7603,Z247⟩,⟨Z1150,Z4858,Z1150,Z1150⟩,⟨(R u100 Z2074 100),(R Z5826 u124 124),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u116 Z2886 116),Z6884,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4016 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,(R Z5038 u76 76),Z1366,Z1366⟩,⟨(R Z2236 u108 108),Z6135,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3166 127),(R Z7086 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z697,(R (R Z4334 u38 38) u102 102),Z697,Z697⟩,⟨Z1516,(R (R Z5245 u84 84) u124 124),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6406,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),Z7220,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3574,(R Z7501 u88 88),(R u65 Z68 65)⟩,⟨(R Z967 u84 84),Z4720,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1885,Z5732,Z1885,Z1885⟩,⟨(R u113 Z2738 113),Z6752,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3764,Z7646,(R u15 Z309 15)⟩,⟨Z1199,(R Z4899 u124 124),Z1199,Z1199⟩,⟨Z2121,(R Z5862 u124 124),Z2121,Z2121⟩,⟨(R u113 Z2953 113),(R Z6949 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4074 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u26 Z1397 26),(R Z5070 u84 84),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6195,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3208,Z7111,Z3208,Z3208⟩⟩,⟨⟨Z722,Z4466,Z722,Z722⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5284 u38 38) u84 84) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2505 u108 108),Z6526,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3325,Z7253,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R Z7523 u88 88),(R u65 Z128 65)⟩,⟨(R Z1044 u22 22),(R (R Z4759 u38 38) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1978,(R (R Z5793 u38 38) u102 102),Z1978,Z1978⟩,⟨(R u86 Z2783 86),(R Z6795 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z364,Z3832,Z7755,Z364⟩,⟨Z1287,(R (R Z4934 u76 76) u84 84),Z1287,Z1287⟩,⟨(R u44 Z2147 44),Z6007,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3008,Z7018,Z3008,Z3008⟩⟩,⟨⟨(R u44 Z581 44),(R Z4120 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5145,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2345,Z6302,Z2345,Z2345⟩,⟨Z3225,Z7151,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z749 79),Z4522,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1655,Z5461,Z1655,Z1655⟩,⟨(R u113 Z2533 113),Z6579,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3393,(R Z7312 u88 88),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,Z7381,(R u65 Z23 65)⟩,⟨(R u79 Z793 79),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1763 u102 102),(R (R Z5621 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2574 113),Z6710,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3686,(R Z7563 u88 88),(R u1 Z201 1)⟩,⟨(R u86 Z1121 86),(R Z4811 u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2050,(R (R Z5813 u38 38) u102 102),Z2050,Z2050⟩,⟨(R u127 Z2849 127),Z6837,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z405 u88 88),Z3884,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1308 26),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2183 u108 108),Z6099,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3124,Z7058,Z3124,Z3124⟩⟩,⟨⟨Z676,(R Z4194 u84 84),Z676,Z676⟩,⟨Z1496,(R Z5188 u124 124),Z1496,Z1496⟩,⟨Z2384,(R Z6367 u88 88),Z2384,Z2384⟩,⟨(R u127 Z3256 127),(R Z7206 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3525,Z7423,(R u1 Z40 1)⟩,⟨Z922,Z4680,Z922,Z922⟩,⟨(R u100 Z1845 100),(R Z5700 u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 (R u100 Z2685 100) 116),(R Z6734 u88 88),(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3738,Z7621,(R (R Z272 u22 22) u38 38)⟩,⟨Z1168,(R (R Z4871 u38 38) u102 102),Z1168,Z1168⟩,⟨Z2095,Z5839,Z2095,Z2095⟩,⟨Z2899,Z6899,Z2899,Z2899⟩⟩,⟨⟨Z459,Z4030,Z459,Z459⟩,⟨Z1375,(R Z5044 u76 76),Z1375,Z1375⟩,⟨Z2241,Z6147,Z2241,Z2241⟩,⟨Z3185,(R Z7093 u88 88),Z3185,Z3185⟩⟩,⟨⟨Z707,Z4424,Z707,Z707⟩,⟨Z1530,(R Z5261 u84 84),Z1530,Z1530⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6423,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),Z7227,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z87,Z3589,(R Z7505 u88 88),Z87⟩,⟨Z973,(R Z4733 u76 76),Z973,Z973⟩,⟨(R Z1894 u38 38),Z5739,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2745 113),Z6760,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3810,Z7666,(R u79 Z334 79)⟩,⟨(R Z1203 u22 22),(R (R (R Z4912 u38 38) u76 76) u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2135,Z5955,Z2135,Z2135⟩,⟨Z2961,(R Z6957 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z4086 u38 38) u76 76) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1404,Z5099,Z1404,Z1404⟩,⟨Z2303,Z6207,Z2303,Z2303⟩,⟨Z3212,Z7119,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4480 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5297 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2514 49),Z6538,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,Z7271,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3639,(R Z7529 u88 88),Z141⟩,⟨(R u86 Z1051 86),(R Z4769 u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2004,(R (R Z5797 u38 38) u102 102),Z2004,Z2004⟩,⟨(R u86 Z2797 86),(R Z6799 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z372,Z3858,Z7768,Z372⟩,⟨(R u26 Z1292 26),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u44 Z2151 44),Z6027,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3015 u90 90) u124 124),Z7037,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z622 15),Z4142,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1447,(R (R Z5158 u38 38) u102 102),Z1447,Z1447⟩,⟨Z2352,Z6315,Z2352,Z2352⟩,⟨Z3229,Z7162,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z754 79),Z4542,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5475 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),Z6603,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3399,(R Z7319 u88 88),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R Z7399 u88 88),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4634,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1786 u36 36),Z5656,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2608 49),(R Z6717 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3696,Z7574,(R u65 Z226 65)⟩,⟨(R (R u86 Z1125 86) u88 88),Z4842,(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5817,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2859,Z6847,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),(R Z3974 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,(R (R (R Z5025 u38 38) u76 76) u102 102),Z1341,Z1341⟩,⟨Z2187,(R Z6115 u88 88),Z2187,Z2187⟩,⟨(R u127 Z3151 127),(R Z7068 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z688,(R (R (R Z4218 u38 38) u84 84) u102 102),Z688,Z688⟩,⟨(R u26 Z1501 26),(R Z5210 u84 84),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2393,(R Z6375 u88 88),Z2393,Z2393⟩,⟨(R u127 Z3261 127),(R Z7211 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3543,(R Z7489 u88 88),(R u1 Z44 1)⟩,⟨Z941,Z4694,Z941,Z941⟩,⟨(R u100 Z1851 100),(R (R Z5719 u38 38) u102 102),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2705 49),Z6738,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3746,Z7632,(R u86 Z281 86)⟩,⟨(R Z1180 u88 88),(R (R Z4875 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2107,Z5847,Z2107,Z2107⟩,⟨(R u49 Z2920 49),Z6905,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z472,(R Z4042 u124 124),Z472,Z472⟩,⟨Z1388,(R (R Z5052 u76 76) u124 124),Z1388,Z1388⟩,⟨(R u44 Z2248 44),Z6166,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3195,Z7097,Z3195,Z3195⟩⟩,⟨⟨Z714,Z4438,Z714,Z714⟩,⟨(R u86 Z1540 86),(R Z5267 u84 84),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u44 Z2465 44),Z6486,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3298 127),Z7231,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R Z7511 u88 88),(R u1 Z92 1)⟩,⟨Z981,(R Z4740 u76 76),Z981,Z981⟩,⟨Z1912,(R Z5748 u124 124),Z1912,Z1912⟩,⟨Z2764,Z6769,Z2764,Z2764⟩⟩,⟨⟨(R u79 Z343 79),Z3816,Z7695,(R u79 Z343 79)⟩,⟨Z1261,(R (R Z4919 u76 76) u124 124),Z1261,Z1261⟩,⟨(R u44 Z2139 44),(R Z5974 u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2976,Z6970,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z551 79),(R Z4096 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1409 26),Z5134,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2327,Z6226,Z2327,Z2327⟩,⟨Z3216,Z7124,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z739 15),Z4500,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1628,(R (R Z5312 u84 84) u124 124),Z1628,Z1628⟩,⟨(R u113 Z2525 113),Z6547,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,Z7289,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z162,Z3645,(R Z7538 u88 88),Z162⟩,⟨(R u86 Z1058 86),(R Z4777 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2015,(R (R Z5801 u38 38) u102 102),Z2015,Z2015⟩,⟨(R u63 Z2811 63),Z6806,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z378,Z3864,Z378,Z378⟩,⟨(R u26 Z1296 26),(R (R Z4964 u76 76) u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2155,(R Z6047 u88 88),Z2155,Z2155⟩,⟨(R u63 Z3024 63),Z7042,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4156 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1467,(R (R Z5162 u38 38) u102 102),Z1467,Z1467⟩,⟨Z2361,Z6342,Z2361,Z2361⟩,⟨(R u63 Z3238 63),Z7175,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4592 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5487,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2546 49),Z6622,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,Z7332,Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30905 ok30905)
