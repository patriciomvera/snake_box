import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s38535 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 1044938474622779440) (lf 57349)) (node (lf 2214830097) (lf 9150287701274697891856) (lf 2214830097) (lf 2214830097)) (node (lf 1867908) (lf 9298086849239174463532) (lf 1867908) (lf 1867908)) (node (lf 1892515) (lf 76973062094860) (lf 1892515) (lf 1892515))) (node (node (lf 5033517067) (lf 3178801) (lf 8560181066288524214332) (lf 5033517067)) (node (lf 57728185999397) (lf 9297861658262689251352) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405666967695) (lf 138552290541646) (lf 131405666967695) (lf 131405666967695)) (node (lf 8255266891) (lf 1044916484390125588) (lf 8255266891) (lf 8255266891))) (node (node (lf 1204243) (lf 3440993) (lf 9003056064037875679324) (lf 1204243)) (node (lf 26941189316623) (lf 6420241642551826022428) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327672045651) (lf 1004423672578670604) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662547) (lf 8117333094534983532580) (lf 16443662547) (lf 16443662547))) (node (node (lf 3959660571) (lf 10940022812) (lf 3959660571) (lf 3959660571)) (node (lf 12416639145) (lf 837761894499958824) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675162) (lf 122609506025552) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121531563521933496) (lf 990883183661023270) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 106501) (lf 3522833) (lf 1044949469739221040) (lf 106501)) (node (lf 319523) (lf 6862963493724590800912) (lf 319523) (lf 319523)) (node (lf 117661570228358) (lf 102266258800686) (lf 117661570228358) (lf 117661570228358)) (node (lf 1876133) (lf 9002902897670079692812) (lf 1876133) (lf 1876133))) (node (node (lf 3020038157) (lf 3391803) (lf 1098981670956924988) (lf 3020038157)) (node (lf 32438747488267) (lf 9150359763266782461976) (lf 32438747488267) (lf 32438747488267)) (node (lf 62128917192783) (lf 138553498501216) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 828743702544842772) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941189333009) (lf 119857237147676) (lf 26941189333009) (lf 26941189333009)) (node (lf 1745045) (lf 1044916484390510612) (lf 1745045) (lf 1745045)) (node (lf 13724936103172250566740) (lf 7453286336677250744356) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 15944730714125) (lf 963864889196724268) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550600218) (lf 9298140890235679752232) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321693) (lf 134148204101727) (lf 6510321693) (lf 6510321693)) (node (lf 16846250203) (lf 8560280133385698639910) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 581639) (lf 3490077) (lf 7748524321546269409330) (lf 581639)) (node (lf 774711505958748292) (lf 113259361976336) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 129207314800843) (lf 102266795671606) (lf 129207314800843) (lf 129207314800843)) (node (lf 15503777959) (lf 990868891083964428) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 3375437) (lf 9003056051943247773766) (lf 1171471)) (node (lf 26941055131661) (lf 8264961083723387158552) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178595473) (lf 1135026961187029064) (lf 132505178595473) (lf 132505178595473)) (node (lf 8855513644349823500462) (lf 8560199058696801173524) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954848893111279762) (lf 3449251) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11289920815357025861650) (lf 9298167905236374257692) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798001593970114710) (lf 1098968476817285156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 846766897147379748) (lf 8121147479) (lf 8121147479))) (node (node (lf 121508719730843) (lf 14227767363) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548349) (lf 102266124582956) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520860) (lf 6272631652368769122316) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067245789) (lf 7453313361573549899818) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4899151889) (lf 3260711) (lf 9003056040948131495986) (lf 4899151889)) (node (lf 8486322024707362447522) (lf 9298113855443775946768) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315628045) (lf 131953878499386) (lf 7315628045) (lf 7315628045)) (node (lf 132506789404841) (lf 8117315071340380995604) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13892968591) (lf 3342675) (lf 8117513262709334491216) (lf 13892968591)) (node (lf 59926403915789) (lf 9298140881439586730008) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020455122562727954) (lf 9298167937122211463254) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507192074449) (lf 6272640672762163413028) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159239) (lf 3441023) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730988573316399126) (lf 8855220874082240544808) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136354475966616) (lf 108858899685446) (lf 136354475966616) (lf 136354475966616)) (node (lf 66528306077753) (lf 936838889694953508) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 221199) (lf 5756068777307456864272) (lf 221199) (lf 221199)) (node (lf 1135011022429847708) (lf 9297978762848117375020) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 12987084341976450596896) (lf 765688905688498188) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056439) (lf 990885383758381098) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 155659) (lf 3326211) (lf 990900775847247920) (lf 155659)) (node (lf 6509830161) (lf 92368640737296) (lf 6509830161) (lf 6509830161)) (node (lf 47834058006599) (lf 8043744281021662281772) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 6936804511016068513804) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3162419) (lf 7748569363040101335100) (lf 13624254603)) (node (lf 7046897705) (lf 8043537104443686584344) (lf 7046897705) (lf 7046897705)) (node (lf 8191291231262545068174) (lf 138552693194836) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250187) (lf 7453286327881157722132) (lf 16846250187) (lf 16846250187))) (node (node (lf 5570207763) (lf 3539297) (lf 5570207763) (lf 5570207763)) (node (lf 96218744414351) (lf 8264916049926136627228) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262509879316) (lf 1098955282677489676) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16846315731) (lf 801730896981262372) (lf 16846315731) (lf 16846315731))) (node (node (lf 85232590957988797898440714) (lf 11275624488) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 136901614297257) (lf 1008898681950765096) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555817045) (lf 1044950569250971730) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615707) (lf 8560136018197622521894) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 2483134469) (lf 3293461) (lf 1044950569250865200) (lf 2483134469)) (node (lf 1368227) (lf 8043555114444149587984) (lf 1368227) (lf 1368227)) (node (lf 5436416071) (lf 117659421818926) (lf 5436416071) (lf 5436416071)) (node (lf 7047274567) (lf 8560199054298754662412) (lf 7047274567) (lf 7047274567))) (node (node (lf 95117487743115) (lf 3350935) (lf 9002920943954426413126) (lf 95117487743115)) (node (lf 102816082665643) (lf 9297942723055982067736) (lf 102816082665643) (lf 102816082665643)) (node (lf 7583965257) (lf 1080963973643829302) (lf 7583965257) (lf 7583965257)) (node (lf 7449960527) (lf 8117414150532183326740) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944596496389) (lf 3457393) (lf 15944596496389) (lf 15944596496389)) (node (lf 62125695672361) (lf 138548935098396) (lf 62125695672361) (lf 62125695672361)) (node (lf 16443416725) (lf 122605479493652) (lf 16443416725) (lf 16443416725)) (node (lf 139104933028069) (lf 801730900873592868) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 33537050976269) (lf 11677319203) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393267) (lf 9298239969427482083368) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718556701) (lf 6567707499954620760076) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 9003056034351061729318) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355835527) (lf 3473695) (lf 8117477217419641045042) (lf 13355835527)) (node (lf 1026915284114751620) (lf 123154966773776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128656686538890) (lf 117659958689846) (lf 128656686538890) (lf 128656686538890)) (node (lf 66527500755017) (lf 1098955282677858316) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5301739535) (lf 3359055) (lf 8560226109981379395658) (lf 5301739535)) (node (lf 59926403964965) (lf 954846689523990552) (lf 59926403964965) (lf 59926403964965)) (node (lf 131955422773392) (lf 1135039055815114824) (lf 131955422773392) (lf 131955422773392)) (node (lf 70926084186217) (lf 8117504222524730900500) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 1089973376620322978) (lf 774711499716657192) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16711950551) (lf 127550328922160) (lf 16711950551) (lf 16711950551)) (node (lf 16712130791) (lf 8560181053094384680996) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572181645) (lf 15033172035) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570745373) (lf 117659287601196) (lf 68723570745373) (lf 68723570745373)) (node (lf 778331) (lf 7305649320498383061004) (lf 778331) (lf 778331)) (node (lf 139105000128732) (lf 7453376411968333201450) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 9740205152083120275460) (lf 3244331) (lf 8560199078488010473528) (lf 9740205152083120275460)) (node (lf 1384489) (lf 9298122862643030704144) (lf 1384489) (lf 1384489)) (node (lf 1495254456089575436) (lf 14227767368) (lf 1495254456089575436) (lf 1495254456089575436)) (node (lf 136904835899561) (lf 6936741465019331723284) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5435957263) (lf 3359063) (lf 8560280156475442823248) (lf 5435957263)) (node (lf 90673421238059478307602444) (lf 9150666008041444212760) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 118211795902611) (lf 9298240000213807661152) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175136976) (lf 7305658340891777351716) (lf 16175136976) (lf 16175136976))) (node (node (lf 1253401) (lf 774708755769425936) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 102265856147496) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961290) (lf 945866978798223434) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13872496543863466164280) (lf 945846088949710884) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1319063) (lf 6715299469142098378768) (lf 1319063) (lf 1319063)) (node (lf 12685090977) (lf 927836086473392172) (lf 12685090977) (lf 12685090977)) (node (lf 1013431976714698912) (lf 8560054939110678544396) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2023647) (lf 936846584397054000) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 936859778536783920) (lf 1204357)) (node (lf 15100813469) (lf 8043537100045640073232) (lf 15100813469) (lf 15100813469)) (node (lf 56630687883271) (lf 8265123224305089069100) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852630117) (lf 8560136003903971360780) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624369291) (lf 3359031) (lf 8117513251714218213436) (lf 13624369291)) (node (lf 128105521160357) (lf 6420241640352802766872) (lf 128105521160357) (lf 128105521160357)) (node (lf 1712209) (lf 136353804124246) (lf 1712209) (lf 1712209)) (node (lf 8389501035) (lf 801722104780570644) (lf 8389501035) (lf 8389501035))) (node (node (lf 10403094675) (lf 3260771) (lf 10403094675) (lf 10403094675)) (node (lf 96218677297294) (lf 783712101901647900) (lf 96218677297294) (lf 96218677297294)) (node (lf 14295916693) (lf 909808493555867668) (lf 14295916693) (lf 14295916693)) (node (lf 2007157) (lf 909817289648767012) (lf 2007157) (lf 2007157))) (node (node (lf 14698127515) (lf 783720904101576748) (lf 14698127515) (lf 14698127515)) (node (lf 1116994424628641944) (lf 8855364989270316662824) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6241869909) (lf 120953527591004) (lf 6241869909) (lf 6241869909)) (node (lf 8255266875) (lf 8560199068592405823526) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1155205) (lf 3424537) (lf 120953527566384) (lf 1155205)) (node (lf 10773096719422698307588) (lf 9297933711458680799248) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1663051) (lf 136351119769646) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 8560226075896518934540) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293082253) (lf 3260743) (lf 9002947965552190685254) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 113259898847256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7583965201) (lf 954865381221662778) (lf 7583965201) (lf 7583965201)) (node (lf 16175194343) (lf 7674737328758622568468) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981046451145187346) (lf 3178869) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11216124826914795126824) (lf 8855364982673246896156) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12618104422856248672278) (lf 909817291058266148) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135043461982863588) (lf 8117396144929766834212) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85835946946058649289785356) (lf 12215148598) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 102816351084699) (lf 6862972516317008347180) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890977949) (lf 7453151215494289850380) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366077) (lf 909820588183650346) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 891803995751956615) (lf 3195173) (lf 8117504239017405317170) (lf 891803995751956615)) (node (lf 88859811084653856798556166) (lf 8855256889685120040976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315529803) (lf 136351656640566) (lf 7315529803) (lf 7315529803)) (node (lf 66528037642281) (lf 7305649324896429572116) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731956875) (lf 3490127) (lf 945866979670638666) (lf 9731956875)) (node (lf 33538393350181) (lf 8265069170114444247064) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 9298167932724164952142) (lf 1728595) (lf 1728595)) (node (lf 62129722499121) (lf 8117513229723985657876) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5838675991) (lf 3416479) (lf 5838675991) (lf 5838675991)) (node (lf 1499191) (lf 8264916056523206393896) (lf 1499191) (lf 1499191)) (node (lf 15101239449) (lf 1004423675128807474) (lf 15101239449) (lf 15101239449)) (node (lf 16577880247) (lf 7748542328248197529636) (lf 16577880247) (lf 16577880247))) (node (node (lf 8117288054694580748428) (lf 16643981347) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980091067) (lf 136350985551916) (lf 16980091067) (lf 16980091067)) (node (lf 1827035) (lf 8117306059743079727116) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 909820590465564714) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1138699) (lf 3391789) (lf 945857084065988664) (lf 1138699)) (node (lf 3288670247) (lf 9298167898639304491024) (lf 3288670247) (lf 3288670247)) (node (lf 100949364644900102929465414) (lf 16107044936) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080992019110461608) (lf 9002776801278559600660) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5436219409) (lf 3490135) (lf 9003056057440805912656) (lf 5436219409)) (node (lf 103915460010125) (lf 6420223628153316507676) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410953375891) (lf 738667311078342668) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679251) (lf 8560036937906308562980) (lf 7852679251) (lf 7852679251))) (node (node (lf 10330428900450345598996) (lf 927831143100301328) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1107986675685277846) (lf 117659019165736) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 138003542139091) (lf 111057922941002) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130805) (lf 1044925280752042020) (lf 16712130805) (lf 16712130805))) (node (node (lf 1269903) (lf 9150269686876188377104) (lf 1269903) (lf 1269903)) (node (lf 1540256) (lf 1008900880974020652) (lf 1540256) (lf 1540256)) (node (lf 942187) (lf 828739301008605196) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 846777889042399280) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1204363) (lf 3293453) (lf 111057922768944) (lf 1204363)) (node (lf 1319057) (lf 9297915697060171284496) (lf 1319057) (lf 1319057)) (node (lf 98531217821732469624815622) (lf 9150666019036560490540) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908965) (lf 7674737324360576057356) (lf 1908965) (lf 1908965))) (node (node (lf 1946263563) (lf 3506487) (lf 990895279363031100) (lf 1946263563)) (node (lf 127555698237606) (lf 7600833261072361553944) (lf 127555698237606) (lf 127555698237606)) (node (lf 5436465169) (lf 136354072559706) (lf 5436465169) (lf 5436465169)) (node (lf 7584194605) (lf 7674674278363839266836) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161207443) (lf 3211625) (lf 14161207443) (lf 14161207443)) (node (lf 1071952929991475342) (lf 10469572636) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1810645) (lf 1004417076045676564) (lf 1810645) (lf 1810645)) (node (lf 13724936103172250681444) (lf 1044925280483147812) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14698111115) (lf 819749701120606252) (lf 14698111115) (lf 14698111115)) (node (lf 67623924949035) (lf 9298113868637915480104) (lf 67623924949035) (lf 67623924949035)) (node (lf 6510321749) (lf 1099000919389798492) (lf 6510321749) (lf 6510321749)) (node (lf 16980599003) (lf 936839989206581286) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1105927) (lf 3375389) (lf 134148204101680) (lf 1105927)) (node (lf 10773348923200854310916) (lf 9150368766067990708240) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6107521035) (lf 981880382318772270) (lf 6107521035) (lf 6107521035)) (node (lf 16040911047) (lf 8560235083095773691916) (lf 16040911047) (lf 16040911047))) (node (node (lf 774698310208405636) (lf 3408201) (lf 8560280150977884684358) (lf 774698310208405636)) (node (lf 8633913991695749628042) (lf 123155503644696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192721) (lf 1080980466318344264) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943791) (lf 9002902902068126203924) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321931657363) (lf 3252619) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466419) (lf 8265105201110486532124) (lf 1466419) (lf 1466419)) (node (lf 14430134423) (lf 1004423674189283364) (lf 14430134423) (lf 14430134423)) (node (lf 1135043461982748884) (lf 7453331372673524531236) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 85837127663780156267462668) (lf 1335368) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1126003273486450858) (lf 8855220876281263800364) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123709890928797) (lf 8559955859918876213260) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658419772) (lf 93465736511530) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4899151879) (lf 3326245) (lf 8560280139982768406578) (lf 4899151879)) (node (lf 127005338443943) (lf 1080943082922901520) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315480589) (lf 116560715481146) (lf 7315480589) (lf 7315480589)) (node (lf 108807456308923179341512744) (lf 8560027921910960783380) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11745222795) (lf 3162451) (lf 9003002010946742485066) (lf 11745222795)) (node (lf 59927477755949) (lf 8855401009271242670104) (lf 59927477755949) (lf 59927477755949)) (node (lf 50033618214931) (lf 8265123247394833252438) (lf 50033618214931) (lf 50033618214931)) (node (lf 111225344864161882050265136) (lf 9003001981259928535060) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12282175639) (lf 3539325) (lf 12282175639) (lf 12282175639)) (node (lf 93694038668630720082395158) (lf 95668786282536) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159665344664) (lf 945864779774967878) (lf 123159665344664) (lf 123159665344664)) (node (lf 9150697582724241866934) (lf 9002920925262728740900) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270363) (lf 116553870278691) (lf 270363) (lf 270363)) (node (lf 12684992669) (lf 7896026213243641315372) (lf 12684992669) (lf 12684992669)) (node (lf 12987084341976450695248) (lf 747674507178983436) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1007735) (lf 936842188229836842) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2885804043) (lf 3440943) (lf 9003002001051137835064) (lf 2885804043)) (node (lf 31339370061861) (lf 702645109585575960) (lf 31339370061861) (lf 31339370061861)) (node (lf 131405666967755) (lf 119860592590926) (lf 131405666967755) (lf 131405666967755)) (node (lf 1925227) (lf 909808493555744788) (lf 1925227) (lf 1925227))) (node (node (lf 87970662170764) (lf 3490139) (lf 9003002015344788996178) (lf 87970662170764)) (node (lf 103365704237196) (lf 8043537106642709839900) (lf 103365704237196) (lf 103365704237196)) (node (lf 1089988771796639890) (lf 936825694683004940) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 8255332403) (lf 6936741473815424745508) (lf 8255332403) (lf 8255332403))) (node (node (lf 828750302635278484) (lf 10201096216) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 66524279136297) (lf 136350717116456) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003407855771) (lf 945870277333106768) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712114409) (lf 7453250308979743342630) (lf 16712114409) (lf 16712114409))) (node (node (lf 1826959) (lf 6420169578360718196752) (lf 1826959) (lf 1826959)) (node (lf 680003) (lf 7896134299634698403884) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 936825693676109836) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 101162317971504) (lf 8657969249) (lf 8657969249)))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 103361341259824) (lf 155653)) (node (lf 6509830173) (lf 9297861653864642740240) (lf 6509830173) (lf 6509830173)) (node (lf 15302557828) (lf 8043735273822407524396) (lf 15302557828) (lf 15302557828)) (node (lf 1990891) (lf 1098955282677366796) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3211569) (lf 7748542341442337062972) (lf 9597722763)) (node (lf 7046766629) (lf 6346436649659320827928) (lf 7046766629) (lf 7046766629)) (node (lf 131405532717255) (lf 123159530176596) (lf 131405532717255) (lf 131405532717255)) (node (lf 7181262891) (lf 81371108605972) (lf 7181262891) (lf 7181262891))) (node (node (lf 1543675923) (lf 3473761) (lf 1098999263142969436) (lf 1543675923)) (node (lf 91277957943850287122169870) (lf 94568469331996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132995624981) (lf 1044912086343999500) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662515) (lf 8560054952304818077732) (lf 16443662515) (lf 16443662515))) (node (node (lf 6107144219) (lf 10469531676) (lf 6107144219) (lf 6107144219)) (node (lf 12416639129) (lf 927833887450136616) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029609626) (lf 1098992666073096272) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056315) (lf 1044926379994775590) (lf 2056315) (lf 2056315)))) (node (node (node (lf 172037) (lf 3178773) (lf 114356457701424) (lf 172037)) (node (lf 352291) (lf 774698305577123856) (lf 352291) (lf 352291)) (node (lf 126457663250566) (lf 11677532206) (lf 126457663250566) (lf 126457663250566)) (node (lf 1892455) (lf 7674755338759085572108) (lf 1892455) (lf 1892455))) (node (node (lf 3020136461) (lf 3506491) (lf 7748542346939895201862) (lf 3020136461)) (node (lf 58827026554891) (lf 9297933715856727310360) (lf 58827026554891) (lf 58827026554891)) (node (lf 53331750412305) (lf 136355548954736) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211047) (lf 7305757411287486660628) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 3375473) (lf 1220629) (lf 1220629)) (node (lf 62125695688745) (lf 123155772080156) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443416725) (lf 1044957719029415956) (lf 16443416725) (lf 16443416725)) (node (lf 139104933028083) (lf 7674647265562168016932) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 33537051025429) (lf 1008900885470511148) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124557991190806554) (lf 8855446054063609479208) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057693) (lf 134155384815724) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 990883184735125542) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617368583) (lf 3522845) (lf 8117459203021131530290) (lf 2617368583)) (node (lf 1026915284316102818) (lf 116557896908816) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 120410416439435) (lf 12214403126) (lf 120410416439435) (lf 120410416439435)) (node (lf 1908841) (lf 9003001976861882023948) (lf 1908841) (lf 1908841))) (node (node (lf 1140973579) (lf 3391821) (lf 1098987168515063878) (lf 1140973579)) (node (lf 59926672416811) (lf 9297978751853001097240) (lf 59926672416811) (lf 59926672416811)) (node (lf 132506252353681) (lf 1080987063388209224) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 909808495837659156) (lf 1974385) (lf 1974385))) (node (node (lf 954846693886673028) (lf 3473785) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 133603213631667) (lf 6420241649148895789096) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101255893) (lf 945847187588923430) (lf 15101255893) (lf 15101255893)) (node (lf 8121147447) (lf 7453376408669798318116) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914654638221) (lf 14362001475) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064438813) (lf 11543314476) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135028616763703452) (lf 738667307924226060) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139105067245757) (lf 828755797172748330) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4899282961) (lf 3309863) (lf 1098976173398786098) (lf 4899282961)) (node (lf 8486285992611741450374) (lf 8043744265628499492880) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1495254456089575498) (lf 136351925076026) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 136904835915945) (lf 747678909252026388) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7600842263877932630150) (lf 3391829) (lf 8560235120479169036368) (lf 7600842263877932630150)) (node (lf 59927477723149) (lf 8855446045267516456984) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020456222074355730) (lf 9150666042126304673878) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175186152) (lf 747687701318516772) (lf 16175186152) (lf 16175186152))) (node (node (lf 14429642887) (lf 3473791) (lf 14429642887) (lf 14429642887)) (node (lf 101717107957927) (lf 9150368779262130241576) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 1098987168514957382) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515496) (lf 9002947946860493013028) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 516111) (lf 6198790635077291409424) (lf 516111) (lf 516111)) (node (lf 516155) (lf 837764093523214380) (lf 516155) (lf 516155)) (node (lf 15101305041) (lf 6789167508031340363788) (lf 15101305041) (lf 15101305041)) (node (lf 2056431) (lf 9003001993354556440618) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 1044943972181000240) (lf 77978150488493595035746308)) (node (lf 10805813401) (lf 756683907067609104) (lf 10805813401) (lf 10805813401)) (node (lf 56630151028807) (lf 8855401020266358947884) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315726437) (lf 828739304498331660) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 3277107) (lf 8117504244514963456060) (lf 11476787339)) (node (lf 101716168335525) (lf 8264898033328603856920) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092566125297806) (lf 119861129461846) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846250155) (lf 7674647256766074994708) (lf 16846250155) (lf 16846250155))) (node (node (lf 3422773267) (lf 3162467) (lf 3422773267) (lf 3422773267)) (node (lf 131403384971431) (lf 8855211860285916020764) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832804051) (lf 1098955282677751820) (lf 14832804051) (lf 14832804051)) (node (lf 16846315699) (lf 828752495148138532) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537361555) (lf 11274838056) (lf 10537361555) (lf 10537361555)) (node (lf 12416524441) (lf 1080956277062434856) (lf 12416524441) (lf 12416524441)) (node (lf 6510321755) (lf 115455969452114) (lf 6510321755) (lf 6510321755)) (node (lf 8389615675) (lf 7674755353052736733222) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483200005) (lf 3326229) (lf 115455969345584) (lf 2483200005)) (node (lf 1400995) (lf 8264916043329066860560) (lf 1400995) (lf 1400995)) (node (lf 7047028807) (lf 119858445107246) (lf 7047028807) (lf 7047028807)) (node (lf 7047274535) (lf 9002920912068589207564) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049483) (lf 3547567) (lf 7748569368537659473990) (lf 95118293049483)) (node (lf 96218878664843) (lf 100065759117336) (lf 96218878664843) (lf 96218878664843)) (node (lf 5436416017) (lf 8855401025763917086774) (lf 5436416017) (lf 5436416017)) (node (lf 7449960495) (lf 8560136008302017871892) (lf 7449960495) (lf 7449960495))) (node (node (lf 46731190542357) (lf 3482023) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672337) (lf 8855256896282189807644) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761367) (lf 1098959680724000788) (lf 1761367) (lf 1761367)) (node (lf 136905641205973) (lf 9002812838871671652388) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 51129237020685) (lf 11678277678) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399583387) (lf 9298275998224501112872) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369885) (lf 6789068428839538032652) (lf 8389369885) (lf 8389369885)) (node (lf 68727732084845) (lf 1098969576329019430) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 11208417415) (lf 3490079) (lf 8560199075189475590194) (lf 11208417415)) (node (lf 1368103) (lf 131951059927056) (lf 1368103) (lf 1368103)) (node (lf 128657491845258) (lf 119858981978166) (lf 128657491845258) (lf 128657491845258)) (node (lf 66527500754985) (lf 738671705970737172) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3154239495) (lf 3408207) (lf 9002947967751213940810) (lf 3154239495)) (node (lf 33538124898317) (lf 1008889885857742872) (lf 33538124898317) (lf 33538124898317)) (node (lf 1080987069898670224) (lf 8043744299713359953998) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129722695761) (lf 8560226080294565445652) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1677910035) (lf 3219847) (lf 1677910035) (lf 1677910035)) (node (lf 1089971177395601554) (lf 7600833269868454576168) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15101255833) (lf 7248273456) (lf 15101255833) (lf 15101255833)) (node (lf 16712130775) (lf 891802893421166628) (lf 16712130775) (lf 16712130775))) (node (node (lf 121508719730837) (lf 16107044899) (lf 121508719730837) (lf 121508719730837)) (node (lf 1423205656064000028) (lf 119858310889516) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 778327) (lf 7453223273088327909388) (lf 778327) (lf 778327)) (node (lf 139105000128700) (lf 891806191956049962) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 9740205152083657146372) (lf 3260715) (lf 9002920936257845018680) (lf 9740205152083657146372)) (node (lf 26940786663461) (lf 8265123208911926280208) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 14362001480) (lf 1695823) (lf 1695823)) (node (lf 136905372803241) (lf 7453250299084138692628) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3288473613) (lf 3408215) (lf 990906274479308880) (lf 3288473613)) (node (lf 103915460059301) (lf 9298239960631389061144) (lf 103915460059301) (lf 103915460059301)) (node (lf 133605361361107) (lf 9298276037806919712880) (lf 133605361361107) (lf 133605361361107)) (node (lf 1990771) (lf 7453232293481722200100) (lf 1990771) (lf 1990771))) (node (node (lf 1677910037) (lf 9663963152) (lf 1677910037) (lf 1677910037)) (node (lf 135802102669479) (lf 11274879016) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 990902975072010314) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259417144) (lf 8560280132286187012132) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1319055) (lf 684626313029550096) (lf 1319055) (lf 1319055)) (node (lf 12617973920) (lf 954857684640268332) (lf 12617973920) (lf 12617973920)) (node (lf 942181) (lf 765688909715030028) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 1044932977064558640) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 945866977925742640) (lf 1335429)) (node (lf 10805780625) (lf 8264898028930557345808) (lf 10805780625) (lf 10805780625)) (node (lf 98531217821735768226848834) (lf 9298140892434703007788) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693605) (lf 846753703007846412) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3408183) (lf 8560235109484052758588) (lf 13624500363)) (node (lf 101166412513444) (lf 94568200896536) (lf 101166412513444) (lf 101166412513444)) (node (lf 5436465225) (lf 138552827412566) (lf 5436465225) (lf 5436465225)) (node (lf 68727060930661) (lf 9002812830075578630164) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 12013707411) (lf 3309923) (lf 12013707411) (lf 12013707411)) (node (lf 130853629149350) (lf 8855220867485170778140) (lf 130853629149350) (lf 130853629149350)) (node (lf 14832804051) (lf 909808494965243924) (lf 14832804051) (lf 14832804051)) (node (lf 68727597867109) (lf 936838887815643172) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12550627475) (lf 11543085091) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 9298086847040151207976) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 122610311331932) (lf 8389369947) (lf 8389369947)) (node (lf 8255135803) (lf 9002920926362240368678) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 11074183301) (lf 3490073) (lf 1098999263142838320) (lf 11074183301)) (node (lf 10773348923201055662114) (lf 95667175669776) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 6107553867) (lf 138550143057966) (lf 6107553867) (lf 6107553867)) (node (lf 16577798375) (lf 936825695555420172) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049477) (lf 3293511) (lf 8117513257211776352326) (lf 95118293049477)) (node (lf 8633913991695816810658) (lf 116558433779736) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62128917192777) (lf 1008919572671742024) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194319) (lf 8117459186528457113620) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182981044251920580612) (lf 3277173) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 91882494582086001678942224) (lf 8265096193911231774748) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12618104422856248573974) (lf 936838888822538276) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135043461982863572) (lf 8560118002699601379364) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 85837127537679366701088780) (lf 12214362166) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001260109995) (lf 783720897994670124) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766869) (lf 7674512144379207122956) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727329235005) (lf 936842186350526506) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1677860871) (lf 3227941) (lf 9002947954557074407474) (lf 1677860871)) (node (lf 88859811120682653817520134) (lf 927820693310603280) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436432397) (lf 138550679928886) (lf 5436432397) (lf 5436432397)) (node (lf 62129453998121) (lf 7453223277486374420500) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9731956871) (lf 3539279) (lf 9002956974950468698186) (lf 9731956871)) (node (lf 26941055082509) (lf 8855364980474223640600) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033618231379) (lf 8265105231896812109908) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129454063665) (lf 945837292856688660) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5838921751) (lf 3441021) (lf 5838921751) (lf 5838921751)) (node (lf 30239992635415) (lf 8855211866882985787432) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711852185) (lf 990895278289051708) (lf 16711852185) (lf 16711852185)) (node (lf 16577781975) (lf 8117477209723059650596) (lf 16577781975) (lf 16577781975))) (node (node (lf 8117414157133615939732) (lf 16644333688) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399599773) (lf 138550008840236) (lf 103916399599773) (lf 103916399599773)) (node (lf 1827031) (lf 8560027917512914272268) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 9002920928561263624234) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1812045835) (lf 3457325) (lf 9002956965054864048184) (lf 1812045835)) (node (lf 57727649128487) (lf 9150666003643397701648) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644900102929465358) (lf 16643981384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117020816129425576) (lf 828743699055116308) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 82209907429036952849072140) (lf 3539287) (lf 1098992666073202768) (lf 82209907429036952849072140)) (node (lf 846771849111306380) (lf 92369446043676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 133605092909203) (lf 1004403881369075724) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679219) (lf 747687705345048612) (lf 7852679219) (lf 7852679219))) (node (node (lf 12416393367) (lf 1008895936393117712) (lf 12416393367) (lf 12416393367)) (node (lf 1107986675685179542) (lf 119858042454056) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 138003542139083) (lf 122609103372362) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130793) (lf 9003056033251550101540) (lf 16712130793) (lf 16712130793))) (node (node (lf 1826971) (lf 9297843639466133225488) (lf 1826971) (lf 1826971)) (node (lf 1507488) (lf 1080958476085690412) (lf 1507488) (lf 1507488)) (node (lf 106994141370981130044981282) (lf 846753699786522636) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 936849882931986480) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1335435) (lf 3162383) (lf 1098989367538040880) (lf 1335435)) (node (lf 15100813457) (lf 6420241635954756255760) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821735768159698950) (lf 9298239971626505338924) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241445) (lf 8117459182130410602508) (lf 15638241445) (lf 15638241445))) (node (node (lf 15944059559941) (lf 3522871) (lf 9003002003250161090620) (lf 15944059559941)) (node (lf 127555698237604) (lf 7895981166252251250712) (lf 127555698237604) (lf 127555698237604)) (node (lf 53331750412361) (lf 138553095848026) (lf 53331750412361) (lf 53331750412361)) (node (lf 68726792429613) (lf 7748461254658811691028) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12013756563) (lf 3309929) (lf 12013756563) (lf 12013756563)) (node (lf 26941189365801) (lf 113260167282716) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443482325) (lf 945837291984273428) (lf 16443482325) (lf 16443482325)) (node (lf 13724936103172250681428) (lf 90167201628196) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14698373275) (lf 94562832187427) (lf 14698373275) (lf 14698373275)) (node (lf 67623924949019) (lf 9298122875837170237480) (lf 67623924949019) (lf 67623924949019)) (node (lf 68725987057749) (lf 127550597431391) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980598971) (lf 9002947947960004640806) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 122887) (lf 3391773) (lf 9002839868166017318962) (lf 122887)) (node (lf 95119098552453) (lf 100065222246416) (lf 95119098552453) (lf 95119098552453)) (node (lf 58829979639883) (lf 1008901980485648430) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911015) (lf 945832894810177548) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907479523466) (lf 3424585) (lf 990900776921169990) (lf 774704907479523466)) (node (lf 1417261) (lf 131951596797976) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461298454544) (lf 1135023662652096584) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040911055) (lf 7674755343157132083220) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321931657349) (lf 3375481) (lf 86321931657349) (lf 86321931657349)) (node (lf 32439284424723) (lf 8855401011470265925660) (lf 32439284424723) (lf 32439284424723)) (node (lf 16577650887) (lf 1044925280483532836) (lf 16577650887) (lf 16577650887)) (node (lf 2023543) (lf 7674692301558441803812) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736230924) (lf 589891) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1126003273486450842) (lf 9150368781461153497132) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053717661) (lf 666609717912698892) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658288700) (lf 7453286339975785627690) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1677860869) (lf 3162407) (lf 990889781804892210) (lf 1677860869)) (node (lf 100616656707719) (lf 8265069165716397735952) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315628113) (lf 117660227125306) (lf 7315628113) (lf 7315628113)) (node (lf 108807751456828358694338600) (lf 738671709997269012) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13892706443) (lf 3195219) (lf 1044946171472969802) (lf 13892706443)) (node (lf 59926672416781) (lf 8265123213309972791320) (lf 59926672416781) (lf 59926672416781)) (node (lf 102158438020456222141603906) (lf 8855419057754612645974) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111225898279995991998988336) (lf 1044916484659019796) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14429659287) (lf 3359103) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123407855654) (lf 6715398561528040243240) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117015867253227672) (lf 990900776048754758) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2039929) (lf 7748569349845961801764) (lf 2039929) (lf 2039929))) (node (node (lf 270359) (lf 1008919577168183374) (lf 270359) (lf 270359)) (node (lf 16980091053) (lf 8264961094718503436332) (lf 16980091053) (lf 16980091053)) (node (lf 12986944728738600452128) (lf 7674593209172499939340) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1007727) (lf 9002947950159027896362) (lf 1007727) (lf 1007727)))) (node (node (node (lf 5033287691) (lf 3457327) (lf 9003056044246666379320) (lf 5033287691)) (node (lf 3288670245) (lf 8043483061248158040088) (lf 3288670245) (lf 3288670245)) (node (lf 114912858300559) (lf 123159127523406) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449976939) (lf 936830091722620948) (lf 7449976939) (lf 7449976939))) (node (node (lf 936836693155233932) (lf 3318163) (lf 1044950569519480914) (lf 936836693155233932)) (node (lf 103365704188044) (lf 8264898035527627112476) (lf 103365704188044) (lf 103365704188044)) (node (lf 1089990970819895442) (lf 945832893937762316) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 7718199347) (lf 7305676355290286866468) (lf 7718199347) (lf 7718199347))) (node (node (lf 1269787) (lf 774708756574732316) (lf 1269787) (lf 1269787)) (node (lf 66524279136281) (lf 138549740404776) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407790235) (lf 990906273606893648) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905641238713) (lf 828753594659766310) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 999887088542466190) (lf 85771570872336) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15369674885) (lf 8265069181109560524844) (lf 15369674885) (lf 15369674885)) (node (lf 1876131) (lf 945832893065068556) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 1098979471933243440) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 936857579513495600) (lf 90119)) (node (lf 2214797329) (lf 6346436645261274316816) (lf 2214797329) (lf 2214797329)) (node (lf 15302557828) (lf 8855392013067104190508) (lf 15302557828) (lf 15302557828)) (node (lf 1925283) (lf 7674647252368028483596) (lf 1925283) (lf 1925283))) (node (node (lf 10403029131) (lf 3244337) (lf 8117477222917199183932) (lf 10403029131)) (node (lf 3825606697) (lf 92369177608216) (lf 3825606697) (lf 3825606697)) (node (lf 113813078204559) (lf 131955623329876) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943819) (lf 1098959680723877908) (lf 16040943819) (lf 16040943819))) (node (node (lf 1812111379) (lf 3490145) (lf 1099005860212736104) (lf 1812111379)) (node (lf 91277957943850287122137102) (lf 6715389547731715719196) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135158293) (lf 76973062479884) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 765702103854563364) (lf 16577880275) (lf 16577880275))) (node (node (lf 6107127819) (lf 774711505823563816) (lf 6107127819) (lf 6107127819)) (node (lf 16711622839) (lf 954855485617012776) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 990907373118521426) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615731) (lf 91266713255974) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 303109) (lf 3195157) (lf 1098992666072973360) (lf 303109)) (node (lf 417827) (lf 7600833256674315042832) (lf 417827) (lf 417827)) (node (lf 126458200121478) (lf 113261375242286) (lf 126458200121478) (lf 126458200121478)) (node (lf 7449944167) (lf 7748542315054057996300) (lf 7449944167) (lf 7449944167))) (node (node (lf 80999653353768227677749252) (lf 3522875) (lf 8560199086184591867974) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 95667712540696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843434513) (lf 138554572243056) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211023) (lf 7453331363877431509012) (lf 7584211023) (lf 7584211023))) (node (node (lf 15944596496403) (lf 3408241) (lf 15944596496403) (lf 15944596496403)) (node (lf 62125695688721) (lf 131951865233436) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443482325) (lf 81371108728852) (lf 16443482325) (lf 16443482325)) (node (lf 136905641320661) (lf 7748434241857140441124) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 51129237069845) (lf 1080958479508570156) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399648939) (lf 9298167911833444024360) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369941) (lf 6051198665889813790732) (lf 8389369941) (lf 8389369941)) (node (lf 16846119099) (lf 9003001991155533185062) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4765048839) (lf 3359007) (lf 9002902918560800620594) (lf 4765048839)) (node (lf 8412490009117514285188) (lf 117657408552976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128657491869899) (lf 113261912113206) (lf 128657491869899) (lf 128657491869899)) (node (lf 66528037642343) (lf 1044912086612508684) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140973575) (lf 3457357) (lf 7748569370736682729546) (lf 1140973575)) (node (lf 33538124898341) (lf 8264979098121896673304) (lf 33538124898341) (lf 33538124898341)) (node (lf 131956429430990) (lf 1135030259721961544) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129856946281) (lf 9002920916466635718676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954848892909928580) (lf 3506553) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 133602945163411) (lf 94569274638376) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711868629) (lf 114354578513968) (lf 16711868629) (lf 16711868629)) (node (lf 7986896951) (lf 7674737337554715590692) (lf 7986896951) (lf 7986896951))) (node (node (lf 121508719763613) (lf 15033172003) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860077) (lf 113261241024556) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232471708) (lf 6789140486433576091660) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067049149) (lf 8560136020396645777450) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4899282969) (lf 3162411) (lf 8560136028093227171896) (lf 4899282969)) (node (lf 8486322021408760414342) (lf 8265105194513416765456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1495245659191197708) (lf 138550948364346) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 136905372803301) (lf 9002758786880050085908) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1187857) (lf 3424597) (lf 945870278205522000) (lf 1187857)) (node (lf 90673421238059478307651596) (lf 9150593950447406153752) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 120410953392339) (lf 9150593986731289870426) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175186128) (lf 6789149506826970382372) (lf 16175186128) (lf 16175186128))) (node (node (lf 14429905047) (lf 3506559) (lf 14429905047) (lf 14429905047)) (node (lf 101717107957911) (lf 9297942731852075089960) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 936859779543466058) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943288) (lf 8117513238520078680100) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86441664369572614215221262) (lf 6346364587667236257808) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516151) (lf 8264979109117012951084) (lf 516151) (lf 516151)) (node (lf 15101304993) (lf 6936741460621285212172) (lf 15101304993) (lf 15101304993)) (node (lf 2056415) (lf 1044928579286925354) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 108858899480624) (lf 1106053)) (node (lf 10805813393) (lf 7600815242275805528080) (lf 10805813393) (lf 10805813393)) (node (lf 43435608825863) (lf 9150548925446248644652) (lf 43435608825863) (lf 43435608825863)) (node (lf 7852597349) (lf 9002839847275296391180) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3309875) (lf 8560226102284798001212) (lf 13624270987)) (node (lf 128104447402149) (lf 8855193843688383250456) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125265038) (lf 123159664394326) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15772246187) (lf 8117369114535909539860) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570453523) (lf 3195235) (lf 5570453523) (lf 5570453523)) (node (lf 131403384971407) (lf 9297933718055750565916) (lf 131403384971407) (lf 131403384971407)) (node (lf 1745107) (lf 1004403881905946644) (lf 1745107) (lf 1745107)) (node (lf 16309182643) (lf 846766893926055972) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537361547) (lf 1080956280485314600) (lf 10537361547) (lf 10537361547)) (node (lf 16711622825) (lf 1134999473396187176) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057755) (lf 1098993765584724050) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255332411) (lf 7748542329347709157414) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 10000375941) (lf 3375385) (lf 1098993765584617520) (lf 10000375941)) (node (lf 1466531) (lf 8855211853688846254096) (lf 1466531) (lf 1466531)) (node (lf 7047094345) (lf 123156980039726) (lf 7047094345) (lf 7047094345)) (node (lf 7986798663) (lf 7748569336651822268428) (lf 7986798663) (lf 7986798663))) (node (node (lf 86321394720901) (lf 3162439) (lf 8117504250012521594950) (lf 86321394720901)) (node (lf 129204361732267) (lf 102264782405656) (lf 129204361732267) (lf 129204361732267)) (node (lf 7584096337) (lf 8265123229802647207990) (lf 7584096337) (lf 7584096337)) (node (lf 7449731119) (lf 846758101054357524) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182728842672787832836) (lf 3506545) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 62125695639569) (lf 981870486714122268) (lf 62125695639569) (lf 62125695639569)) (node (lf 65426781003847) (lf 1098959680724262932) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461525) (lf 7453313358275015016484) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 51131384569877) (lf 11677491246) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001394393259) (lf 95669054717996) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890978005) (lf 6936642381429482881036) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889558125) (lf 846770192460939306) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13355901063) (lf 3522847) (lf 9002920932959310135346) (lf 13355901063)) (node (lf 30239724216359) (lf 136349106503696) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173398212746) (lf 123157516910646) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 66528037642341) (lf 6567779561946705330196) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5301985295) (lf 3440975) (lf 8117513259410799607882) (lf 5301985295)) (node (lf 59927477723179) (lf 1080947480969412632) (lf 59927477723179) (lf 59927477723179)) (node (lf 1080987069898670224) (lf 9298122896727891165262) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129722695729) (lf 936830093601931284) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1677910023) (lf 3375485) (lf 1677910023) (lf 1677910023)) (node (lf 1089973376418857106) (lf 7822194198753371848744) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16711868569) (lf 7248535600) (lf 16711868569) (lf 16711868569)) (node (lf 16712130743) (lf 9002902910864219226148) (lf 16712130743) (lf 16712130743))) (node (node (lf 121508719730829) (lf 16107462768) (lf 121508719730829) (lf 121508719730829)) (node (lf 12685107373) (lf 123156845821996) (lf 12685107373) (lf 12685107373)) (node (lf 778319) (lf 7674584201973245181964) (lf 778319) (lf 778319)) (node (lf 139104999932092) (lf 7748542331546732412970) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 9740205152083657228294) (lf 3309867) (lf 8117504242315940200504) (lf 9740205152083657228294)) (node (lf 2751782949) (lf 9298140877041540218896) (lf 2751782949) (lf 2751782949)) (node (lf 44535523139655) (lf 14630469704) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117024664621465828) (lf 8117333085738890510356) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5435957261) (lf 3424599) (lf 9003002014245277368400) (lf 5435957261)) (node (lf 95119232770189) (lf 9298275989428408090648) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410819158163) (lf 666609717040283660) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986913395) (lf 7674593222366639472676) (lf 7986913395) (lf 7986913395))) (node (node (lf 2214797333) (lf 10939924496) (lf 2214797333) (lf 2214797333)) (node (lf 135801968418983) (lf 113260972589096) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357895706) (lf 1004423676739420234) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710125199416) (lf 990882085223497764) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1826977) (lf 7822104113566684741648) (lf 1826977) (lf 1826977)) (node (lf 1540280) (lf 963864884029227052) (lf 1540280) (lf 1540280)) (node (lf 876647) (lf 9002776796880513089548) (lf 876647) (lf 876647)) (node (lf 137455464202462) (lf 97863783039024) (lf 137455464202462) (lf 137455464202462))))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 990902974870536240) (lf 1138823)) (node (lf 1319065) (lf 8855193839290336739344) (lf 1319065) (lf 1319065)) (node (lf 98530627489893313900199942) (lf 8855446056262632734764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564517) (lf 9002857861673805905932) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3424567) (lf 945859283089244220) (lf 1155085)) (node (lf 1044936279962468516) (lf 6715389545532692463640) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6510223439) (lf 123159932829786) (lf 6510223439) (lf 6510223439)) (node (lf 8389533805) (lf 7305739396888977145876) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161191059) (lf 3342691) (lf 14161191059) (lf 14161191059)) (node (lf 130853629149326) (lf 100066027552796) (lf 130853629149326) (lf 130853629149326)) (node (lf 16443416787) (lf 1004413777510744084) (lf 16443416787) (lf 16443416787)) (node (lf 68727597867093) (lf 945846087204601892) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698111123) (lf 11544059948) (lf 14698111123) (lf 14698111123)) (node (lf 33539064487979) (lf 8043735271623384268840) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241869853) (lf 1098999263142838335) (lf 6241869853) (lf 6241869853)) (node (lf 16980599027) (lf 8117504232420335550502) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1220741) (lf 3522841) (lf 127550597431344) (lf 1220741)) (node (lf 88255274378863047984037892) (lf 783705504831881232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7181295691) (lf 927837185985019950) (lf 7181295691) (lf 7181295691)) (node (lf 15638257863) (lf 9002947933666353479692) (lf 15638257863) (lf 15638257863))) (node (node (lf 6346382602072256233604) (lf 3342663) (lf 8560235114981610897478) (lf 6346382602072256233604)) (node (lf 8633859947400709554314) (lf 117657945423896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750363153) (lf 1080977167783411784) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194287) (lf 8560181044298291658772) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981046450943836164) (lf 3309941) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11216124826914795094032) (lf 9298113862040845713436) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134471) (lf 945846088077295652) (lf 14430134471) (lf 14430134471)) (node (lf 1117027414004498644) (lf 828752498637864996) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 85837127663781805736280084) (lf 12483584058) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001260044443) (lf 7822203208151649861676) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733455517) (lf 7748299120674179547148) (lf 121510733455517) (lf 121510733455517)) (node (lf 68726792364093) (lf 990885382684278826) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4899086343) (lf 3260709) (lf 8117513246216660074546) (lf 4899086343)) (node (lf 100617059377319) (lf 954842291477479440) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315628107) (lf 12482838586) (lf 7315628107) (lf 7315628107)) (node (lf 66527500509225) (lf 7674584206371291693076) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11745239183) (lf 3244369) (lf 8560280153176907939914) (lf 11745239183)) (node (lf 59926672416805) (lf 9150512885654113337368) (lf 59926672416805) (lf 59926672416805)) (node (lf 63228026200147) (lf 8265123246295321624660) (lf 63228026200147) (lf 63228026200147)) (node (lf 70926083956785) (lf 8560280123490093989908) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10268893331) (lf 3473789) (lf 10268893331) (lf 10268893331)) (node (lf 65424633258023) (lf 9150359772062875484200) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711950489) (lf 1044938474623066172) (lf 16711950489) (lf 16711950489)) (node (lf 16577781943) (lf 8560199067492894195748) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117414155484147122316) (lf 16643981379) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100906021037) (lf 819749695013699628) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827023) (lf 738667311950757900) (lf 1827023) (lf 1827023)) (node (lf 1056879) (lf 8117504234619358806058) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2885787659) (lf 3359023) (lf 8560280143281303289912) (lf 2885787659)) (node (lf 3825541159) (lf 9298239956233342550032) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644900102929432590) (lf 16912449608) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117024664621465768) (lf 846758097833033748) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 114908697059469) (lf 3359067) (lf 8560280157574954451026) (lf 114908697059469)) (node (lf 103365704237220) (lf 6715371533333206204444) (lf 103365704237220) (lf 103365704237220)) (node (lf 1089990970954121427) (lf 891789698409218060) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 7986896979) (lf 9002758795676143108132) (lf 7986896979) (lf 7986896979))) (node (node (lf 12416393365) (lf 1080953530431176720) (lf 12416393365) (lf 12416393365)) (node (lf 1107986125593821334) (lf 123156577386536) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510733373595) (lf 1098989367538212938) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456441) (lf 1098968476817391652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237135) (lf 6198808649475800924176) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 1116987273641525292) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 891789696731316236) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 990893079265738800) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 729663413244969092) (lf 3375377) (lf 945870276460675120) (lf 729663413244969092)) (node (lf 1843361) (lf 94567664025616) (lf 1843361) (lf 1843361)) (node (lf 118211393151111) (lf 9298276000423524368428) (lf 118211393151111) (lf 118211393151111)) (node (lf 2007269) (lf 8560181039900245147660) (lf 2007269) (lf 2007269))) (node (node (lf 24740957921293) (lf 3277113) (lf 1044938474891575356) (lf 24740957921293)) (node (lf 1400875) (lf 8043555118842196099096) (lf 1400875) (lf 1400875)) (node (lf 62127843434569) (lf 131956428636256) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389500973) (lf 8117396136133673811988) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161240211) (lf 3244397) (lf 14161240211) (lf 14161240211)) (node (lf 26941189365777) (lf 116558702215196) (lf 26941189365777) (lf 26941189365777)) (node (lf 14832803989) (lf 990873288258060308) (lf 14832803989) (lf 14832803989)) (node (lf 13724918087124272316500) (lf 1098968476816900132) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 8043618171440365453450) (lf 94568939323436) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94902964506261946789871642) (lf 8265123222106065813544) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555767837) (lf 1099005860212703327) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315739) (lf 8117513239619590307878) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 188423) (lf 3440925) (lf 8117414167024857743410) (lf 188423)) (node (lf 125905692598437) (lf 102264245534736) (lf 125905692598437) (lf 125905692598437)) (node (lf 50033081278475) (lf 1080959575597318190) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577781959) (lf 9002956940865608237068) (lf 16577781959) (lf 16577781959))) (node (node (lf 774704907278172292) (lf 3490121) (lf 9003002008747719229510) (lf 774704907278172292)) (node (lf 26941055131685) (lf 136349643374616) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353743) (lf 1080981565829988424) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040911023) (lf 7748542319452104507412) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525703317) (lf 3408249) (lf 117108525703317) (lf 117108525703317)) (node (lf 63225878470707) (lf 9298122869240100470812) (lf 63225878470707) (lf 63225878470707)) (node (lf 14430036119) (lf 90167201751076) (lf 14430036119) (lf 14430036119)) (node (lf 8121147507) (lf 8117414159328276348964) (lf 8121147507) (lf 8121147507))) (node (node (lf 103914386186381) (lf 13825761358) (lf 103914386186381) (lf 103914386186381)) (node (lf 1126003273486385306) (lf 9297942734051098345516) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1135030266232520916) (lf 9002677717688710758412) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792889672121417788) (lf 801734199408476202) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4899151877) (lf 3211559) (lf 9003001997752602951730) (lf 4899151877)) (node (lf 127005875298439) (lf 8855364976076177129488) (lf 127005875298439) (lf 127005875298439)) (node (lf 6241787917) (lf 119859250413626) (lf 6241787917) (lf 6241787917)) (node (lf 108807751488355205353373736) (lf 9002749779680795328532) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11745222791) (lf 3277139) (lf 9003056054142271029322) (lf 11745222791)) (node (lf 33538124849165) (lf 8855419023669752184856) (lf 33538124849165) (lf 33538124849165)) (node (lf 102157552558725185994768402) (lf 9298140915524447191126) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111225898279995991730552880) (lf 9003056024455457079316) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12282159251) (lf 3383707) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 783718698971414568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136353804877976) (lf 1004423676470984774) (lf 136353804877976) (lf 136353804877976)) (node (lf 66528440393833) (lf 8117504231320823922724) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 270351) (lf 1080977171206242382) (lf 270351) (lf 270351)) (node (lf 16980091037) (lf 8855256905078282829868) (lf 16980091037) (lf 16980091037)) (node (lf 12987084341976450695200) (lf 8117315066942334484492) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 974959) (lf 8117513241818613563434) (lf 974959) (lf 974959)))) (node (node (node (lf 2885902347) (lf 3506479) (lf 1098979471933669432) (lf 2885902347)) (node (lf 57727649128485) (lf 8264843990133075312664) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967751) (lf 131955220676686) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315742795) (lf 945837291111579668) (lf 7315742795) (lf 7315742795))) (node (node (lf 114359947894926) (lf 3375457) (lf 1098993765584830546) (lf 114359947894926)) (node (lf 1433647) (lf 8855193845887406506012) (lf 1433647) (lf 1433647)) (node (lf 1089990970954113170) (lf 990868890009985036) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16577896691) (lf 7453250307880231714852) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946378259) (lf 783715955829489692) (lf 1946378259) (lf 1946378259)) (node (lf 66524279021593) (lf 6863008542915004121128) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675210) (lf 1004423677142073424) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712114361) (lf 909818389160394790) (lf 16712114361) (lf 16712114361))) (node (node (lf 1318945) (lf 702640711539064848) (lf 1318945) (lf 1318945)) (node (lf 1867988) (lf 8855364991469339918380) (lf 1867988) (lf 1867988)) (node (lf 1925351) (lf 990868890009862156) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 936852081955274800) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155655) (lf 3293443) (lf 945864778902454320) (lf 155655)) (node (lf 6509830169) (lf 6420223621556246741008) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 9298113870836938735660) (lf 1630279) (lf 1630279)) (node (lf 1089999768121016482) (lf 9002812825677532119052) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 11476770955) (lf 3309873) (lf 9002920938456868274236) (lf 11476770955)) (node (lf 7046832169) (lf 7822176175558769311768) (lf 7046832169) (lf 7046832169)) (node (lf 8781650092566125297862) (lf 136353669906516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943787) (lf 7305712375291212873748) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 3514795) (lf 3422724115) (lf 3422724115)) (node (lf 91277957943849737030778894) (lf 774704902646890524) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327672045589) (lf 122604942622732) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880243) (lf 9002776810074652622884) (lf 16577880243) (lf 16577880243))) (node (node (lf 6107389979) (lf 11274616867) (lf 6107389979) (lf 6107389979)) (node (lf 101717107875993) (lf 981877083783888936) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810525) (lf 1004423677276291154) (lf 1810525) (lf 1810525)) (node (lf 8389615723) (lf 9002812839971183280166) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1409392645) (lf 3277077) (lf 990907372917112880) (lf 1409392645)) (node (lf 1351843) (lf 7822194185559232315408) (lf 1351843) (lf 1351843)) (node (lf 1035945575865442438) (lf 116559910174766) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7986815079) (lf 8117477196528920117260) (lf 7986815079) (lf 7986815079))) (node (node (lf 86321394720907) (lf 3277117) (lf 909835983628353606) (lf 86321394720907)) (node (lf 90068884532266470469812234) (lf 8264925054926368129048) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6510223433) (lf 138555109113976) (lf 6510223433) (lf 6510223433)) (node (lf 7584210991) (lf 7674692292762348781588) (lf 7584210991) (lf 7584210991))) (node (node (lf 46730922074131) (lf 3441009) (lf 46730922074131) (lf 46730922074131)) (node (lf 26941055115281) (lf 136349911810076) (lf 26941055115281) (lf 26941055115281)) (node (lf 14832803989) (lf 81371108990996) (lf 14832803989) (lf 14832803989)) (node (lf 139104664576213) (lf 8117369123332002562084) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 18143888187405) (lf 1135001675037114412) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399648923) (lf 9150666016837537234984) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241820701) (lf 666609713886167052) (lf 6241820701) (lf 6241820701)) (node (lf 9298289549712696230074) (lf 1044926380263669798) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 7748542335944778924082) (lf 11208351879)) (node (lf 1026913085091496068) (lf 119856431841296) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 119860593516682) (lf 116560447045686) (lf 119860593516682) (lf 119860593516682)) (node (lf 62129454243913) (lf 9003056020057410568204) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3154255887) (lf 3490125) (lf 8117504252211544850506) (lf 3154255887)) (node (lf 24741897609229) (lf 927825091357114392) (lf 24741897609229) (lf 24741897609229)) (node (lf 123159329751184) (lf 1117024657037197384) (lf 123159329751184) (lf 123159329751184)) (node (lf 62129856946225) (lf 7748569341049868779540) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954848893111279748) (lf 3539321) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 837769598262853778) (lf 6715389554328785485864) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14430150809) (lf 122610311200816) (lf 14430150809) (lf 14430150809)) (node (lf 7986667575) (lf 8117459195324550135844) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914386137229) (lf 15033720928) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860061) (lf 116559775957036) (lf 68723570860061) (lf 68723570860061)) (node (lf 794719) (lf 6936714439023520940044) (lf 794719) (lf 794719)) (node (lf 139104664395965) (lf 846770195682263082) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9740061028098951397380) (lf 3195179) (lf 9002902921859335503928) (lf 9740061028098951397380)) (node (lf 8486322024707295297670) (lf 8855401004873196158992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124504285802479628) (lf 13825065032) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 132506789388457) (lf 6789167512429386874900) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3288473615) (lf 3539285) (lf 9002956978249003581520) (lf 3288473615)) (node (lf 90673421238057828838834188) (lf 9298167903037351002136) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 133605092925651) (lf 9298167939321234718810) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507124957392) (lf 6936723459416915230756) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 7896026202252887867526) (lf 3539327) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669491) (lf 100066832859176) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626072694859) (lf 1004417079669555274) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259515448) (lf 8560235096289913225252) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1319067) (lf 83572547584016) (lf 1319067) (lf 1319067)) (node (lf 516143) (lf 8855274919476792344620) (lf 516143) (lf 516143)) (node (lf 15101206689) (lf 7305676342096147333132) (lf 15101206689) (lf 15101206689)) (node (lf 2023663) (lf 1098971775352274986) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 1098987168514752560) (lf 1138821)) (node (lf 1319069) (lf 7822176171160722800656) (lf 1319069) (lf 1319069)) (node (lf 47834057990151) (lf 9298122878036193493036) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047258149) (lf 7748479264659274694668) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476885643) (lf 3326259) (lf 9002947960054632546364) (lf 11476885643)) (node (lf 128105521160359) (lf 9297915701458217795608) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092016033906830) (lf 131955757547606) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194667) (lf 8560090972305744085012) (lf 7584194667) (lf 7584194667))) (node (node (lf 10134659219) (lf 3228003) (lf 10134659219) (lf 10134659219)) (node (lf 131403384938639) (lf 95667980976156) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416787) (lf 891794096455729172) (lf 16443416787) (lf 16443416787)) (node (lf 9224480056519836713138) (lf 891802890870849572) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550643867) (lf 1080956277062393896) (lf 12550643867) (lf 12550643867)) (node (lf 16711622809) (lf 8265069178910537269288) (lf 16711622809) (lf 16711622809)) (node (lf 53332555816989) (lf 1044956066809110620) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255266907) (lf 8117477210822571278374) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 11074117765) (lf 3408153) (lf 1044956066809086000) (lf 11074117765)) (node (lf 1351717) (lf 9150359758868735950864) (lf 1351717) (lf 1351717)) (node (lf 1477237857751474246) (lf 131953073193006) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 6912794663) (lf 8117504218126684389388) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743109) (lf 3211591) (lf 936857581392625734) (lf 95117487743109)) (node (lf 129205167038635) (lf 10201137176) (lf 129205167038635) (lf 129205167038635)) (node (lf 6510223377) (lf 9150666024534118629430) (lf 6510223377) (lf 6510223377)) (node (lf 16175194347) (lf 7453376399873705295892) (lf 16175194347) (lf 16175194347))) (node (node (lf 83418980732527781374738436) (lf 3539313) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11215841098488869093392) (lf 1134992876326420508) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12617996332616565440534) (lf 891802892548751396) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9298276040563618513108) (lf 7674674287159932289060) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 51131384569869) (lf 12214255651) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001394393243) (lf 6715398563727063498796) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218715) (lf 7305577262904345001996) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366109) (lf 891806189405732906) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13356032135) (lf 3178789) (lf 7748569357542543196210) (lf 13356032135)) (node (lf 56628540203047) (lf 138548129792016) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241787979) (lf 131953610063926) (lf 6241787979) (lf 6241787979)) (node (lf 66528037642313) (lf 6936714443421567451156) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81605370723237347941498886) (lf 3457359) (lf 8560235117180634153034) (lf 81605370723237347941498886)) (node (lf 59926403964941) (lf 1134990677303164952) (lf 59926403964941) (lf 59926403964941)) (node (lf 131956429430928) (lf 8855446074954330406990) (lf 131956429430928) (lf 131956429430928)) (node (lf 70926084186161) (lf 9002947938064399990804) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 3691192343) (lf 3391869) (lf 3691192343) (lf 3691192343)) (node (lf 8929061901273685835922) (lf 7895981175048344272936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711950549) (lf 134148203995184) (lf 16711950549) (lf 16711950549)) (node (lf 16577880279) (lf 7674755351953225105444) (lf 16577880279) (lf 16577880279))) (node (node (lf 6936696433977169445004) (lf 16107044931) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107357) (lf 131952938975276) (lf 12685107357) (lf 12685107357)) (node (lf 1843423) (lf 7748371178268217606156) (lf 1843423) (lf 1843423)) (node (lf 139104597278908) (lf 8560199070791429079082) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 9740205152083657228292) (lf 3326251) (lf 8117513249515194957880) (lf 9740205152083657228292)) (node (lf 57727112241189) (lf 8855446040869469945872) (lf 57727112241189) (lf 57727112241189)) (node (lf 43435743043599) (lf 15033172040) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150666052579048063144) (lf 765693307761541140) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 44533509398541) (lf 3473751) (lf 1044949470007853136) (lf 44533509398541)) (node (lf 103915460059277) (lf 6346436651858344083484) (lf 103915460059277) (lf 103915460059277)) (node (lf 133605361377491) (lf 1004384090159480844) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255348851) (lf 8117315080136474017828) (lf 8255348851) (lf 8255348851))) (node (node (lf 3825410069) (lf 9664225296) (lf 3825410069) (lf 3825410069)) (node (lf 1107986675685277862) (lf 116559507521576) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 121510733439179) (lf 1044946171204460618) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554793) (lf 9003001990056021557284) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269911) (lf 8855121781696298680336) (lf 1269911) (lf 1269911)) (node (lf 12617973920) (lf 981879282807144492) (lf 12617973920) (lf 12617973920)) (node (lf 942183) (lf 801717702841729036) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 1098976173398310960) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 1044946171204288560) (lf 1204359)) (node (lf 15100813465) (lf 9150341744470226436112) (lf 15100813465) (lf 15100813465)) (node (lf 98531217785703672605851654) (lf 9298167914032467279916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 7453376395475658784780) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559947) (lf 3473719) (lf 8560280145480326545468) (lf 15944059559947)) (node (lf 127554691580068) (lf 774702703623634968) (lf 127554691580068) (lf 127554691580068)) (node (lf 7583965263) (lf 131956025983066) (lf 7583965263) (lf 7583965263)) (node (lf 68727060930605) (lf 7453313349478921994260) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013723795) (lf 3178857) (lf 12013723795) (lf 12013723795)) (node (lf 130853629116558) (lf 102265050841116) (lf 130853629116558) (lf 130853629116558)) (node (lf 14295916693) (lf 936830092729516052) (lf 14295916693) (lf 14295916693)) (node (lf 112434676557187077582389332) (lf 990882084149395492) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12550627467) (lf 11543273516) (lf 12550627467) (lf 12550627467)) (node (lf 32439015923739) (lf 8265096200508301541416) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605853) (lf 1098999263142862940) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 8560226090190170095654) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1351813) (lf 3326235) (lf 1099005860212703280) (lf 1351813)) (node (lf 10773348921001831055364) (lf 8855220860888101011472) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7181393995) (lf 954858784151896110) (lf 7181393995) (lf 7181393995)) (node (lf 15638257831) (lf 8117513225325939146764) (lf 15638257831) (lf 15638257831))) (node (node (lf 702640716170477700) (lf 3375433) (lf 945864780647383110) (lf 702640716170477700)) (node (lf 8633913990596238000266) (lf 119856968712216) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843385361) (lf 1135020364117164104) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943823) (lf 891794097328144404) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981046451145187332) (lf 3342709) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11216124826914660876304) (lf 8043744272225569259548) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16577650899) (lf 990882084351082532) (lf 16577650899) (lf 16577650899)) (node (lf 1135041812513980628) (lf 9002839860469435924516) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85837127663781805736280076) (lf 589859) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 846779546229620890) (lf 8264925065921484406828) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 139103322218709) (lf 8117234002149041668108) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672658419804) (lf 1044928579018031146) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2751668231) (lf 3309861) (lf 8560235103986494619698) (lf 2751668231)) (node (lf 96218610196615) (lf 1008885487811231760) (lf 96218610196615) (lf 96218610196615)) (node (lf 6241738765) (lf 113262180548666) (lf 6241738765) (lf 6241738765)) (node (lf 108807751488355205487820840) (lf 8117306064141126238228) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13892722831) (lf 3342673) (lf 990902975944425546) (lf 13892722831)) (node (lf 33538393350157) (lf 9298086838244058185752) (lf 33538393350157) (lf 33538393350157)) (node (lf 50033483997203) (lf 9298167936022699835476) (lf 50033483997203) (lf 50033483997203)) (node (lf 111225898279995991999184976) (lf 990873289130475540) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10268893319) (lf 3506557) (lf 10268893319) (lf 10268893319)) (node (lf 65424633258007) (lf 9297933724652820332584) (lf 65424633258007) (lf 65424633258007)) (node (lf 136354475983060) (lf 909835982755938374) (lf 136354475983060) (lf 136354475983060)) (node (lf 16577650871) (lf 909817291930681380) (lf 16577650871) (lf 16577650871))) (node (node (lf 8117414157133615890572) (lf 16912769148) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100906021021) (lf 7600878308063751618604) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843297) (lf 9002749775282748817420) (lf 1843297) (lf 1843297)) (node (lf 1056863) (lf 8560226092389193351210) (lf 1056863) (lf 1056863)))) (node (node (node (lf 5033271307) (lf 3408175) (lf 990893080339775544) (lf 5033271307)) (node (lf 7046766631) (lf 85772107743256) (lf 7046766631) (lf 7046766631)) (node (lf 114912858300615) (lf 116562057658446) (lf 114912858300615) (lf 114912858300615)) (node (lf 1117024664621449384) (lf 891794094777827348) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 114909770817677) (lf 3391835) (lf 990907373990936658) (lf 114909770817677)) (node (lf 95119165653132) (lf 756690504137375772) (lf 95119165653132) (lf 95119165653132)) (node (lf 981902380739747986) (lf 1004413776973873164) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8255332435) (lf 765702099828031524) (lf 8255332435) (lf 8255332435))) (node (node (lf 12416458905) (lf 774708756306296856) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 131952670539816) (lf 1515577) (lf 1515577)) (node (lf 138003542139035) (lf 1099000918181838922) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130745) (lf 765703199339659302) (lf 16712130745) (lf 16712130745))) (node (node (lf 1826967) (lf 6346382602065745772560) (lf 1826967) (lf 1826967)) (node (lf 614467) (lf 1135001672419442732) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 909804095509233676) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 1044936275599491120) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1089541) (lf 3457297) (lf 990906273405468720) (lf 1089541)) (node (lf 303139) (lf 6715389541134645952528) (lf 303139) (lf 303139)) (node (lf 126458200178887) (lf 100067235512366) (lf 126458200178887) (lf 126458200178887)) (node (lf 16443547813) (lf 891789699281633292) (lf 16443547813) (lf 16443547813))) (node (node (lf 1946296333) (lf 3359035) (lf 9003056046445689634876) (lf 1946296333)) (node (lf 32438747504683) (lf 8855211858086892765208) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523123217) (lf 136354475212896) (lf 44535523123217) (lf 44535523123217)) (node (lf 110016824881924623630630956) (lf 8560117993903508357140) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161436819) (lf 3260781) (lf 14161436819) (lf 14161436819)) (node (lf 62125695688749) (lf 117658213859356) (lf 62125695688749) (lf 62125695688749)) (node (lf 2007253) (lf 1004423673115541524) (lf 2007253) (lf 2007253)) (node (lf 13724936101522781798484) (lf 7305712384087305895972) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1286173) (lf 927836092177694764) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 8855419032465845207080) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402717) (lf 1099005867393450088) (lf 8389402717) (lf 8389402717)) (node (lf 16846315707) (lf 945847188461338662) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 319495) (lf 3473693) (lf 7453376416366379712562) (lf 319495)) (node (lf 125905424130181) (lf 9664266256) (lf 125905424130181) (lf 125905424130181)) (node (lf 99740291233317385788735498) (lf 8265069182209072152622) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781927) (lf 8560280119092047478796) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907479523460) (lf 3162443) (lf 1044943972449714246) (lf 774704907479523460)) (node (lf 33538393350187) (lf 138548666662936) (lf 33538393350187) (lf 33538393350187)) (node (lf 123709085573265) (lf 1008926169741606984) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040714415) (lf 8117477200926966628372) (lf 16040714415) (lf 16040714415))) (node (node (lf 702645114753925252) (lf 3424633) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11289920813158002606098) (lf 9298140883638609985564) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16577650839) (lf 90167202013220) (lf 16577650839) (lf 16577650839)) (node (lf 8121147495) (lf 8560136017098110894116) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506572230797) (lf 14227767331) (lf 121506572230797) (lf 121506572230797)) (node (lf 1126002723126591642) (lf 100067101294636) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1008927827197329564) (lf 6125057699778824273932) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792886373586534460) (lf 9002812842170206535722) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2751668241) (lf 3227943) (lf 1044932977333436466) (lf 2751668241)) (node (lf 6715398561535624495238) (lf 8855391997673941401616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315529741) (lf 123157785346106) (lf 7315529741) (lf 7315529741)) (node (lf 136905372803303) (lf 747678905225494548) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13892706439) (lf 3293523) (lf 1098989367538319434) (lf 13892706439)) (node (lf 59927477723173) (lf 9150566928849641881624) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438002440724053245970) (lf 8855446079352376918102) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 111225898279994892218925104) (lf 1098959680724369428) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14429642899) (lf 3408255) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 8264925063722461151272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136354475983000) (lf 1044943972181205062) (lf 136354475983000) (lf 136354475983000)) (node (lf 70926621122665) (lf 8560226089090658467876) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 221207) (lf 1080987066810892384) (lf 221207) (lf 221207)) (node (lf 139100905906333) (lf 9150404810258172526636) (lf 139100905906333) (lf 139100905906333)) (node (lf 106390194929471084095471648) (lf 9002758782482003574796) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 115457138689183988937637950) (lf 8560280135584721895466) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 5033385995) (lf 3522863) (lf 7674737350748855124028) (lf 5033385995)) (node (lf 3825541157) (lf 9150287705672744402968) (lf 3825541157) (lf 3825541157)) (node (lf 114912858267791) (lf 136353267253326) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315742763) (lf 990873288056373268) (lf 7315742763) (lf 7315742763))) (node (node (lf 114359947894924) (lf 3408225) (lf 1044956067077619804) (lf 114359947894924)) (node (lf 26941189349415) (lf 9297915703657241051164) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 990868890211549196) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 7674611236765148987428) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946378251) (lf 10469269532) (lf 1946378251) (lf 1946378251)) (node (lf 11511308765289750265880) (lf 9297978760649094119464) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8191345281055680184474) (lf 114356457824336) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712016057) (lf 936839987327270950) (lf 16712016057) (lf 16712016057))) (node (node (lf 2214830105) (lf 8264843985735028801552) (lf 2214830105) (lf 2214830105)) (node (lf 1736836) (lf 9150512896649229615148) (lf 1736836) (lf 1736836)) (node (lf 1990887) (lf 1044912086343614476) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 990895278289027120) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p38535 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x175424444878baa121a246c5d509190996114826484c308a413042678452099a15bc22b056d0d1e1168346869708b41a5425f8452097a2a0c5d30a810d3e116834e869308b41a4434d845a0d3215cc22b057116162e885848b0317442c0457f8ba215fa2c1c5d10b0517a62e785e8a42f08ac90b51ff844e47fa8f1c20f23c546461169190a4ef00c48a051478452451a294c0350a5149d61e68c62a4e7185c39852718d6a1b9a937c0fd008e098a41dc5c70bba23fc4a8883b07c606048b281b70182025407c526d986203540fd526b82e249a64808831928220c2933c6b5062949962ff8730a4c72264478c90711e122564a08894a4c3011c0fd525f8d6a1b8a92ec21301f9496e12f8261001a17d412352598a3a050292bc21507e149564148934861f1fb418781faa4a7037406c801c9fff39fc7ff81a91bf9494606a9156a49f06040da524d8fee167491c924b840624240da88439156210a924c1870f26134c2b55247842605e2922c79b077117862e385e0a487174c2e78556a48318dc339523f8d621abc303523d8b8e1fdc2ee87632477240449fc941127d48e62e382030b3a177291bc621017d48d63f087c8a4671c3408f84f8a46346649138606a45f079c0f78178a45b19fc03a85f3054a2454437c8a910dd48ae0f681f702f148a62e985cf0ab5489e31f863b0fd90cfe112833ea44b0b641718dc2a447045427c52218f360eea90fc6290082196c90ec06b1237246c409c8fb1025486e31a8422917f08a431b826090eb22fc43a5219818e0c1290bc68d01260ada90ac20f07d50926113861f049137866f092131bca0b0c7095213a2120afc6f54de19bc237cc1668e00a4230c4c907c6bd0d72181a906c22300ea0a9a905cca3193247a46535209844e0a2c1b88266a40f1fc43dd52058dfe1c0c1df5203844602041535201844e0bc48fc51ff8c4200dc12351fd821200ac282916722be04ca414c8fb105147ee0178240a3f300bc12451f78f8e47d628d8732905722a441540bf806e02fa8f9c5fd0bfe1e9a8f8c5f70bf21e9a893c641224d47be10e83eea3db08741f851eb8d4e0f9c19280c7060547a63f887890d2a164c3de86db23cf253c4a88924a3cb035407d51e387ba0fc28f0c6a70d2e1b6a8efc5c70ff212e42ef51dd84320fc28c0c611004a46028edc865109d47664448822a3af46ec3f651d5843646da8e9c7750fd9474604082a49113252444444fd823e13f21aec3e506b9473e02480e1084d47361b19126a39700bc05f51c98112111a8e3c191031a111a8e2c5d302c600740c581faa387257443a4e5f9c9609b472f51c18b8e177c0d991bf91fe46f64a8883aa3771e5c3ca8606a37308648dbc0d501f946d6789826d1efd091634286c0817f089c12240bb8176003c05f42638452098a8d9c0890891449e1149126a3630e141f951af8d121124222801b0f3a181a8d6c1e101e503fe10c80fea357060c2b651a98d4e0c8c36e51a78d4e093418251a58112112a8d1c79d09d61602482c9071209468610c80fca33f0f6c3e5519d805a043c00e519b8f46466635787eca32f17443d287eca32b00d42005193843a0fca8c8c70d023e0d2a8c7c0d503af086407c41d583aa079c0eb518d8c1e08da8c5c62f008a10628c4c235230f01a48c2c8511023252c40851838d6a1b928c0c21f05be08e28bfc16900d545f60cf85c2a2f7087c4278236a2f30a0c11a51778bea108a8bac7af0a0e1c7a8b9c21f00520b8411c5171875607ea48ec939123945be3d8871ea2db1d5c0b28370a2d7003c20051698a0a042409a51678c2a08e28b2c20303ca1774422895d11f9458e1fc86f1021213828b0c13522bf2154413c921104d1dbe3b787ec906720cc4838944a2bb148c0a0515b8d661b928acc1eb03d20c5c3f38372a2af1ad418b515587ca053c3a1835f0ed6090e448895d1275051e30d82428283051c0088140a2a7021c05a51518ee61fb28a3c637051e0da4025826482231a340498448821f044408781fa90b7451c42d514f8baa1afc247514d859a3c028a5c16303f5122e2ea848aa293218c459c8fb116522fe4ae8922915b252445f47fd8ffa22b28a3c949122d231649588c490cb252443248dd82b607ea402c80511b9246631484169003200448c488b900a222a457c801115d451629083fea2871884200485d92962172294c61d0a51450630c84008a5314a4201513f8fea1d9a89ec521080544ee31086191ba544e64a4885a90d324e44345137844e092289ac62b0cb544ce08a8511028944c6481881f9256207a897c20d015a07420b1c15f02c60072896c16102ba0072895c5d101ae034c00e84ed0b0215fc3448448a253055c0aa801ca24f013c1325125879e448e10783f083c7078c0f0878b07421ef4406c89f12ba2532405c6a7095a1fe42e480c70412177c47e8903101a202c47a881f125215b407984590db51ce6089834a85570aac18a47338e7217e43995121a23e37841708fb8a23f0b5416982bd1bd544766e18f1b059e3bda88dcf751e3a0b6c6eb511985c20b547015117831a06442254235843e08d288ad11514b6330c2578a5894b7129c255849314b544562549113895a125c6595111808e443e02581fa880b00c4202510d805a0512885c023004200946d2510985c60b641668de0a20f0b3416c82df1ded) (ReplayFast.packedGroup 6 0x327c593928d06ad4a4630b8672a51f06040db528d84064a3425385daa51b080c1e088ff237a0f6c1e88bd118c6060405181b69177022405e48b9836e46fc2ef4217964e4a3c10b85512545085e5bc8217116f29340318c72842f085c1ab8b79078231cc94685e90a96124426184bf1922328c63f865325421a94204842f116e22e445d88c9237a249c23a84710db207740f08459036d4a365bc8357251a31cc10b91ff25214a369508ca30986460c618831b25194a8e2d38c86a5430ca4946c3db17a148b68de882ea4134a5c2f0435786ae329c904835718e6329c946855124594a7e2f1912ea4db07841d0435798e62de494d928f06ae082c1f98383079e0f6494f83d917a2082c5bc89d3037a02b40e680a7225247ec69c8f17063649b294fcc5118c62f445bc918f01f230c406980d106360a7c126825f05623dda94ec1cd01fd0d5e9478357243d4a5e482892c903b232440e52898d7e0c5243ac54308490d5e5938ca7251e0d5c2d185a9193e15446434357a51e0e0c62883e9164e31cc6538b7910ea327c3f98203252e4a4c1ab927b11fa470c944929b80c62932944d18f01f230c406080d7049a31fc356830486af4a4c1018ca70fe6171c1c18c5107ca0fa45bc83c12512293493d918f01f223f461880d7113e0c6c63f8bd10d5a0f3463181810f1620ec1cf835712194a5e5938875193e080c65387f316f20f0493d88ff1dd221c45e892971e2e4a6628c85c4a52f0c9c18d8329149a30c465180d5231e1ad418a8095053a1a7417352958c6a19ca774c8ff237a23f444f83c1079a318c0c0878b074206dc4a8c29d012a0bda43ad28f070631441f48c73194e2de4774929300c6470424883e500c62934261918f01f2328c61880c10fe2194c8d4887512a14a4e17891fa9dd30fa46398ee91e2e4a465bc8063149a152c2f18f1301fa10a406b80d308423c3a774c38307d23ba28f3c61907f93ba66398ca716f209c40318a4d23ce475407e854b01ae034c6488c7f0842097c2048ee8a51f31cc946cb792517019455e5275903e20fa8f3c3c10986328c19491e717a21e2c93a528996f20c8419683271862328c5e886b505d61b8c189861b2481479e24884c3097e328c63f87f10ca61a5435286d723ce1ef2943c93312254a163de9283926623fa940c2771e3121be4378848a4ff186c123527d921a23f2924c80911f948c610783f2a45b16946435225900e211a90fc21507e524be0f28910904303cc36d8821125d486649085f2a4271acc37352098b3e327a8fec7f323c3168c93d51d1895e177a8e0c0ff149946ae49486daa34f1ad4189519986360ca41938c311946494452648a5914a24228c6c11f0e1a0d328bac7bb0c221ef241dc2031075459e1149230a25703448955165844648b28aad20904c5259e2e391649017162c40549658856487a4b1c2032381258616b92128bbb1fdc2ee495f8fe247824aec61122e9256e30a916e92a30c8c8d3494f86f645524a5c5c9249125263cb919892830b7c912493987ce4862495c21f23f9246634191d0920f17248d548fb87ea246247cc02b22cd22ae10f918c8463087c118430387ce0c0a153c223054d0a9611182a4887f0fdc21f45df8b8e177a209c3f5082510661fa841886bf0f941af42538442094a128c22104a10c161f3830486c30f941b0435b87ca0d6a1acc3e506b10c1e1f38306846f087c11b4233843e08ca11cc21f04710d06112834089bf0fe426f441587ea105220bc3f5082d106e1fa841a89b70fe426d44e387f2138a26ec3f909b915b62e4856c88e7173423945698b9215a241bc8ab106d229645588a4913722ac44d487f915621fa41ac8ab10692086455882083cb241c0f24841920e2102463c907118d234648388d0917b241c47c48a9920e22f20c4c8a90311002e454800a90b322a442c481591522052447c8a9111d201e47d8806903323ec40c48df91f6237a494c92b1251233e49588ce90f724ac43d4873925621ca472c94111c923b64a088ec9177250445d493392a2253a47bc95111ed238e4a888e29187254446148a192a22282438c95110e124364ae890c9013257440448f592ba23d2474c95d11d123264ae88c8913f257444f489192ba2242490c9211265229e49088a6913b248444e48d592722352442c9391109220e4a588829097252442540cf9292033a3fdc9490ff523664a488d88fbf258c3ef491592ce1f7a489c95f0fbd24464b287de921f25843ef490d92b61f7a2f9c9110be5242e48785f2909b24342f9484b921617ca424c9150be5211e48985f283cb212c0f248459092079241bc84d03c9206e42381e4901321140f24189906e0622067c81b019d002e404800a900f201c00548039006002a3ffc7ff00151fee3fd800a87470f8c1d1439d87c60e721cfc3e3073d0e861f183a08ad717242b545318b9614c2297c5cb0a5d14ce2e5853288e3173423844758b9a11d2270c3f909c149ee2e385dc8bb3171c2ec45db8b8e176a8e6c641239947e611391f8a3f7089c8fd51df8412477a901c6832405479610c91e489fb1c3427e51738c2645ca0a3c227028d462e1fa918aa34717448d152798062100289ec6192279451601a9144848f089c1234241844e0902247c5d5091d0ac611582b0856b08ac15a42b384560aca2bec5d10af91ce611687388913)) (q (ReplayFast.packedGroup 6 0xddc97284bf18fe47045e8869901460f0463992f10b4e321c2a18c9108121d1c29988eb11de23cc438892911360ba436c835f045e190c979c24b052d4bc60db92ef907e231423452eda332231c593820323822f441e083d118c606042d080a325bd4bae2d080a311714ba6188831725cf1ae415b52e5949a4b8e10b92c7a5924b1c55e52e183024b7e0db91bd11fe176a961c5d325854b76109928b25b707d40bc52d98f2610cc2b652a9815e03fa8e8c0cd08e947061ed88c693a3168c95448c7994e2c9c8e08c9f23a22f441f089d119464adc46352d78f4a1612964c21507160fca4e8c9d113ab12cc63949d18782168c9548a4d04321a5c3f982030bbe240447f8903106224cc49487bd0f7e1f6c3c387890f0a1b6c36b8c99063e17440cd8c3101aa07ec0a48c730c1a080c10b89d513a2191c42589310e3a0fcc1bb838b157a04ac0b852a9840612e4195809d23be4aa448181e1103e03ca8e8cca72382327c59392c923a14b5605780a900394b4e2c2858309ca1712966c2f101fd4b2610b821907e60e2c55e838118a2053c1e68c630b461fcc1e0883aa3a32c9c65391c1193e29342d187f304060f041e68c6323a24b160c085a3040623fc8de809f036d4a2e10980f8a3834a2c10b91c1258a08748c9838b157a4b246538bd10d3a130c96652d180220d2a967c5f906954b3637286e92306408c357828f18623e6407e82ff01a20ad47ec52c5a3822c9c65385ab25894b2e06980fca58b085c8c9838b157a4b14964ca4d258f018463952c5842e464c1c58abd070231440a781ff079a318c0c083e30782130c07f8095036e1b948c188390d6630c463f85cd019a202295fc2a9062947066538ca30d2a4a2c10b83c123822f441f0821d07e60e0496292bf20460c7c8ea8c30a58b2c9c5e880a3149a02ec1958e00a57f2c9c25f8c7f256232643d2819b0bc6160c2c0811123220efa8e0cca7164e4afc34a87f10b56085c1e0821d07e60f341c58c63157a06043c581ff0f7a255c42081b7012a027c8e052bf994e4afc59352b18d2a1fc42d581830f1210cc3de92b10ad94afe34a87f10b56085c1e0821d07e60f341c5838118c62af462883e303021e2c0ff814f0f7a255c42081b7012a027c52684bf18fe17340f280c101f14aee41e883102e14ae63de895990862562945d28b149a12ac639528b843612446398493235a31fa93ac49101f6035c63f849318e546b606b80fc86af061c3c983a084f306dc93a80f2842f09e494592bf193e168410192b906ae09e410b83c107b60f445e88c63014606040db8839107e46f444f881f11fe177c3e883a1053a0af414f8c310d6a0c5406080d501e629328ccc4a718e53ba60c3856c84f3329c13c92b91dd20d5c1ec92bf193e46645e8859f2576407a8ccc3cf18c61e2c1ec8bd1041e4afc64f8b79078207348cc8a4d04124a8a8cccc6317a2479407d8c3101a20c6c14f82b11f653ba695f8c9f194e4ae47748b26918f2f443f982030b46177c47f88c3118d09e695f8c9f194e0f0424882792332293410491ad164e0f641e78bd118c61e2c951c7f30b3e1a74950d2850bbd46b695f8c9f0412085c11787f30782168c2ef88ff120646f440f91ad013a4a828d6d1ad036d466624892bf193e1fcc1ab83c10b3e466459383d9079e2f44631869d0f161ef44ab894d120a227c2ef81d907420a7414f92a2a3334afc64f8ee98b3e085c11787f30406177c47f8ee911862f44463c0a30d3a11a213cc491042e08bc95f8c9f194e1fcc5bc8279149a08241938bd107b22c9c2d188c684f3124410b92bf193e329c3f983c104320fcc2cf827907b20f3c5e88c63057a0b543c587bd12ae2534482889f0bbe07641d04279a57e327c653859f16f20d5c10b826b04f208bc3f983c1164e080c2ef890111fe3ba444a91bd12662f441f080a323320c6c16a81b718621ef40ef81830d6a1f6464c919706be0dac62852c38eae1fb2960c63704c54afe5bc88b7257e087495c821707e631cc960822f16f2019414191b9236a2af48108383117d4b0610b827b16f14afe5bc8357098622da95ecc910a86321a95dcb790636460c61852b986ae4ade2488c730926456c63f52b58322160a959c64108494ac645e8956a55f12a463952a984064aa2956d2090db549b63c5895f0d4e0a7c49191c3113e49b418152a19dd22f4294dc19b0f4a160a463cee90bbd0d5e463835725170f7459346df87420a7418a435796f231cc1ed8bd101464a6c1ed8bd107a2318c1e08b7919464a8434c8c730ca612a436c892510e20b9414f8c31053a248c8e18357062a1af433a90348db31b7c3ea86d8918f2de46518c730ca612a41e08ca70fe21a5495786df125a2494463893325622c9c9458c9f0b3e1ef43c583cf18c54a2e6398b79194612a43298ca7255e1a543f886df125a231c492893325622c9c1e0928b0f7a1f6c956920aa5171694643855125154ac66518ca70d2a1fc425483c10b561ef43c58c63079a2f440518468a55f1a543f883c1065a0ca41918a4d17a230c406a83d9079a2c9c63185ab03021e2c3de894d12aa227c49483a10dae0a743508314a55b16c481843578182035461886a7053e0c0a10bc35707ba085a955c0d506294aa68ef92a7a37e06da952c90510f94a8e618928d81aa499a10bcb27042e327c63985a1042e) (q (ReplayFast.packedGroup 6 0x54c9b092630a65091e30f8246a62f1a9c98b538b87c61e2c48644f38bfe108c2795389845608a418944f389e615029c3c66b0dc51c1e3858706a70b1e2c3de52538bc6131a155c01d24a60aaa405c32510154e0e04f8201036d4e0630e9278a6ff086c26185e8a6fb1c9c396920e855b0c5418b82ad04b2181a651c0cd19454dee3f386e2a6c71d040a88532a627082406493130bc11f5606488ef11d2233c47e84750faa4d8a9bcc21507d54dde012827f0c2a4dd60359373a30a08da9b8c19b0f4a1602985c7f326154dbe06880d300394db60c0878b073d4dae10e85e8a6d31d541ba53678b1610cc24a90c6a6cb0f641f85363841212d42f053618e8e054c1af535f84324d761c683f2a6b7449497449d387920a7c4e94be787920f1c5f353598b4606da9abc1510e8214c29aad03504f63dc29a9c27f1e314ae61e392b89fef4d4c799827b1fed4d4e14382831e154d464808903127e24a43b587dd0dad4d3e2f0934b1137226c484519d810e08ac8ce534d8406060c2c792a7a54e49ea9a5c37b029e1d0c1af5349a6920b8416d8f18a69337fc16a8dd2a68f4d1c6f882d51b894d1e17082db1e154d1670582d31e694d0e7b8903505a639125d5c64f17554d060b28540a67f1634540533d8f124a825ecc7410ecd04760a7815117b1046608e811903f54cee272855e967f167c2d0858b167d4ce616d8f6ca66f167c2d08a80a66b123c26253338b3e16842cc8b34a663003400a80bca65f0e048c9532d831e07ea995c5b10bd14ca60c783bc89170ad435b848aa64f1afc070848ca64b3c346f982c71f594c0e0a99302a6470ad4045808701f53ba63c98ee894a7125425784a714a547063818734a35716ac34a87f1040612b462891ab254119de48691c08ceb19d42fa8676a26344c40795321884a123a422c84501e549262e38151249217820d8c18107c6080499080eb03614c8641c80e710114c5698a8195068d4c7e01f8252a60b1afc9825315a3224c541a4531d8d160ada98dc4c90bd14c663c487bca62f0c9436d52bba57606ea98ac70b0b014a0e2cd9282a62711cc988c8cf12054c3e2cd820726154c362cd878b2507481c94191dea61749ec94187baa613226c48a52a18fe64a82983d253062d1b7e35086dea60b038418b53038e8e0d72980c017027d48b691681b093ab275446648d3906e234a97fc38107e54bf64ac81b690ef228443b52b983021e2c95c81b6a5f705d40a044718d2e0cac25c87f323be11c48d5c9030fb646aa97cc03f0c56489297bc02d016905261f1889f10120e7c0a4833906e14bd6400884c957b0f3455e42a985524a260709288a5e3201c43652ed8496190c14c42af8f460abc1de52e7a50649ea972c1f101f9122e346848aa5c706440fd52c783360eea962c5f70c061cd240ec81d08e54afe09581b2a57b23dc47f52b78c3e1cd255ec2a907e2079c0f58abca55f23a4942c8fd0bc149d630d8672a38b029c0a6c0ad2389052e0a6814b067e482e4458802916f0a74297c1810a5d06360c5818d0039085e45b8219042e0fc2297c3c70a5d211640f8844a3cb23dc46551c192461b6a8ccc74f0fd9329e2198ca38d5a11ca64fc79f07761c1e38387ec99331ab41814c91806644da643c65b18ff20044284c738de6212a631c68b0571207640e80f296f308046288a4d878e4b1245bca4d116e2de2526d2c7149931462d187f30bbd2f46481892911fa470c19686a7235209dc49c4abda57e1f8c1de49d3830214be3c583a085d316148c883ba842f0ba4972820d042e124493a81cd0a5e466410b452f8bd2327a10bc52f05d24b94106821707820f741ec83cf2592329c5e88c63157a1e2c62881cd0bd2274c64f4c51a5ca14bc07f48dd8ba62372297d2e50a5e130c64f821705d20f041ee83d9079e4b246538bd118c62af4618c78b13a7081c95148c781c2131a297cca3255e231c9718a4d05d214bc65183d917a20c7c61889d3164f08442f481cd23c9274e9718a4d1946231c17483d917a20c7c61880d5042e14bc9648abd04220fcc1c08c51029e0f7465383cf18c61e2c1f187f10b9e274c25f8c7318fe1734352918f037a029c05681fb02c632442048747121e27564768532918f4b8c52682e90a5e0844651821707820f741e783f3194e318c1c087f10d2a408c6a58d4d0f16314425f8c7f0d4a482c36d85b1124640c448685a50e8e4af236fc0c103c21b7a297cca305d2327c4ea83dd194e327c65186950b3e1fe417483c1079e318c3c587bd12ae24142ec44718ff24a148ef446f886211ca174c2e9255e4adc65142e9918e4b949768c9f0436085c1748ca3098617a42db86e90cce0ff2174d1c117a22c9c46392e525da327c051821b0d320ba42f485b71c66119e01883fe85d34bb464f92e5097e31fc35288c723822f4434c8b2701460f04639821707a24b248c98c63157a0ddc1c081ff18a2053c174831f1862035497884670b4e16546438c990a861e6464884090e8e14cc47788f3119e226c238835f0862092c2c18311062e0664973446783fe4bc40c083e30b9a06dc41e8839107e20c447688f5101223140b892d908ce04ac64c843108de321c3cc857d0a8613442978c90a5e306042c385af036e326441c88f525b10ba610b88c725da327c9648abd23260e04628814f164e07fc1e88c630302) (ReplayFast.packedGroup 6 0x178c7a58f571ec2501e314842b280d4b3e378888d1112237c498871d0eb65162796c2871e353b8630485f528aa516c134828904ee3b8479a93b11de53b8637881090bf217dc30485f522de4b3c1a6827705123cb4770516fa2de06a449a882922d13b86770886d11be137c270852b0ac6109422594569dc33b841b18ff69e5b10ac02084591e5a112c224856308d613849e888fa9e5b3cb41b18eeaa8af515c7a54ee187263bcc9068ee7074a3b82906c67f059e48329dbc4df09c214ac2b184251e8a4edc7a3545b82120fe4a2e8935126e20a4a2d545d8bea1824a2a86f1021217dc1fc871d0eb65164470882b28b745a40998c6900b226fc04c800aa8b31bc408484df09c214ac2b18425089615742ab8169026620944089459281a3d2aa2cc95d08be51642158f450bc63d1aa2cd3f128af11647a154558de204249e5c283046e213c42b885511b220a44909442a7630d8c132531f8f361f2a70dc62b263d385e70b82870506370a70bc6f10212385c0998823104a209c46c881110aa137c455852b084a50346e44e1782d21bc40848c69085610b49d884df09c214ac2b184250ab2112c70c85e31c2e159470d53b191c2236442c893111561c7c38e8dd51b9a1ebc3ad93b11ba104be08485f90c1217d400f8011001a04bc6eb82832796381c37d939f046e05a4427885111b2200426f852b084a1574710875b28a718a4215865aa79704246eb8283278a383411b885710524f2c0995451885a1b2c32c53cb82d231a41a58b6f085610b403083891c4238d45218561097e108a097c1090c12007c1fc812f1eea0a0c9e5544f90ba1ffa9e5cf75043e4f2c11b412f88be04242fb8609003e003c1fc944f1ec611642308f591ede112c224943d0bc6158c2358f4d0c5210ac020841713b222d4458882b0016201404c84dd025e14ac0b48558a89f042400f83f9043e0b8414193cb046951261b1834aa87f10ac47d53cb90ae20a40998c6900b24f2a02bc5f70c1250fc02b91051ee6391c8b98cb30212007c007917310ae20a4099813502d206ac88094490a5613742b1844b289b116486e54498ab2178ca22c45f21e1015e2fb86090bea007c007800d00ae3dc4722821f288a2384415885922d2028c47c54458de2042400f800f001a137c270852b0ac6109422590bf21b6010403b944880af1bc408485f70c1217d4a22913b00ae5124a2584e10ac6112c21c8e28a897087c47088d910b224c447c869d0e3d015e08480411c3a109429584df11c220ac42c813300ae08daa24c21f0de204241fc87fb0016208c49888e1288704cc38e84df02d2510aa23c52b0ab95116a2286f10212511c26f88e111b220ac49891690e3e25740cf87a91ed617142f1845f1ebd511ea2286f10a56117ca238f5ea88305a4a205447821211642308f551ed6112c2f185630ab213840b488e1105604caa22c6f10212087c170892b11f205a4427885511b2248426f871d288714aca20c75b0ab950fe76d8edd1cb236e4378917310aa248438f871d287e1ebc3ad852b1daa155c2f1845f1d9550fe3789173109e215446c892109b61c7c2b187a90f5e117c76a8ecb0bc616f29a0c757268150f62fb85f508ee108ca1dc015089150a60868341285208e2a1cc251066650de442885ea86b006405e5433a85208daa18c90d285f24ec3b5542d803202e2a15c6150de608dc19f94299112213a8fbc77d23ed509e08686fb09c150969e68910a84700241a054218efa1cd248fc921123d223e1a0888f109101e628e92fa8087088403c80430015507e2b284e0a83b1fec411541ba2720942a0cc0150171505e0088019016d505601f816f00cd45be28286f122dd208634a8820a8271d8438e541185c208d2a07c42d0c52010432c8069094a105aa03c041280d503621593f0a81701a448d8658a8131b4c32c540788da105aa02c6290cb1500e38084f8a803185c28f8402a7ff04248b4871f0b2e13829fec7790cd94fee3ad871c908f22cc423486f8d0621bc90153f981321fea9fbc81327e14fd646788eea7e705445ec8833906605c29f8c04100d54fbe3b08216a6eb00ac0b7827f26e9205e40b80a4a7cf4f9c22453ed8d22212a9f5c349068e17fc00b8266a7d3021c15c53e788d6105a9f2c5e3099d2076314842b0082213c42b88510ffa204c40088fb00d601a432c820501921b34362881ca7c71a3404982b8a7c31b3432c53df9966137a9eec02511554f6e33f884aa7b317f422453d791e214ca9eac1090de2137a9e9c4df27a320144584c878c1e321c455480b830e1e4c40553cfa30a08d29e6c5cd019a07929cfc107273d4f2e42788570ff620a404c8134a7931384659c8df10ad296e403885694a7294c52d8cb30932295a9e3c641009e099a9e2c02b02de4e7a9e1c015016d4f0601a852707fd4efe29a8424882718a420953bd8ade46929ddc61d07f94ed630e93b4a77314941fe53b78bc616fa9dac52508094ece30c8404a763178c2b0513d806a44f29d7c91d0d3d4eb643f8914a757130407e53a9806e188420153a78266495438e53a58d9a292a9d1c5e30b894e8604382b0a73f04cc8af88aaa73b10ac314939b808210629ccc02b0266457c11b52238a6a488a9cbc535272b18d421253938df6043426f4143822a050a9c8c2390e3a4e3e4908854a71b1bcc38e52638e8e)))) (q (q (ReplayFast.packedGroup 6 0x112438b846b0a02395c33d85768e2f0a1c725467b88d6245c3fe864b1ca211dc22f8e548aef182422f8e55287a178c728842b0082192ca2988b50eb620548bf8560886b0a0c1708235109e215c42988511026247440084350aee117c75d45778a023afc46c87fd0bc619747578423084a11f423f852b0a7a14ec49a85770d9a39e22f6c7990fd915de68a87ed1d7e34546898d110de21e0c2bb869f0bda19ec32b875b0ec21d7c3ae85611d2e24440b48177117a019c0fd800702f615b427145779a2a1ea43d885bd0b8a3a942bb81c503f5197621580410c9601a423580e524a510d614182e1046a214440088551242215c40c884f11b21ff428086f1089611242b1846b0c9610d4002800708be138c29584251d663ac42f185570eb61c5c2e2819f014a039402a84cf0d86197238bc75b0f521c6221ac28305c208d442787fd08d6192c2e888571026140422f84351d663ac42b984790bc6225c2f2c06702d2159e3f684d78ac21d2c2ac443588be1744212847709063b242b9853b0fd9032e76f8e5b1d861bc4141812f0896112442788570ac611ac3fe88d91026192c75b842508ee14ac76684e3085a03b40038068807b0fe403b84591dbe396c378821f025e213c46c803d0bda032c748810d0ff6010475b84250a5610dc27140cb9dbe396c097885110022154490884f2272140476b82830de2032c70d83510695032e76f82831a52398c21a80cb28a6196c32b8eb7085a1b0c21184251d9a14f423f85e30b7a133c2e2820d25c5032e0658e62886b3b7c3d4871901971d84457403d825e21544538921109e22b444485011dae087c3788d271a4a01dc1fc884b0c4e1894314862b1d6e108c235843f0ac6135c2b384530ff63b3401e85e30b7a16fc3d4819f01963a441eb8ead05ba0f2a065c33f0e321d843af930906bd015e2fb86090bea0fe46dd8da51b7a087c14186f1025e1404427885710aa214c4288db70ffa204c490891d1002015c6d78629281e212c33e881c80af10d446c86f1050633bc21184250a5614f402b8db1089615d423b84850ac607ec6d984e30bca10b436580070cba01ac3ad81690ac1015e23588d9115a1bc410f83f90cfa212c2288db300ae158c21f800909c5015e2f185bd0f521a7c3228718808717e42fb86090bea007c008800f001a0fe402b8043019636ec6d28dbd043e1bc4097884f10aa1ff446c892112b636b438b8db10cfa212c3148daf084a14ac46d84db1b52158c2b28db707ae11442f18db28e2f112c224856308d6136c325852b084a36ba21ac2d51b4d04be14193dc819717e42fb86090bea0fe40658edf1cb61bc410f8283025e3adc2158041086a203c4278069014208d221ac6290ffa212c325843508d61124761412f85061bc4212852b11b63a4438b884d109e3b0c46c812f0895236e14186f1021a4f7c9ee484d85061bc438b884f10aa236449084db08a6115c2b1884d1d9922be1a583631d41213676b85e30b7a1ea438f4717846a0b741638ead1cde078e1d2834c819717e42fb86090bea117c06581e31cba395438b8e51287a116472947178de20fe4314842b13b211642308e531cae112c224856308d6192c45888af1242201442684db0d2214ac38b8cbb0eb616bc2ab41e388be0a0c1708235109e1ff40f18ecf08b23b14224847708d6192c75c41e385060b8411a88511002213c10f83f90de2236c22c81e30de20a0c170823510aa24844ad884f11b2117c7528eaf1d76109429584db0ac6118475f85e307af16f42df83d7069924d60758e7891b71bc414182e1046a2154490884f11b21ff422f844b0892158c23584e109b6001c2958425287e3ac446d85e308c23aca46dd3fb0aad225e0758e76819717dc30480cb109e225c1419410912f117c72a8e4d08b2394c225844908ee158c2358e51284e18a4215804111b622bc20b40cb8bee17d41fc88d90196397472686f1044a0434a1384df0ac614ac22584251ca6394403b80410ff5032e46c85f701963a4ca1384590ac6112c76240cb8c1217dc06541e38c5210ac425868f0cb1032e37882e1050608d442a892111b2117c38f871d0f521ebc3ad80cb1d163a342f185570b7a14ac097c56309b5032e46c810d284e137c22c85630a56112c75f8ebb0bc6155a021c01f0022003c0068043025d02663d4917c80871bc408485f70c1217d470b8ee127961bc408485f70c1217d41fc804308be078c11280cb1052237c8b4819f03564edc0208099100d078e22f85f71e46078c46d88af08b23c84224847708d63c7c325c6290856010420b41e389c2158c22584591e41032e49a80430de20fe438f871d0eb6032c41188d928b2192c32a89d927d9032e49a86f10e3a1d743b0875b00861c7c3d587a912ba45bc22f810907f245a4099819f034205a40b581e3100a032c79393a31e45032e4468225067e032c1a041e3a88e137a065c0cb0c96078a065c0cb0c56078e34885f28197221c436835f1126225c450887b074219fc16780750be60a9440186250c8a032c02983370609010e378810907f234fc69e8f291e5a4b3c19f834128aa24d438f871d0fde1e2c3ad875d28b223844159169026606a40d381a1035605ac3de895312ae22540f281e300861d841af54558de2042441488b311be45a409984df09c206ac0b4852b0ac63db42ac84250896) (q (ReplayFast.packedGroup 6 0x8da412c811104945ee31092789e9b087c447884b000645ea758d139101d368e04382b49a531df40ba8523245133be6778d289a330d8c1a44d158c1e09f4a044cef8a3a33bc2e885d51a2a11447a68d189a2b472468a4d3d8446182c9ed48af86960efa28ec51d1b4634f445784611a3d22be457851c9ca3210c48a4d3d8a3a34a4457c5211a791f9617f94388a3b3ac48be851d25661f9472888af0f954ace2e785d125654b8e014860f05a609f411a52cf821a0d02236c46d201d4ace0e585bea52f18ac01f827704a145e63079178a4ab183c11a50a98b9e174429290a9115d45f668a84591a513ac6758917ca487490c0b84eb19d62148475948d391a611ca921c8351229136626c840f0ff545fe14188aa9e5b0fdc8b7810d10053ace3f48eb31e593ac68bf85291d61357692180411ab9490e01c85d30baa10828ecd2970db53ac67588f2ca2ff148c8becd1f08ae34528b7c565284d450e2e885d5239122be9da85cf03da07cc2e88529115d42a63e385bca01f011431784169a231bc468891689d77146475d4f4d8fd6173c2ea86e30989200e40288029e5b173c2e985589e47081c3fb927b1e3f48ec3b54ee18de61c7a75dc7e50b9e17442de85bf039a1f2a759c1750f02490a758d22b0efa490a757c51907f93a4600a91549ca3173c2e885bc9c2f06bc5864e158f622f4a6d7c7030699368e28c8d3c9b3f147c69e4d77806e450a69ec5d10baa111c222800f0bee100a692c93f0ed5348e3ad855e89fb174c2e884fc9a23495438f4815902a344456d85a315c134462c7859715cd32660668c989a131f940e585290f9529f649a85de94f71fac37149d9a47617624abc7f90972477c49ad2970db92476210841f11bf00342fa840091b70bfc12848af839e16fa44bc7a503360ef2426c215071e0fca14ac229044e0a52411c04f256520762e3859b0e2a177491d8766902b29ec99f8a7c8e33041c379813323b20d0237bc28727c119ee17088f88cbb45848b945ed91b2208a2bbc8df1119138e9e884da89ab00f41fe44358f3215f21fdc2b50bfa098a1ebc68d0895015663f8234807b00c401b80350c3a0fec30c8043003f00340078011003e00f42818505086a04242fb86090bea01547248dd71c860a0c2bb8235109e215c42887fd11b2204c400865d1c42108c212846b0a560f5c26a84e30ac6112c71584511c6a178c2de85bf07be0bea26ac5050c12140c7218283046a213c3fe885710262144400865d1c42214c48e8829115a342468581090be217bc37a84d50dee514471a943d0bc638ac21f800500f601fc33d816902d605b42b081e50eb617b432b467b825a019c0cf80e50b8a133c3d486c30d3d0f5e26885050c12140c7218dd7050617dc2bb8235109e1ff442b881310a2200432e8e210bea108c45685f907ae17c42f784d50df6381ca288e3508d617dca1e8e2b087e02046f682b707660ec42c28bca87af390c1418577046a213c3fe885710262144400865d1c4210942958855114e236408484e30ac6112c71584510cf638d470385e307ae16f42df8e150f52067c1e5467b843e042433d465da81e197471a43d788960f5c71585e308a238d233dc8d9111221941fc8341067e0e4c1a882b71bda19fc42586290c5638846ef842504ce14ac17e84e31232158c2258e2a8aef042415d82c905be37b470a82b707260e942bb8e0680ab00340078011003e00f42818505086a01547ba8f6f0bee11647ac844908d619ec1438f1c8cf7182438c943d0bc63d34314842b0082192c45a87fd102a245c034865901ca19ea38cc45f1ec517962f184c480ab00340078011003e00f42818505086a17dc30485f50506179402a90df089211ac40e8235109e215c3fe88131032192c861847721e610b4076806f00d2001438c481d8212007c00782bb05ba0b1c8508fe7056e0e4c1d290630aef1beca19834080ab141402a82d32071015603b85050a06440c141821f0212007c00683f9046a213c42b87fb1026206402090c30846109429d871900aa01bc075903880ab010486180771b4610b402a90f3014a178c23e819f0aed1c66095871780a602922f2c00d001e004400f803d0a06141421a82830c120b8411a884f10ae214c3fe8813103222142f2467b8d86133a2f6c6c90d8a24422f2c5050a0617dc2fa85e5089211ac325845f0bda17dc224844b0cf603fc37493a5204919ee2e8943d08f611e485e85e30dc6133c07c8213041a135c2bb45ed81d617b4a1e900e8bcb19ec2f2845921b119ee07f86e90bda116480d90cb0d9a10b452c45ed81d603b481245e58cba17940758459203517962f18459203642a4211842508fa14ec3668459203635dc19982fd0aee067c05280751fa60ae415a83d305f515de2e285ed0b7d10d688091051ee6391c8b98857102615dc81b80eb0bca51342f18d9f0bee007c007844b089215cca1e8479086a43022f2ce47288a44122bbc27b206d00f62fb803d1db63b7472c8db90a0245cc76a885710261164760844b089215cc2bb827b1d0115de6dc85011daa11647608d2308be3b2c2f1943d08f23ad4020856702d2019c0758e80886b01042f240cb82ee015e0b981fa807b17e42fb86090bea015c01e80cb086a3974762828305c2112411a846b109e1ff43258eb908ee117c76744358bee18242fa84351ca6) (ReplayFast.packedGroup 6 0x384611f8a210c2e187c79f82d91c221cb48ee83f12246085405d81411ba639640d48aef065a27da60dc5f70bea528c07c944501aa1b02510c6170c3e3cfc3d487b51ed628841c691f4953f146c2b04a218c3e185c79f87a905b20fc489181e7043202ec6e98f3f0fc603ac5028a2104e20ef4a448ef0847f1f8c3e5823f1f8a0b6454f8f7318352a7e3f187cb047e3f1454f82d906ee1b44367838d23da0fc41c081fd1ee6307460b8be11deb3bd42f04f738f6218647b952d18e861daa77ac9010e86349254fc2d91dea2d4c1f8821504322a7c02f8a2c9deb0b643f18e110f620fc489181e7043202ec6eb80eb140a288413883bd29123bd27e2c23f1f8a524c1f89123043202ea7e2cbcf0da23cec70ad1ed07e208642674e11a3ba523a11fc7e30f9617e42fb861b292a08fc16d82d9058638449688fc4847f1f8c3e5823f1c2a4ca2a50d23b0bc14ca630d83f12246086405d94a11c8d08fea4a823f0516186c1f881eb04322f3c368908d0d2a28c419280eb177a384418885f726525082a4ac61b292a0b6c16c91fb1c2152565e783f104321a54a47cb57065a28c2585c193291e2c2c1f6548f8c2e187c7b84b0b832652942fc85f716165254a4782bf29263c14968c08728421f8c1f891230702079c10c80b525a20eeaa57c7f5295950c63a19430a91f064ca5287e30f962c2ca4a85f9291d52b63a189278dae1dac49f8926a93f0354188548f8fc60fc4891838103ce0864a4783bd07760d2c008915329423752a4ac7e30f96186c11f949505ae0afc7228fe507e2448c10c9152a92b186c11f83f122460864a4a915329423912a4ac1e70fc60ef4a4f4b0b8fc61f2c0c994a5292a064ca528b0b29523dc2a55c90312521b5aa54c77f0ce92c2e3f187cb0c362d1458582711f4d2c2e5858b44a94b427430d8f408327064c1f6549b96a62d543278b4893eb0c2c36041938c8617dc4fa819329360b6416186212926529477c54a781aa083407e54a5810e0ad40cbc30b052d064e0c989f50c8617dc3108f4129260afc7829421032e0a5a0c9c9f50c861884a528193052d521604380b8832717e42fb85f50fc652141b1834b002e064c133830b077952963108643052e3d042fc85f717ce3c1468c8f29072a2f02a0ed41d0269523ea4f8f40832f1f8c018948f032d528e0f381f101f14ca62fc85f70fc61fac0cb8087056a02f405c830d031e03dc99454a181d62872994c3bb265a0d9408b834a832f0ef499481970179527e5e98bc1078e448c58149f58c4227d4366949f04e62f3c16c82c31dce522477c549f8fc65284a4f49f5850e1f8c5a289f5294318743e54eb1807e4a5c758806893eb18844fa8f40a93f2d4ca4ec69d1751526e3668bcea92f11e48d9549593ea0ca4a4a49f5a92a448c4fa4b0ba92e2c2aa4cc6f3020e0d02a4bc5f90bee1f8ca449485077a0d8c08d834aa92b32941e491231649524ea4982d905ae3752a49cdc705b63d02a44c5f70bea52224fac32b07e2086450c83c913e9524610680f8a91f0c2c6d1548d81d61b34516548b92761d9aa44c30b04c6521e00a82b4a90b1f8c1dc83bb0616520e04782b497cf0c2c1594b0b87e2448c585832d043228864fb8a21078e28c2585cb0b17ce306a0c5c18b024144ae0f8912a9e5b08947964d118a0a3442a14c6fb28511976014865c90df0fdc43742aba7120aaa156d20f055951463f186e4a493081c9245165859e4592a09c60d28254ace28192b2a82b09d4a0a53c58c16514240ec7ef10391bde30586f6a67b163499e47d5893e1f529cfc02b273d4d6614493c4a627128c9895343a6924d0a987c20326b149b63f9930e878b0f14936544d82365132a1fc203287d44c61049130a7db163c9f6541180525042a40c02b046d4f6e28193da8cf7087c33d53cd87ce4f32653c0cd194d4b660c392d893a30f244e84b27964e47b292dc22724b517762e385dc92bf0c7c4af547f8fee253aa3bc2cf28ed096e0b0825aa2f300948bc4ebba76a3aea70dc2771c354db61e3936ca4471444911532b84224caa628c20318a12466111891891f3087c47c49b9937a271c24d89b8930b0c8418e8984a8fb004c91f48bb806222eaa3dc621240151e63668b52a7bb14149ee547780ea19fc15254758ade112a38bc3f700ee1c5c3fd5473a5d20ac20a2c10f028951c631886330fd951be1079364a8cb16d4a32546d8e860d72a35c2930c360a62a34c08701060c52a33c5df262211d2a32c4e528c706442c054618fce1f8c387923ea8bf10b421490b489e707bc0f481d082bf005c0af84f2a8bb18e4211545b809207ea537c4a7095612a4537425b84b60dca9a9c28505124d4aa2cc20d01a607eaa2bc10722c15156315825082af489c132815724c151360f994478e0e0d32a22c5d501ae07eaa1fc58f24f550e61ed91dca8671adc3035131864a031c25c913123bd508604382b6a83f1f8c3e454098b16477a9f6c18327d94fee10181b4a7db080c0db53e18fee2f629eec02b1a214abe3fb8207255e4d5a9edc109283d4f4649f8766a2c300ac8b08236a7971fdc9a653b7801e44da8edc21f11f2476c48c4b8f892e2e3a9d2c61f284148ae45988568fd3173c2e987e924561e042ad52f7838e4bda39cc3630e714e8e282871ca67f2e8c24d8b90a56706b43d98d10a4530a2c8ff517da71e))) (q (ReplayFast.packedGroup 6 0x54c610b8a49148e4f2c4fd552f80960992a96d52f2a6150dea2a9437066954ae34e933c95b32b642048ad2aa4f14641ff54f5810a53d2a91c089017153bea1083cf22a553268c68374a5d30c7c1948a390c9e2d8a6dfcef305b636fa51bc32b06522822503ca3706560c7c1948a06a44b3d8416d8dcc891718642454c3d94722e2c18d8c3c94730c7c1948b5c8917122c3108f3303264ba414b85f70bea48942fa82972992539c51c830b143231c2a64c5f7052e54ac51c85f52992538e36094dd81ae4682a64d4b30d7e549c65a8495198528e614b85f70bea28e4912c6c107d2306e1c094dd183528e62fa94e1052e539c2fc85f70d7e035412a830b2a6654b407b8f05044646cc7ab8683010253247948f711e9618a402083f50c1218748a28f7514721bcc01181072449527601894e499931a7466452e9a5d2122c3108f33032617dc2fa83e9183652d4a4e86c11b4611f4a718a19171552760c98f330c42122c1f48c1b0bee5274a9a94e3850e548c7b8549d83263ccc310848b25d20fa4a5a8c1b0bee17d45c594ef293e473ca1094e307a25272a9bc04f04c54cfe99f8b8aa9f3012ca7c52e98c4253847998329063e122c0c985f70bea0fa460d92e90d822d746d1847d14314ba6310848b03263ccc1f48c1b25d217dca4f9535a842021c1e79503806202f2974d4e106520c7c3f5948929de54cc5ae80f701ea1afc01884c507fe53942a785512a05122e3108f330916064a51cce590d9a396a245c48b1496122c51c92e8a9df17d4a4494e71433538c1618f0308563bea245c48b0c32286251cd4ef0915286618f832b0bee17d43f583e914320e341c0829729ce53bc3608a3504ce28e424094e3001a0054025864f269253d40fd5533a6861b34a98cf050582375250cc5f506520c7c19585f7140e282ca9891cf29c61b34161869726923c0c50c83d1284154c62fa948929ce538ca96c6cd2a470b0c78154c39ec254a416d94211b993d1606c94c290b7216c32c448b8c32122a52eca5d093e31f2245c3e92a4617dc2fa87eb1e8a0e0414b952d0d82546c133800d002a012c023804f091607eca7194f52a5f0b6c1618dc0aa5b549c638552b9ec254a416d830b1b4637327a2c3e92a46545c51b86bf1e8a2974193849f17213d162fa8f5f2a5210aca4491cf1e8954a67b082c31dfd29762498a5caa4f1afc14b825706165174a7182c31e0610b477f5523a9c21dfc18f832b06ee19d41c095232a4b1afc51955238656250aa58c7e3296154860a8814f1955547e3a1881ca9ab07c4a6a831096c3066c0c883e0946f2d8450a831b146d2d8618e832716c15476026853d0849546e52c831d187954661d3834caa2f2e2c1938a58a9fb292c974c31d185d473e97491ce9d63008c75851cf8d7e1fac21391cf002a53f2a8ad4b52a271afc26249438d4228ec51f821714821d0c3fa864f093a1dac4a189290d321b5a974c6bf0fd614f4a2e801501ba4ba2a88ca3b13ce28fc52482170e86081c3fc864f1441543e25f94b2aa1b1d0c0a7892eaa17451c0fd4f339e662f3aa84c0f101d63732a83c7f72a0b081c2f054dd84ce003402594e528893d9e35f8e169e6718847b3861905363ccc1f99495042a536ca6e94ca82af1f8c3f5815729be0992a7ac1bd0169286ea7a8323065a286aa81c39106d207eaa80cb4506462eb27b3c6191ecd53fe3a18bbea96b17dc2fa94b495230c940308a90a9fb0134974d2e922e20c42a6fc00d29c93d9e0c9862129be3d9a459c8631166462aa79c64f042d217e42f8250a9bf0e341c0838b29c20fa42fb8297049653f436694df183600c4a4b83ff1eaa146422a8f6aa9bf1b34367821729e61afc5d7894f29bd53f61c68e111ee153c699494ef8d7e13227b3c62129c2064c1f494ef0d9a53c47b38c1aa9f70bfc5a154f986d209927b3c5f70fc600c41ff850d292e14647b3857d1eaa3dac2b28bcaa9ef1a545fb54f1a9de1b342fa94db29e2532c1c194f30d7e0984778827129eb28141928b42a9e71324a7054f180c2019450254efa9c217dc2fa8f71050e2d24a71864f08fa539c20f842316aa1b0429a8545002a03741c7861d26b63da45a681411eea141472d54e1a9de1b44a7054ef9ee21b4c7b054ed8bc61f2242fc85f29d7221419754e98a32119aa73c47d009e108aa72c085037a02f2a71d4cf1ee153863668f5ea9bf27941928a90975f2ebc1928a1ea6534ca451154dd850a018450254db96920cb451154d98abe1584a6bc50d26813cce79a86cd1e6553465a594d1169152ce10d85f70bea4754a5954d58756023c97454d387560adaa68c409169d533e2158f4aa99b1fdc51054cb93ca0cb454154c98fd60d2c1a483a7022e07eaa63c69517a553161018a20a987021c18854c189a24abaa5fd26b0bc152f62048532a977083c05d410f821e04faa5cc2191837306ca5bc1f501f152d68dc94b381fa035c360491b923601a2a58c5b70f9152962a784cca92b08641f9548f8f2649f2994c32517654aee5178fc5864a2eea7b9c0eb1c65385e5d683251439384610b864f17852c2e0ff92ba847f10cc86b419383262c2c11f83ec94433c7c2f0423f847e185c30f8f3f05b22f3c11f861f0c2e3cfc16c8a211c220e341c583f12246086405d8dd31c2e47d439681411cb206a45814e179e7e1f8c3e68e171ed5) (q (ReplayFast.packedGroup 6 0x10448d940498373ef40c9822f032e08fc30c8c1a8c8f3ef43238193057a0b540cb80e5047e186499d8269045e17d414b93670616539c7f28fcb22ff0094215804100d22044428917ea677064c1178197183608fa994d2b118d9306e14b85f70bea1b0410c8c1b07e14aee3a1837b0ed53f7e3fc94ab0bc13f5e08d81fa8c8f191c5e74a258f56243236ad33b0ac1191e0c9823f045e28940cb8193047e3ef436a8491051e191ca5c4fbda92a065a36ac197047e064c07f94b30daa3ef424e84b329ba2fea7decbf1094253745f44f678c5e106a52ec025046a53ac42946d58c32191e134822f0bee17d414b86d505fa1b046d194dd29ce525c5e186470d9a1824012823510aa248452e8fbd07ee18240128235109e087c040845500620ffc5c880410ff62ebe28c91450a1a3b5408490f49723146485c4a5d8c3a00c41ff914521ba14642868ec121aa433c378895c8c8f087c3048025172208d41fb884f0c8e3f9485f808100821fec01883ff228a143476d810921f5191e1fb86090c8e10ac7e586830c3a00c41ff884b2186143437890b68dab08bc14b80e504d217dc2fa86d529ce525c52e8da317662ebc36686091ecd29762fb94970bea539c304830b14ba1b347b3c025046a213c42b886510523d9c7e78fbd80620ffc28c84551fbd3d9e012867f12320a94038861d00620ffc8a290dd017a1434760819f22d2433a52ec5f7292e182452e85f7292e2ebe3048025046a213c4328b91123254d25c8d0db0856429a52ec025046a213c42b8865102601a40208fcb1232429a36ac0e50bee17d4a71822f052e09a42fb86090d7e095c185945d1fae43bc85784b7804a45e42158041230d065e0c9823f14ba065c36a86bf29fa12da36ac193047e297411785f70bea1b0436a8b91223d2a460b2837286630cc411a49439bce10ac6f446d5832608fc52e84b7832e2f3a198c853110a0cc20cbc4b706560c7ca9284b705a60b540cb9193222a13347194197832e19a425b832b06ee0e044a14197896e0cac18f82d3223e0b5436a81970d7e11f45cf8a34832f08bc2fb85f5032e1b0236ace450da638ca367d1e30e6512de30c92c904d208bc304829b052e0e041c684b70da21b3c366823310a6221436a8a911f7a4ca2548c2fd01d60cba36ac24b1c6253c4a4486bf152112de117829704960a6c1c6838125923d9c36986d5096e391435f80eb175d3d9e117829704960a6c1c6838125923d9c72280eb13ca287c5178f738fea253a7b3c22f05360e347b994f11ece193c95d4f739ee643bc511864f145d52262648e30a837506c4274f678d7e08bc14b825728ba132465ad0ef085642ba5cfce450856387a52ec23f032617dc2fa8f67295a0b5415e8cb514ba1b046d18b9f1fb211f4a9c4b9f885a2e7a52ec6bf09921afc1178a5d291132d615e82d52a361afc26486bf196a296405d9125093250847ec54ad979e3d9e7b382d50176478ca634fbd85360a5c1c0838d04962a465488baf975e4aec4a789e49ecf09a42fc85f70c123d9c15e832b0176067c891912523c6083c0e681c728420fcc7378fe107020d247de8107149e16948b05367852e0c2c7ec86d31fc93d9e35080bb041e0fcc9ae83770702085c3fa8f670922132435f9329175e193ca564f678176448c10781cd037a17dc3f185e91ece46cc2c18bcb179a4d9c5e244b7896e2fa42528a22a75f4ebc4294fd78d9a3f5c0128235109e219448c91b3219152267ec8b918616289630c8296896f12dc24e8a24847f3cd411f94b895fb22441af430f8236546211fc19304f63cd410c83f10326545415e82d505a217dc2fa87e3061e5424a8786c1236652d4a44942107560f44a998afd047e2e42a99c5f723662db45798b7b256254cc5b95489a93e52245b5430f861e2dda0ddc21907e2029c0de81ba861f064ca8a82bd05aa3cd42fb85f5063e0c3c3608da316be12b47ec847d2a722d725cfc6191fc908fe2f18583047e2e7a97ec18325fa4c6211fc595047d52262fa948929ce54e630c95359f9610ac7f255338bc6160aa8ac19304f62d12a84c21907e217dc2fa80a7037a07340dd936b097e1b02187c2192a2907665b0858283770864a4a80d5061e4d6a0dcc1b903b206eaa5dc02b046936fe6df8ba6a8d7077c0da4fc385a20b541698e12900f05fc403430f8fc61fac3f394f9061d3cd65d38dbf174e0ca4799c32d14392e9e5d38b769d232254a364e0b8b4631448df81ba9bc713249b54dbf979e0c9c5254ba7968a0cac5044a3796920cac5054a2d808218bc1284a1b940e286c5a98a2d06422ee2509c42301ba0c42506d537009e1afca2e448b8a56157a0c9c48b1e66064c2fb85f50fce52ec1f9949503d20854506946b1426186ca96830b17ce0ad41d2801506e2099a509d46b0fce0a6c30f87811426378c51b953304aa53f251bc32b063e285c12a8a32942f085c4f3837b1475284e2fb85f50fce0c2c7058be6941b52548c98a070d7e285c30d8f35050a283450a84cd2a112836142832b1426283425084cd2449285ea4a8a0705fa1884a9693431e6a0a14a448dbf252e18ac89c8917146e285c3b0861d2235285e50b832b174d28dea4a86090eb628dc32b4e0b874a3a4415a4de39bc6382c1608fc29e6b4d1c79a4de385b60b0c6f154bb89160fcca4a94baaa67085c627837b1575) (ReplayFast.packedGroup 6 0x530c15e82d51fb1118e88d82c31b463c1a173c2e715720b9c61894950c5a0e049af849106b21a842e387f30d3a167c10b8aab0e86176447e88ff2716230c556912508d2028c53b42e7986252541bb819323ba0f04316838126be09a424883590f521acc35a86090fc61a84231869d042e27246168c7b189a1fbc1f385cd029e1d0c2af85612b2a233446588cf112a21c43ef934b28da1e243c5878705fe093c3c28f4d192a0b9ca3280a3164556566518ca7086232544dbcb6109ca1612231c60903261ad43598c3106b212448ee862d26be52541c089b706ee0f0413487a901ca1b0c3f187f3040e17842af8561120223f447f8895127e232446189332a8a1a742cf92a3267a4e143ec87850f0e085c3b586492b2a053ca55835d297e0884083846307ee223aacacc451896328c5b0959389ca10c42c25545840e1fcc2f08901127e0cd444092a30fb21e143c38217135226b43b58649109526dea4a8377184631bc1e086a1040e1a7495187d90f0a1e1c2cf82070fe6178448088ff112a24cc9c2821718ce310c4dd89b7019a053ca55835d28ce52fc31795448c5b18b40c9959186b21ad4ac7ca8506362a92316cc3106b218b40c986b52b1e0c6c0328c22ab1f064c5b586b516b2563c5ba49d588121d1c4ea558f87ce52541bb819323ba0f041c284910d66182435085c70fe6081c2f0890111fa23fc44a88c912661a742cf92a3270a1f643c287871316261c5b68b67019a11d40a78809081652fc1ae8105111d54b62af952d0ac118b60c986b5186247743599495072208642fc85f50abe059431695158fd61f9ca9b842306ea005c0249514ab032dac18d8c22aaf7199c37443599862064c1ac84c30c325602469c1ff11a50d660c983592af6085ca6cc6650dd10d66abd8c3106b24d7c10b4be99b46266e15a808b01f10d661ac8a9290df053c5df43598d4218240c986b50d6655ec2488c31292a0d640328b448c5b0e14a6c435986ee2a5c5f88bb313362fa45fa8b490b8e1fcc103859f07ce03341c285df28ce2f5448088fd029e093444a91c3119220241af8359060e11cc1cb862d0e8a21baac6c7872b17093c447558982124582ac3d4e7052d56162868540aaf7064caad8667186255ec2619580ab07124c5e255818dd2064aabdc1930d6655ecabfd56f179955ee0c9955b186252541bb83810d661ad4350957b178555f63f394e704ce012c2a0557b8fde2f345d68a93178a2efc103859f019a1d0ca33842b144155e65e18065152555ce38a8bc69deb080c77a556f978a126c5e1556b9696126c5a4555b95262d140328bc2aa5b13949a04ef1850e09c413d8ef0a23f447ca9655318e5a52c2936c207103a1c543ec926c9863064c359956b186229042498a3ea95b52b43df4c31aab6064cab782172af255cc1f3956b2ab6064c35987e30d4230c499791ed0782290451d85cd0e8654c489291e3147a293c3c587ef0d3a24343ef894d119e4e146518ca70b0e10c40ec8a46aa6355acaad8193186247b4abc86670d6a17dc05d89fb2a62293c1e882b3223e1884a96553181461a742d586e90bc63902618d5792ad654c4891912523c60f0451e8a4f13ce30c45245531aaf255ccab5955b032602ec4f389fb149255bc35987e32a62081cab480a30b42293c47f91bd251e28f41e88fc30f96187ca4955318d3a1fbc5208a4913f6081c2cf8c5101460f2495c88fd2a62382c51e88c9033604ac6518a430862161426884e5255e2912419c8330ecd55e6ab58a1c829306043c58148aadf199c359956eaaef081cab48901127e1fdc1bb8381147610ac96855758e864e2aab9d56b03261ad451955718d66131aab7c38d232655b2ab5d567063a064c35a956b15494f469e88952aad70184ab5556d898e1ba2ab5d567063a064c35a8c22aad31fdc2f04b07813e2c1aab3d5651525522e9c5948aaacb01845e155638032005c071556186ee0fb2aafd26b0bb5282e51a831b1415556eaad81930d6a3f6aaaec16506e9556e0c986b52aad55662c2850b0b89396613d8e589fb73f6c193831b14653f6e504831d16b13e6e7ed82ff1f35555e50e8b4506422eb2aaac9f706422c02aa9ca3106422ef2a65d4cb06520cac4f15551955e52bc555554f82a614c2aa6c49d295d552e25994ae9e673ccc5d35549964a04ac6425547960604ac5e35545820e223a758ceb1297d492e92585deaa87385caa0c31f065628caa9fc3850f0154f68df927aaa772c540958c46aa735404194831f16b1473e50691ceaa67323c2a18c84aa4b2ddca8dc31b185d5456a8c81faa95f193ca5754dba9b60ca451b550f9792150c5e355098fce0e343c04fbd89663ef2459c8b314593f7e2598fdea6130f943a3930926c153c61958a3e93ab275423a54eb841a51127efc2071fbd52ce0a894b292c7077c4b154b9850e52e2a71c14f28d91ffe40887fea9bb0ce4a36528f84060f0c94754b984f63d7aa5ac7f7295552ce20487410a6552b6499893ca957081c9a754898ff217829b9c14f02e14d9e3fc85d8a45b07fc9168170924f1fd44935219a4321c7a99dc89506bd3dce3278f72a15f028c9e54fbd8c9e3f7a60dc409215d191ea6a81fa847f4dcc03341978c52321a0c9c193032e039411f82690c8e306c17e8335110621447de4f459e8a4d6c05e4fbd84d2182401282369237))))) (q (q (q (ReplayFast.packedGroup 6 0x287c579912516d24e2c47e8aa78b3e176250fc49b0fee1a842d18203103a519c5b784090a8e2dc24ecc1930d6a1acc4ec8a1f023a08542fa92c907e60e0c13085f7151e555c5e18bcd175a2f145df937f098609342d79583088a2f2c2198f8a951f4b245a24a1f823a213410b811d13b2287c2a88bcc943f064c35a811d2592213410a83f3070627643998a8f17862f345e98b452ae60c840c986b50bea0474964821507e60e0c13086b30bee195450f824d0c323ea250fca1f17ae130c24993231f352a3e2fa82611686188430c8ef093b3064c08e92c9042a0fcc1c18377109a1acc4ec91e3042e175cabf87f717862d145df8b030caa3bd24ecc11d109a085c0c986b30bae55fc08e821507e60e0c1bb92c90fee2f0c5e98b45177e19542cf89d925a1289e3fb94c493ab555457748cf944e0c845a642e7aaa62d5a08ec2e7119e1f8c39687c90b66161c3e595310326047435986b50d420f444ea8acb15a22a9c56d8ac5019a10cc24992d923ca11ca4eac2e70fc6233c39687cb0f9216ec2d985870782064c5b2811d0d661f7c4dbcab714ee080c4ea48cf85ce064c61886b30d6a17e42fa87e3136e130c10d86e90c2e199433387cb119e15724dbc19318622d9408e86b5154a0c6c542935f0ac10b9e0c98c3116ca047417386b30d6a1f8c5548ad706362a3c8ee866726be1ba4576849109862b9c3fb85610abe2df42ec88fd1192328c6538431136e2b825bed3370b1651945704b65823a2a4a4eac5db11fe028c8de93ec91a7022c15a48cfa4de233a08ec19318620474316c4c30c321ba21accc750926320208ec193023a536408e81931862477410c86b30d6a17e42fa83590dd2199c93788cf0abd0d6617381930d660d643168cc509263342316c4a7092a32da1acc2e71942064c35982e70c5a30c463a856116fa2ec48ee411d8c5a30c4a4a819323ba0b9c35987e30d4212441ac8c1126be0e143958545023a478c1e887c90b66234c3f186a1023a1f242c3959527f504765b2811d06362e6c5c9959116fd0476600811d17c2303c06689d49823304431685f50bf2064c35a86b3186247742488359183a478c1e887e30e5a1f242d9949504321a8485788d387ce31ec6268c5f192a2c8c2e680cd029e060421988d2982318b40c986b3186247742488359183a478c1e887e30e5a1f242d982070b0e176c47f91bd11fa23d460883c1042e530c58b8b1b25b22c82a61c0a3251e4f2c62e4c118b0e530c5fd8be51822532696c91e5194d530e2c393fb840e176c47e88c927f542be2af850b215d4fee5e28ca7179542be1c081652a2a4d0260ec62d03261acc173849118620d6463a8b7d23ba32845d8c55f07821f8c1038bb128ca326c2c585db11fa23246538c809763081c59485a10146176c47e88ff119246f49f681b71902326c0bd959319452df63f186a10fce307460b8c010fee081c2f0890111fa23b446494b3194e47446518c0f1826101c21884e50b0a2bd60f7854086b330c40c984910c5a0f9ca4a837723ba0f0410c86b50bee1f8c85791e307a20acc2b0935f070a1ca43e4858706b20c6c5d891fb01f203045ba85c7040e176c47e88ff237a2bd40a7880916d206045794af596fa2bd4051928e86b3551c5e682072abe176c0ef814f11fe0d6458250af986218b4173856126be2f4c18d8b7a96cb2fdc18d8b8c919f0864a4a87e707a20e440b2951529921502316c1930d661ad47a685f703261ad461891dd119e186c3708b6507a218b45d64fd985aa3f625b2c1930d6a0b9c61948cf83261ba40c986b518620b9c8ee88cf0922130c5d683c10fc642bc9af872b18462d948f187c90b0e16cc61682070bb623fc8de93fb01464fb461553fb80ca2bc25b2c06516c942be0c986b518620b9c8ee88cf09862eb41e087e31866478c39687c90b66085c6168b0f215e30aa467c1930dd2064c35a82e71862477424884c3119e52542fb87e30ac21df461983d10f920acc3108bb0976f04ac5874bb1a9d2447a580c207029e557a467c3c1176e2ef45da820723c60f442cc85db1602551c5d888ff03020d668de93fa85cf064c1ac82e7119e0c6ca618667150955160a99544a95b2abc5588ab51556124c60dc0cd12b3054c4ea48cf85ce233c0c9446388c652b20dac9590369118e16a846285cf064c61882e70986536460d559586362dac5b68f9916ce2dc4ac8c0cd029e2752aa2c49313a9306e0c98c3105ce52549bf91dd09860d6435986b50bea530c3218667042e161caa2869d06360ddc1e094ad1e0e2dac5b68f990a86107c60d8b709fb33f6415e8f60aa8b308c0328b58a95b1fbca56876ca98730c40c982e725cf130c3744f9996d6124c5b64f4d9846124c6124f078e2a2dba563c6b516b11f7e24a84a7158d0b9e0c982e72af61f7a467c6b515491f7e0c987df2b21232e10680bc8fbf0b9c0c994d903260b9c1ac87df11960c6cabd8b7491971ad461647df83260b9c1ac87df2af6167c34e831b040e1fcc3598b6d092a177c47f88c311961ba430d8f6091970b4c2344871a5ce4e123efcc31292a0ddc0c991dd07820b9c1ac80e50d661ad43618609184a12543ef82692a8a308a3efc59f0fe6081c35a86b323ba0f0461284950bbe240449f92a30fb21a74a4a8377043217d493786e90c86186c3b58f991ec209ac5b1462d8566) (ReplayFast.packedGroup 6 0x4fca4a8bcf0d621acc357837701ca055c08e839104d20cdc44087fd040e55a447e88c9120224fc3fb86a1175a2a6c5e28bbf153a47449ce92d0973704fc5cd8bcf0d6655ba41dc83b06e92e6e8a594951dea1fdc103837702ae0474350956911fa23249eb86af0d661ac45e28b45175a2a6c5cd91d127da2f229fdc9a70c0d4fb62038b7d26814f5e09f8bce97af081cab4923b17ad2a562688a94a48745e4915939ca3cb0f445e94bd78fee2f5a8a5ca93176b559450e499182ae555a4c2c9851321233e4678bb4a15f056c2ab413f82ae04fca9c8e11a5922a4a668c21b1553035c5544aef82f6259a09fc13f19a2055c9af953893271fac07c80ad037a029c8a5483b83de0efa1afc7270f9104fe10b8cd104320fc40ab813f0bfe1b0c30186c101ae0d7c41d84bf0bd2073407d483b99a2055c1af95391dea264a1afccd10432055c09f85ff0d86180c36080d71552334410c83f106be0f441e091e5177e2f340a787f5160620ec5e0435f99a208640ab813f0bfe1b0c30186c101ae0d7c554c4bf01f90d7e350815719a2525410c83f1215e0ddc1af8bcc9543081c40e488d840e171c3a1814f07ca1fd42d1927b120223f44188895127e4e2c486817128da4d2c3b58785024a008c1a0803f0c9e01a4409888c827f085c09f8cd104320fc4a4a837723ca04743508aa123c644943988aa90b722bbc9b54aa98fea0f043508bbf17a62f04a638bc70e8655cc2d293851b422aa2550c7f5027e3344a4a83771542490c27f85b726d612fc5e18e112a1e23a45e25243823a334409f8aa104320fc41e887f5292a0ddc8f286a10e6a551ca0f85af177e2c0c5e08bcb07ca053c3a181ff0b921e4c9214aa199a252541bb91e50d422a842548bc2a6fb12a4a574997aae62f4a09fd1e5027e085c4c9cbcd0fea44948f186a10b8e081c25685e111fa2efc5e99575178104fe10b91e513262f32016c02d027d264e3fa8cd104320fc41e0949506ee055c3508b0306be0f445df8bc1029e20ee2d0883a86bf2c0c1e083e107262f4c10385c70fea168c5df8bad1326265c93d8fd907ca053c3a1890111fa049444a893f121a0d7c1ae876b0f0a1e1c127864d111d49ae114822d06dd47d63438da2a3cb055c66890af9dea54e27ecc1ff24f6240447f8831237a3ea6a3581709f3718c43374f9988464d027c5c6310cd93cce012918722f13bd61c094949d631aeca194d2586860dc2668c1572a851f562f08a9d12011f4e06484090faa11d429988c90fa64a12205c8b308e907763f787150ecd055e35a8bcf02ae07742058cc5843a4d7265bc4eb28c5102e2058216994f16b48d1440b83ba102c5ab81571822464c1bb8b7f0d422f0c2548aa118034df4a584b7f823a0ff2577c49115432efc5e194c7295d23a647494b288172f0c0ab92c908162a4a54ec93f15de1c445ec4a9b932a181a54cc4eb0e1d2a56388870e90bf3ac496844efa3f203fa206c22d0e1a181a0eecbcd1786055c60892c90d721af435f811d0d4212cc0ee935f26ba0e340f48c01081a2a6454a897713ca03242778959153513be3fc86a10fce15042778a9d08664c4a206d35f0817018450e41dd82ae4b242af86b50d7a04745e1866d0ff212cc0ab8c11259209a435c86bf05fa1a843f38c3106ee2dfc54c8aa1152a193c3a192d11442251449d81dd03b60824468889108ea0d7c206840b10bd30c696483f3052a07a460085410ac2139c3034b7f80c22dfc50e4c1d868e1c3a608c38125fe303e12a91589803108c0068257226e0a4a5ebd4ab25da4b424bbc9770c0d267e4cf86069347268c30341bf837e02f2577c74702a61f8c3f388ed112a2bba5d8c2870ed52e6e3a082070bc224041438d249727081c095926b24711db63c981870ad5055e3b681572ab52dfe26291b891d31d04474942e96fb139c2b0476d8d6a1db224fc49f019225625b2c64f0caa2d4a0abd495070608641f880d50d7a1fac8c7805782ae535402b4b57845608a4a4f440f840e55a448088ed10621d040a8853302e2103c0118068969b551c5494aef8a624c0c26883390e1d06ee0dd918e95c31c0439a476d9e662f3a3b4c76d0fa61da256bc9690c0d2b1e3a0876a958b0a147fb4aa79fb254a250fc7f3154d27660c881d08c5b55c4374419381c607ea08ec11d03261ad44ec8a1f25923f6c562831b0c5a30b2562d2c91fb618b45ba4a1f823a213410b85c7023a08541f88a1f07a2478c4ec83c107e60e0c0c992c90d661a843fb8ac507ce0c6c5b68b6715e62da4066820303020a7c5b5849b0bc223f48e1889f10120c1c1a9839c958b1fdc08e8215143e478c1f9838306ee064c35986b5158a309460f8b0f0e86080c611865509362882562d2c916b1287e08e884d042e287c4ec811d042a0fcc1c1837703261acc35a8ac70636309460f8c33185a308c3a187ef0caa152c9688ac518512b1e50f89d903261ad42fa811d259208541f9838304c2213435985f71fb62dd45ac8b7b26fe130c2a891f526463c1c7cc8f9a958b2514204815327ad287e08e884d042e171c4ec811d042a0fcc1c1837703261acc35a86a10fee287c18d8c23184a307c619865509361d0c9688a211276080c9c58b0f224a3082554d38b1299287e3fb85c7023a08541f9838306ee064c96486b30d422b1c5b58b6d16f62d9c066849b0e86)) (q (ReplayFast.packedGroup 6 0x318490785cd0fde0f8c3c581d90376304462787432716243c49d8a9d03ba54ca0ecd1e322461ad4652912518c21e2c1f187ef0d7e31f42e687e30d422d2c5258c4f040a03243a1814f122223440f28187192e16c499581d9092211ba56bc49d0d6a1af435f813f17362b5c5ab8c7118fa2c945bf8543083e323c6008409194a16ac34e91b90bc642ea56bc6b5093a2b5a5cdc49d13222df635a8c9c969f313c5928ca5190a27c63f789f0969730446df4b4785aa0b4c6dd4b059cba0b5476f449d823a127493c918e83771af40dd4ae982be139c60e49278d32249a54dc64f0d2e441438a8c472a9a31da4f8c1ff02561c54419449d827e0cac35f86a1093a083c8f183f306ee2a6c6088b04893b264457489f123260ddc8f683c1027e0cac35f86a1168e0f4451d8a3f148225b44fd8a3d029e1274a57818105b63004916812b14852d1e4c88ae913e2464c1bb813f06561afc3508b05947628fc5208a4f093a1a5ca574ae9827e1ad46088156946f04ac5b749f1827e0cac52449eb8172447a4f4c5b309d64c543874991960a28dc35a813f13222ba419589f093231ad451b8abb0fee1afc35a85d7222a28dc08e8f8b0d721af409f86a10fce0caca6589eb1822193c4f487430abe30c41bb954b14421a5c101899096872df42a04a37946e085a02cc2072ad2240449f87f729564b4402c9436961b053ca6e4a37946e2c168dc85d70d6a544a51bc6b5146e2b5e525806118e12a6e35a8157027d28de35f86b50bae133488a8207023a3e2c09f832b146e30442eb8a172a2128de09f8329023a1a8451b8fbd05aa02fca7049f3a366161242fc2072ad2240449f87f7029e217c9a749e1861645624ead3472689268e18583be93332e4c0ef8998933f16d465b499d840e55a4480893f0fc61f9c9578a9517b12666095924c932f0dec5eb499193e6478c4f0440b9192102a3e9d5690e823c7a0abcba7065236fa09fc13f109a04fc9eb899102ae04743e94977a8ba10342a047d38cd61ac435986af0d424d7c9ae8cc52a1207f44ea87250a8a25dc56b89a3133e26644ce899702a21f4a4eac38d07da4d7410781e903ce5424662935f0ab227543f387230e020f842a09205290e108a4eac97715ae01844cc49a18efe1ba24cec99f093626664ce860693232644a4a811d027e02fc0ab93d70d622664130877f1de22d124ccc385027d265e4d0923e908709ec77642438c72539a0dcc49b081226142f0413f848606e4421813f1832151c60686b317fe055c5dd821507e64b241bb838316aa2f7c126874702a64d8444c88f1297a2fd24c2d31123a1239e066849b12b1090e42181b90aa2055c0dc92c9042a0fcc1c182430d620984359811d017e210c35085470ce6239c4c289971de22d445a18b4b2ad6306a4cbcef1169d26167788b4691cf3bc45a44243827e30543fb8157027e2ee40dc92c916a608541f9838317ba09341bb88430a8e2fcc6058b6526c2090c96848e38fc653b2421c84303724f5c358811d259219cc973815703724b24aab48cf8452089c149486f8412128c2f04843842e06e410a83f310de478c4cb912527ae2f1c1f883c107060ddc35981570d42233c5e9859b1085233e5fd8bdb182e2f942e687430fde522a437c1b927ae2f1c964821507e6055c1f886b30d422c0c1c18377179a2eb45e28b45177e171c3fb923904060f9c066824d0e86240447e881d112a470c48691e506b60c1c1cc8bc083732a4c10b8b9b037221bc2dc813f179e4dfc5da486f973606e49eb91ed10de4dfc261929c90df06e48f18bd3173606e49eb91e3132e47b41e091250d66055c3508991265e2f1c2d288438fde2eb45e28bc1177e0f9c2e6878b0e864a1c3dd48358e6a17fc30186c085cf1d9c306817c83732e6c09f811d03720b9c5e786af0d6252c43938a9a85cf06e409f8bcf17361acc8c98bb509fe0ddc26186e90c862f145e98bc32a1e1fbc474417d8e86053c1f387ef03fe2244404890d269651b40be958c83732c0c5cd9193106a0e048f6954727ae0f041bb81ff05ce4dfc261858701fe02540dc883d106221bc0b842e79736464c41a838123da0b9caa393d707a21acc1e08bc5177e2f0450e85cd029e06c241acb9b02ae4f5c358811d2aae20be26186730dd10b9e5cd821d27ae1ac435986af23da04fc0ab811d0282551c399899707c20b9c1c980e509864c8c738882f04d20cdc440886524063b148d980fe905f49bc05f942f29f63992173cb9b23da0f844cb87332a8e05049eb919306ee055c08e82e7070220bc4fb8b0d160a081441a482f9a5634b435787e30fce07fc42188cf14622ef46038be1018e053c0b8882d105e224440488e328da05ec0c18339077e304c38782b50126160c26885870a11233e0ff87ef10662efa421c6b10d5e4fec4cc88358fde20ce0a7874310650b9e5cd91ed07c2265c399954727ae0f048c9837702ae1f8c3f3839113aa233c17381ff0b5226141a1870f09a214244738843106a3ea24c2c6b10d5e055c08e8ad7130a48fa41dc7e30fd61f9c91f9167045608b441d5483868648fa1b7c37106de0584131546b86860ee4a4183ba97372a4c5cd8216a8cb3a4440d543383ea03f25cdcb9b179950be72e826b1cc94fb60b284e706ea54dc9a04b9b827e2f3c5cd86b32afd2e6e8a58b9b27d926664cc923ea7db) (q (ReplayFast.packedGroup 6 0x323446684e7112a2c34a304343827e0c6c77a8b74866b04fc18e8a4885cf096c35c8c9c84b7096c3fb820700b21ae40dd86a105ce1abc35986b1066a52548ee837707820d0c1f0878510de314c63a8c8111731d0c24d8a210bc210ac4c2486f8d621acc35787f7040e171c1f3813f023a1f8c350926d10de22e44d889b513721d0c3c5927d0bc122e63fb85c70c0e267c2cf927b11fa23fc49988b918ba55d462548b98fee1a7498c486f8fee171c6238c5918ee31a43a1849b27164a123c2c1bb0d72016412d82e70d5e1acc3588335068604fc18d8ef516f63bd48ee83c10d66081c5b48b6d0f161254951434383761ae417386af0d661ac419a91dd078252541bb813f063604743f186a1224a0d0c59483930fee081c2e383e724da2c7458d8b151302260c4bf80cd0e86053c30386eb0f0a49ec48088fd112a24fc48688092696538c96887670f0e042c127860d111d1e162c3858d1642066c27585808687449477a8af2866b04fc18e811d0fc61a8419a834306ee3f6c1c08a4f0fee081c2e3831d07ce27ec51e8a3b148225b43c58743029e547c06686071222290c0f2899f030e291a1a1c3f307da083c1f04335863a44944fd42e7827e0c6c1f38a7f164a44945bb8ef5194a1fdc10385c70d423184627878b0e86243447e859f24f5096e0cf87f7027e016418d83e70d7206ec08e87e304b60864a4a83f106ee0f8416b82e70d5e1acc19a83430f0a32246408c53019a053c42f8c9b033613ac2c291b3022211249db911e90bf163c0c189668f0b1fdc0cf83e1027e0f0410385a324f6240447e88ff112a23248de89330f0a217c0bd930f012a528a42fc7e317d20efc19c885f29c6311242fc3392322538c62585850862125465147858b461fdc9e582db26310d0e3f186b3247e0f9c115822d1362275c4de85a3029e033457783be866b1ac41bb87f7040e1f8c3f3838116f626245b785a3247e49ec1a1890127da23b449f8b7127c22a549ab42e7833e08641f883e107260f04a4a83770fee081c2e383e70d42273c4e58ca516ee168c77a927b1fb2313c48088fd024a1d0c0a78895127e24343b3934b28da1e143c387132b15096e0cf813f063a1ae40dd811d0fce53f41738377142e0fb49358fdb07c2096c91f42e78d661fdc10385c7027e0c7408e86a1149e3f6c4b68a4112d625bc2d1923f019a49ec375890111fa24fc44f89d3147a096c51d874305ce4b4212dc7e707020d0c1f981e906e101660dd8c2d066a478c0dd8b0f066a1ae40dd825b00b2102e1bd8c1e80b322e435981bb0d720cd412d840b01ca52541c88269184a307c24a805910bd102e35886b30d5e1fdc08e86a1124e09a451989ab184a307c251886f0c0e0324a55890111fa018454e840a917306ec35c8c2e84b71fdc103813f04b647741e083d1185e1acc6128c210302125497548b38b4222e212dcc2f0d621acc35787f7023a1f9c493838104b60fcc1f681e907a20dc42068a33184a308425180c907c606047cc924918510cd60dd8c2d03761ae44598335185e04fc08e85611866081c35886b30d5e08641f883c10fc626ac6128b0f0c0e267c61584952a550cd6459821907e2525435c81bb185e25f40cf83c106ee039435c81bb023a0f841c88269066a22044448c2d072607fc3fb8c331356307c2d1923f029e49ec7ec86eb120204941a08e9092fb08641f8949506ee3bd44be8c2c951749bc1ba497d986607fc09f82d7184e1fdc358819f023a1f9c2d18b59135649ec4be923f120224fc9f68c290e822ec2459c6b9037622cc1bb837b07da0fcc10781e9027e0474a7e8c1f0fce49ac545497da9060f82459c6b9037604fc4be88b329fa30b46198a330fee171c35986a1161e449460f8743184a3084437938b11f922ce4be813f023a22cca7e49918b4654f498748b3985a3f6c1348a3318661fdc35981ff0d42168c60f89ab184a49ec91f84a3019224040308a9d295622cca33497d9536264409f897d041e0fcc4fcc3811fb525f609f811d0fce25f44fc923f07020fcc1f681e91a4a0f8254dca7f033e04fc08e87e71fb60e041f983ed24d607a4545c3e129060dc253fd4fd027d27e64fc832715e126465898a1b041e4bfa493cfdb027d0b5e3fb82d68d73085c0dd9543027e1ae477a949506ee0c7c350869909391ae60dd9538893b307c9be8c2288df1a1c15942d7840e16744cc812b24722e4c16b81b391fe077c8de81b283b30deca5741bb93221ad435c86bd0d7e04fc08e87e303b2249c8f1849d16ae2dfc0dd8ad315c62bac90785430b7232dc566841f15b22b74222869d08dd06ee10b813f093a249c10783f306ee07644c886a115722c9c248869903763044aa8492783b21ad455d849d16ae07644c8892716fe300455c4927827e0ca424e821907e20f045ab81d913221afc08e8a9b1516249c56a8a7f15da483c9588ac115bd249e24e813f03b20ca4a4a83770d422a1460889270d2e2abc9be8aaa924f1a845678ac30c9e12a43a1892695832d846534a8ba92a0ddc35f86a115ca2b445458ae718221a5c560954d15952a6e10b813f03b2127408e94950d6a1ccc19483770d7e1a845428c111f162abc54d8abe893b076435a8abb03b204fc19589e688df10cc85341d9842e264435a86bf023a1a8424e8ad7041e478c89283f306ee2df44e68c7d194a) (ReplayFast.packedGroup 6 0x507c2758587136d0efe2b08359837607748ee831b07a211bc08e86b300b204fc26184ef154e2abc2498ab08637085c0ee8ef500b20c6c1ac9125157e1acc3508ab90fbe171c3f78a1f11fa2aacaba8aac86b30c6c02c813f157e1acc55c869d0fbe4cdc50f8a7711fe028c461846886370c6c0dd81dd1dea1acc02c86a10a8652b4552431b8ac204740dd81dd04321abc09f84c3264615743c283be85cf079c972405986b204fc375831b0d7201645bb417d89de2a9a02cc17d23c601620bec2e702fa01643f185b70a3e1f22231c13f0fc61fac14b922708c505f60be82e786b20b9c10b417d837601640ee821b07e20f44237949506ee3bd408e83590d7204fc3f1817d097e178c41a87c882fb0f0410d954909de17a488f8587012a313c0a78b0b164901661ac813f0dd60c6c35c8b7706b207740dd821907e23bd402c912508de1e340be81dd037604fc08e87e30fd61a6c2dc8f8b0f7e447c14b80f5037a489c88782668f7f44dc8fc880c8f1b1e340bec17d042d1e360dd8059224a11bc0ee821907e204741ac813f1f161a6c3c6860503ba04fc08e855d0bc61efc88f9137101b3244a51912e8f7f03d44c9478d823a04fc34d84bf0d8218ec14b913723f23244a51929e8d3713bc34d85e880b3085c0ee821907e20f84a4a83771dea04741ac81bb027e1f8c02c878d1f161efc2fe86030d0e118c145880c8f7f3bd410c83f1023a1f8c3f587bf097e1b042ff863b101a0ad41d580150032022c0fd854302cd203614b913723f20044a5188ae8f7f04742778cd10d821e4631d82968f1b0d6435c8b4e8d37073488f4463a23e0a5c998826686b30d6410b43bf8986086c8ee83e101fa1abc35886b30fc61f9c0f881f501a625dc1df435983ba01641ac869b023a04fc0dd91dd07a211bc26184ef080a447a1acc46306b21abc35981dd037604fc08e821900b2130c9bf93230b7213bc5538b1b09262c62231c3590d5e04fc0ee81bb023a086402c84c326461e142318b288f0b4dfc26191dd039a13bc88f4463a92a47749bf91f70b0e1abc26183c106ee04fc08e84ef081a1ba43218462881b1c5458e43598d5e1ac435981dd037604fc08e817d0436130c9bf93230b0e103441785ad0a861ba4321949523ba0ddc14883c1223e2a9c04a835903fe1acc09f87ef0f0a1a7497e478598da31e44748c8a8dd71ae40dd8c2f042e077402c84c30d5e0474374821903764c8ca4a86b10d6604fc41782911e9a2a9a206c19f03ba016426186af023a47749bf821903764c8c35886b3027e1f8c2e183e116c213bc1df911f081a27ca34dc5b726fd07760ee813f0d360c744f3469b8376077455242d7901a4e120eec2d703ba085a1d0c69d033e028c2d580bb1c82178c71942d785ae085a1ced16d231a15021a1c59d2abd0b5e8f186b9037604fc08e805923da0f4423794fd01760ff409f811d0b6e4dac471911f0e4e51f489b41dd80b2464c1bb86b9037604fc35082d7063a27e4a7e86b3149e290451d87ef0b9a03343a18335148627c40ee89fb127644949c58a3c866b28fc3598a410d42150caa28a4485af06ec12dca33049f018461141a5946a0c9c5ae4059827e1a8402c83e7063605f43d491e305ce1acc19a949523ba0ddc1e083d1034a2c8c63d89c9138a2dd462f81ff0b9a033477a829f030231340a793cd1012228c41683a102e21f44095824e834b05f419a91dd07a252541bb82e70d66478c09f80590636047435082070fee0d0c77a81a5162a2c6c45c8b18834b1a84359869b053e1fdc10385c70f520f9c3f187e705ae06041ce86eb0e86096c3c289bd18f248fc2d9931503491e160a787f7040e171c1f380cd279a202443e894511fa0c1c9689569044210b44dd824e8dd71acc3f186a10fce310c62289b1037248fc624872715d10e7662389bf13820e7463b469b8fee081c62b8c41117231521a1c7f7040e2da457980a30b4254f49474335827e016418e8a4905ce1acc0be91e30f5204fc02c831d03761a842e382070fee0cd41a183d113f6285c16b869a8687478c09f831d13f60fb41bb83350fee081c2e386b30f5204fc18e86a105ae0d0c34dc96b12de290451e8a3b053e06041cec14f049d0d0e1f881e70d661abc1f387e3077a48845208a3b056a024c8c880cd029e161442f8a46866b1acc8f1813f063a047435087e7066a27e41f983ed03d20f041b88373148227ec51e83390496033414f8181060e21dc1ce43358d5e1f8c1e8946b10750b9e0be813f00b21ae40dd811d14fe32748ee83d1292a0ddc8f187a906360f9c3f186a10fce171c10387f7164a273c5bb89cd1396318416b8ef5053e06046428c4f0e86053c1278c7d1d621c9c12d89e9192d096e2e3948f287d093e3a183e7019a4f3443e894512220c1c96887670f1a1e44127860d243106963938a9882fb0b9c02c825b066a47741e0949506ee1acc1f3813f023a1f8c350834302fa44944e38c7b1942317c62685cd0fde48fc14f878b0e86244c48788a1127e0e840ee81871906267c64a417d87c232841c983c106ee1acc35087ef18de2c8c4e38c7b1392271462681ff0b9a033491f8743029e1bac3c288330ece251449d893d279a05f449981a50d361efa3c2c9f11906271c91f86eb0d6631ec06685cd138a27243f786a10e221c4c0be893b25a210b4215895923a2)))) (q (q (ReplayFast.packedGroup 6 0xee602b84e524ee0ee41de8993138e1b068c991ed07020efe17886c0877b015c27283b9149247b41789193070249dc50c43b9939a12bc02b927713e2015c51a82ed0fc60bc41f881e7077a13942eb83b9044e51bc93b86e913d21abca4b823d07020ddc4e692c90d661ac410b80e7077d20be5268c56877f0254a0b83470c0e08243fb85e111fa23d42e386a1077e230c1f38a39105e2934556482f8fee178447e87e3105e259a51ccb152aea2c5a4b3c5d70b8e168c0d9816b101221bc0c092d318b50efe2eb87e31652314c4b383bf25a6324a51ac38100ae51bc93b84e5143127361dc9277139a27e624886e8939b015c93b89f100ae51bc1dc82170bae49dc27287e313f2089c17882ed0dd20fc44f481fd03ce0ef404a946f13f628f452783c7139927e61c092c9042e49dc27289e713f228ea461cb0f16f23082284c5990a110ee6964927700ae27c4461837707020ee44e94a1993261b021dcc05728de085c93b87e3095e0824ab48901112a23f42e38807185e313c59283e7018e053c4fc94e310120bc4176833903020ee46304807841255a4480893f112a23f43fb85c7064a26b44d48b0f183e0f940a794ab29c64b44a5f80e700a6016c94b81071012201c43148c380ae139410b89e71186282e2568a4a91870e041bb946f012a230a446c88d0e2226e452748c3840e55a447f88c3120224fc3fb89fb1476292c96885a10d9a11a24fcc7f725e652aa4f4c6af292e1f8c178823b047a1f2c3e680b7247e02144f449f38fd62334930826693e30fb4178829a93d3217c38085850b7d06ce10385db0366557a4e3cc2d064a3272474c7f7138e329463088e91649271e19284b9161e30844e38c3293a72a941928aba939b1fdc4fd8a3d11d2293a3e9c7f70fa516be2d787c8939316ac9c149c78b464b824e2c0451ecd27060308c42937f1fcca3349bd87b61f3225ac2090fee12d4510449b8fee126ca6249bb947627ec52189f1149d26e63f1919e936f4f3c03548e385ea0fc404381e711c526c6009801b016d267e1f981e906e52676369947e932700349e149918de64b3a1afc7e306bd26163f587e706ea07ec4c2951890e3168c43849858fd6045c7eb496d964630b46508c7b189a25b462f497d8436035c25f80fa92ef023c457496d83fe0f9c0c0878b0e861734a12449d893a1a54619496b8fc61f2c3ef873492cf326c6408c650b2a4b62487c90f0b09256634a92a0924f1c0c1a5491381ae1222487c58309da1712028c0d300a123a60c0899091c71f8c17783bb115d1bde31486f6919b012c0ee48b98e821d0c65548af8d0e0ae243bd445098921be0c1818118b920b630b8f8a901b18e420f478d83d252da3c2c0d302c2014229cc5f50f091396406805709ca086c29c883505ce03f4a2280d30f1a477477a92cd0d83077414b4539901a139425f80570a721b042fb868724f20bda29cc057047608f420044e5a592015c3f3855f0ac220b405488770d6e035c4578539106a12242a084e5089514e68ee882d01ee22bc43b86bb10de015c05480af01624b242b0855f101a3bd41e688b90a7213a4272819d288922e63f385412afa0a5c7c585fb02c522be43b80d708fa468243bc86f00ae20b405792c90ac2157c40687e70f1a1b0426282970c0a20d443b854109d24dbc8d04877809e5172437c057105a08f490091dc90bf1f8c39387ca905b203402b882d05ee1a1c36080d703ad20b602b879101fe4b242af880d047a131407f87e701ae11f407c81e916863ac2406c057101a4b248ee8ef505e220b441dd2770dd120b635884c30dc20a5cac381dd009620b21a2c22d0c0e0d1496a483583d250ca419c2f705f60f4c15c482f8fee2672406c0ff09864b2440681d6905b15842af87e72b0920362b0855f0d621acc3f381f5009256123c8c22b044e0bda360c6c10f1a1e423efc7e30b661f323eac2f907760ae23dfc2031c151e363f187eb28e23e2c3c2c5f70d811c3ea8f8b148dd730cc8e88c8083bb1f8c3f581dc8d731a1422443a78fd605f6042808303f501669ad80ba80af01640be8057074e047435a8f9b042a0fcc05f83f102e6191c09f86b507e21af48e784630d35191e3f5830b061a191a34dd4db2a2d13ae3f5846f11a645c21d3c05702fa249a18dc11b074e0d1a024c049084506960d2831d141506fe08e80be837702140df405780b206ec109817d0fd60c6c35e80d500ae03e218dc059042605f409f811d0636472c34d8f9b187a152c27585fd0c722fa4231469b82fa0474358882e8637084c09f811d01f2034405f869a80af015ca4a41bb823a05f418d86c300b202fc0dd811d02fa1b0c7cd813f06520c7c02c86a125d228e45b18b5f096652541c1837716b652bc16182d5269247d4781405787e20e0c02b469ba23e13be34382b486370c6c02c81bb027e05f4a9244eb842604fc27586b701ae2fa492e847d08c513ae360841f0d0e118e50c82bd05aa54d218dc11d02fa016405f86af0d6a084c5f4831a877f1fdc10187d4863704fc08e831a86b3023c0fd431ba4f2447a0eed22704cd06ee06a951324b905f6964805982fa04fc02c81bb154a0c7c55d417d827e01640dd958f00b20d6455c811d00b2077477a91dd07820c6c1e883bf03761acc3ef846f23c604fc3f187e702fa1b842319137002251f41a387270e1e) (q (ReplayFast.packedGroup 6 0xa0c77649c19ebe09b47cb49bf858e3f924ddc03f12fd260e18584ee92ff00948c3823692ef02047964245890609124b6c613046d1b0610186c0916f489416a8e3305a64892451c8b7114525ae78c8fb7059240d2487d11f027d230e78782c91f5d22de8838fb9058a3c6a459cfad059e400a452c2cb22123ee2451cfad20060b24786489984064b82443d0af02f121be2b095850abd1b063fc86c090bf384c7e382c71e8120f63f5882f823213da375c013003602f2360c4ad0d324ab22cdd4890c9e24d2274c5410abd0d6e3a1835a89cb47642ed449d91da20f223ac1ff257d103e2b084e90abd0ee63c58181036b06d43de439f98a22294297439d832a243a19ac5192751042e964810a860f1fac34382b912ee022c0fd425b8b661f220d9c209060d052638a859b2615042e02b946f093a042c02b83b907b60be412d91ed0fc626f43c886b30d621abc0888149036616fc42f860682930f6c8f68148860f027c45941498f221ac435787e307aa096c3e581490c0d06ce02b83b90fc6096c3e582f912d625dc380858482931f8c3e6885f0e064b1c2df410b8292127408581b3265e47b41e08057079a2a9453b86b307ce2afc10b86a10fde2ac45558aad0b9a16ac3a1878b030239449c1425b847a0bea0a4c149036706cc12d82e980c22c6212dc4e5093a015c08581b3042e06e48f683cd265e1acc12d83e7018e0ba42e687ef040a1a8417981810f1654344e042f380c23152174c06118cd06e60308c748367139424e86b302164cbc10b919306ee290451d8a331376033419a41898456089c179410b82162ae4085849d0d6606240d9849918f506ce0858b23093a042c0c486b30d82328410b820500ae1a843f381b306ee0dec1f683f318f630b462683c1079a07a42e683e7037106ce24e810b0312328435986c1042e081402b8c7b0b9a1fbc35087e7185a0f9c0d9838107da0fcc1e083cd03d206e662f837103021e2c19c918d073e228c46881e508ea05442039341191906ce61683e70b9a1f8c3508c4d029e25b41e683f103ce0eec19c919129c6226446881e508e6060c21885851929062608584e51491042e24e80570216052455f84af0d6629dc6288901112a168c3f982090fc61a843f38ab1149a0324a338aad080e0f341f683f106ee0e040f381e915560eec19c91912606150455a414989ca279a085c149042e06cc2578057093a1acc0dc82072ad223f446487f70b8e1a845878b1b07ce031c9898475080e062458a837b0215062635087e707020fb41f983cd03d22c5c1b8938b231a1d049a08b1e8217260c4bf82072ad2240449f889511fa1fdc2e38b1514721d0c0a794ab29c64b441c9890d0ece202431586f302161e243c3871300fe062442441b9840e55a447e88c9113e1fdc02b849d0d661f8c35087e703720ddc1bd83ed07e60f340f381e911860f9c063882f262611d4218840705d20e741b842e9949a31020dcc2072ad223f4464889f0fee015c24e87e30d421f9c0dc80c9262611d421883f7080e0c1c174838107da0fcc1e681e703d2230c1b883e7073b0ce48c6936d2682161462d886f24910ba635087f7262610c43f18a4d0866310462583cd03360ba2183c2072ad2240449f889511fa1fdc2e383e50e86053ca5594e327161d9c404805300b60884379810b068205fc90541b99202225435987e3149a315c1e683ed07e20e040f38c45161a0eea0d9c149095e2ca410b814900ae1274103956911fa23243fb86b30d421f9c3758c811866101c06483e703660ddc1bd83ed07e6314c1e681e918ca0dc40c0918d24924d0464941b38d421fdc3598c81262610c406482072ad223f42e387e3013e168421981b3193605ac404817b25a61614a608c928293139410b8a4f13f61274361826900ae0aec19b8887102622043fe8865040e171c35984e50fce223447e81b906ee285c1f68a3314820f041e680cd029228f20dcc6b31466290424a80cd040e1fdc44688fd1192470c2d185c7057609a435087e7137e11cc0dc840f23164d3c1838a3b24060e041e381488373101c3fb82070d421f9cabb81b907da0fcc5eb8a45079a07a41ce8a3a808b0114129449d80ae51bc24e48918872296a24ec4e500ae1f9c24e838107da0fcc8c983cd07b607f40f48371067222dc4488b0f064a2c92448c2171122329464e8c61149a2232448c3251866271c4488c20916f27ec10b8a3d149e2924448d36d114a22363f791e0900f227c45b449d89ca015c40383c1079a0f6c448821713a612746278325183d127624e8b25185e31846528181111a20e44e4449d86f60c94350849c9123279c51d8891149523a634a93849123085c50b89fb0fea293c5198a3d111a24ec968864f147d2236448889f26960bfc29742d785ae14ba403d1ed2ac222344e3888d13a6223410b84af00ae0824ab48901127e225447e83f103ce1fdc2e387e3100e313c5928c2f07ca1d0c0a794e3018e1d9ca5f80eb0672202438883bb034626e4474488d89ca29242728a0b09ca015c50b821704d2279c52583f103fa55a4480893f0fee1a8451d89fb0e8622343b349e98b624ad21dcc05728de0ee2360c0c9018e30fa1dcd27709ca015c4c986c109ca0ee435992772ad9273614d8369052d0d7e2db953106be48fa4b3d2f3129d0ee602b946f07710ef687985e32205) (ReplayFast.packedGroup 6 0x3412209ceaf01df18640778413085a366a209c42d0c3217e42098d89007a116ca938d8e882714341ff801109f210a429a8d5e8393148468e40ef8392186407784bb09221ba43658412897703bc30c84911a9a1ba436984138b96171c65e8cc30a86119a077c62101de34fc22f8cf081df17e407784bb07fe004401e8cfb09f204bc42787fd082614d467a44bb9a0a116c28c8cfe81df03bc22f8d4c890b121402441c98c320724681861908be366a0e4c6210c3234ec6cd85f7199e12ec0cf845b08a2363c6b793bd039207346c48d211aaa1ec45ad44bb8062188430c8d3b1b36333c2e685c71a921b4416a88d5016e039425d88d710b223e4690845b1b1e149c23348d5811211446b740ef8b9a171c36992e301de23520f1c11303c5349642c812e89b717242e586f109b517b62f69168999f368422f845b1a1653a46cb44138b9a172c20942818502520265bc5c90b96042426e48d5897623544294cab8df60cfa653c025017a02dc15d80e52311328e45a87fd10b2245c8bc86992809323e01b8621226d322e3fc85de82070414081810728c932063a687ec87af024c1eb4c13809e304a63ec6650cbe181a3a5c74b0f0131e635985e903d6123263bc011285931b68888266813b027492f4c6ba28a074262bcc45143a028c4fd4c45813e02845814b0781422c1a61fca09186301845424c2b955e017c51f4c138c82108a605c06500c6279a551c3ad26392a0635a915718620c4a4a2c5fd0bee19ca454c7070691210663a83a118d11bfe30a9390813b302c30c809c885f542c8ab4409802a0364132915687431c5410b413785de02ea04ed36b097a30a48c9877f0c861ad48f685cf181a304c8ab8c2b03e207d462285ff0c0619cc9648c570aba468c9b5855d09fe173c8f686ff22ae036461f84bd26fe0f048c98377085e0f3c55e80bb026e210420488a9013a02844fd409d915202741d0440989221024a8743a189220e8450e4841817621045278945013a22a66e88dfd05aa3902420cb2f140601845404137892204dc42083a1115104de09b89450b562c0a4a2cbf70e130184551442f87820adca378709085e21042d588a98b262c82420cc9b0b2a2ca2217c42f149e31d40308abe885f1244204c2170fde1d043b58945108222a4636842f18d610245584c6d98da2c6451f8183270531ae204806114813176818901508b237f2384cab5148a018463547058e121c143f64c578e9e1fb43848540988b173c35a91930efe31143f694710ce60e043ac8c498a860ff2622c5cf23da1bfc9b586b52326304c3bf8c0d22ae036461f81f503e212f40889389075a1a2c3d3857f0c0e46343309369072215441fe4c3f87a20f6c91a8949056d1bfe8f691930d6a173c37e925f0ef6185c37f4c3181b20ada615c2eb183930a690d86350092013c8ab4c1d8522051a60bc63704c9304e1898315008e0a3c31b8c0d070a099237fc7310e6a1f0c3f694710a8619cc1c087588dfb1bfc37e87ec981b0a3c9204c0b8bc6460a600c61f0e6d2ffe8ee82ef25192fa635284a50db52f9e1e091ec97cb086c1f94be1897a484a2f0d209235101b63fc806c80df1fd425c806d1202240c49f89290ec61f7436e406d841212e42f0400180de00040364bdf883e203431ec63d0fd92f76a38866c97732ee433a4bd982ea464a5ebc823062e1afc4064bbd8c9e2dda5ddc22906310c162e683e70d5a4eb4182415982b205e2096c02b046e457c0964bb9852618dc3364bb58bfe01225d8c3630241127e352849e974f0f648ee4b9b806a0ffa5c9c5bb0f9d2e3e3f186e28b371fd4259859a9587199432f91ba93ef198433391ba826f27dc5188597145104c607582d31586019a001c137000604c252dca5b04612dfe14794a896fb09ec5934a7d80821b3430582870c5210aca0548d187e607ac8ab48bd8ff2080c53e41e188661a943f886950b261e2436b892d117a23442b681e108e52d8e31893fc835f06ac0d78e7496bf194c36c4b5b8c2a4f725a7c02328290f1618f83c495a7447c56949f58d0e27d25a5c37b29c52d0e3438be682bf1d3c0af4b278c265042548c75715212c36320953696171a14a4b401f89fe007a38bc0210e2d13661fa84d8911f0894447414b829e052a506c63b14192bc623e945c95ab086c2f4485f85c6217a569d11d15aa44841638e0085c70b8c56949bf9ee226fc72242e385c60b3416f8dc095a72b4c6e382c91bc92b4e1708ad295df2e2c2568b8895db12a45d14aeb8952129c2498cce95d34cfc2568b8e95cf517c871842b21552b9637080fe95c71fd49f94adf81aa03e2567cacf050609b47d04add8c760982272c7f909c92a567788a9490ef03fca51878d10ed2b66286840293eb18ec4fa4ad7842603e406a8be895ab447416491208687080c095834295a70b3c1718ef895a30a0c78d4ac195823e9c1368f7095830a0c5604acf9ed609dc7774acba252491a561d18504612b0677982771ee12a7630a9038953718ec1314a998c5609bc64349bb84da26ea54aca9525023b8a54ac28304da3e0a53fc011286928e6378871e946b28d479f82771dcd28d613682831f11286681182c91f65282e2d089f184064b7a4e9d3410abd107620e855e939320d417380fd288a01220adc5610aae056c2a049138d6e469448949c78b6e17a24e0c9c104ee))) (q (ReplayFast.packedGroup 6 0x449c982519fa21e0fc28ccc20b26593a467488314a31708541c183f293b3082c4ec51898432511216bc3c705ad461e10c91b0a2fb47b426751718e0a13ea5b0cb61075e47ca8b3c3d905f5456626086e8a2930e44a4a41db8e86076a8a1c0d7098203ea897c3d507a60eac96985c0a2431a2c1d682b89733167c2cc8b98832705f40c94f279e4e0fc288ecb6f065a290a888d5491575441e98286b9220d443e55187eca21306443d3510782220c4a857c70109f5416639187290c0d415e1ec9214a0ab32742578a4aa09f4c1408842a58eae0e42002c2c305fe19fca2a80050549410e0e3802ca0830f6c92b503f873a1702793c1eb062d3c9606b80d108913c8635a810a9d1f0bec04382f4854f0e54a1182a69d1b035418b44d589aa0ffa2efc2030b1e177a0f0c49703c1178632987f909661782745c74102a2129435280c908e64fd4298496189624c5a452c3c11bc2258445249418782250416894929283250478d82dd1c01281609f86e293cb3a2c7468a0500ca2792746c06300c22a0a745cb491446017c54b4e898eae55720acc21502b1138e271939c960f2c1c5114e878c96452494b4d01804234022b9c6890ae6112a726c477182534ae2ff85f90cd9328e13288bf008e0c5200fc4611946007c6958b9a803f118400f8ca31d1e42ac7464d2ba32a149c30c90589947182c230801f1aee34ac22f842b228a3a2c7468e4d05c20a0c25b8ca301ca192c23592529a57007c22f845908c234ac743865d20a24f047454e879d0e4f048214d2ba0924f04744465da87a11dc200800d001e4f64211401f88c2116422f801f1a56003c32e84010a323c84828465d803e146400f84610cba147c82e465d88c2007c27f80411aee3c9c32e903e9a57007c28690411a56007c2308f249a5734ac0208d77003e13fc230851f0a32417432e8f269a57007c2308d2b0a32410a695cd2b0bee1004006846108b2007c2fe842308ee1464824504788ee108a820c01f08be118428c90509a57007c28c84611a56007c81fc50d20a934ae00f84ff09a2042481f851f1aee34aa81fc519003d3c9628c90549e434124a1e90428cbb04241fc8027043e19ec32e93f9109d34ae22c846120923c9c82e905508961bc433d85632791010e46c84e0803f007c01ec01107fd007e69593a90246117c22c8461012a007c79290ab1e420ff49dd83ff0086413c01e90469e4b007c695812308b2118404a93a9207e3c8432183fd27760ffc0219054803f34ac9d4812308b2118404a8f211e4a415481f8643003d3c96091845f08b2025485590af07fa187401e90530a0a413a01ec5f7275250f41ff800f007a112482b904108d610ac79250afa752411c00fc3fd2776007c1ff4f21a75213e429a8f21207e3edc82590ab8c323aba81fd1e720b13c86790842b20863edc81f4f218c1613e42958f211f6e42bc7934f218c163c84855903ea15f410c855c28319464e727ecd3f710ad3c963058f2520820a0c651864a9faf1ff43254fbd88d6192a7dbc56f09f53ebe12a8316917b0e2c9bc4839895a22f2403c5ab1f5a20e440382f49f5b06041e381b6896f0a0c25b4fa985fe51da7d3c3db07e13e862e991989f3717fc2fc8672869f1c1c1a748218fe220827cbc6f102124e9a7c5c20d03a51ede1f2814f106d1c4e38986930f6d3e262ef92bd0ad93dee1e691ec9ecf131c37347cd8f361f320d9c4af03653d361ed83ec91d31fc44744f2da3f6463a1acc2b101160d6278fc27f1ef524d619286a700db1fe403684b912693c1e2fe8603069a0dba6f5cf0716f532ae0868caa9b3f0434a154d998cc619a43034d939baa0b146f54d7d8c0217ec336466f8bfa17dc3374d6d8bea10926aec5fd0bee19b25ddc22b1775354635a87ec9a8f1d341b84d398c324a5260dd23f0dc50946a27825095fb1de49484a218d5a306a0edc7f70caa0de412692d1144224ec0ed8afc835f06bc6d381ad1be5347e11180750ff52096099882500d507e60fc8d771a7134060758a7c97f712b45fd41f99a0207e48a18d6d0b9e17546c98451098a35f2680ca7b24ee07e60fc8d6d09fb17442ea8445088e17dc8b541f983f2366430a8d0109fa09ec6a344fd80ee0fdc6ae80291aa2087c11a884f0ff613f468f913d0a3907e668081f90b9e07b42ea80f91b3e35b422984c71af9361e30a917d147135466c982d51a8d13f608481071aa213f46c34ef18212141437884e09ddb131c04e84c898ff183c141917918fe514a773d41b04693a4658680e1182539c62d182032615382e0c882110b62074a47bc3d1244123ae47b88ea9b831cac39286069b7f080c95341998c6a107a0cac1990329357e10c83ea81df03bc9dd851f01dd355600985fb080135361c292148f4b066c3d283ba9a930e3c9bc4d2b8bf20ff20cac195003933fe0f885848f3b066c96b44bb90b225b2209c79d0f42181a077ccff097603bc6958413097633fc22e8d8e99ff33fc22d845d24ee3412696c6150a021ecc51c4cff882649dc67f845f1b2134ae93c8d02999f035c2464cbd806a100a3a7c6330e9e181a25dc413097603bc22d845f080200c467f48d78062022405b48d5825e34da0dac12b036912ee0778ccf0826364446a84bb11c221642008037025e34fa46ac4ff0a0e100c01a8d26897703bc66784db1b161434201803108ba) (q (ReplayFast.packedGroup 6 0x467208cc1cf02311dbe0e78c9e8bff073c4a445d1839e489a2e7c1cf23a516f60e791d68a4f073c3b7444f839e466a0fdc1cf0fd907e60e781fa83ef2e0c5ae8b891702494c5c341a1839e01342114105820a068409a41f38bfe17e433841ed8c5e212a0e7cd83039e0ddc22781f90b9e174490185bd0b7e42ac68487e8839f07dc22781f9039e42a46778d290a4e3aca0e7d1a7089e07e428c8123089e07e42e781ed03e617442de85bf07ba073a2e9c8511002501228ec025190d07de0f681f70a3a048c0bc85cf0ba6480c2ac451d9a1a44f422781f90a3a3aec6795203889e14640fc4825821220928d3c44f1d7607e269ec6f11a79403e2ff873489b31dfc606443d8ffa0884807843d09b145de28c84d4a153113c0fc85190b9e174c3bf85569f531d6c1c84d8180ea088c01f8d809dc3006415b4d83889e42a40fc4d81a5e23ea20e5c00d260101e60e580788b1b3ccc2d1858d164135ce1bd837927e1359e31b86709a0f00a437f4a7b97962f342c68bd2919318547704605804a361a2eac7af16b513f6481881f1b0505460a89294889f13f430285cf0baa131422746058baa1744302844514f649dc4644cf79e663282460c00d2831181646086051191113e227845b08aa359a227cd73089e3602302c5f70c0a180c93b8c1a9193232468384571ae52326230845519ed23062fb85d10baa45ac223456d8fce4e1a239c3ff07fa00348bb4465830610cc23288c1119223d423987db0ad945fe91f86e4a2371d1caa7504385de070c8a942a78de618443d8867f0e3e24c44328889054d3ece08990429f3305bc7cb4f8b8a1a479a7bbc59f0b263252799c5ab16453b8e7bb8ee305923e126f2c7f10d2a25826e3c4cf0919360e10480f29aff08042d592029af7168493d404d809a516a6bcc18d03a13596049868d0569354606f801c829308240a44d33a66203e268bc0a7015a44a205ac5b5032202d2423d1b30bee10148e487a1011200c445d80b9238e16d47c5851728c5105e423841699f304242704c798a7649aa5ddc7990f952d8e3718b578fce1e0252dc21f14b5226e2cf889a94330f7c0ea48218d16181a31ec6390c79134e41084d293e7051c37149dfa2360b4c16a8e48911f041c379888e93bb1f8c37349db8bf6180433949d78efe5252438c20310e112d63a184b48bc3081c2f0425b8f32096a497c61716c5191e32384ea89cf139c497415987060562140c60f0501270628f93ba936b173c6a849b1897a31e24d5c087253d03be0778d16934f03bc6bd49a581de34ca4ccc0ef19f126560778d7e930303bc6b2497b81de35e24bac0ef1b0525ce1f2950c87730f1c1dc49718406492a438c7f310e1052e112814a9227244c66744eb8d0e13aa34dc2bb0d3525a63fb899882af0aec0ab494b85063cca497c5ff1f31241e2e593088fd70bbca7746eb850645fa31dc63b13e516e678f8ee304ea3c2a160ca191e25006e00d91e30581132e0f4837485834ab416089948787163c48342c1845a08ac00d924507861bac16040b5841604f40e9401ba3ba275c89180b5130226541e4801a83130e341f640b5a8de062200dc2bb0036004c89180b505810e664d582290456527c1cc43c3932a26d41e18980894b089c1148a94894707ac1f94399873226ac4a585b9094a132a1ccc4a3131226ac9c4822b04520c440f587e30fd6469c11385fb26ba2f7414b43559fd20e547d9435387320d4c1aa892e894b08a411591a6894726ac114822b234e26ac4a58b5712d225c42528975094627724b8c5fb0c0209a411382290ce227024b4c9ab16ae16e4113822913be25cc19691b5094b16e44d5894b094a25a44b944a58b7226ac4a584b9094a276a4b4c4a112e1252e07086bf177523ae11385fb04521804338877f05252086475894a8b7308ac11489ab06224e240f580c10d42469c9828b57044e16e44d8931b1b8e16dc3c88ad3134a25ec4b4813f134e027c10084b11041371e00985fb080516e626485fb002617a42dc84028583089c11592af1bca371c1608ef89bcb0af41698de4a55f089c1159324a55b089c11582f4a54f03fc92e80d325a94a8e35f86b8877714d441143b787760edc3458da29fff035c9d547718ee21fb23f2c2c30fc91e8e80e90251cf624ac789472b8f3e1e8c63e41af835e3ffa0c4c9b103111c96392872b05594a861c68f4c91cf1ab4473529f85de2a8a269c74709a51d2e3a585589e3f09b478f43738e9a0dca90ac3cf24292a863a1837b15411ffe3ff806aa53b14fc3ac44d389a6553a929c49524a512d632a837909694a5610394bea5231acc37143ef842a0f6c1f75269a4d21772947c5b726d50df61be82169f5f03547d7528789861b92927c3c7249d4a163569424a5030bec93ec2f7079a0ae293dc09f226149ae0f987ec808b18bc02252618f021f843e552538b1653221f5c3a507d549362ac84d70a81459e0589166a4930dac1325247841e4d7291cc0951f5948961ed91eca4431fdc2ec5219841e0f741f7520f87b61f3a905c1eb24cd482635a8eed0dc9481672180eb2065480e04f8faca29b0f1c9c242c5858a45347b642c5858a0b7c7f044878d66121a8f2c0e1229d47861c283eca3b30e143a6837103d246c28e8c5f50bfe197c60d51cf88ce2e6c0e8489b895a1a54272488d840e223444d8b4aa397) (ReplayFast.packedGroup 6 0x2e7c4f080570dc601648c7814d02ad27868ec8d09236227841d2820f0f860f82821d30501c21fa25cfc059231e053415d8b9f246e463c0a6925f0d360af415d8a8d224e4c14a6a9325043a1524776c04d08412e7e15d8057173d016602c930093c346c41c289e117011fa61f48d2880b3016415e82bb01aa08648c38057062e34a4a4a4059829a1fa402c830d173f1b8c0ab4059973e0aec3f4808700b11fa615d87e9173f0af40a682bb06123bb4018915320862e7a776c309057a26ac0a682bb04322e7c9988fa09b9317d493c4b9f879e06f4a1081f90bfa54ba285c5c50b82142c3ce4a8da6862a342158b9f05aa3722546c2bb05a60b6c91b94cf26850b6612080bf001a0b62016ca7f0059278e9828eec8657278c1958a8c9f870c241ba4fa18ba209927b3c09d1ecd1e7e3cf86068ea73e843a98606998f314c1bd8abe903b180c15b474b8e9615823ecc20902921f6440e414da4be053245bc217157e4d2c6294755875a0f820a2c141042a05120a6c2bb191e05323a8c7050eb114fe31e842285a31d543a88606829b0a6c14b838b071a05341349319268614fc8f19323198e10b445b8fc305a114fe14b9319223e0c249a1825907160e340a68269263a147c28c853f05a3331c215821725d2193c03082d08a7f0e2c98e911f05760e3402b82bd07d2150c29f8093011e07e4a8e914f264b133488a88b68a7f0fa45518c9f0f9214fc84083e0a6371f0c0fd5319852e096415d838d00ae30440a682bd28d24c640de83cf26364c3c66353238e6649244ef531d995205045a352e9a5d2279a98dc3e90612327ca1081f90c064a7298cc2bb029a02ea98acc770172059c0be53138d1207ea988c551099d4c3e9448c1308c5053614b825704aa096415e82bb26be463c02b94692556327ca81821901aa0bf41cc83cf029a50843018758a6172c6463a8c712652319a984c7330e6a0f442fb9420968f2d1c6d282db1cb54c0e00c8166a5d30cac55d52d78a7e157a924d24914860cac6425249874232941958a4ea1030eac0fc4e138a7e059a663d4f118e126764ce94b499534abc1959110959b1ddc0fd41bf837e1b8a52cc11d0dc5285615d8c8e857b0aec64782bc81c7022c07144e9881e13a24fec9fd210210a484649fd885a2852050c0a3014227f250ac42b20fd232e5ab938685b317d413242bf8c7e492215ec2bb142a0af496b418d84ca063489681f8857b285415e80f707e10af615e82bf14b2384c8c188cb057d0af615e8f3b05b23d8252cc2bf2306285493b8e13057a5384974824b057e1a6c52c8255053647b41c688bd1952330c6638acd01e252d2974d2e505b24ba479f52e59ec210b47b8526383e23f1e0f581d29df31f843c04e13a3720afa528c42b1235285615e949291974c1477c42d184962854533829b04aa0ddc9318a50857b4b9416a82d105a6384c15f82bb057a4c0c3f4c0d5062e047493c42bda6060b5416882bd1f8e0afc184909d0c1e09f41698e13010e006c15d8031119603dc05e819f24f2119c2fb84ff2842063c02587e9003a3ab40809160919700c446580fca6070b5416882bd1f8e0b4c709930185760b0a971c16703f13f0e2a184ce9df347b488a42c38062521215fcfc30576524c16182bf05b24b8c78242c39f86524c15d8f4105864b8c77c52ff84ce2e240c79330a5fb008c95952eb8a7a1082974c42d1e754b9e2fa8266a5cb0b4416a82d324ee384a7e1c2d5057a0b4415d8fc31f8e4b8e6d185f724f14b8637184cea5bf4f1c14b52dba9f2098c3f69330a5af448c05d52cf86c64f1a966c03f0c56502a963c5d104cd4afe0be80b8a57b044c00e52af9486279c09589faa55b4ab46ea860b1ba54ab630786131c894a7e8dd87c88817085c2058aa4a2333c7488c9038a4f71ab4989524b9ba24ce478b5245832a1602913cf131bf20b747fe5203882615f28ebc7e70dc91ed63da87b321e5444e17b83ab05f5230e461900c9f6b3c5c7da82c920613bee30a948089c317c433c84e10ac6113208bc11703f1387e426867485832a9c1604de795d6444a163cefb1bce387c1638fca9bcf0b241708de68af315e493551d3876a0ada8e3c79903391cae39581faa34f56045e14efb9b923d2c1678efaa227444c638519f8dd2467693b80fea33713048ad415d82ba0482895c5b5225546660f592daa2e319ac92f51518c6a547267fc21301aa07e2220c4410f4233fc247513583f60134578404b8096011c0fc510f83e2471c88b86b7091942a608f870d28913aee01381ab22d13ace306913497f7125c5fd4e91941a3a445864d838d6a0864a4a80d51b0610bc3714d83a51a52548ee86b50756023c64f82b724be1dd44a24d2986d60da464f8d0d811e07e2684c74d2a7d332666494f717e5332634c8cc89043112422386890b011fa607b87e8839f47645c08707104101360e7804c8c7b073c31e4771839e1dc2454c1cf1151043e0e7810e8327073c0c94cf3839e45c2677c1cf2331327e0e7910e990f073c8cf4c81839e4542065c1cf01950d660e78358869f073c1a7482f839e20ba636c1cf288d2f760e78bdc885f073c217417d839e05f2382c1cf0e091bf60e786fc97bf073c5ef4b89839e31b25c0c1cf190105160e7814496bb073ca2c4949839e51c22b3c1cf0acd1c1e0e787068fdb073c99647e9839e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa4c02c863703ee1864336453fa90a0c4a16ac1f7005a14fa0fbc2d5013a0b5402c802d230607dc14789e283ef016416a88d1051a0c740fb840ba27a2d1a0fbc05905aa234414692c9063a2754918816f081607dc53b85a11571102e02c866b259214642b0431da46227ca16ad2c9121e0aec02c866b00ae0af416a831d223e06fc2058211265e0f3c0fd82b106b2005400c8e1288170af415d911f037e015c1e7820f03f64b5c1ac431d85aa0aec02c8c1d24610b5616a82bb00b219ac02b890f1aee447c15e81bf0cce198499781fb18921d64301916b05690b5615d890f1aee447c6b282bd037e016433580570cce19846aa85610abe13fc18e8a1703f64b5c29b840b0a32148428f83e9240648d45a3910b13be0d6440a8393074a492c38c82d520b50c7602c866b0abe0aec4878d77223e359415e81bf00ae00b41e08a0703f64b5c29b840b07d20d641e8879d18ea28fc3f9831d01d630e49a68b10942f0164335855f121e35dc2b082bd0576447c0df8057005a190c030840b06ee1b940fd84910e7614845a3816d042e5334524440b857a0aec487911f037e0164335805713aa4b0c2054a07805a281a205c02d142e0c742054a0794ae0c7461d44eb89d60a4a4f9c2bb005a02ea3b5caa3190100b6487918f121e00b402c82bd05760864a4a80f9183a1dd4068911f09de327a016c0590ed600b433a476b8ed600b415d8d828ed71dac02c890f005a0af415d80ff0dc252544f985cf037e447a3b5c2bb00ae243c0168059128a08644f9899b223d1cc64f88af28b1b09ec1388eee831b08340de80ad16ba06322bbc08723ea327a232d24126d103069b7925c805b4b2402c82bb005a463c10c82bd292a0a443c680c1079e0d6456940c18aee00b4060935f231e0864232457780b20304333919488cb016415d8d5d0aee447c15a88d3001e043a016c02d07165252016c2bd0182071c15d802c88c71fd43b542d38fee1fbc67440c1921e03041c592dc8183243c9af80590182118c8c98d5d05a5118e060890f05b7086443b42d380b20aec8c782190522266c56940c1921e0aec9af80570432016415e86610cce52548a18ef506ee0a448c780ff0f1a528c07c849109860304068911f168e15841158c87037e359415a8359074a13fc39d860307260f441e7844f0e6214ac9698a0702da14dc02c864308ca0b4c16d846288cb085ca668ca118f62c8c64a858d08c9281e02c8643093527ae6138bb71549272630b87c317b9264630b86fd0e61126e10b8ab114ee2abc24d8ab8921f49dc02c479f8112123a2bbc61b192113ae31b8b88889f181c3ac85ff07c207ec227879e88c73ca47ba8f6913220e662bb9392863f42041ac41f7a4960b541698e40837f1a2c0fb411d83864c5205fc17d0179016618f8d5500b20aec0df84eb0dc604741cc838d017d0e6691f8b570e0602fc89b8299001a47640ee41bf863e1ba40df805909d61b8c357890f034a2724231839915e127260df8059034a0c7c37482bb23ea13bc546801515e1243e1c6829a89d70c7c15d80570dc50e6615d800d002a0ad44f54329802a4c0a0fbc3ad0565073638284f882ef05dc0ba81d0837f0c7c15d81cd065206fa0e6c399039a1e3418f820d00b20af415d911f09d61b8a0e6c31f057a0aec0e68a592401073618f86e9057a0e640de8241039a130c1068fff00b20aec48786e3292a0f3c3f387e30d6211bc5859135256a53e423181f6921f0a5c4e6863b0dc50e6618f8059057a0aec19486e3023a02fc1cc878d121e0ebe10c84ea87330aec18f86e3023a02fc374805923ea4cc45788463234d07de54a81f686530c7c15d86e326be015a18fc0590a7e0aec15e8329063e083c02c83cf0f1a0eba194c0590a7e01641948399063e528c10c878d288a03fc1c0898c873301641cc853e86534ba4194951a87330c7c10c878d00b20af415d839907a20ebe1ac8a15223d0e6615e831f043203e406994a30f1a511402c82bb07c20e6461e8a15151a0ebc88f439985760c7c02c8c8f073126368c984c48a7f5504a7e43af875a14fa1ccc21901f2528c15d8297029a2b4a18fc059057a272418f8a0728f64c8a18fc2bd28f608644e48059057a0aec991831f07320f3c05380ad037a0734158912d048251149b58aa715d630f21ccc9c926460164994821913924c8c18f82bb14fe01641cc9331230e015c15e83af261d0e6607e803126dd0c7e1cc84a5063e2632994cac525d10ebe15f826306d207ec0be8241075e471c5b0532387020a6a4e4c059057a0aec01889c9140e53d4a3d829705360fa46e48b88939308640188059057a0aeca3d927929ca17d42fb8b891b460a5c61e846313924c6429e8240a6330134212530f952a4ba2980c04b04bd4ba65ac831f16ed454e2078f66a29f0eac4f74f67848205f40ce4f2d841a07425cfc5f7080127be2e88b888d7b14349d4469b8f8a07ea0a6c1eb0299090607b80f503f1053646985fd171104b6307812c80b30164944814d0d6a4a347b3414d80b24a240a682bb173e1a6c4f783130622015c35e81eb009246c4120846293df01640a682bb13dd2e7e02c814d0576527c796930f16d60ca463849efa46e4c3a193c9e7064e2a121b8c7e107520dc2120c0bf048217d408e800d04ca0c4a4f0c04704c90cae1958327065227ba02cc2bd0576) (ReplayFast.packedGroup 6 0xaf40d2828b051e4c8c8db82e70c761b9a15ec2e70095069610c91dd02c208a415e82bf251a1ad406a92711a52069215ed26f258227742e8416190e2058415e8a8e90e310bc1c088711166130c8ce48b390e210bc335864306ee0af48cf8491179a2a4c10b820729fe5332438c42f1aee0a5a2bbc3c710e110be0b082bd1689076e0d6916082c30584a4a41bb95f23c2c1388ee482c32bc44598161042609a40ed8637228e2a9c1b592411f36251430b85770dc207ec0dd928d01aa10bc56b808723a506ee31b82132582034c025928b25b64cc40dd91088aef084c1738576954f2bc44598161042609a460b88bf001a0054069928d251602f4553924083b705848c59251116605841098fff057a467c26181da95e305848c582691b062bc4134816104264c0412f94a3001a53948ee4afb8d6a2b7257cc27b1e3d2bae5618c8083b72f34abf8bad1786085c0ed8bbe95370ea41a448b3909a05820ddc00d009606eca7287ce875f012c131416182c2063626188b301fd05860c686b50d622be413483af0dc22bac8ee840b152a058454d4aeb831a0ebc37086b504d2086407c80d315362baa1d7c18d0d660af409f86b50d6209a407f83af08162bea0c6c6e3031a2be413486e5098647746c18b05162218dc960816182c24cc2588c55f0eae3a240b281fb075251341204b058dc61b9457c818d09861e341348d3914fd06368c38af882c30834114801501a605840c680f895f755fc8da4af984d22be48a443058e861fbc066824d0f160c1257cd4950efe09a46c18af1045247441304af184d22bae91b8a94954f17d42fb84092a5e1fb415b4a9d8f3207ea546c181250929fe2af875710dd2966706846120f1285e2e88260942b14ac6914a07832a15fa4f9cf3d0506425a4eac58b0b422be246fc59f11bd266e896801d03f2046c1ba4985819a0c124a0c71916d5246e83a82831e612346468902e921f2e742ca8afa91cf4d4c7fb48df8b562bea468c42b2011231e5b48b6d16ea2d649298b72847f009411f485b8c56216c70d48b38062549c9bf48a588a238a242fc2c905c237a23cec60f0f39205628f87328f3b00943ce42dd84ee4b32165c85f1b260b2c16e8f048f3b0a0c48d4755996a10a421690be8e9f008c7cc42bd857a467a2bbccff24dd0ebe10c926e86df1a2c15942d18c0e0b44383836e863b1a2c0fd42bd863a461c26082bd005a0aec1d780f723f61d3c92f86e30d6247d456e896b11462a542bb88c308562daa3a7c9d7063915de57894df03410ebe15e82bb246e2b4c2bb83ae8b7b187420043af85760b543c6925f075e1b8a2bbc2bd063a08ac8e882bb05aa16f42bb471996e22d9c5ac8b7511ce2db2167cdd3059e3c0a2decaa3081206fa2bbc6e1190114fe02692eb03f1139e5cf82b4889f098446f825e88174a4c8ee431d857a0aec91b831c8657229401688b31bc10c7626184c1057a00b415d831d01ee03d4195840b11464a343719495089e0e0c2af856102ca0904a72800d1536139c4c2444f805a228c07a82bb07225274065440b86564dec18e82bd0576360c2bb91dc865749dc18ec2bd15a60c743438327928a1b8a18ecad3057a0aec6c1821913350af615e91dc862700b491342d5805a25047868df305c2400a15ed35f259235dc18986e906260a5c16a84c305360af494682bb0abe0c7499886e30702077218ec229014e06f4056816304810c4e93b82d5857a35dc56942bd857a494435a9495051e1b8a15ec2bb292a0e0415e91f51b4615dc9d086e50bfa180c1d5929d04810af610c82bb057a1b8c3c68646857b52541c08219057635940df822b005a199c3308ae50f1a528c07c928706b2234c1e783d10c06113c96985c118ba07de59f8cf682af184c54e40d99bde007c7f640598e9e056a016c05901b2055c0168e1e80af07d48a38316805b0af40fb8157109a016406c82bb00ae1b944a2821507e60b5404e802d118d0b56065926703c7023ca69415780b2078c3bf8156834b327c00780150032305c983415780b2055c15d80d9028e00b40d2832b13aa05bc20541a583c606940ab80d91aaa016415e82bb0d6a199432f8147223e073c204876a83c7036402c867502ae0b5488f82bb00ae069406c802d057a460c04e81e30722410c26341e382ae0b540d2809d00b2157c06c8f9b005a447c15e89d503c62d1c0b7832683c70fcc0f59157041e072c60b81e322d90b5615d80d9028e01620d2c02d01b2563c0d2806100ca28220abc15700b21dfc18e415780b2036433a81f702ae00b4944920882af0af418e82bb00ae07dca3480d9005a327c0ab809d054b0a942af41f7805a3f6c06cc05901b21dfc02c80d90cd2198c16a81f7005a355415e82bb142a0c4c88f87732326491c99286bf190216f43aa431381b2491c4f940d9a5921c6402c82d5057a0aec189853f223e015c8c9828f062e03645518949193e30440fb802d1aba2f7415b85f9079e1d642a1931c8a7f0aec02c8719183a464a189c71900b20b5415e82bb00ae464c147831313562524a348c9f182200b40fb853f25ee35745ee94210bf2185c1e783d10eb2150c6549249160914fe146802f0a7d1c6616a81f7005a016438c8291051e4c143ce93248fd70e941a4860328411e7615d82bd005a0b5402b80590e320a3c18981f71aba00c43f54719942a)) (q (ReplayFast.packedGroup 6 0x2ddc504832516b123ae4758321065a30ba475ca4b064628ca3f2c74d0fc9228e4518d64919b23ac48f88cd1c01247e22f84511bed23ae6fc901108b2408a466c4532031232e883883a918f46bc0fd48c3a3964c9a2b9c57303f522be944921723c9228e993811090770f5c3d293e290733ac424647eba3e61742198c60f04fa0cc23f2c385133d1e764ef91188f2300b47da4785805a230a28ec2830a391d3e282874e8e4b3554392413184f604c23abc02d12d51cc634c94c68e3310ac3ce471385de1faa0a6c3090299041601381048d8300b4360470b805a281235bc02d11450ab66aa82ac8d3f355490842e5805a0b92197c02d065d0cde0168336866700b4199456f8e162a6a169c7f505a5153610191fc88831adc22040198ade144c2fb844b003217e427d425184420942285c7f526a1103e2828f9682070f940814331805a0cc2098c02502610dd64758d7c831b1fd438941658b4220e209fc02d027d0586999850b166503de0168e4b1d060b846d34051831a1a7c028918b01ee477208fc6e124d503de0b0837505de4a34058811f0a9a01441e6816501ee1ba20b2c21902c20f34028837505de4a3405480af0162047c2a689db225a11942fa80f7023e153402891d7151503de07b855f02ca3a24586840f2a5a3d9a1bac78d29461c6408f805126f62e3c1ba87310432463c2e8804b22a91cc638c816105f608648c786e3079a232a38cc051231601442a6811f0f1a119430d871888cb1194339471980a2058417b811f0a9a463c57282fb0abe1d5c74481fb25820054890469fa30e0142205c2f70e320ae208fc051230e047a1a2c91f0d3d047e028918b2336047a0ebc27b1e5d047ea4a811f00a205840eb80a9045a02bc896854d068a102c120434582c2047c10c81d700a2514407e86e51292034c35786190689102e7cd830f23b9047e0eb805106c60d9c0b080a9045a02bc37480f501ee266c3c2912d0482046c0bd8491171e02c404a854d23ba102c3718bdf07820f3454a8b0b023e06742be85870e622dd20ebc1d729291c6617b83a505f5075e2a6805102c20d9c1b1925123ba0f3407f87190dc207ec636801124fe075a38cc16100a208648ee83cd231a1b8c35894a30342274a08fc535023e1e1496a454d9dea0142207c55f081e4d02261d2771aee0a6a260c50b16821694599405180a252521eac3d50571124e83282871fe108ee01f862b0fc901460b0943900a2130c41d823a80a3058411d80b100a213043bf91dd079a2ffc8cd8c2d07ce2c8c24992c9157231346508217118e31ea249c05102c208ec05884c10efe477459182f123362ffc1c888bf16ea15342a384928a9b1714285858c898313048ee450b8b4e16ac66b44c1898208ec0b082f125920e341e687188983477411d816100a20bbc178928d0dc62b744c4423b8476130c07f423b84764772193c8cd0a16318a11dc23b071608ec1098adf228601442608d7702c20f3494580d104262b7c465832724f913062a68493892631ba11dd1dd134201440b080ff2946124426083d9071a0f348c7855f185a08ec14882f703ae04449698c7b18be33dca648c948477463c10c81610f2208ea249cc7b092622ba0afc34702be0d224d0d1dd07221dfc0b0925f0dc608641e68d771195262654a8b74918f317c2e6814f0fde1d0c0ff878b151922be63d8c4d185a2884646449b8f9e2eec2df405182c250e4028439d915e00540ee4051a3ba01442eb816109360bc41ce92c9079a49dc38cc55f02c202bc05480b10dd245649bd829701ee08a460981630a821b548a9449b80a20e2c028871901fe13040b0829105ee044457294a3051e494433586430bae0ddc2af83d903ae07ec969873b167e175c10b8f2309351c66028839d071605843c880510bae157c10c918f04771b8c07f84c12946058407c863b052e08ec11e936f02be306a1cec38d00a30584a1c8050844f006c561877b0f9501468ee82270e32276c4c4821302c20f047ff88c7012a02c405480af05de4a4c894928d117e0e74248824102f6276c2eb89a100a216343984051967e014499949a18b8a1704028c547032a0664028439d844e058446382ef251a22fc38c89db13124a4c1098fff128a46cc05885d7254e514481f839d167e16344d048c79312084c1138719128a05849458adf01a235dc93e45ff811e0ae22c6c58d1f0209b478b4227844e2a3c20589890bfe058454780a9015e44a410985471ffe47740b080af0bae0bbc374928d171e09041e686e317be2b740288a95032a231a547c5ff1312084c7ff928b294603446bb85190a1a20842bf91dd1312084c0b08adf29464c0454a8fff0bae26861e688c68bff26241098fff0e32175c0b085571aee0ff41ff846708e60bdc2fc8b8f26f60044a5185ff02b6044496984fa93131c641c84227844e08a454a89888e331dfc38c41d782c20bdc0eb80d122411c666bb8718919b55642e04719a4be1b8c56e816123ba0f3410c89a10982175c54a8b6b119602bc1ff85450e31232e0b0878d11670c1c17b4871a2420bda2ffd46f02c30584a4a42958cd60a549bd91d1119617fc82c442fa596486a0d2c99717a90586217838b02c210bc147925f034a10bc1c68161051e0a2c99184c30982304c43847538ea607ea438d37b0dc6233443746e79586173a0d2c1610432) (q (ReplayFast.packedGroup 6 0x2af494482ef042e19549aa885f19521a546508b2919261d045134a0ba946463c98049bf82e615441c582db09220254120817b24ae0f045ba8a0b15e50b6e02882da874f526ca688b46817b22ec018805124f203d42fa80bd098a4cc41d3932090bf3cfc84f42cf937e0b3c42f89be85c708dc4b682e2892b2fec24a8c14968f430485a8eb512563d2257bcb8317162d1c57b4f7793e63cf481e8ea9273e425a64acbef0b262fda512cb230b2a3252362c6c514492e8e5d1869517493cce8cb83670f490a9e84590ed21d641441538fd484ab09549824c19945e00b47e28c189e4720842bf4cd7842e2a4c5e694b5177d159680d90330aca40b264dce3f05063742462c8c519ad16e62dc81d7850a075a501d337157127fe4ff859f140529ae28f93a886c3053c1b048c59eee162c64d47bd83020e8a2ccc59914d6164c538446988d21ef446289549bd7167c799435b842e38241ca835b078e1fdc6504a6d9bd603c479145998b3e162c53643098612320c2d28ca0861316642cf8c8881c70c240714fc79d560a0c7274f3f9d563cfc4959092811b023441c4ce78212140c8b0406b9026001c0354273a15a3d7463f90e8847709c411d400584e60012166c5a119cd0a9e16682a685a7175c1694fb787a24c7a0a6c1f10299180630091d0861b1a1c1864fb5845a4af21a9c3e306a53e66177930884f3080413c441787ea105a7cbc3ad225d08ee366823a9b0300846c04d0d8a22343270bc02d1c2e2f3a564cd830f4a22ba1a7c34f03f50c3618688d286ab0d547fe4161959205827c0c7f50dad045e08b83469ecf41041c84ce78b56339a798c42b21592b762c585a1164115be89391e515b90c6e2b7831b13dd39de740842b1ced3cbe797802700563732797ce55005236ca796d0c71eba3f5487691db1d913c8e0768dfc9e3f409c73f850520653c368178f1718fe4022785cf13200a490c8104f07947e31c41928c229663153c2674b2b860e123a589cb1316562cec5108b3095eb00940334a1394264f1a36ac55f0daa2bd25ebcabb13ce0c945524bb5862e07ac7d34a13a512284a06ecbd701ba03842104a13976a304c2fa8a129e070e3c1c5867499cf165467345779492293c4fd857714793bd607a93349dcf12348878fc69dcb003493f4ee1a09e4f8a70fc3d7091d384e1c08b89052d382658a8a77296a2c8a6f4cde91cfd37be6378aaf042e52d4621439598822ab4a5a8c5e86b70d6c59183c719410d6e10b85d91bde240447e8395112a227c1ad88b726da2c526f9c38125bd13f627e85d89bdf176450288fd296a227c6298b150a5e31026f5d01f01d638ba3b3c7f70ecd37a60758db69bc331d42d58b189b274c1474684c89b074a241eb91e49afb0da41334d5186c64faa694cf2d01ae1792691c0eb1bad343629a9232976b4a24609869f176a0c4250cc255052d16ee2dd8a1899ef52e4675cf1305064082671cf17050640ba657d36f25152b76586825f15ba011c24749d58d4e2442169c2d30fe61fe467540db81b63542487c9d5121d22e645c8caf0e8e338a5d5caaf147e017c5b54ba998e212c451f4ae3840a2b8a5b8c62b1dcd2bd657a857e8b232d9c5b48b7116e6164426947eb8fd6098a5c2c01727612bfe5d58ba89593169c2d28afe94ab2b245c2805f14a91b6632886d899d319448d44cd79eee328265ac1910afd1f9e328850a8ea71f843f3875299532c9465283c718c12b5e56b905499471a248d941c1838217123cdc2610ba21e6c130825f2602174400a8017238d324613f82891ed5265e10b8bcd177e265c549462d80a218b21a7c68b07663b841a74c8d9bd6085a643d2150389196601f862b0cb12c26515809f161131ee7f880eb1c111d8e3fb94a10fee1d8a0d0c47f034131b68dd87ca98c7022c6864c49968a085c1bc8bbe987b234c18f4b078ec218343a7441f883e10842fe943a814302845834c39827e1b924fbc9f70f91309e31686e28ee31f0c3b8411d817602e400a811c8f4f0ecc3d3479f81061e7a5ffc0611525232e04988ca863b0c74a104af995f22daa5fec05113c92f7e046844a977b085c5b68b5916ea28243fb927a8cb3487432c4bb78e4e1cb4303470582fa02da27ac70509e92e7e017927e96bb00342124b57a75e08d2329c65318311e9e34587a6968f2e349588b86875f17441d74b419682123a263c051098d2d0631a9318949b29342a645b99e2609fc7f941bb8b720a140dd4b3f8d7e038418c47218c6e328a38dc1fb0c7a1d620cec015033a012a2f5c7210bd61c6a599c04b25812c4696080171e0d2c1630e93b886fb2dac1be8aae95f301845044af18d4e3f7a576cb4506fa2a4a572c0d511a50d3608b834c95af12c42568a48954f146c2e241c5838a1092171c61522090b2e17182ca838b47cc31e41c1838a07040fc4a9b894e2bb20cac1950b092a3e0e181bd03f12a362fa9264951702dc82b80b8892b12545fe496b96d225ac5ba4a05957e29dc1cf8aac93bf31d462a839f1631276e0ea8b0293a72d245fa865117e5249e1ed82fa8c0751d43018fb68237249c08bc11b022d195610b865516d6194463846558caa2ef24d0c73116ed267e342844a93374abc19691108e6f1c0c39b46858d0a4c4a463c6b9118d26265bb849716d925ae5bd857715e5247e88e8c8480ab183c02a48eb91d6) (ReplayFast.packedGroup 6 0x150c48e408f86ca023c0fc411984320fc408c8d77052e08646f98adf08421904a8e80dd048631e41204119870208649ae8d77052e092c08c817b01f205345698177042d05ee10c83f102320e0410c8d77052e05ec2bc419599ae1e843c8417b884235dc14b8257045201440bd803108ce143428c92451b0613120bdc1190062539412084211aee0a5c12c838104324d7423384010bf2092c019805101ca178c2a187c906521d640fd8983027e085c2c88177806601445df8bcf15263dcc5e14119870208646bb82970232528c8c780f905f6012c0bb92c6823308641f882ef078202bc0589439023208641c0809526ba35dc14b824b0922014420084c50bea4a24709817b0066014410b8def063238244f88ab9193a3dcc6264119843203d41c083cd022e0bbc1e080a9015e02c4a1c82bb26ba35dc14b826906ee014425f8467080213fc2fa86090bee46cc08c85391c26099c01c8017033a158c2a185ad09d615f43c1819505e2160c73b4195812a124402882c718ea31c46f087f10d2a11a208cc2ef078202bc05880f505760a5c114826905fa095c21092d5020204640ca84ff097e01442f1823309d24c2a119c05101ca08cc98545918eae1e1421586eb19923c6a2bcd2790acb00c42fa94e51711155e3d78a3889d339dc46884e90aae160c01191610b2e361c2b242338466164452e85788b233dc47f291051db6476c86d423388561644199888310a208cc2bc8f4a8b231b3448d8f4b214e3adc8ed8fca8b0713a4119884f11b2155ca1391631fdd155e803842b205113a678c842b1e1d0bc64a085e308ce49e427f850d0bee207465385571e22115478b42c782f6025424880330aba13fc93c86090bee20742c18233109e236407282c709d216441788751284e1154825475188aa433a178c2f12202458c76a459180a20394366842b1626548491685910ea2458ca1390448ea31154851459185e2458c85e44e990ee13a486d905f22de43ea274c42b09d1160e2ab85798af2160c22a8f548b0710ac22a8f428af33dac2158f468aaf3db472d8f571e0a3da4794802312ed13ae3a8857889d3246c85b91631d6d058e11480af015200cc2af816325aa099c31f84e888431f8c4d592aa871f01446f343758e0e1e9c0fd423d990a1a546444033884200cc07f413b8efa1b3a019c421006502d614591fa806700cc11e813b027202d465e85fb195d0d3663a869518e10bc685990f50dd63d9211ec03300a25244a518d28842709c4421417781a221c20a2cde70769016691d846280672134109814502ee0144019867500b2239c1789378842701645f28051006601640bb94391abe0f341a44145828a03fa0bcc71516f50516426805917ca01640bb80b5042601442628887027a035c05781448123123c04887c324d501661c7805882b71ddc2478acd01220d3202cc421016a4ea4109813d0a9625f407c80ff00a21794068817300b233fc019867502ee02d417d82f7224204441d78583152a0e0c7bd859080b302d4233805882271a549aa405983e24a2a019c21326ba0dd406b80d501a603440fa81f102ee02d41098051071605e45f288cf0aae044c019823d1f6a44cc8b6815b0532486c6ae805882b7099c609863f02b5044e14d84eb1aba45b4089910d081527d68f383fd25ce0a5a1bac177251602bc02889f506ea02a41c58acb016a05124fac17713ea4a2c17888bc93eb0e2c14d48d38c9e1da2275c4eb053505de0bb8421816a119a1d3c031017d05de10981770aaa04f20bbc177232605dc2a58051259219d40ba8c8f00a205a405a821301f2034c06a80d708420ffc9dd83fd002217d42fb8539039a098c4698a9515a60e9a4e9c3a117a50ed687490ad0dd63d7218ed26b076a0c722c8c59116dd0b8e09782e292373dd437590c290ef3db485d86eb21fd217e79d908d0dd641fa40ec09108912036648891a8f8715ec22547a397d630dc6588cb9078a32ea1d8c5f5201d0d362bd899e811f023c1d8881d0699134e5f18beb17aa2fb42698bee8ca703746c1438793ea07ea1a4cb7716f61a544b543199bd6217a163c233230a2bd2162c7c315190a9ea4d89d316ca194a116c82306322cfc4064177842604f6028887681832f0c5e28bc9177e28845d640b5816a525205ec2cf08560b1a05ac0bd027a147c109816900a205dc05880b5045a345c2a985470aa2143493b92791aee17d42fb85f90182035406b80f50092234c6f382c10f4652e41d38387052e4bfc1a440c199de0d3205ac0bd02ee02c409e851f09fe084c0b485190aa205cc286927724f235dc2fb85fb144a03040e980b50f9e063c46294211eee0a9c1628a279786129c5e640c1815a06f409080c0944b02f40bb92790bee35dc0b985530aa2146405883770a3e014424880f519de508454780b50f9e1adc53d8217179e2f345e192210c9e1cc42854177817a1464a518176817b05d405e49bf8c1e18343058f749283055c78d860b1e31217e59485a119411e8656e8a248e834dc490b82b70f4215f205ecd77017a03fc01882e7042646dc07e850d02e6154c028874104d219d454a822926022ec49b74741817a084c2a380fd01ae46dc2a8838307162502227ca9b15dd02f628681730aa615442a383770a3e084c0b48051092226fc134867523fe0e0c54a8a0b017a0aec82084c5089e)))) (q (q (ReplayFast.packedGroup 6 0x232e22c90c88a4714d471b413b8a4605d409d8140913b0e041f64887891e1312441c02d249637f4170903090ef32740288a48893f2f0c5e28a1d177e2f3c24f8bc8870f0e1c75c48718062548a40bc58b0b262e923a7c08b061a058c2e746419b8a09ec6f845bb815a0a6a249cd1f102d108e51b8af2836b1e2c0ff81810b5206d21bfc5ab11d10d663f085d106b10a161428492851b1bc49d1426f91ce18dc0dd426b8c36359a118c28d1acd019e441805104d63de4033802510e208c45bf8fcf08563f244e08641009e0eec7e980ad276209947e68fbb06a2367a118c06704d63de40288b7f04d63de41188fc9009e1904033822f084609bc9448df284df09ac7bc88770463019c1358f7900a203940208b7f0b763f3a033cfc1110e39ac1378fcf02de09fc1358f790c6e1864015805101ca19b43ad8fb1005a08c442b885510262274033837f00820d445098fc884df221c7358fc105022154490826f09fe147c7e994130de214347e6426f84de4eec7e9426f910e39ac7e0826b1ef203943b0860f0dd61d3c1378fc8910f09ac7bc80e51f6200b4117913d1f9e0a6c25b88779d223f22438c27b1f61195e30b93fc84d727047e9824b04d516ee43b894a84d73de47d8826b005a18543888051004a21c411a80ad109e214489c88010cae221c11780511f623f4417b85ba8caf3ec40198fd124ee3f3c3158e1b0d9a195c1a88fa8910f52a47e748839aee3bf243bc02d1f6121c60728fc1103a215c4098f79169e4514735481d8c2a009413f82368da3008c26cc2831b0d0cc6a2994050c964e7474593f084df0eec7e640f19be60bf4198401f9aee3cac26c8f87003e414c078906104de18ac012842d1fde015601680551a2903c67f784d91f0e007c82980f10c3235dc795826b24f21b447034469866e2c9a00fcfef09b23e1c6bb8f2b005a09ac8318613003e213ca5d91451d25007e234904d003e35dc79584d91f0e09ac89c8a2d0cba4112234c01f09b23e1c4388e0724ee4184234884f22724a5a234d06308aa41746bb8f2b0c2613647c3826b005a52ec9e08e92803f418c00f84d91f0e0bfc7df82fd08d2413446582ef1ac911a6831803108aa11a226cc4d920c23fbc40e90631aee3cac26c90611fde00b443b85d3208921de43b8883209921de43b8fef0cba03c4829488388b2115470394e920b921de43b84d91aee3cac8308fef005a12dc822917910a6221413e829b065e0bf46f948779aee3cac26c90611fde00b425b904522f2214c442827d161a0bf419744d9a4ee381c7f7802d1aee3cac014827b09b2215c11844d98c323fbc93b8e0701d635dc795827b102621dc822804115ea44f4749816f09b121de7f792771c0e03ac6bb8f2b04f621dc82986d1a0c62df4368833790a6221419b4877a4ee381c32e904d10e31164831485f8efe0fb22e9c60f050645e421585d29087183c2e994ba870f183c141842b00820e1a41cc42b2809136626c903a903b1b3483147cb851a3b9496047c583562c0a3e1c29123fd1e9e148927e803f007c7034797a2be000a0d0c1c303422a3a334c64b0d86198e23584c88b7700b4a3c415fa31a4d040af44338dfa4ada1efd2a523d502ce21983df0c3a147c05943df8cc60f7c2dd87828cc714a4219c3df17264ea417d83df1726119a0c5cbbd16e610cc5b6401b8036198c3348c6c827304e40c547959dce46ca059c0b308051e0e9d482fa8d9f51443e543b18c2e0ec4339463f8c262d5a31dcd550022005c63b8d788c73186492045e587fa0ffc2fa8b5c845b08b48f245ad8c32359a2c1c7c90b061e5c3ca8d988b230a6c5b545839df21f222bcc77d2381159650e8bc300c62d12087c033006a043a29cd23107c113c62fc85f5170a5122276c3f91a79131e25e915a8427084c8da44c5898e13121d4c3a907c10a561c6829489d710845054171840e49a40b841438a22050a274d15d0a461b3a24bc635107111a6a93905c876f0144ab843a78c6a411a1c3c025136d0dae2f184c70bc90d6e09e8b2e86b30dac130431b9b860a0c6ff42f1891e2b2441d42c786d60e1a12cc0d31a65058e34582b4815b4514056413d8b56164c59640c18f62361a056d1dd015a058c3c694a30522014410c935f0702463c07c813d288a35740689281187a2b4c06980ff092227d42a180c082c749dc05641198fba5332056c11901fe058c8f180ac832b35b420040ad82c608341f88163015a35dc14b82290232083407e82e70096529c0588381032a0f3c963856523e644ac2014163a3ba4d7c0b1419585ce08648dc8e1282c70e0408c883505ce35dc14b82c702c608641e891b91c260d644f7863f0f8a1e6412c82e7106a511414b824b006601446f38194858f50e40b1425985ce086c56a91d50c761a6a0b1d1dd02c604646bb829706c608648dc831a84af2f3c24b8bc482c70e046bb82570232058c9af8297049620d4173837700660144072821923da46e4a2283191be60edc6f3835b10bd058e6bb825702324d7c1738297043247b48dc804b1be6058a12bc3810232095c10c8835074d095e08c8d7726be0a5c114883505ce4aa40198219079a46e48d08e1300964b1c9b791f3024213b4278855c837f06fc32381fa848b18e41224243885a10a48604233a1e210ac858419d885638620bdd0211e261bac802417788e6) (q (ReplayFast.packedGroup 6 0xf5c16788f910ae21541ea8829124245a404c8a3888230654718845b278238fa121c61311c2236442c8931082208e20cac4b50262197470e822f032a01044e084d507fe0ff47238e39001e00442fb85f90032112427c8e3f08d614ac20a82431df5105642788550ffa248420d85ef12b906560ca851f1c8e23e41ea850d1c710f5642a89210de2257428c8e3e832b08bc9a4413188de08bc11f93430262116411f83d5032a11bc33e8415096b45146dc4415845e14642f18eaf160a549c26a836b0bee17e4723800f002238e423584fb09f223e42b1852b0a6a213c70e91e50ffa22b4020843f082a02044a182b9056a3e5c17d406b80563bec9cc806b10ad12be05b8e8f0175104634e8a38847f53a40cac46f0c26087c098845908aa19f41fb8e3f006208fc233914509fe143428f8baf1daa43d4880802b11f21114378884f0872212c46c87fb09be00e42958411032a42e211fc02d205d001e9cc8007047d11be098845508de35dc7b5446f82621164a74913b1d5d04c625a846f20d212bc714846121aa14648a28eaf1d82549c26a85f902de04c2237d1451aee3b042b484af1c52118486a846f21923d541709177219e144c2f18eaf160a0daca9385590bea17e486e846b001a0044295853509f623e485291e50ae2213c02088cf0ffa133c20d80ad0c5e098c7c8456982d212bc714846121aa35dc7aa85191d5e0ffc26a85f90263004486784f90a6a42940208131202d135e2b485c50b7e135c34d8bba8ad3146c55387c10acd12be25791451d8112be25784b59aee3d52257c46700624e0486e95270a1a435486787af088a16545ad446f89220f54233845b0a324352222c6110de21414a258ef087ab0f5422f88a487ab232c718439da36e49ba116c0e1045904e60aa8138872f0f443e6438786160e72071c04701c50dbea0488fd238647ac2c59131120624a43fc896110164834434868f0d4e12b419286dd0c1624e4110862b10ce217470d83e70b8e2414488874508b223d42b483f912150d4e1cb835286432c4445f43059be60a6a159c20d2389073e11581ce84f71e642d7427998a20e7c47f829d237a48e417b42158dd255ec3308606811712bc2568a3f00a231c202bc0570dc64b248c58afb011647fc54a408ba43e05cc02b86e326f6497c9649257042a09e42a891ff08ce022c0df8ad3168909e602b824d8c5a1b8a045c3cd1165015e93b827b28de495c1e6805725920acc370824d23fe022a126c2b3092209eca379257079a015c42682170782487c1bb92c92316014404e84bd117e0c14190827916522dec6298a4f049a30ca190cc2116d22c5c6208a3d049b093404f83211bb109e610b87ef07c61e2c13c8b6d14122d9c5798b590b9a35fc3a186ad1ca109e61c3836f14762c5460f80c90642027c0c085ab04f10e1e5208b1b184a16ac19080c7013e060413c436f86de018c519436f842e1d0c3c587ef049a1ab44c289070642152c522430596d631d46218c6718aa308c18282b796d6308c1908a3e85674b2437286b12306495c13d83cd109a487c10a86730c360bdc0b9830684f721349649257243e307413d861906de19cc4a483ad070d09ee02892c90ac9015e42682172592462c028904100ae2d1450e8bbf178612d45e682778aa2479a02bd21f24ae410460e83d123c64b24426821500a2251413d8c1d07a2478c02886e104ee0acc15b805718c50dbe4a286190ce649044a48a8106de0e1e93b8ad284f71b948c1846f04ef02ec569425380a2294a121c31b04f6374a045c4c524ae0f84964884d243e085437182f7128a090c77093050bfe0ae404588dd1681090e30c8c0c811b112c04684448467090c11942318a324daa078c2fb07aa0bda02ac61b0461011602a861904ee0ff4022803301e23b3c2a88ad681e3011401980550c320ff413b9310808b0114078805524ee09dc1298ecf01fe29ba129c2db099d03c602a8d771cba094c30c83fd0802003413b80f100823ae431a84250a8a19b2129c0550c3209dc134826d1ace3992078c05524ee36f40788d771cba442c034881110a22c9c76f40f184ee039407684cf1d9d011602a86190802003c0068d771cba49dc6de83fd04ee011476f80f104d22c9c42787fd0a86153c9ca866d1aba116475c86231d8a01049f340f180aa18641fe82770a9e19d2022cedf00aa1864200800d07fa011475c863510e901166bb8e5d00aa18642008011001e003493b8dbd07fa09dc2148ecf0a86179c2a78bdd0cea19b46ae82690c6e2c9c22c8e65109e3b1489c844b0af61124022847b06a24b8a02ace8504a636f476e8edf0d9a0a1c01682771aee397401285d31d7201545c580f10985015676f842d00aa3b3c7268ec529d20e1a129cedd1dbe340475c845f08b2094c76742779d0a09dc6de80eb1dbe1b0c6bb8e5d04f611a213bc27722f6397220cc477098909de20c8ec524ee3a1401686c304ed1066018841884ef3b7437485d30cba3ae2129c65d1d89015602a8d771cb9015673280551236094c13b8dbd0062197476284199dbe549c1c3c4551db109de732891b04a6015476f865d08b23b12129c2770c5600fc0129255109e44e4129885710261ff475c8387085631fc2e98419096e35cc5714055804a3b3c2168e6504ee18ac02a8e84923700b474248d1833a38c2467c6b30acd) (ReplayFast.packedGroup 6 0x1342aa855123c6071418fc4d515cd071642084d52059055641e956309ed0136105854b111e05548f185b1009a44940e241558a96082c9b5815503e211fc77641558a964dac18f855123c6082c44781f90a7e0134065815508fa07342bf8c86911f152c8f1818f032207142a8800d07fd21e62d283a12206436422c8e4290eb300c60391e9180921a62e789448853479421446e59e421b92433c5a3085d00be07f802f01f90ace159949090bb0fc47a294e5108f012c7d0482d9d06397c4d0481580a202b433a47cd9e3e1f3473e8501008915066798540902304bc0128fd89017318c55147cd9e3e140c283902c8f671c443e747878f3225223bdd1ff0b71175616685d48e9f168c1018c51237e3eb239cc02d1766288c1928bf28e33017c55946df8bc640c235cc02d1e320b7c81a425384a6379a358c1ff26e519be02b8f028b371c4405641198b36193c25981188cd3183c5b84663913e1b7a217c8ff237a23f444f842f1f59174e49d864f2575128e94484c4839f1ad48d881cf241511b66aa86b515d50a1647382eb050909b61c08f4c82e31534480893f0d4e241447e85a30b8e1fd41bd888d0e86053c4ce92bb271644fc13681710c5619343c3888e885f254429741af85aa06bc4ed441fa3c616fa18fc477083d0c5e3238317063d10a69f18b2a884f00cc02b88ea87f7015c1c843eb952a0c3613491fe828705d40a142c385863aac93b8dad05863aac30c830d1d5e3aa2186c4611d590b0e6bb8e4f061a3ab43218fc707d63a9c1618dad164e11644278ea50ffa19741fd86691d450b26331864a85870fac75382c91d5235dc72780250c863f1c75682c324aa213c3fe92790bee1154752865d23663ef475142c39aee393c18682c31d590fae75682c908b63aa2164cead05923a9ca74845f1b590b2675683eb1d5a0fec75294e908b236b2161c2bb05920b0c73443fb9aee393c1868ead0cba3a8c2e982bb05c221c46d643eb8d9a39d2186c305061a3aac30c8d7724f20bea186cead07f60c1415d80e51d5a0fac6d6845f061a3a9a1f5c305057603941f5830d8cba0c3475143eb9d5a3a9c22d83ea860b39d418280e5084e3ab475380ff106a0b9c2288ea5117653ac4234427804a3ab42138ea314fa3aac93b90ab1b5a118475444279d5a19741fdcea508b211546d683eba9d23aa2186c4b7060b35dc72742dd8de2141408494428563298434a8a5e84db0f9c4ea424980621c120b1c77b105902d6902845508c238aa017c2bb009200bc05a84a2822b4084314900481a340d481c902b160e3a0a017c2bb009200bc12491fb23f2186c056829880930aec06a80d100a204541868ae502c60124337826d05261d3c6ae426d80a2035415d8115061a2b940688163009219bc0fa814d051e09b46a38d5c84db014406a82bb022a0c3457280d102c60124337828f056207ac1f540498576045406a8d65005a03d402487391e25012615d811515ca17dc2fe80d501a20ac411580d701ea07d40f8826d080a0124018875526de148428682df02420e944fe426d805a09b4163c6130c1e40d2136c2bb022a2b942fe802d01aa03d40f583fb058e09b4020803f201a3e14182839c84db09b41fd42c7857600b407a80e505ba0b1c4dd8f7e85bb009407286cb05ba035415d8d65005a0b1c2288f7c858f2b942fe80d501a2058c06b81eb00a20e740a682c705350fee06880d501a60aec08a83fb15ca17f40b182b1005a035c028903505be40041d28429008200fc8058f83084e0534163916c87f709a41fd8a94885303944bf426d81ca0a0c4bf4115805a035c06a80f503d6039416086b104da1d5c2168115073a2c342fe8785008210a401282830e3201a4365880f0ffa501c8d9901888531ac408a80f503d60e742fe82c1005a035c0688f1b08a21124788411581ea0b041368757085a1ac435b802d006601440728a950e1a088431584291e363bdc365860b278a19fc4c78d5505ba245c018884b26de008c7258fb3022a3c2437d8f148853039430789ba84db1ac407a82c1005a035c06a80d103d607c402880e516661c3401f842f0f0a10a435c8739004a09b4034880f0ffa11b47d882c920311ce678d84511e211c360168ee28d73328c22486b90cdf320433746b1a4ee4e042dd43b7876e133a356c76100891a7e0308a0e8d1f2154490828c8d0732f42fc922281031a0c040462f8c2a01aa316c7430ecd188e9e9939a8c0714d4a0145ff8e1a1ce22d7c7610512514a2bcc5af0af21c9c9d445ef9e421b8a2d7c51f2749122606d84888a2b145457045798efa2052123c247002236ba28dc51b0af113a63be84e88b170f94a1840a581d60292040c3f701024be22b4c0410c5e09c446d455999a202da25ac6cd2065128657f8b8c88df1edc4a392ba8837432c87984591c6910563d98ed685230a4493a43458c220d1438f41ed87ea07b21b4c3692601077e0ef88ff237a11d2208c4a12a0d100e01280231ca90f5699d8878832b18dc34f40198132117c230813107aa0654201865d21d2438c00c83fc880742e416790b487ab117c230813109aa06560ca865d1721065628c90e8813302646bb8dd2813304c40ca8e3108b638fc04c8e39059f00642898403001e00443014099813227047234099882236e401581951c62116c71f8613045e04c422285050ac6))) (q (ReplayFast.packedGroup 6 0x11be004846e89b70024362435380120d4a269c0090ced12f600487b6820700240814481801225ca23dc009271511de0048844836300240d844518012206a0f2c00903c911260048808887f002441b4429801224521eac00912210e9e004890c82eb05d414d438f89721b6207dc0fb01ae0e3a1b4c7f912c60d0a0eac3690096064a052c1d5014909de7808f651e2e3bbc72b8dd1021236020eac61924f244f46bb89c12282479c885800d09fe4e54295845508b236dc2918dd11c860424378824309bd029605286350dc2355493b8619227a35dc4e0914123ce34e47c5929f2216003427f82692406486c9ca84bd0a56075401682771ea611846e5427780a23554901929f0c2608d442788d904ee0b342cc87af01690b3686c90cd27aa3afa13bc613046a215449080511aaa480c94f86c30c7e19e4303870704ee4364464904884ef0b342cc8461016a38945ad8db083ab405473c90132036175478841a1837a06820cccbf70e1228c2052c3a708ee00540cc853b014907262878602831f32cc097411f82de0424281939881670bac94440a58d0a1122010c02d00420292013c5b1032208440e84009938217342e48009004e02cc8a28ced023e4ea48f38cf11a0604bc42787fd11b2192c67a83ff07fa00342fa84251de214d467d411f804e02cc0c780270166451467680091a0a17246bb844519e102ce08f80b324ee172ca7484671aee14340ea81c91b12362c6c28d3508aa11ec09741c98012136c470885904ee072446a8d8e84ef34fc0978d9a8393002437880b30b92172c0e484551a7634c4271865d1a5d075605984670a1a53a48a29277001217242e58d271a42346c68e86f108aa138c689865d1a1d07262e4844482e71dfc40a411f89fe119a077c0310a260ffa059c9950012009c4cc8031016603bc1ff85c924f218844d2844502e502ce29084d5039225ea013c027132a02cc23089a68167009c4ca80b312f611641678980816711848bb89a6804f002401384d31aee02cc08f84290a1a10fa0e4c5171735047e6bb84d10b9a161c9e082cf0a26075468991e707fa0ffc33d8d6f0bf2004442784f90ffa192c29a82768167134c1ea8027001202cc6b484db11c221642308d6b278235dc689867b1a6102ce26983d5004e00242e4865d1aee13d4059845109e6047c23084811b0a34dc22281c88903172c2e385b50b66137208fc4c5088211446bb811f09b6238442c84610a32148469b867b1a39047e2a28d590902350c11484f71b12186431b8753082619b428c811f0b0113de2e5939c89e7150c27944518b96479c26a84511b1113ce13d8d77004e02542e685cb09e60444666869d05ee2fe2279c65d012a172c22084bd097e13cc27b8a690d2a299a27bc5cb013e2cf434a8b3a89e716c488b821118d502ce2e685c90b96171c2798cd9199612f425f8cdb14c61a6434a809f181233740598b3689e71974279853f08c213da29fc54309a913de2f18d8489eb35dc45a88b110b2201426d846103aa361433d93c11a3513ce9a08d770b92171c66a8cbf195a11842a28ce50a8e2b6c03284f509e622d44588859100a2c9c26d8d3489eb14646ad44f38fae172c240939d129d13766708b390d2a027c66f805114c9134e22c8026890317342e589c4887f173469b848122e50f5627f93a90852002401385cd228a10fc1ea8d371a3a19ec240c459109e35ac3fe865d23ce356c3258d8e87ab13449d491451d5e479c16795270bf2004427c853509a612041ea44d388b20752240c5cd0cf611644278d6f1fae355a21fc027001213fc9d491450b9610fc2828d3523ce19ec6c4845908f7213c6b487fd0cba11469ce8d58887f135468d442988c2009a1eac4591a25009e004802709fe0f546c88507228a349a1ead3a91a7e173475791e72a4e13542fc8d9b0022362c27c812f0a6a213c7eb8d60804f172c2e380271ac219746b884571b22178c28c8cd309aa14d46c54027804e366c2e68d771a7e192c915812e804f44f430c8d271d5e009c6c881ab227a349c0048f8b1b1617b426d42779aae0b3c6ad41d59a6234dc1678d34839b0b848bc418f8a1a33ea0b9c50d12f500266d080091aee3502004c0250c26063c68592771b3a0a0c004884f02e608d2004c97524ee36742e685c90b961ff445688d90c96358c32e8d7508ce19f421f84ff08aa00246cb84dd0a2636320c7c18f1b3a479c89e84ff008a073442788d9196e14346c641cd96fa353a0c7c2e112ea17348bc884f0ffa192c22c8d630cba35d20b9c02d1a9d02f61ea8938809b1cc45e7869d194900be106802e807b082c01991e30aa2152c5ec804d007a12442f1817302aa073425e84671aee27041ff83fd23ce473c27981d5001e17dc0f8818f0782112c8f2848f08521a8413b813f0f9a1e8c05e887484ef082c0e6804d0aa200f42f191cf03e2063c5ec846709e605cc1ff800f07fa17dc22584291aee0bda0e6c03d0066015c2644155905e13d424084c90d6a05520b9c03d0bc62f642a58551041600cc0c88e0b13b2056413b8173019605f422881cd07b218ea228c57f08f63c8a13bc20b07e505663f18b0b13d100f613b932b009a152c2a8803d02b1071622f84511c4900f601e831e82b307140168bd90a9615448f1946f192a44940ac84d2838b27042a58551038a00f601e84f6838b) (q (ReplayFast.packedGroup 6 0x51bc42682690396050412f84f70432035408744f7861a5294a5c854f222913d6638832d147d131e13494a8857f09a4a4a9193131a44548ff81d684af09a4426802d04ae52544f2425784d2095ca5483ea84af095c13484c9098e0fa41c2813f141603d415f81fb0842097c98081bd04b10afe3f08359057e003442e44c7a3da0fc410c84cc84af0e141348257098e051c10988bf23723cd2263c26907d60b64a5c4257805a095a249cad3151e1ada245c7c103f511e601386e888d304ac557444b82562c62223c60d050601aa211c61722fd106e461825e86230bac188417380a224bc0b99494883311e426243bf8b3e2e721dec3091e190ee68b88027077e4e1a1b2d27700a2309c190c54f08cd0b462118a8484bb098419082d0808f011c12e8305091d0cde23380510a9e0edc93b86e2864f009c14c430583f6104c4cf429fa1b2106487642778916137a0bfd08b211e422479d80f7805609da05ace83008740ac0118042814b37546dd8e49221609dc71d40438b0e1f34741903904ee3c6a013d13d0cce198413480511aaa35dc93b91e71f1642ac4e0910b09fe27dc1b2817f0086029401380b509ea014401380b501ee115c23082359eae09dc761402785ee2b4c518859f0b56164c5158b03004e28a207bc3f9008a1e7408481ab08c2115c86f865d2186010405a8fe700ea124a05ac0511aaa04441eb84c708260c9a052c269227a35dc93b8f8b1382479c27f817f00860d943708d55215627dc88586670cc21b0c11a80a501ee3922052c0a5016a375211acdb51b9e0ee471e40f79aaa27dc8f384ff24ee35dc333866104d21b0c05a80450f3a380c6eb8613066e52ea05ac0510f5e184422a80a51b4a370c6e5802d14620bdc6888111098e0c12052c27701ee0292021c17f06ca1b848f384ff24ee44f46bb910b1382199c33082690086011407b80b51c9603ac6d240b5814a03ac2308e82814b185411a8855124235543618dbb0f5e18fc4648679053e36a2021c17f06ca270485591e709fe49dc89e8d7722163e2c33582690d86010c3ce83bd083639247018e3d014a184c08f8e21297602d452c884f051e44e46ef85691bda0f5c9b88ee0883703ac0d581572b1240b21decd231e39010e13483bd0836042437884471baa1ebc3088d1112ba16540218930888f03ac0d58f1b0f5e1844688441b9e2a03ac6e743bd84ee0ee4075846120550ee677d8855124237ec71d87af12ba17c4016863e84ef3bec42b8829109e23646c38ef10b2e45a20bfd1e709fe49dc89e8d77221627048558f8b04d2190c4418277240a37a420d844b0c2a3bec1fc81090de224ac6c391610dfe213c102816f00a605ac3f788d914b6137c0bf809701862b1c67e893f08a109de8f383b906ca179c2638d771f1642ac4e09141001a13fc28992770922003c89e82690d86111c13b8e571dae11a46db4277898e35dc441910b04d209dc1de8e4321f23dbc85e845907f2042430994bb0082436442781111a3e3f8a13bcd77088e199c33584f71ba23db47b2845907f23d4c0888277181a0fca27bc2690d860cdc77d4447a06639fc81390311e2e31742228563088d0ee66bb8f8b215627048f384ff24ee220c89e866b04d213dc1dc4513a27a19ac1349395014a14ac7b690f722063b5c77d81090de24f7a27bd2051bd2106c77d884f11b2112c08486f11256137c0b4848a8897409c0758e36883737440758f16878b015c5498ab905f60bdca3783cd053a28121dcd2771aee42ac4418365092201446aa89c113ee28741b7c0510d860bec17b946f079a0a744fd8a3d149e0e7c43b4365a282003c93b86670cd619848ad91d70dca231c46643278b32518c4ff83058b4216ac538429f8e0e181a0acc29f174e2d14016805116ee478c5bd87f1134200bc8f691251a96124425f83c116d22db43c583c50d4a134c5ac91e90e76463c5b9842102b207ea14fc05116ee0a7c6688b6d0d4a0c9a14fc29f05cb270413d429f95e650e45a280a300a22ddc34c8033150a2dcc2ca818305ca2d6414f87f5042e153c5b58b6f09524bbc23a42e595e62dcc2ca805116ee2d1434c802d043a1b7c8db429f97ce01445bb86a715e6060c2ca9439168a028c34c802d00662a140ff821d036e20fc439892905ca1b6c14f849116d2271c56a925907a2108c1824327a3da0f045798b7b0b5601445bb86950fe200cc54281ff064e2d147bd8b6911d20ee4668895508462624494854f0caa1b5a193d1ed15e62dec2d5805116ee1a54051802d043a380436f9293055f012407e421b95e62d645bb86a70bae35ec3608a09168a50e410d8b7a8337066c44b87a5055e0d940fc8f25064e4a6a0f0cb7506de478c5bd859f03c10dbe5ba8b7716b21a9c5798d7b0d8228245a2836f28722dea1b7cb7716ea2d643538af30d822d146bd8a090f52086e34a896b079a47720f0cb770ff212b42ec890312522d644af946f168905e60bc8b5916ea1e243ad81e114120dbc08dcb770236015c54241e196d601440198b770caa2a1434a8af082f31d6c0bc8a0900a2086c5bb865503c22aa45b6417996d61d6c2b187a9095613dc5b781790e660ff423383ff0bee003c225841b0bc621e227bc5511861046e0288af8811f023c08d44f588ae118486844f3835639ea271cd55247d1376815902708aa404a004c0090b15) (ReplayFast.packedGroup 6 0xbc400c89bf0a42442c28c84ff038a0fe412181cd0a86208c567829f08b20c2c10f8b27109e215c42c8829059a18ac170865d21da3b248b4803f02124fe2170c21f07f23afc86c86d10de21a4442442cd9f2a19747c7429f87f2442c7178db71c8637446ee865d025e042410f8445007e22447134243880e006422a846104860a7c1668dcb0cba3732166c28301ed0a7e71a865d1c55090e6d9865d1b6107364e08d77080e0bc400c89bf0a42442c28c84ff038a090c22c829f06161bc427f82e11a0e1d6c10f845907f21464290850d0506073442788d9059a14ac4118d870d22212c2af862b0c9205a43178e6086173d7432e8f52859b0b3426f865d02123b22121c9bf221636dc7218c9b1ba2042436886f10d3a4e6412181f38dfe05a40f941c5838a0bc4186830b13f22b5a185c30d0616124407dc21901f50c360e2849104610c2e0e28491046212440e282f10dd2116c01885190a4214346bb89c115ae16ec56b84911aee113c173858d19c620340278b0d224e283408791cd02ba0aaa178c6190c6a4504142800d0a8a4e520e2c46707fa0ffc26a84730bea003400784250a7614d40e2845f08b638da0e2c1c505b3120c2b942c989fe1434290842d21fe43ec88280f71db50af64e090f321d60af427f850d0a42439407b8ecc857b0ff41ff84d50bea00349df90e4850b19cc013866c84df00c42574265926224dc432885904723d3c48c8efe84c73d0407b909484c30b0c3d8841484af0e64655424790ce1532114cabb0d2a2afa0f9ca1509bd078e0f18d771e6d078e0f181f320f641e493b8e0d08c241f20f9c1e320f203bc141822920ce10ac0f99179108612dc42786c301ca1ff416442298cba41ac22a907c83e700b47fd41e3a0fa42ac83d8d771e6e53a428c95271d5e383426a80110bf2073483984f9109e14ac29a87fd273a419a077c22901de2c1402240ef845242ac750822903c63a6474f82471b5603bc0f942478452116474b82cf22ee3a6a114cea1045236ac2308e9c8453078c74c92771d3e119c9c080450a1a07ca0f1c49103c507ce3888ea11d3601140f98e950cba08a20f9c42b0c5201040f987fd09da23ec733846b022208a6a748e9708aa3a720f9c42b122e1bdc73941e39d423a6422d845f1d3a53a46d541d78cae009c57e41bb82820112087c02d021e011c5a2410f821e1b0c79a810f005a54040dd810f0d8600b48c7867523f6239c5a241bba3ba043c09f802d2a023a3401992ab01aa1fa41c8410f821e06ec01681cf80ae27920ddc10f1e69051e0168bce821f00b40288bce816704ac2ce8368812312cca444017802e0fac3bf826907d6051c0dd401784d2024400b83e903c60b6408781ef03e2073c7d08acd001a0c2c57d86bf016615240eb94f515a6127a059c10f012209a400b83e903c6073c56686bf15f6011c16c877f1bce02ca0f1c24723c61e6a0ebca0b151e4cc20e7c1f103de1f8c4058314821f09a4048801707d24c04426884709d6302c61540b3898a33aa00bc26905b2449c04883f311ce079c0f58c17117e005c08780b3074a0d2c93381f2821f239c8c99231292a0f84457846d222a26342dc40b3917e02cc3f183ad0e4102ce4d18c808123217c1f583f10432448c426826905b202ec16a8a1d00be2a4a023c269021e011c1f58229039e02cc09f81d70ade449c16c88e701220fc40f381eb0432286c94488af0d1a1dbc0f1860709e20bc20f1c3eb04d2449c09f8749069e0bc2048d127027e0fa40f188af04c24c041ac85fd03e202420f1c56f07a2078c944824784c24c045b08a1683c71a340f183ad108d075e059813f008e1d34684838523b247845c0931b24620ea2059c04704d202cc684838523b2478456283cd048d02ce02383eb021e09a42b781d70ba2095c1ed83cd23e615ec059826f07d2012c98084eb04c6106a059c0b324b5098e0e78b31109a075c137946f039e011c15e4257821e075c35d804707d609a489381cf23da0fc48ee81eb1b8d075e0e78269008e0fac0878261118638541348047021e0fac130928903ae1afc13289e1224e0fa40ad804a83af0fb41e08284839f011c948810e808f275c6aa810f04d20c340f5820f043a075c26783b70cca197c1b28047070a1dd41f486e70b9e1cac20988a90b8207dc0e7912723fe16320e7c269091e360c41d88bf05f2051c2c6404783ae275c186821d099e197c33283b71aaa043c1348311039e011c6bb81ba808f22fc131874d002a011a0e7c3ed0cbe19940878269039e095c94443118cbe19941348d770376449c0e78b0c83af0c3410e81eb13ae355408782690efe456c0f98ad703ae186c24b8670861b1dfc1f942bf847e4d5215ed2fb084109761f983ed03d60c42087c269021e18046aa825d07d61c2c371925f04c2098c35783651a12476400a840b0c3e41646e0873684bb09a48ff877f07da043c8c982bd057e0f3433280511aaa180413481bb117e1d3412e86e114a61dea15fc4c518710af63bf83f303d60fb408786650c0209a40e786b524ce095e204876b07e607ac933918306ca124423683ed232600b4175836f00be0f12087c2bf098e0c3412b946f109a043c15e84f70843266c1438e58857b0fac15f838504d2477410c8a0b03960af419084c484bf112c2348a7883973e84210825e821f0fac15f838504ae))))) (q (q (q (ReplayFast.packedGroup 6 0xa601f82ff0cd1007e00c8005003e00a403340a585e2479a033ce3b08ba439432e845721a100a600f8019000a35dc4e084d509fe1484178802910462b0488580a500ce396c7ba8ef30de2088401f81c11eae197422e8f60838304241fc807710064f6a033c4d50a4235dc27f80051382007c014801905e2208c56080a52216019a0c7c00502ee090c12982bc80cf1354178852109fe00146bb89c108ba115c15e865d031d00a626a82f10a4213fc00f8019000a35dc4e0852b0052019c72282830149019e4e08d77000a007c26a84ff0a420bc429580292216019c22b818fa1b6437c141823480cf2704002801f09aa13fc290852b1aee0bc4014865d08ba43bc14182bc8053375472d8f7502121bc426f88e110563aea00fc019000a35dc4e08e411eda440c87b84d50de213fc29082f11dae43fc084801f0a56063c26f401f82120fe46bb8f6d0052087c4118fa3159e00fc77d884f11b2347c3fd8ef11fc201dc2b183d721ad006629a850d0bc900160e28d771382001423383fd07fe13545cd91e7221617d400684250a6a007c033801905aa07047078e2d1c7237ec3d8865d05061b3431f867d1c4907066bb846705aa135417d84590382197487180ff0dd2523480e41c185f60b5480980eb036f043c2dd8a1c80cf0714002846709aa11cc1fe85f507fe003421285350a76003c0338e2d08b2431424185730399019e0e2800508ce135423983fd0bea0ffc00684250a6a14eca8e847f08fa073401dc5e30d36070200fd0e71c7a197422c90d28033373c7ad865d08b23d42002c1c51aee270428c800500323d8c7b7865d08aa3d6200ccd77038a1464002803b061619f41788f6b0a1a007c37884ff1e2e00b436680191e7a1ec41a240198a3235dc0028f17038a3d74121847d08fe0bc47b5801924f217d4a8e8031138206840f181e729ca092417780e50b763c04748823b1ddd00ee28685190032001400f92790bea54743048521038a35dc033865d090a0c3401d4067800a07146bb806708aa3d3a033c019006249e42fa951d036e00141788d771382090c0d0847f08fa078c22a81e729ca3d54788824905de03942dd80671d2208ec77541b78a1a146400c8005003e49e430485211aee115472992fd1e7100ee2018e5525663cea00fc1c51aee3d947ad865d08aa3d42002c01924f217d4a8e803105e21464290850d09fe07146bb89c1036e1974121847f08fa00ec0d081e303ce539412482ef01ca16ec7488005003e43d48138fdd04763e7200fc455047e3f34809823b1f19001601d801900620bc493c85f51382071427f850d0a421464a8e81b7048611fc23e81e329ca0bbc0d081e7049235dc2dd8e9107d60aec32e8609003e08e402294bb109e219489c845521ba406c7e980051f2508e600f803b003200c417892790bea27040e284ff0a1a148428c951d036e090c23f847d03c6539417781a103ce09246bb85bb1d220fac3d78604803f27040e284ff0a1a148428c82f1003249e42fa951d036e00ec018824308fe11f40f194e505de06840f382491aee16ec74880e50bf2182400f81db1daa39fc736823b1cc1078ea8e824103f2179c97041db80560424378803103ce539412482bb006612fc47c86ff109e1d6c46c8276803f197402290d92202042433e935903c6042410f812f109e0d2c37d801f061e01ee1f481f8807727040e284ff0a1a148428c82f1003249e42fa951d036e197410f86091aee101c0ed8311007601ec170804521b2440400f8109025e19f437d834b109d076e28c89c1038a13fc286852105e2006493c85f52a3a06dc32e81db051a1f3c87a8ed121f2424483787b102de4fbc2a98abe83b7197493c86091aee101c03d82e1008a440483c810926b101ee32e92790c1201ec37887af0e3e24dc692823e807727040e284ff0a1a148428c82f1003249e42fa951d036e090c23e865d0c1200c46bb8311007601ec0ed82c3062a34b20edc02b256603dc13491cd146901ee32e92790c120114084845521ba421c14181da80770fe41bb8339043e13fc20382e1008a43646ca910121360424015867d05060b7c9cc9161047205b40b5819f0346213c89c834b0dea00ec224845111fa22542ed835d1c363e940278823239a0d8c9678543015a2f6ca0b82aa807700ec03d8a5a869723641fc884b09be18ac29588231f490b861fc821f0de20d2c161908513e6425c6a98109025e19f417086d08697256c18ac93710b24602188c28d21ea3b4487c90cd21220a0c015867d05be1ec431f86cd09b90a36146845521a50a363a8812f10aa229c146845521050a363d782df08aa0c4475e41b79aee06dc76390e721c2438c3d7812f05062154453828d02fe0b7c188c1ad07950a36870831108aa43120dbd2790c12025420381b7051a01148788109050645840d6908f062211548654311a4f217d4188428d880e35dc04a92790c1206dc01287af051a13647654311890a0c3654791a111ad0a3667b80f6836f009487490ed1d920a0c11b86d10de204248b0884f10aa1ec49cc81ff11b2248477884df051a060c9b1849d036d0b8642788590f5a1eac9cc884911b205ac312862709be14cc166c8f107a90a7e11092f8848705dc26240198a3214340e28019039b073422a84611c4a197471641cd9c6e438422c865d219900664e08d77080e) (q (ReplayFast.packedGroup 6 0xaec05b91e3009e49dc002829729d200646aa800124f217d430485f70bf200ac0de81c305de0f4c0258d19003a04e40ae855f17121d6c1dc9289099e2b5c79188c504e500ae8f182691aaa0bd4931802b042a2e3c1db84c528c6387a015c19f099e2b5c01d88c50055010e0279277000a0a5ca7480190002021404380830196010c0f48067018202ec8f180db0156156c249875b0779036e00a813f28d2372413340c187d20bd2055d4e901120214286857f0a4213fc93b8005003209a401885bd0176067c8f188c500f739fc819902f1e2e409c306958880cf49dc9918004809f49dc00294e90032000402780850106032c03389cd071229fa033c467010602240438085002a14ac93b8297006216f4000850d0a4215fc93c85f504ce0bf49339469099e2b5ca0f82c11e163cb409f80ab03ed013e01880b728de02e2021c17d139a0ca200ccd77000a00c493b91ed0032505c05b8993010a020c06584670a8601ec4e68166803347b42339277000a35dc14b81c3037a012c01e81c71aaa00c428685430032273450c8363151e048406d819280330f6408e4005803247b423380190aa2150c93c86090bea1434a74914523fe00c42de9277000200148f183d900ce521408e94f906a20fac02186c313ca1e1438687570856216a021c3eb021e279441689a100861e42002c4670032153c2a192790c1217d428684ff29d245148ff80310b7a49dc00088d7000a0faca7c804e800b02dc04280831aaa264c50380c101760aeca0b81370782001417e822d055613244c4941f1e5a100c57b82650eaa2b9c2ab8232800b03046f1848f283e0012060cb8f26f61ba45f089b50f92179c0ea83eb000b001410b401988ce1434a74914523fe355401892770002006406088d7282e02ec4c98a07184e0f046aa84cf15ae122467b83db01be2bdc79890e8818349e4304846709fe47fc0cf91e3184e133c56b8cf7018200ac06fc817077e2e82060ccb507b221c200cd2790bee1824233850d09fe53a48a291ff006216f493b800104de309c0cf87cf099e2b5c01d840319ee0062040c13121fd006600c817f0056205c3da8ba080cf070c1ec92be809f0fa4382946f257d00eea318cb50fc61e52015cf5d1d92562487040299d9241b487090e9160e43b2010c0e500a2244c0a2401f965204ac55f40199d9a011472a82c301823b1a003cb99174a16945cb400596f605e45b94003800616541ad4003827a3302000c003000e02940028d7713820064000935504fa2b42000c9c11aee00140528001000e000c00c86e929d20af456b85bb089d00663748f7125ca3d8478d8ad729c20a1c2dd8b8a8007001c001800124f217d4a8e85fb0c12119c27f94e9006202948a28019000a35dc4e0865d048611fc23e803b003e078c0f394e504920aec17785bb1d22008437880291ee2396c7ab8f051de604240118223010100a64e08d77000a02940009145003200c493c85f52a3a53a423384ff0c1217ec00180070cba00ec00f824308fe11f40f194e505760bbc0f382490b763a440108ac103b6009476d8e831cde00a4731402195823dd488290391fce3eac0128028803f007c8818045214206b4010401f803e00ac0278e5b035a3db2027c01f00561bc43e78025009e0b8c6c3884f04c20f2446c810903e64e62027cac10506013c87f8a0703ed00ee0cf81a1004200ac00fcf41213a0a0c00f402b80563b6c72d8261004a1362015c02b25fa3db2015c10900564584959828321fd00867ba9105008a0a0cac44007800249e42fa951d0bee119c6bb854302ee109406f8007097e179c4c988c10fda068417a80dd27d1007e84c82630585001e0bb800124f217d42338543084a0054a7480310ab208442f44003800249e430485f508ce13fca748031014a451400c80051aee270487e8f691da643ec01580030a86208c2128f9f158200e400a8efb109e44e470d800721ca0b249ba862f12fe2a64653816d01d2067c0819160800f000400c800508ce000c2a188231f3e029487d8d771ed2270487e91451da62b0477d884f2272386c1a8817724f217d421280df0a9e54742fc94e90cba11f425f85e70e36264c0d08b93196a1fb48f8400380322704002800121fa35dc7b480a521f653a487b846709fe000c07880070cba40ac2dd812f0506043c42a80b11242237c48785eb086a1d6c2504007800a0064000800301e203944e091451da635dc7b480a521f649e4304846709fe43941418007089e05bc05690708007006400280011aee3da405290fb29d20a0c0c79213000253a40028d7700323da405290fb08ce0144141818f0d664514769812f10ae20a493c85fb0c1217d427f803108fe0cdc001808503c5000e05b819f22c2000c0808169083a0072000c0a5228a00640028d77003e549c28c800d001e0ff426a84730bea38ec7b48ed321f65474212812f050614ec42b8813103206dc03386b30002197423f803b21a2425403b81a9004240aa000d0fb21ca2774076842d0ace05a400041b79c76178c872845305b24342078cad7099e4392033c9c11aee001400c80a5003e1464a93800d001e004c26a847307fa17dc2fa842521f63da40978853110a0a0c71d902b01d6019c07882fd01c21afc19986d321ca133c01982b309ad03c615a80f110661712033ce3b205603ac01682f7036d) (ReplayFast.packedGroup 6 0x2d47f980350d06401421580c10ec2065a058d0211e2604bc428880110ae204c42787fd0c1e009410f8cf7009e13446a29005022a05ec1fa842b28a6192ca02884b06621d743af86a90cfa1a0426940ab809e1af40558e7b016200d48108f1301723fcc05f80c18b7a409205fc60f009e20743b0885510a22484400938d0b5e3fa46869004817302ac73d80b5806a050c02740b1815644f473d40aba3fe02c40b78ff301561dfc02781690a1a4ecc31c80ff04261a7c52a40ab816205b40b5804f09a2351481091ff1e2602ac05a8827200a0454215812f02f6147442787fd273a192c9ab80c911de23cc40f843f020a03ca05ac0b51fd2013c29a9021016205bc7f981691e2602ac30789210a1a15743ad877d271a409205ac0b9009d02c602780230162209c0538133020e3fa405a850d009d02e629a850d246502de2158446816b2dbc8c8821306c616e2058c0a7015721540278f130156409428787010c3a04bc810877928021cbc00881d70f0e42ba055cf1310aa3bec03dccf7042601ec2dc40a78d7a013e02780a70a3e4092053c04f015635dc789881d1fe6148473d80a71df502ae6bb8f130c2a009442a892110ae20a442788d9203a1bc402784ff0a42146473d93ff203d013e80e804f204a1bc49d48f13004a18548a28e7b02121414055884f10ae215446c8829124233e409a8a390ac6067c2cb87a90b86407a055d1451cf64ea4789804f204a207477d8ff3014f09a467b821300f71dfc31c404fa75202ac7898025009e16e47f9816f23ce40841408857102650340009004809f01ec80e813b1cf6008c0848503203e18748f391f7080a146c8108df914d6013c1898fe91e2633dc8bc8225025a183c4278857285220641c983550e2e404408893e300024c9a03dc0a714d6084c03d8cf6814f029c055c5291cf5029e80e81090046029c7f9816f0266209c42a91e7204204bc9d48f12814f407405391e72041029e9d48f130c3a183cac48405009f37e4091804f0352407c8fb8ffc814b21ec181408984be31a2042cb4d028203ba041c73307420112040c637050901ee31b81d680cf222c32285f2809f13cc6fc404b8bfa17dc1424043aa920504161403b96ee31c40328aba805700b45ff402992920a12009c013005600a41f981e92326015c0138619050a34e4319886e802700ac01483f303d6464c26286e10c321004009800f0c02029401d848e805718641fe802b0a9e00a4a4a84ce80771dcc182402b805600a630c8401001e35dc93b877f050a3034318803b1b26010c01482f722422f72014c77f0c320a143188c0d0076364c4e088151c2e49dc30c83fd08021dfc1428631007617f433a8c0d1b26270440a84cf001e0ad46bb8ad309fe00a450e914b013e00f4581404380761dfc4e0881522f900ee01380511aee49dc01d82fb05aa159201dc6190efe0a144a48051181a10040078d7724ee00ec17b89e3224100ee30c877f050a2524200802700a2003c6bb927715462b4c0e7402f981630fa015cd770c322ee2014c0290a3e479a014ce0323ce09a489e850d0a32369c6fd8dfd01ee35dc6e1402188be026200ec01923ce00044e083ff063e0ff411980110bf21d5427c84fb0dd229bc2a4827b003a008438a84ab095229ca010c4ab0561007625584a914e9006600c801d0a32143400086b3136212340f880210882468c37481f10b021f840fa8d55000231f402b886e8043000400e86b3091a121c5ef85fd0bee1a240108c8105090086374801d803a08c400280fa803b08c456b40198462094a002c005232653a40038005006216f493b8001228a119c2868019003a1f8477c80210afe48bc36a402180620224545401d8afa518c46b4019800249dc01885bd000a001c6bb91450986239c233850d003249e42fb91a501be00745b186e926f60edc262848f03ea4664437401d95ae133c01440198062478c91a941f11ae02dc3c09469086a1e7c0c54007a92a001600280070642334401885bd015a47fc028927724f217dc8d98655057e0562003d4e9003200c42de8007246a507c54e4007803200c42de8005015a47fc019805124ee0004003802124f2119c07a84c50bea14349b8802b06320d2400e841902b654b41c8402b898a02b4028824129f20fac98281e08043001c00c80310b7a001405691ff24ee000441a82e70042143456c85f500560fac10c839c80570144072816123122ba41da40218b0215fc3f18089199e2082003c019006216f400280ad23fe49dc05880a70322043c0108835005e53acabf8f2319ee407c28680068043001401885bd016202b408780190322067c8ff805124ee451493c8467048217d427f850d29f20fac4d080b500f5006601885bd000a49dc00c8321015a33440288159239247fc32a82be803300c42de8005015a47fc02880e524ee000400c927929d213142fb8d83234a3bd4a0f88c5003a008478b90090dd640ba010c05101ca00b408780b1010200847b684b72175008610d8ba2803b338c14382be803300c40028835003200040028913006216f4056805100562ba400e80b1021e2684811401d8002001401885bd015a49e493b85f5003a47fc2e08020805700c42de8005015a47fc93b825319ed007606f81f707d608341ce40198432478ca1c80be800b35dc23385210a1a13fc01880430172))) (q (ReplayFast.packedGroup 6 0xb40158a1c80672a845494031827e043c7d78033005a00c410c803b000e01240168997021d00ee003919280634d7c08740079aee00c424891a1043200c4003803b071a029c0f880d701aa0174129403b8922014407e80d71311001e0188491000e50e410c805104d203fc8db80fd05ce02bc06b80d304a647b47bd936b295201e454a84a51aa2072c1d787eb26de15c40ae40318062023c8f68c6f000e023c17d80a9012a08648f680b9011602c401d9167006250e4053821716460c640ff8695100e317c55e8c2d0d4e0764626838103362dd42e0832319c5023e04580b10d2a02c400383cd006200ec04580b9011e02fc0658c5f22ce2c8c10b864f0fe250e41bb80c106324532065c2170c9e032c34a935502b1032e10b83cd07821fc41c080db0d2a1fc41bb80c10195036e4b38c4081971e2c2cd87b88183254c4aa893f1252118c3ee8f80817f02e40038217011e0f341e0808b01621fc401d9167006250e40288b1918aa31bc0ff80bf0702310c3a18de1069a23a495c894d012a11ec4be86a518cd02fe028865516d60d349aa40b9811602c43f8803b000e459c018943900a247741e083cd01722c6462a8c6f069a06d42a78c6881734d7c01d8031017201945ba40b9a6be00ec0328158816300ec003943901624d7c05640b18062001ca1c80b123da3282058c08b0076001ca1c808f18ea085c3fa864f015a0e044b38c52815b02c463a408b800e50e40288ca5007600c40288c9d0116001c8b3805106ee47b47bd8c71164a085c1e08c610f1601945bb8381189e1d0c2d5859b01231fbc9e887ba811701449af8b7700ca31c201dc03300a22aec01d8007287200cc045935f28de47741e083cd150a2afc02380330d2a2d7c4928933155a0dfc53b408b8062001ca1c803301160e0455c91ed28de3dec1e0809100662afa048c2170d2a1fc40198aad14ee2aac2d5874305ae23a414e894d08f61a8435392ab1549022e02886750066001ca1c8abf0caa044c542403b80662aba018c007287200cc0288377006200ec10b8aaf15762afc259864f015500ee00380310076175ca1c803300a20ddc0538217069a31d4638808b143e1f9c5b5838125e637ba01dc031042e02b41bb84a7143e240444a803b0c9e024201dc03100a2029c01d8381189e4bcc9a5403b8066014401d40ad800e50e4028803105a6129ca828901127e01940288377042e32945bd859b11a502ae50f80918d2a142a018c00728de00c48ee83c126be50e40288b6b18ea31c458c8047235500c600391dd079a51bc9af9439006601440188abb157e29dc55684b318a2168c101842e8063081c0188091015602b443380b180ca2dea056c06515e502ae0328b6880632c9463082471949001e018800726be0e1400b8b44814f0144695881524e627248ee404980a212448d68494800f00cc0188007014e0ddc02480ad0a3e1582024c10f0091001e8f6808f000d029e0199578811f014440a89c902c62642043c9d3178d001e00380310432014407f94a3231e178c02e810f054e45147408dff205e07443e2405da3da08641c080ad052e2e2416289ee809300cc0288b5116922a0c5aa8b53040e0462018c033011e017401880a7072100c602e80ab0162021c024808f057600cc1c8803128e62d0c3f44031815602c40248219006601740478391010e08ac1d581f9006244b202ec219011e02ac0588049010e0aec3ad8385002e0fc48a289ab0e2602e40f7884728e60f3c47b877d006600b40288b6b150a2ddc5798b7b0d2e3c6c7418fed207201740ab823702564e3c9c640b9862e2a3c12c81ca8163023c05582bb0432014416a878d231e202c3238c3d10d24d0c5668654811f023c07f808f04320aba047c2bb011e190c14b80ab04320e040a680f9010e260c056838d006602c42af91ed1356327c37e85d10eb102c610c82bb01560e3404783810c860a5c0a680ad01f2021c4c1803301622a7c2b084c50a1e1d041eb848f0a7a14ec18e9444816347b42a186fd1f31023e1c680ad23ba023c0589342811f477405680ab04320aec024808f010e0e341c08269005a26ac0588297206a3c647f589830ba2009464f86fd12da1d647cc884f0a5613fc46c93930a6e40a2058c051017102ae05580b1015902e60b989c9132102c69c08ad28157014405586750caa1d5a055c21915a6012407e82bb070a005c0288159098a4a240f040a7870a0e0402886750caa00b435c900080ff0bec09f81ae80ef0aec45182ca809f1a3c77d403580ee39ec02780b5059e00d481293b5119900d60538f13004600d4134804f09a2351430a8efb109e21443fe880100fe408414b83bb200a02c421580ab102102d602786bd006a02d481280b90536009c3bc8617177102e605a90250efa013c05bc61d0a2902d601a826900ee39ec7898efb10a2200442787fd0c2a407c2838023009e13446a28001200a01fc81080b1016e10ac055c197273a192ca0286ef0dda1d7c9ab86a5059901fe7c5804e80ef44f40278511275200d4027817505360a5c27485ff077640947f486f3016100d60278f8b000200d405580a71cf64084789860f043e33dc802842b00820fd4011804f09a23514097817b1022213c42b8851040a049c0b587fd102620043fd8331018601fc03b8476806b408405584ff009e029c7898cf7004a) (q (ReplayFast.packedGroup 6 0x4e601d8a4a81fb00ec4fd40d98076132205ec03b148d02e62da80f6816b1b2c010408995220dcc2af405180764f92025c9c100961b8c3598b8f0f920dac374404b80ae009c02880b4809300ec05a4003811203f401380510052497c96486e90dc61a8435980b923264cbc10e91ed06ee0dac0028003147e012c02480d9042e319c6118c4318ea2abc62a83e70e86053c05e87ef040a1e2c1a9842910fe3262001c00500a200a41e783cd027202842868dfd26e2000a044c02700a24b243718c2723c63554028802906be48940a080a1017602246d34139805205040448da71d06118473f40fd804e01449ae821d184d038601d84ce81973a0ca4c8fec8193053c3a283a70df20d7205fd193049902e605486b3016f009c37140a984a61314053c47900f6032c03d8005014e11e40288a6d1411029e85586e8809f27040278d771b99013e71a807b045e18540278e2d015244f46d98f2f1df6029c427885710aa2364414892105b9013e71a8f8b009d02a671a804f9c62013c03d91451b663bec42788d90046029c42b88290c2a215449082dd1c5a02a405b8535033902de77d8855124218549198e05273e51049c640a98c8601ec8a28db31df6213c46c8023014e215c414861510aa248416e8e2d043e141c71782cf1c4638cc1fb867d11a20eec29a8ddb246618ac6398e04814f01ec28c850d017e38ba04ec77d016d025639980fc81171a8c8b240818356141c3cb8efa809f00a401a4049818e032461a40478c2a013a018c09f163100a601d8031056e0124018810f00ae2af404e802924be460c25180950722011c0708c290152157c0af80a6808f0254040915680530124018810f0052015c1f683f303d6499c1778b6b008e0df451f80eb0c8100a601483ed07e60bac9054029a4be02547cd80290522186c1758194809300c427a8b6a806300c4024935d03d20e346628027052a4b246aa808b0172304c19340b9804e15b43c08601270e1abc14d8dc102723002024c049006304ec018813d028a02e209dc03118220e048c9813a827b00b409e91ed079a2f0a09ec02d02762af45f840b9806231bc05c813d005a319c5e18a3f18e2315410b946f1886032491282050d4a1fd458c8c7503021e2c24040b9a5922aba018c031017204f49648f07155e2af4103814307ca053c6338a3f18e2315410b80c908221a943fc8743120223f444a83a708920e6c5a541439822310a018c0b9027a175c88a92c9005a1ce454b8bf5006230440d240b9805a2f0c9648aaf071a0fb49ae81fd248e04f42eb91151e0e4a841e68c67147e315458c8c1118ea03240c08c430172314209ec02d1786050c09e8145998a31ba09ec1431e0e4a2414e930504960aa412a92c928de31bc6218aaf18aa085c58c9225269631d409e889282873c1c944829d260a092c15482552592175c56b8def28de4a844ef413d914214ba09dccc314ae0c9461d41398e02493209bd4f316d504be83a8ff50d9a41da079c0f326a900ee002803b05b5020630c808080f735dc134807a820304040e4407580ea4bc4a3b4127a80a294448b84991fad048e2158810824309bc17d40ed828203b208ed2a30489044e6aa8ac30a4d005e08b8c83002e290c4268ab30312044a00bca43002e04741e68bc7190a005c52183c1109a2acc08e83d1079a04844e880611975048659a8b03266611c208ecb1d18b232143fc83c1030206ca00bd46f041e005c08e820f26ba2dba08ec84d0e31045e426821d26ba019200bd2472362005c507411596de018c634411380be2dba088c5a109f904163a1837b0ecd03fe3e887db0db903967af90f121c6039487440fd84be210402240f9a3c64bea076cc8d05a2011205fc0e51c5902a63bb82a48107157c00094d680f31ea4041401b80364982032ca5500f2019403189ec80f303e4507405d810e0172025c8a9068e01e408b4029804e0fec01491ed017d00a601383fb0052012c0548e8f05ea47b41b380fd01fe03b415c86e11e660dd205fc02901520bec01380ff005202a402883f1224607a40f5899308ca4b042fa8e8905ea03b44718425017e221a076c02701fe0144081803501da00bc15b4103a2b6094a014c77f01fe0a44319804b0f4e003c0138b9f0f96186c05482f900520ae41d9805707e2132c1c840ff8d6a1dfc07f861b181a3c9a07fc0a924ee0bea078c0f10ed103f611380271f36004c6aa84230d9d02a660e80a900ae009c5fe40a985760b5435b80a91b46004c8c140a98d6e02a402540fb86f61ac207ad3330981032e07a91e301ea03ec01e80ca81f72dec2cf8b7481ef083c0c8914503a503d657980f50b562dea07ac0f516ea00ec57985950b4e0b9407b40f980c22a1a07bcb9514222e1c2a88061151103d62d08af281e70a1c56840f1a4761772076c427006903a61059364817f02fc6b2401d89220072072c50101ed037e3fa8ce881b708840f6407980a201e206bc6c909b5028e6228a2f0146280204cc0991c8903562cf895881a716741a181df0bb5032e8c98007800e02d60178baa8033004c8f390ab003202d205fc2ef107502e625e89088163133488a8034815f2b5c267803481531a1c34585ce814f07d47e140958efe497a047c02d1831022e5f08c2680f31ad4359956280bb2d340dd4049804e17ba018c0310057043c016838b1786) (ReplayFast.packedGroup 6 0x5d2039c003164901c60018c4e80db000c630406b800630ba034c003027101960018aba80af000c64e405180063292024c0031395011e00189ce8083000c06c40258006325a010c7c723d900660058003008200640018041008e0014010860b1aee01440008dc3063600d46fa8025016a0074093401988be0062010c003008e01040108018808f42ac020c041002600d422f845b000a37f2020c0051382000c0238dfd08b600d422a8df70cba37d46bb92ad0132370c020831b085645146d380d90a0e01ac235806d0dd5011e6bb84611e2e40bc4e08041008e451473f404788c2117c01a867b109e000c3fe8c5d0cba40247de80d88083380c2309032802f000c00b403b8006038201cc003089e06b201bc0030075009e0c481ae8047000c0284019804e00d2005d1450032002c35e902a801700dc00c87c3206a0004806842b07ea48a47c2862b007e08842bc90390c1a47fc1348e830046352c08486f10a0a188c2968039053e1fec00582510d56203c48b88b511c23acc41c940f1de21d7c3c784d2807300dc00c857920721bc4741803902da05ac3e190350002403421592291f0a00fc30691ff04d2323c0118d4b00e20104407891700d23acc41c875f008e01cc03e8e0105da3ee2023c0c3085618ac01f822108920794491887d17d23a1c20b82a323d50106378860d0ffa236406d88fb1de219e421d846b0ac6113480c4039806e00643e190350002403421583f524523e1401f82210af240e430691ff04d23a0c011940d101e1ff489c88d911f64e7470d846b06a200e43ff8071008240ac37885051de2036c21e84e120310106000900d07ea00dc00c87c3206a10ac8ff826924523e14110803f1d06008ca06880f2272386c1a880390ffe1ff49ce8153252e23ec06685792072183432c86a5111225943ae84d1232214c406588ef0542029201cc109020e00e200ccf1b003240d40208123008d010678d801901e60b1c81a8e83004622ac020884f10ae214401a87fd10262004a07804780024032020c0031d06014481880051c0206ac0b48f1b003203cc163803719ce40ac28680410a0e027481c404181e63c6c16380371d06515c0328fed21520a5a01bcd77000600dc7418ff902de3c6c13f8041206a0b1c091842d201a00d400280511c0240c408f8081035640ac81c8101025901060018ff91e3609fc74189c10c3240e45dc875b008e3e2c81540399fda4644815403780063fe401c803704d20a2413a903504d63e1201bc0391ff2000c741816f004600dc81a89c100aa1af419a8f8520561f3401f8824806f190c01b86bd0b7a034201ccff91e3609fc2c8827f1d0605bc4e0903926ee18bc2828039008240ac9cb900c804f178c01d40158dfa10cc00d8c008007015c0018048801f02b455f4003800a000c013925e800702dc35980a9004e2e3c23c86e317c2000c6bb82f705f60a5c07185e7001e27340fc9113060d003e8a78386800735dc0078ad3028635dc02b800f15a62a4c0308002801f009c23c8d770dc64dec2778015001e0ffc14b85210a3207742f3807f139a06fa00ac00d002a139a025d1930112029c03d804b07b60fbc00d86750105029e248810302f101ee03d8013014e19d42d687e480f7464c03d80e12522131203dc9c1017e029c03d8b771aee464c8a28d09042e03bc09b929900f643a4072850d01e902fe82b8089821e464c01d8089017d020e4e0874b1a12020a044d193029602a435980c5031e02240fa9151002612320c7c057029503160a5919301521acc02583f300ae0fb40f480c506da07ec1b88538818b45b4062414b821e464c01d40318062056a062d1d90abd0166328805880db016c32584bb1169016603694890fba016204bc113042d01d62d191df11fe24cc8de88fd113e242425c87f307c645349b681811f5a1e2c1cf80970f761bcc0a581a50892031403a4113822600b40c74191832a22620c7c04b0075044e089818f02cf0f6c00d4113a542478c5e68b0300360f04057804b07a20e345e78bc103221fe40c08587032a36fa00dc01b01630e340d7401b835e006c057c0af0ee21df41f640af815e1ca439181670efa044c8c980b0822706bc950813e815f1c8c39484e3022602ba03cc4ff00f1042e08581b2815712b405540d38406034a021c1690085035625680d4823f09fc08f41bd865a0e3a091c2830245037606e88ae83774b24087413d8406080409e40a18142013a0dbcca5164a293463041b584e226720d9c427009106be4268048835b2da45bd8af30e9e2dd2077cecb0d5a03ba0d2c3e7018e10fa0d0c65108c506765e691311759066e030817e833319d402b8048815f355460d403b807602ba090c03b024100ae01d802a822f00ec08b40178076005a058c03b0161023e01d808e814700ec051419780760662017c03b005d007601d801c832b00ec62b4155807605520c9c03b161106466aa858280cb00ec032408d9aaa02320c7c03b0ac9062e01d8e1681c700ec071417f80762f5a0bec03b0aed05ee01d8ba882f300ec56b40a1807602820bbcd55176d05d601d891e82e700ec95741679aaa3ac205dc03b0175058e01d896e82c300ec521415f807628f20aec03b149d056e01d8a3e82b300ec51d4157807629220a6c03b13cd051601d8a08828700ec50e413d807628aa09dc03b1465)))) (q (q (ReplayFast.packedGroup 6 0x1740238d7b0005011e00a8217109a01742ce819f09fe000c0a080490b8a011c4f58c330d2a3b5a024c015012d011e023819f09fe01741018003008a167464588ff237a015c2e2809f00922f4c55f8abd08ea060463240498d2a028a023c015042e067c00180570286059c55e815d0d2a05f2015c29d00190096353893525da24e200cc10f00310056023802500ba1d6c2ce819f002a0ddc00180571e9a487c1f98143032a2efc5768c0f03390066001804500ae01740a1805916890056023802500ba080c00180450b3a322c480893f11ca067c27f80570092006400a8195168a02ec328802b021e37c2015c19f0176014c0158dfe802b13fc2df879907b641041f8849b03ce1c4400a858501e2134432882d10a1100663ad8003033e012c00c83db09364e043c1401980560062029c75b033e190c1d8846309361f741ed802b02c9012e0cc812e8093067c27f8057259201241c08f4d01090126001804500ba2aac0ac809f0165011e02e875b0b3a067c27f80030b8a010c27f819f00ba011c2e280250b3a000c022815d18a635ec04f8c3301a6304455f83830091011e1bb84ff033e1714012805d0eb616740018049008609a4001805d02ba011c6bd8c1118650126024804b18a501263ad84ff0006010e34a80a0804b01743ad80030b3a067c27f8049004a1ccc2e280430ec212d4881404389fe067c01285c50092190c001805d040601142ce8c8b120224fc021951f16f6057404f80d3157e0e2c097402580ba080c00180450b3a322c480893f00a618b4388819f09fe126c1e083db12d20092029c05d0406000c0228c8b120224fc1bb837b1e9a009602b8e1100490126001805d040601142ce8c8b120224fc021874306a2067c27f87f900ae4b443b183770e221c5402380931f6e0f041ed81911781011e001804500ae01745e98b7b198e057404f88bd07820f3444c8c6480871d0c1bc81a0804b1d0c1a8875b0006015c62481a11689000e0538057015a017400183db004a0142001c069000622f405480648007017402182170fee000c02b80ad00d2023c03280e900e6011c03580c7013e0442023c0e900e601a455e904100da2de4028404380d206246a480af0235000e02b80ad00ba010c02880b1004a06240018216804b01a41e683d900da2de4039400380ba015c056804300a201fc05888bd00ca01a4023800300e603ac9e587bf004a05bc3d28339111a01c41c0800518f5011e02e8057015a010c028807f016222f403295071202225448487f300d208240248047033e415c1bb838124da01c405b83e5029e51b4073805b00a602e494a843f020e00940c2941c816301a408d81b3157a01b45bc807301d202be02f806480ff010c02b80ad078202bc03280e9117a01fc55e81b2815f01a4054c0610189010e02e80690412015c0568f4d02ce41048f1821700ca01cca838901121220c4021806901ce017c08d838100e203ec0d184bc8087478c0398057015a41040328167042e0f6c034805d008603ac9e58025013b1e642d989bc811f017c08d408186ee4de203cc65b130e262c97a40218282008202ec15718de01840318ab925922dd2022c4b1003a056a00fc01f157d00c605f800a803f007c016c6950015007e27f81410027000400884ff002605cc03c815c802700040088013232647b427f802d00ba0f341e08217065a03b41c0801f07422afc5948c6518a6053c09581b0803f000400987f507820ddc27f8045006202043a18765127624f4499809d011e007a04ecaad02562c5a047c78b08f61b1c3dc4081aa762aaa018c4ff0002004c3278094802713fc0104011843a02c41f940018022178c000400d800a0be2000d1ed0002152c00885e70026464c8f1839707b60e0c1c5804101ba1e6a000d193002600c4040855d006200441fe83ff00020b9405480410bea00346c18d7c8103478c8c98031028202bc0404013802602bc8c9803101f2020613d80af006200441c6821d07b6045c087854902aa1f32009d193000a00440208081006203e48f183db0026015c9828b4d015a00640a1808f005231143278db881030f6c0dd801880632704008803104b6150c02080190ca60272018c5b7241d00469478011010200448f180050062013a008c3fd07fe479c00085f900220c7c17284fa81534eec1ff8001246a507c0088540814700ec87540a18e660e848814093a43247bc24d408d871a0a6202bc02d0031000e001805680ef05740318b7a8047478c011946f007b01340054023807a478c016946f032d0086054807900a100569da808d0b6602bc3e391e30042008c2c38711012600549d4807709161cec0538313009e02840568b030146064c327813d247901de061813f00ee289c01a4015815e1f1c3e08023004202342d991e301264b142ba82fb0c3e005439a87030199024e221809304a60be40ca804e819b4a8c085883b0faa00d41958a26811b02bc046852525890236010808d0e5a107a046c02100461f0420f872702ee18f40464003800606da065c003033503160018c708187000c08e40bf800608a205bc003190902d60018146815b000c5e7408f8006023a054c0032221010e0018042809b000c026405580060152052c00304790276001818a8113000c0bf4083800622e2040c00302f501fe0018ca880fb000c32a407b8006) (q (ReplayFast.packedGroup 6 0x6a016cde50005006e00b80150006011402e801b183d005e00b80190b0e00ac1ec91e301ee2312015c58700320c643d087991379005e01581af005e006455e802d0056005c1a8805d0006477c47f893311fa23d444f8217007a262c4c38b6916f61e2c0c6918b150a00e482b83d906ee02e40068b73053a061c3b6803b1dd100e65bd8b69130e262c02e800323be23fc8de820900722bcc04d924f078e049403a403d80060cb401b402f805a00ac00a807b014a002a016c019005600148ff89268057304400bc019002a005c623802b18a6478c0b383db20823d341f8839103d600b44dc8047176900b63968727055900ae00b8019005a00ac0748b14805700b400c805d0006477c00b802b136623fc49991bd11fa0bf410487f9008a2af442688bd1882085c1e0878b005e3eb48a6839f22ea0122016c05d0006477c00b89b311fe24cc8de88fd11ea227c17e820900321fe40228aab005a085c55e8c410f16063401e8b15005e3eb48a6839f00931cfc39e9164807b006455e8c410f16017410b89b3135e005462380030ff2011482b83d906ee02e40068c4b053a061c7c4856b00770e8c37d810d086e02ac033833e805b017400191df002e00ac0169247162900b602e800323be005c01589b3135e23fc8de820900322af40c48c410782493c092804e80572d9c015805f155500ae0018b67120624a402e884d042e1a540de40178032005c015802d02ce3d9c7a6402d800601145bd832d007500ae00c801728de000c015802d15e500ae00b8019157a017400182fd002a01140158b69005b0cb4016402ba3be23fc49991bd11fa227c10487f90f163eb48a6924f073e4db41e39175240e026c0839477067a21b44358829124204cc38e801b803652d200bc019157a017400191df11fe24cc8de8901112a23f41048015008a00f401592c90092085c950946f26ba005c1c681eb0e4a1514025873b0e8e1e046498b1f18b6015413c404b80322af4964805d0412000c8ef88fd1202225447f91bd126600f40158049042e4a84a3781890782005400b854500960d84112805319262c7c62d89c30676013a029c05d0006477c4808895007a006455e92c9041223f447f91bd126600ac0248217254251bc0c483c1002a005c2a2804b06c223b488d8053037100ee01d803480a70ba408683f9044a017400182f3009f477c47f91bd041201d4094924e8097017400191df11fe24cc8de890111da08243fc8aad157e29dc55a93851f5a1e2c927911b0d26026c2078e7080930064001804500ba1d0ca5a897928de000c022875b00322af41ca82fd00ba382401788b707b63d34023c28b024100be44f87f91f5a1e2c9b6914d08f60f1c017403381d6013a017c39f031a481c379808a805700f400c805d0006477c47e8033003200ac017821680570f94001804500ba1d0ca5a802a807b0064125803d005f0e34017403d8032092c1f2805d0006477c47e82fd002a011410b8743003600ac019c38b005f0974149402b80324c1455e801500ba000c3fc8aad15662ac4352847b074e2afc3c983db176a1f7c55b401b8e860f948ef88ff1266240449f889511fa1fe41bd8b4b1602041495d86f3020e016c326929710c621844148921111604d438f834101ae453200cc0570286559c42681bb002a015c5e381430006017410b801917962f0c327806f0e22096c0dd803c8033085c00d8057160606ec005805d0286000c00c91df120624a447e88f5008a4b245a2865101fe0f0c21881990261009e00586950005006e02e80570286000c104804523c62f4c00d83c1009a4cf200dd37923c6085c02e80570286000c00c91df120624a41c58b45009a06f200cc01900ae01748f1801a8033015c00c805c8037167c5e940198b422c0a00ac057004e006c5a2805d0286082400a802b042e017c00c80811525005602b802700ba050c00a8b030782478c1e78bd317821e2c0a482170057213402b80272ab6006e02b80270286005458184ff0006017400d83c107ba491c1e78bd3010e4c345e0401b80ae006c0138bad002a2c0c02e924723c6304410b8bd3117a00cc5df40278036005427f800300ba51bc07e8b0f04122af458b8027109a410410b8b29081a1e2c94183c126f20ddc1c1870e804f51bc00a8a7705d203f200dc01500ae017400d85870b12009c01591e3160500ae4de879923c62c82013c01b09fe0c2200dc01500ba000c3fc804500ae4d9c481892900362c0c0a1931723c6013200dc003008a006c10b805d26ce240c49480df11fa470c00a802701fa2bcc19291eb053a0094006837707820f6c3ec8b28804f000c022801b042e01749b389031252037c47e91c307b2009c01591ea804f083c0748145029a415c7d3820706ee0e040ae951f02b1006e00a80570036050ca3780fc8037000c35383e700ba1fe4022820923be0c945e8890111fa240c4ab84e5112a470c49486430c1647ac49c867f049618ac00d8027011a2bca013c75b01d20f6482b81891a9a0ddc542802f00f203245b3401b8006015c00d8de517a5006e00d816707ba2c0a00ac00300ae01740cf859d002a085c02382fd004e059c0a181950339009e023805d000635ec013805d0b3a005410b82030006011464588ff237a067c27f815d02be493c4268172804f005410b80570092050c1e680268093) (ReplayFast.packedGroup 5 0x968c9800280374cbc0014019a3da000a00bcbe70005003e10b8069001a51bc07e81ff029a4b240a286510332003a00ac5e32201003e0ff814d00d2000c000815d17b21a5476d81a7000a3912006c0570285000e01b800306ee00647a680248007006c00a800f02c2006402e80030ff2011400b80fd004a059c1ed809d20820fc47a68217001a02f40a681e7053a163c2ef890111fa20c444f88f5004e057c3c983570f7a1db40d480fb02a2095a013c015001e05847db839711ee1cb428d4025801e005c07e81630032000c02e815d004a2af41e6813b0366062445e8217004e0532012c00f02ba000c02e80fd0406057c3c583c701a9006e0158019001e00940ae801b042e017400b80fd0406000c7a683770232056a015c05d00061fe4022800f002e03f400c801502c200940ae809d017a177c47e88f5113e163c1ed801b042e080c8208f4d001a05341bb829d00562af40af87930eda1ef40168145036a19443e98256805b003c00c801502c200940ae809d017a017400187f9008a005c07e85df11fa23d42c7802b157a057c77482fd2082053448481830036085c101826918220cbc0ac8881296a12f401f92d90872033a015c00f004a057400c9041029a017400187f9008a005c07e801502c2027405e85df1212060c00d8217040604ec0d9826d02b252d418084bc804b006c10b805d001e005c07e81630032000c0228c510e9e240c0af8929157a0f3409d80df028a22f40a68025004f05c444e8158804b000c353800f002e03f402e82031135006e02e800f002e03f400c8003008a044c0ae874f02be006c0a68abd079a062409d81450bc2056a00dc015001e154c0b04017a8de0062007c019002e410400740178006005c02e800f003203a4012801a801f005c00180250032017400783d907b6006e6bd8b28801f005c01280190006011402e801b157e003c0c4800d042e0a741ef9506801f0094007401b8032005c001805d1f4e083c006829d23d600ac43e4017804a005c00c8003008a0174619816707b6085c0138aa500be541c5ac890104da24fc60f801b020a161c3d940278032005c01290411865009600b80250366009a012c0170032017400187f9008a009410b884d28de06241e083cd005a26a44d68aa5161e30842d18181009e04944b8402d804a085c1c6801928de017400187f9008a00b419286a710fa24b449c92ed0db900969648024805b000c02e802b920a00ac8ef4025800600940138325002e093a012c019005a415c3d480170006017455280891406477c47e91c3004900b63d48017070200b40448030805b000c022805d2a0e240c494802d0b3e))) (q (ReplayFast.packedGroup 4 0x262000c00f000600240008c8918ea01842a88abe801f005c00980030022000427f87330032003c964801e801f000c0078001002a01da007c003232600640078011000213fc3998841155e4b24337807d206d005600d80030022085c009864f0742005c00084ff0e66003457981990b52005200dc0630011006600b80030022000427f800902d205040308094802f000c0078011000213fc399805728de021c02690388027004c02b946f0159004e03980030002014400883a1001e13fc3998009000a027c701400f8006464c008800109fe1ccc004800f065a005c0118b7b25f60e2c00940178b4a000c008800f001a178c00084ff0085003e001919306ee47b41e084ff0022085c0008051016a0e841ec83cd00e6008403685a90a960e0c3c5808301210036004800d006a0014019400d808a007406240098006004400480030002057400685ab01f90036a37800c8013000c8f6821700d200240a28651002e000c022800102ba00941bb805702860f340af8695018223a2004c017001e000c10b8069000205743f8801900360564013813b23264b2402b8377029a050ca3783cd01fa057c3c5818102b6193c95d800908de198c49d4027842e006c0ac8743003201a4001800102ba1fc435380250716015c0a68143079a057c23d85d302b5) (q (ReplayFast.packedGroup 1 0x4634800500c22aca002d2c90002002400781148003000c2a880010d2a003402080030022085c00491930016001401480070c9e032c982828f01d6) (ReplayFast.packedGroup 0 0xc0078001016e15440008065001202a4000c00f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38535 : (runProg 6 (evenMask 217) (s38535,get4 s38535 0) p38535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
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
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h26 h38 h68 h88 h90 h96 h98 h100 h102 h108 h118 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s38535 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,(R Z7519 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),Z4766,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z5396,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2533 113),(R (R Z6957 u88 88) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3545,Z7702,(R u1 Z213 1)⟩,⟨Z985,Z4920,Z985,Z985⟩,⟨Z2013,(R (R Z5565 u26 26) u90 90),Z2013,Z2013⟩,⟨(R u49 Z2717 49),(R Z7092 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z406,Z3760,Z7850,Z406⟩,⟨Z1135,Z5073,Z1135,Z1135⟩,⟨Z2142,Z6088,Z2142,Z2142⟩,⟨(R u113 Z2946 113),Z7198,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4134 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 Z1425 96),(R Z5248 u100 100),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2344,(R Z6648 u118 118),Z2344,Z2344⟩,⟨(R Z3119 u128 128),(R Z7316 u88 88),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3399,(R Z7549 u88 88),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4787,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z5419 u26 26) u90 90),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u113 (R u98 Z2577 98) 113),Z7008,(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3591,(R Z7732 u118 118),(R u38 Z263 38)⟩,⟨Z1037,Z4950,Z1037,Z1037⟩,⟨Z2038,(R (R Z5583 u26 26) u90 90),Z2038,Z2038⟩,⟨Z2806,(R Z7116 u118 118),Z2806,Z2806⟩⟩,⟨⟨Z455,Z3823,Z455,Z455⟩,⟨Z1188,(R (R Z5110 u26 26) u90 90),Z1188,Z1188⟩,⟨(R u108 (R u98 Z2177 98) 108),Z6159,(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,⟨(R Z2991 u26 26),Z7219,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z676,Z4290,Z676,Z676⟩,⟨Z1471,Z5306,Z1471,Z1471⟩,⟨(R u38 Z2363 38),(R Z6711 u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3164 127),Z7392,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3456,Z7599,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z911 u90 90),(R (R Z4818 u26 26) u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1911,(R (R Z5509 u26 26) u90 90),Z1911,Z1911⟩,⟨(R u113 Z2636 113),(R Z7032 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z300,Z3671,Z7795,Z300⟩,⟨Z1079,Z4987,Z1079,Z1079⟩,⟨Z2066,(R Z5782 u100 100),Z2066,Z2066⟩,⟨Z2855,Z7149,Z2855,Z2855⟩⟩,⟨⟨(R Z508 u90 90),Z3861,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R Z1260 u26 26),Z5189,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2241,Z6231,Z2241,Z2241⟩,⟨(R u63 Z3024 63),(R Z7246 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z707,(R (R Z4395 u26 26) u90 90),Z707,Z707⟩,⟨Z1500,(R (R Z5328 u26 26) u90 90),Z1500,Z1500⟩,⟨(R Z2398 u102 102),Z6902,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3209,Z7426,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3503,Z7631,(R u4 Z159 4)⟩,⟨Z965,Z4888,Z965,Z965⟩,⟨(R u38 Z1944 38),(R (R Z5529 u26 26) u90 90),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2680,Z7064,Z2680,Z2680⟩⟩,⟨⟨(R u79 Z346 79),Z3706,Z7819,(R u79 Z346 79)⟩,⟨Z1095,Z5050,Z1095,Z1095⟩,⟨Z2108,Z5859,Z2108,Z2108⟩,⟨Z2891,Z7173,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z555 79),Z3883,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1367,Z5219,Z1367,Z1367⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z6595 u118 118),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3086,(R Z7276 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z732 15),Z4733,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1551 u90 90),Z5351,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R Z2479 u44 44),(R Z6932 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3253 127),(R Z7484 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3327,(R Z7535 u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z767 15),(R (R Z4770 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1770,Z5403,Z1770,Z1770⟩,⟨Z2541,Z6971,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z227 65),Z3553,Z7712,(R u65 Z227 65)⟩,⟨(R u4 Z990 4),Z4932,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2025,(R (R Z5571 u26 26) u90 90),Z2025,Z2025⟩,⟨(R u113 Z2743 113),Z7099,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3764,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1167,Z5084,Z1167,Z1167⟩,⟨(R Z2159 u44 44),Z6097,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2955 113),(R Z7202 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z643,(R (R Z4198 u26 26) u90 90),Z643,Z643⟩,⟨Z1429,(R Z5273 u100 100),Z1429,Z1429⟩,⟨Z2349,Z6663,Z2349,Z2349⟩,⟨(R u63 Z3127 63),Z7350,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3418,(R Z7554 u88 88),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4794,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u4 Z1825 4),(R (R Z5425 u26 26) u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u49 Z2597 49),Z7013,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z276,Z3613,Z7775,Z276⟩,⟨Z1051,Z4965,Z1051,Z1051⟩,⟨(R u38 Z2042 38),(R Z5614 u100 100),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u63 Z2820 63),Z7124,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z470,Z3829,Z470,Z470⟩,⟨Z1195,(R (R Z5114 u26 26) u90 90),Z1195,Z1195⟩,⟨(R u98 Z2182 98),(R Z6164 u118 118),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3002,(R Z7225 u118 118),Z3002,Z3002⟩⟩,⟨⟨Z688,(R (R Z4313 u26 26) u90 90),Z688,Z688⟩,⟨Z1480,Z5311,Z1480,Z1480⟩,⟨Z2367,Z6888,Z2367,Z2367⟩,⟨Z3177,Z7396,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3464,Z7608,(R u65 Z127 65)⟩,⟨(R Z915 u90 90),(R (R Z4822 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1920 u97 97) u102 102),(R (R Z5515 u26 26) u90 90),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z2655,(R Z7036 u118 118),Z2655,Z2655⟩⟩,⟨⟨(R u15 Z309 15),Z3680,Z7800,(R u15 Z309 15)⟩,⟨Z1083,(R Z5014 u100 100),Z1083,Z1083⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5787 u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2870,Z7154,Z2870,Z2870⟩⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,⟨(R Z1283 u90 90),(R Z5198 u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2274 108),(R Z6391 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3049 127),Z7262,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z715,(R (R Z4407 u26 26) u90 90),Z715,Z715⟩,⟨Z1520,(R (R Z5334 u26 26) u90 90),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6908,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3224 u118 118) u128 128),Z7453,(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z164 4),Z3521,Z7664,(R u4 Z164 4)⟩,⟨Z970,Z4893,Z970,Z970⟩,⟨(R u38 (R Z1950 u34 34) 38),(R (R (R Z5544 u26 26) u90 90) u100 100),(R u38 (R Z1950 u34 34) 38),(R u38 (R Z1950 u34 34) 38)⟩,⟨Z2688,Z7071,Z2688,Z2688⟩⟩,⟨⟨(R u4 Z360 4),Z3716,Z7827,(R u4 Z360 4)⟩,⟨Z1102,Z5054,Z1102,Z1102⟩,⟨Z2113,Z5870,Z2113,Z2113⟩,⟨(R (R (R Z2911 u88 88) u118 118) u128 128),Z7179,(R (R (R Z2911 u88 88) u118 118) u128 128),(R (R (R Z2911 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z565,Z3986,Z565,Z565⟩,⟨Z1375,(R (R Z5223 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2316,Z6607,Z2316,Z2316⟩,⟨(R Z3095 u44 44),(R Z7281 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z743 79),Z4738,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u96 Z1644 96),(R Z5374 u100 100),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2504 u128 128),Z6943,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R u127 Z3258 127),(R Z7494 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R Z7539 u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),Z4779,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1785,Z5408,Z1785,Z1785⟩,⟨(R u49 Z2546 49),Z6989,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3572,Z7719,(R u65 Z238 65)⟩,⟨Z1011,Z4937,Z1011,Z1011⟩,⟨Z2030,(R (R Z5575 u26 26) u90 90),Z2030,Z2030⟩,⟨(R u38 Z2761 38),(R Z7105 u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3771,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5092 u100 100),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 Z2166 108),Z6137,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2965,(R Z7207 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z648 79),Z4254,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1444 u90 90),Z5289,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u38 Z2353 38),(R Z6695 u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3139 63),Z7374,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3434,(R (R Z7562 u88 88) u118 118),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z885 u26 26),Z4798,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1871,(R (R Z5429 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u113 Z2621 113),Z7019,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z287,Z3647,Z7781,Z287⟩,⟨Z1070,(R (R Z4971 u26 26) u90 90),Z1070,Z1070⟩,⟨(R u38 Z2046 38),(R Z5665 u100 100),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z2837 127),Z7138,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z482 u26 26),Z3842,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1204 u32 32),Z5169,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R Z2212 u44 44),Z6203,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3013 u90 90),Z7234,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z692,(R (R Z4370 u26 26) u90 90),Z692,Z692⟩,⟨Z1490,Z5315,Z1490,Z1490⟩,⟨Z2378,Z6893,Z2378,Z2378⟩,⟨Z3195,(R Z7403 u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3489,Z7614,(R Z139 u68 68)⟩,⟨Z940,Z4835,Z940,Z940⟩,⟨(R u38 Z1927 38),(R (R Z5519 u26 26) u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2665,Z7044,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z328 79),Z3686,(R Z7806 u118 118),(R u79 Z328 79)⟩,⟨Z1087,Z5032,Z1087,Z1087⟩,⟨Z2083,Z5834,Z2083,Z2083⟩,⟨Z2875,Z7159,Z2875,Z2875⟩⟩,⟨⟨(R u15 Z519 15),Z3875,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1341,Z5204,Z1341,Z1341⟩,⟨(R u108 Z2281 108),Z6436,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u127 Z3057 127),Z7266,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z719,(R (R Z4413 u26 26) u90 90),Z719,Z719⟩,⟨(R u96 Z1530 96),(R (R Z5338 u26 26) u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6913,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),(R Z7466 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z194,Z3528,(R Z7676 u118 118),Z194⟩,⟨(R u4 Z976 4),Z4900,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1998,(R (R (R Z5548 u26 26) u90 90) u100 100),Z1998,Z1998⟩,⟨(R Z2696 u100 100),Z7081,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u4 Z372 4),Z3722,Z7831,(R u4 Z372 4)⟩,⟨Z1119,Z5058,Z1119,Z1119⟩,⟨Z2122,Z6035,Z2122,Z2122⟩,⟨(R u49 Z2920 49),Z7185,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z588 u44 44),Z4018,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1390 u95 95),(R (R Z5229 u26 26) u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2327,(R Z6623 u118 118),Z2327,Z2327⟩,⟨(R u108 Z3100 108),(R Z7290 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z748 79),Z4749,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R Z5378 u100 100),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨(R u49 Z2518 49),(R Z6947 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R Z7501 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3378,(R (R Z7544 u88 88) u118 118),(R u65 Z28 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4783,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1789,Z5415,Z1789,Z1789⟩,⟨(R u113 (R u98 Z2570 98) 113),Z7002,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3578,(R Z7728 u118 118),(R u38 Z256 38)⟩,⟨(R (R Z1021 u68 68) u88 88),Z4944,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R u38 Z2034 38),(R (R Z5579 u26 26) u90 90),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u38 Z2769 38),Z7111,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z447 65),Z3794,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1181 u95 95),(R (R (R Z5105 u26 26) u90 90) u100 100),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u108 (R u98 Z2173 98) 108),Z6144,(R u108 (R u98 Z2173 98) 108),(R u108 (R u98 Z2173 98) 108)⟩,⟨(R Z2987 u26 26),(R Z7212 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z659 79),Z4262,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1465,Z5297,Z1465,Z1465⟩,⟨(R u38 Z2359 38),Z6700,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3153 127),(R Z7381 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨Z88,Z3451,(R (R Z7566 u88 88) u118 118),Z88⟩,⟨(R Z889 u26 26),Z4811,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u38 Z1880 38),(R Z5468 u100 100),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2632 113),Z7024,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3653,Z7791,(R Z296 u102 102)⟩,⟨Z1075,(R (R Z4975 u26 26) u90 90),Z1075,Z1075⟩,⟨Z2050,(R Z5771 u100 100),Z2050,Z2050⟩,⟨(R u127 Z2847 127),Z7144,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z486,Z3854,Z486,Z486⟩,⟨Z1235,Z5179,Z1235,Z1235⟩,⟨(R u108 Z2219 108),Z6220,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3017 u90 90),Z7240,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z696,(R (R (R Z4382 u26 26) u90 90) u100 100),Z696,Z696⟩,⟨(R Z1495 u95 95),Z5324,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2387,Z6898,Z2387,Z2387⟩,⟨Z3199,(R (R Z7409 u88 88) u118 118),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3496,Z7627,(R u4 Z150 4)⟩,⟨Z950,(R Z4865 u100 100),Z950,Z950⟩,⟨(R u38 Z1934 38),(R (R Z5525 u26 26) u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2670,Z7050,Z2670,Z2670⟩⟩,⟨⟨(R u79 Z340 79),Z3697,Z7814,(R u79 Z340 79)⟩,⟨Z1091,Z5044,Z1091,Z1091⟩,⟨Z2096,Z5853,Z2096,Z2096⟩,⟨Z2882,Z7169,Z2882,Z2882⟩⟩,⟨⟨(R u79 Z544 79),Z3879,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1362,(R (R Z5208 u26 26) u90 90),Z1362,Z1362⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6579,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3068,Z7271,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z726 15),(R Z4561 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u96 Z1540 96),Z5346,(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R Z2475 u44 44),(R Z6918 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3237 63),(R Z7472 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3539,Z7684,(R u1 Z206 1)⟩,⟨Z981,(R Z4911 u100 100),Z981,Z981⟩,⟨Z2006,(R (R Z5561 u26 26) u90 90),Z2006,Z2006⟩,⟨Z2700,(R Z7087 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3739,Z7839,(R (R Z400 u68 68) u88 88)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5068,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R Z2133 u97 97),Z6075,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u49 Z2930 49),Z7191,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4067 u26 26) u90 90),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1403,(R (R Z5233 u26 26) u90 90),Z1403,Z1403⟩,⟨Z2340,Z6631,Z2340,Z2340⟩,⟨(R u108 Z3111 108),Z7299,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z755 79),Z4753,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5391,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6952 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),(R (R Z7510 u88 88) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R (R Z7520 u88 88) u118 118),(R u1 Z5 1)⟩,⟨(R u15 Z762 15),Z4767,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z5398,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u113 Z2534 113),(R Z6958 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3546,Z7706,(R u65 Z221 65)⟩,⟨(R u4 Z986 4),Z4921,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2015,(R (R Z5568 u26 26) u90 90),Z2015,Z2015⟩,⟨(R u49 Z2719 49),(R (R Z7093 u88 88) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3761,(R Z7851 u118 118),(R u1 Z408 1)⟩,⟨Z1153,(R (R Z5074 u26 26) u90 90),Z1153,Z1153⟩,⟨Z2143,Z6091,Z2143,Z2143⟩,⟨(R u113 Z2947 113),Z7199,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4135 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 Z1426 96),(R Z5269 u100 100),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2345,Z6651,Z2345,Z2345⟩,⟨Z3124,(R Z7317 u88 88),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3412,(R (R Z7550 u88 88) u118 118),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4789 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R (R Z5421 u26 26) u90 90) u100 100),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2594,Z7009,Z2594,Z2594⟩⟩,⟨⟨(R u38 Z267 38),Z3595,Z7770,(R u38 Z267 38)⟩,⟨Z1039,Z4951,Z1039,Z1039⟩,⟨Z2039,(R (R Z5584 u26 26) u90 90),Z2039,Z2039⟩,⟨(R u63 Z2811 63),Z7119,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z459,Z3826,Z459,Z459⟩,⟨Z1189,(R (R Z5111 u26 26) u90 90),Z1189,Z1189⟩,⟨(R u108 Z2178 108),Z6160,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2992,Z7220,Z2992,Z2992⟩⟩,⟨⟨Z677,Z4298,Z677,Z677⟩,⟨Z1473,Z5307,Z1473,Z1473⟩,⟨Z2364,(R Z6712 u118 118),Z2364,Z2364⟩,⟨(R u127 Z3165 127),(R Z7393 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3458,Z7601,(R u1 Z100 1)⟩,⟨(R Z912 u90 90),(R (R Z4819 u26 26) u90 90),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1912,(R (R (R Z5511 u26 26) u90 90) u100 100),Z1912,Z1912⟩,⟨Z2647,Z7033,Z2647,Z2647⟩⟩,⟨⟨(R u15 Z302 15),Z3672,(R Z7796 u118 118),(R u15 Z302 15)⟩,⟨Z1080,Z4990,Z1080,Z1080⟩,⟨Z2076,(R Z5783 u100 100),Z2076,Z2076⟩,⟨Z2859,(R Z7150 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R Z509 u90 90),Z3862,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1274,Z5193,Z1274,Z1274⟩,⟨(R u108 Z2269 108),Z6271,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3025 63),Z7257,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z711,(R (R Z4399 u26 26) u90 90),Z711,Z711⟩,⟨Z1508,(R (R (R Z5330 u26 26) u90 90) u100 100),Z1508,Z1508⟩,⟨(R Z2399 u102 102),(R Z6903 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3210,(R Z7432 u118 118),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3505,(R Z7632 u118 118),(R u4 Z160 4)⟩,⟨Z966,Z4889,Z966,Z966⟩,⟨(R u38 (R Z1945 u34 34) 38),(R (R Z5530 u26 26) u90 90),(R u38 (R Z1945 u34 34) 38),(R u38 (R Z1945 u34 34) 38)⟩,⟨Z2682,(R Z7066 u118 118),Z2682,Z2682⟩⟩,⟨⟨Z349,Z3708,Z7820,Z349⟩,⟨Z1096,Z5051,Z1096,Z1096⟩,⟨Z2109,Z5860,Z2109,Z2109⟩,⟨(R (R (R Z2907 u88 88) u118 118) u128 128),(R Z7174 u88 88),(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z2907 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z556 79),Z3884,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1369,Z5220,Z1369,Z1369⟩,⟨Z2295,Z6599,Z2295,Z2295⟩,⟨(R Z3092 u44 44),Z7277,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z738 15),Z4734,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5353 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u108 Z2491 108),Z6934,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3254 127),Z7485,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3335,(R Z7536 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z785 79),(R Z4774 u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1771,Z5405,Z1771,Z1771⟩,⟨(R u49 Z2542 49),(R Z6980 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3559,Z7714,(R u65 Z232 65)⟩,⟨Z998,Z4933,Z998,Z998⟩,⟨Z2027,(R (R Z5572 u26 26) u90 90),Z2027,Z2027⟩,⟨(R u113 Z2744 113),Z7100,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3765,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1168,Z5085,Z1168,Z1168⟩,⟨(R u108 Z2163 108),Z6099,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2956 113),(R Z7203 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4199 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u96 Z1437 96),(R Z5274 u100 100),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u38 Z2350 38),(R Z6667 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3128 63),Z7370,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3420,(R (R Z7555 u88 88) u118 118),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4795,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u4 Z1828 4),(R (R Z5426 u26 26) u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u49 Z2598 49),Z7015,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z281,Z3620,Z7776,Z281⟩,⟨Z1052,(R (R Z4966 u26 26) u90 90),Z1052,Z1052⟩,⟨(R u38 Z2043 38),Z5640,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u63 Z2821 63),Z7125,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z472,Z3830,Z472,Z472⟩,⟨Z1198,Z5124,Z1198,Z1198⟩,⟨Z2189,Z6165,Z2189,Z2189⟩,⟨Z3005,Z7226,Z3005,Z3005⟩⟩,⟨⟨Z689,(R (R Z4314 u26 26) u90 90),Z689,Z689⟩,⟨Z1481,Z5312,Z1481,Z1481⟩,⟨(R u38 Z2368 38),Z6889,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3182,(R Z7397 u118 118),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3465,Z7609,(R u65 Z128 65)⟩,⟨Z917,(R (R Z4823 u26 26) u90 90),Z917,Z917⟩,⟨(R (R Z1922 u97 97) u102 102),(R (R Z5516 u26 26) u90 90),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2656,(R Z7039 u88 88),Z2656,Z2656⟩⟩,⟨⟨(R u15 Z317 15),Z3682,Z7802,(R u15 Z317 15)⟩,⟨Z1084,(R Z5017 u100 100),Z1084,Z1084⟩,⟨(R Z2080 u102 102),Z5823,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2871,Z7155,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z513 15),Z3868,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1285 u90 90),Z5200,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2275 108),(R (R Z6393 u88 88) u118 118),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3050 127),(R Z7263 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z716,(R (R Z4409 u26 26) u90 90),Z716,Z716⟩,⟨(R (R Z1526 u26 26) u32 32),(R (R Z5335 u26 26) u90 90),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6909,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3225 u118 118) u128 128),(R Z7459 u118 118),(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3522,Z7666,(R u4 Z165 4)⟩,⟨Z971,Z4894,Z971,Z971⟩,⟨Z1977,(R (R (R Z5545 u26 26) u90 90) u100 100),Z1977,Z1977⟩,⟨Z2691,Z7074,Z2691,Z2691⟩⟩,⟨⟨(R u4 Z365 4),Z3718,(R Z7828 u118 118),(R u4 Z365 4)⟩,⟨Z1107,Z5055,Z1107,Z1107⟩,⟨Z2115,Z5872,Z2115,Z2115⟩,⟨Z2912,Z7180,Z2912,Z2912⟩⟩,⟨⟨(R u4 Z567 4),(R (R Z3993 u26 26) u90 90),(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1376,(R (R (R Z5225 u26 26) u90 90) u100 100),Z1376,Z1376⟩,⟨Z2318,Z6615,Z2318,Z2318⟩,⟨(R Z3096 u44 44),Z7287,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4741 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z5375 u100 100),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u49 Z2511 49),(R Z6944 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),(R Z7498 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,(R Z7540 u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z789 79),Z4780,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1786,Z5411,Z1786,Z1786⟩,⟨(R u49 Z2548 49),(R Z6990 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3574,Z7720,(R u65 Z239 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z4938 u26 26) u90 90),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u38 Z2031 38),(R (R Z5576 u26 26) u90 90),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2764,Z7106,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z440 65),Z3773,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5099,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u98 Z2167 98),Z6139,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z2976,(R Z7208 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4257 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1447,Z5291,Z1447,Z1447⟩,⟨(R u38 Z2356 38),(R Z6696 u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3140 63),Z7376,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3437,(R Z7563 u88 88),(R u65 Z69 65)⟩,⟨(R Z886 u26 26),(R (R Z4799 u26 26) u90 90),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u38 Z1873 38),(R (R Z5430 u26 26) u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2622 113),(R Z7020 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z290,Z3649,Z7783,Z290⟩,⟨Z1071,(R (R Z4972 u26 26) u90 90),Z1071,Z1071⟩,⟨Z2047,(R Z5764 u100 100),Z2047,Z2047⟩,⟨(R u127 Z2840 127),Z7141,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z483 u26 26),Z3847,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1205,Z5174,Z1205,Z1205⟩,⟨(R Z2214 u44 44),Z6207,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3014 u90 90),Z7235,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z693,(R (R Z4371 u26 26) u90 90),Z693,Z693⟩,⟨Z1491,(R Z5317 u100 100),Z1491,Z1491⟩,⟨Z2380,Z6894,Z2380,Z2380⟩,⟨Z3196,(R Z7404 u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3491,Z7617,(R u4 Z146 4)⟩,⟨Z941,(R Z4860 u100 100),Z941,Z941⟩,⟨(R u38 Z1928 38),(R (R Z5520 u26 26) u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2666,Z7045,Z2666,Z2666⟩⟩,⟨⟨(R u79 Z331 79),Z3688,Z7807,(R u79 Z331 79)⟩,⟨Z1088,Z5033,Z1088,Z1088⟩,⟨Z2084,Z5839,Z2084,Z2084⟩,⟨Z2878,(R Z7161 u118 118),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z531 15),Z3876,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1355,Z5205,Z1355,Z1355⟩,⟨(R u108 Z2284 108),Z6517,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3061 127),Z7268,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z720,(R (R Z4414 u26 26) u90 90),Z720,Z720⟩,⟨Z1534,(R (R Z5339 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6914,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),Z7467,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3531,Z7677,(R u1 Z199 1)⟩,⟨Z977,Z4901,Z977,Z977⟩,⟨Z2001,(R (R (R Z5549 u26 26) u90 90) u100 100),Z2001,Z2001⟩,⟨(R Z2697 u100 100),(R Z7083 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z377,Z3724,(R Z7832 u118 118),Z377⟩,⟨(R Z1123 u88 88),(R (R Z5059 u26 26) u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2125,Z6056,Z2125,Z2125⟩,⟨(R u49 Z2921 49),(R Z7186 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u108 Z601 108),Z4034,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1392 u95 95),(R (R Z5230 u26 26) u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2329,(R Z6624 u118 118),Z2329,Z2329⟩,⟨(R u108 Z3105 108),Z7291,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z750 79),Z4750,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R Z5379 u100 100),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u49 Z2524 49),(R Z6948 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R Z7505 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3382,(R Z7545 u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z793 79),Z4784,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1791,Z5416,Z1791,Z1791⟩,⟨(R u113 Z2571 113),Z7005,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z258,Z3579,Z7729,Z258⟩,⟨(R (R Z1022 u68 68) u88 88),Z4946,(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2035,(R (R Z5580 u26 26) u90 90),Z2035,Z2035⟩,⟨Z2771,Z7112,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z449 65),Z3799,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1183,(R (R Z5107 u26 26) u90 90),Z1183,Z1183⟩,⟨(R u108 Z2174 108),Z6147,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2988 u26 26),(R (R Z7213 u88 88) u118 118),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4273 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1466,Z5302,Z1466,Z1466⟩,⟨Z2360,(R Z6703 u118 118),Z2360,Z2360⟩,⟨(R u127 Z3154 127),Z7382,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3452,Z7577,(R u4 (R u1 Z89 1) 4)⟩,⟨Z902,(R (R Z4813 u26 26) u90 90),Z902,Z902⟩,⟨Z1885,(R Z5469 u100 100),Z1885,Z1885⟩,⟨(R u113 Z2633 113),(R Z7025 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3654,(R Z7792 u118 118),(R Z297 u102 102)⟩,⟨Z1076,(R (R Z4976 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2055,(R Z5773 u100 100),Z2055,Z2055⟩,⟨(R u127 Z2849 127),Z7145,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z496,Z3858,Z496,Z496⟩,⟨Z1247,Z5180,Z1247,Z1247⟩,⟨(R u108 Z2223 108),Z6223,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3018,Z7241,Z3018,Z3018⟩⟩,⟨⟨Z697,(R (R (R Z4383 u26 26) u90 90) u100 100),Z697,Z697⟩,⟨(R Z1496 u95 95),Z5325,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2393,(R Z6899 u118 118),Z2393,Z2393⟩,⟨Z3200,Z7415,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3498,(R Z7628 u118 118),(R u4 Z152 4)⟩,⟨Z951,Z4879,Z951,Z951⟩,⟨(R u38 Z1938 38),(R (R Z5526 u26 26) u90 90),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2671,(R Z7051 u118 118),Z2671,Z2671⟩⟩,⟨⟨(R u79 Z341 79),Z3699,(R Z7815 u118 118),(R u79 Z341 79)⟩,⟨Z1092,Z5047,Z1092,Z1092⟩,⟨Z2104,Z5854,Z2104,Z2104⟩,⟨Z2883,(R Z7170 u118 118),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z545 79),Z3880,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1363,Z5209,Z1363,Z1363⟩,⟨(R u108 Z2291 108),Z6587,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3071,Z7272,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z727 15),Z4634,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u96 Z1541 96),Z5348,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R Z2476 u44 44),Z6925,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3238 63),Z7473,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3540,Z7686,(R u1 Z207 1)⟩,⟨(R u4 Z982 4),Z4916,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2007,(R (R Z5562 u26 26) u90 90),Z2007,Z2007⟩,⟨(R u49 Z2701 49),(R Z7088 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3756,(R Z7840 u118 118),(R Z403 u88 88)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5069,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R Z2134 u97 97),Z6079,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u49 Z2932 49),Z7193,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,⟨Z1404,(R (R Z5234 u26 26) u90 90),Z1404,Z1404⟩,⟨Z2341,Z6639,Z2341,Z2341⟩,⟨Z3112,(R Z7308 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4754 u26 26) u90 90),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u98 Z1758 98),Z5393,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u113 Z2529 113),(R Z6953 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R Z7511 u88 88),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3324,(R Z7532 u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z763 15),Z4768,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5400,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u113 Z2536 113),Z6964,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3547,Z7708,(R u65 Z225 65)⟩,⟨(R u4 Z987 4),(R (R Z4923 u26 26) u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2016,(R (R Z5569 u26 26) u90 90),Z2016,Z2016⟩,⟨(R u113 Z2738 113),(R Z7094 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3762,(R Z7852 u118 118),(R u1 Z411 1)⟩,⟨Z1154,Z5075,Z1154,Z1154⟩,⟨Z2146,(R Z6095 u118 118),Z2146,Z2146⟩,⟨(R u113 Z2952 113),(R Z7200 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z633 15),Z4190,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u96 Z1427 96),(R Z5270 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2347,Z6659,Z2347,Z2347⟩,⟨(R u63 Z3125 63),(R (R Z7318 u88 88) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3413,(R Z7551 u88 88),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4791,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z5423 u26 26) u90 90),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u49 Z2595 49),Z7010,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z268,Z3596,Z7773,Z268⟩,⟨Z1046,(R (R Z4952 u26 26) u90 90),Z1046,Z1046⟩,⟨Z2040,(R (R Z5585 u26 26) u90 90),Z2040,Z2040⟩,⟨(R u63 Z2814 63),Z7120,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z460,Z3827,Z460,Z460⟩,⟨Z1192,(R (R Z5112 u26 26) u90 90),Z1192,Z1192⟩,⟨(R u98 Z2179 98),(R Z6161 u118 118),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2994,Z7221,Z2994,Z2994⟩⟩,⟨⟨Z678,Z4302,Z678,Z678⟩,⟨Z1478,Z5309,Z1478,Z1478⟩,⟨(R u38 Z2365 38),Z6884,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3166 127),Z7394,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,Z7604,(R u1 Z104 1)⟩,⟨Z913,(R (R Z4820 u26 26) u90 90),Z913,Z913⟩,⟨(R (R Z1918 u97 97) u102 102),(R (R Z5513 u26 26) u90 90),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z2652,(R Z7034 u118 118),Z2652,Z2652⟩⟩,⟨⟨(R u15 Z305 15),Z3675,Z7797,(R u15 Z305 15)⟩,⟨Z1081,Z4998,Z1081,Z1081⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5785 u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2860,Z7151,Z2860,Z2860⟩⟩,⟨⟨(R Z510 u90 90),Z3863,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1277,(R (R Z5194 u26 26) u90 90),Z1277,Z1277⟩,⟨(R u108 Z2271 108),(R Z6373 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3031 63),Z7258,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z713,(R (R Z4405 u26 26) u90 90),Z713,Z713⟩,⟨Z1509,(R (R Z5332 u26 26) u90 90),Z1509,Z1509⟩,⟨(R Z2400 u102 102),Z6905,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3213,Z7441,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3517,Z7640,(R u4 Z161 4)⟩,⟨Z967,Z4890,Z967,Z967⟩,⟨(R u38 (R Z1946 u34 34) 38),(R (R Z5531 u26 26) u90 90),(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,⟨Z2684,Z7067,Z2684,Z2684⟩⟩,⟨⟨Z353,Z3710,(R Z7821 u118 118),Z353⟩,⟨Z1100,Z5052,Z1100,Z1100⟩,⟨Z2110,Z5864,Z2110,Z2110⟩,⟨(R (R (R Z2909 u88 88) u118 118) u128 128),Z7176,(R (R (R Z2909 u88 88) u118 118) u128 128),(R (R (R Z2909 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z557 79),Z3885,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1370,Z5221,Z1370,Z1370⟩,⟨Z2300,Z6603,Z2300,Z2300⟩,⟨Z3093,Z7279,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z741 15),Z4735,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5359,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u108 Z2493 108),Z6935,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3255 127),(R Z7486 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3341,(R (R Z7537 u88 88) u118 118),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),Z4776,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1772,Z5406,Z1772,Z1772⟩,⟨(R u49 Z2543 49),Z6981,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3560,Z7715,(R u65 Z233 65)⟩,⟨Z1000,Z4934,Z1000,Z1000⟩,⟨Z2028,(R (R Z5573 u26 26) u90 90),Z2028,Z2028⟩,⟨(R u113 Z2745 113),Z7103,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3767,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1171,Z5087,Z1171,Z1171⟩,⟨(R u108 (R u98 Z2164 98) 108),Z6124,(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,⟨(R u113 Z2958 113),(R Z7204 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z646 79),Z4242,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u96 Z1438 96),(R Z5276 u100 100),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2351,Z6671,Z2351,Z2351⟩,⟨(R u63 Z3137 63),Z7371,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3432,(R Z7556 u88 88),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4796,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u4 Z1837 4),(R (R Z5427 u26 26) u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u49 Z2608 49),Z7016,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z284,Z3642,Z7778,Z284⟩,⟨Z1053,(R (R Z4967 u26 26) u90 90),Z1053,Z1053⟩,⟨(R u38 Z2044 38),Z5643,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z2826 63),(R Z7126 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z480 u26 26),Z3831,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1201,(R Z5152 u100 100),Z1201,Z1201⟩,⟨Z2203,Z6167,Z2203,Z2203⟩,⟨Z3008,Z7230,Z3008,Z3008⟩⟩,⟨⟨Z690,(R (R Z4315 u26 26) u90 90),Z690,Z690⟩,⟨Z1482,(R (R Z5313 u26 26) u90 90),Z1482,Z1482⟩,⟨Z2375,Z6890,Z2375,Z2375⟩,⟨Z3188,(R Z7400 u88 88),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3467,Z7611,(R u65 Z129 65)⟩,⟨Z922,(R (R Z4824 u26 26) u90 90),Z922,Z922⟩,⟨(R Z1923 u97 97),(R (R Z5517 u26 26) u90 90),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2658,Z7040,Z2658,Z2658⟩⟩,⟨⟨(R u15 Z320 15),Z3683,Z7804,(R u15 Z320 15)⟩,⟨Z1085,(R Z5018 u100 100),Z1085,Z1085⟩,⟨(R Z2081 u100 100),Z5827,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2872,(R Z7156 u118 118),Z2872,Z2872⟩⟩,⟨⟨(R u15 Z517 15),Z3873,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1286 u90 90),Z5201,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2278 108),(R (R Z6395 u88 88) u118 118),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3051 127),Z7264,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z717,(R (R Z4410 u26 26) u90 90),Z717,Z717⟩,⟨(R u96 Z1528 96),(R (R Z5336 u26 26) u90 90),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6910,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3227 u118 118) u128 128),Z7462,(R (R Z3227 u118 118) u128 128),(R (R Z3227 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z166 4),Z3524,Z7669,(R u4 Z166 4)⟩,⟨(R u4 Z973 4),Z4897,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1978,(R (R (R Z5546 u26 26) u90 90) u100 100),Z1978,Z1978⟩,⟨(R Z2694 u100 100),Z7078,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u4 Z366 4),Z3719,Z7829,(R u4 Z366 4)⟩,⟨Z1108,Z5056,Z1108,Z1108⟩,⟨Z2116,Z6031,Z2116,Z2116⟩,⟨(R u49 Z2914 49),Z7181,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u4 Z576 4),(R (R Z3994 u26 26) u90 90),(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1382,(R (R Z5227 u26 26) u90 90),Z1382,Z1382⟩,⟨Z2319,Z6616,Z2319,Z2319⟩,⟨(R Z3097 u44 44),(R Z7288 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z746 79),Z4744,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R Z5376 u100 100),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨(R u49 Z2514 49),Z6945,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R Z7499 u88 88) u118 118),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,(R Z7542 u88 88),(R u65 Z24 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4781,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1787,Z5412,Z1787,Z1787⟩,⟨(R u49 Z2550 49),Z6991,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z247,Z3575,(R Z7721 u118 118),Z247⟩,⟨(R Z1018 u88 88),Z4939,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u38 Z2032 38),(R (R Z5577 u26 26) u90 90),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u38 Z2767 38),Z7109,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3774,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5102 u26 26) u90 90),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u98 Z2170 98),Z6140,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2977,(R Z7209 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4258 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1452,Z5293,Z1452,Z1452⟩,⟨(R u38 Z2357 38),Z6697,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3151 127),Z7379,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3439,(R (R Z7564 u88 88) u118 118),(R u98 (R u65 Z70 65) 98)⟩,⟨Z887,(R Z4803 u100 100),Z887,Z887⟩,⟨(R u38 Z1874 38),(R Z5465 u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2623 113),Z7021,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z294,Z3651,Z7784,Z294⟩,⟨Z1072,(R (R Z4973 u26 26) u90 90),Z1072,Z1072⟩,⟨Z2048,(R Z5765 u100 100),Z2048,Z2048⟩,⟨(R u127 Z2841 127),Z7142,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z484 u26 26),Z3848,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1207 u32 32),Z5177,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u108 Z2217 108),Z6211,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3015 u90 90),(R Z7236 u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z694,(R (R Z4374 u26 26) u90 90),Z694,Z694⟩,⟨Z1493,Z5320,Z1493,Z1493⟩,⟨Z2381,Z6895,Z2381,Z2381⟩,⟨Z3197,(R Z7407 u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3493,Z7619,(R u4 Z148 4)⟩,⟨Z948,(R Z4861 u100 100),Z948,Z948⟩,⟨(R u38 Z1932 38),(R (R (R Z5522 u26 26) u90 90) u100 100),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2667,Z7046,Z2667,Z2667⟩⟩,⟨⟨(R u79 Z334 79),Z3691,Z7812,(R u79 Z334 79)⟩,⟨Z1089,Z5034,Z1089,Z1089⟩,⟨Z2089,Z5843,Z2089,Z2089⟩,⟨Z2879,Z7167,Z2879,Z2879⟩⟩,⟨⟨(R u79 Z539 79),Z3877,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1356,Z5206,Z1356,Z1356⟩,⟨(R u108 Z2287 108),Z6523,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3062 127),Z7269,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z722,(R (R Z4415 u26 26) u90 90),Z722,Z722⟩,⟨Z1535,(R Z5342 u100 100),Z1535,Z1535⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6915 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3234 63),Z7470,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3536,Z7682,(R u1 Z200 1)⟩,⟨(R u4 Z978 4),Z4902,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2002,(R (R (R Z5550 u26 26) u90 90) u100 100),Z2002,Z2002⟩,⟨(R Z2698 u100 100),(R Z7084 u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z383,Z3733,Z7837,Z383⟩,⟨(R (R Z1124 u88 88) u118 118),Z5060,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2130 u97 97),Z6067,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u49 Z2926 49),Z7187,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u108 Z607 108),Z4038,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1393 u95 95),(R (R Z5231 u26 26) u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2330,Z6627,Z2330,Z2330⟩,⟨Z3106,(R Z7292 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z751 79),Z4751,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5380 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6950 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R Z7508 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3392,(R Z7546 u88 88),(R (R u65 Z34 65) u97 97)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z4785 u26 26) u90 90),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1809,Z5417,Z1809,Z1809⟩,⟨(R u113 (R u98 Z2575 98) 113),Z7006,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩⟩,⟨⟨Z261,Z3585,(R Z7730 u118 118),Z261⟩,⟨Z1023,Z4947,Z1023,Z1023⟩,⟨Z2036,(R (R Z5581 u26 26) u90 90),Z2036,Z2036⟩,⟨(R u38 Z2773 38),Z7114,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3813,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1185,(R (R Z5108 u26 26) u90 90),Z1185,Z1185⟩,⟨(R u108 Z2175 108),Z6155,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2989 u26 26),(R Z7214 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z669,(R Z4274 u100 100),Z669,Z669⟩,⟨Z1468,Z5303,Z1468,Z1468⟩,⟨Z2361,Z6707,Z2361,Z2361⟩,⟨(R u127 Z3162 127),Z7384,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3454,Z7584,(R u4 (R u1 Z90 1) 4)⟩,⟨Z903,(R (R Z4814 u26 26) u90 90),Z903,Z903⟩,⟨Z1886,(R Z5470 u100 100),Z1886,Z1886⟩,⟨(R u113 Z2634 113),Z7026,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3658,Z7793,(R Z298 u102 102)⟩,⟨Z1077,(R (R Z4977 u26 26) u90 90),Z1077,Z1077⟩,⟨Z2064,(R Z5776 u100 100),Z2064,Z2064⟩,⟨(R u127 Z2850 127),Z7146,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z498,Z3859,Z498,Z498⟩,⟨Z1248,Z5182,Z1248,Z1248⟩,⟨(R u108 Z2224 108),(R Z6225 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3019 63),Z7244,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z705,(R (R Z4390 u26 26) u90 90),Z705,Z705⟩,⟨(R Z1497 u95 95),Z5326,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2395 u102 102),Z6900,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3201,(R Z7421 u118 118),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3500,Z7629,(R u4 Z156 4)⟩,⟨Z963,Z4880,Z963,Z963⟩,⟨(R u38 Z1939 38),(R (R Z5527 u26 26) u90 90),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2673,Z7052,Z2673,Z2673⟩⟩,⟨⟨(R u79 Z343 79),Z3703,Z7816,(R u79 Z343 79)⟩,⟨Z1093,Z5048,Z1093,Z1093⟩,⟨Z2105,Z5856,Z2105,Z2105⟩,⟨Z2884,Z7171,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z550 79),Z3881,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1364,(R Z5212 u100 100),Z1364,Z1364⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6588,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3073,Z7274,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z728 15),Z4638,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u96 Z1542 96),Z5349,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R Z2477 u44 44),Z6928,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3241 63),Z7475,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3542,(R Z7687 u118 118),(R u1 Z211 1)⟩,⟨Z983,Z4917,Z983,Z983⟩,⟨Z2009,(R (R Z5563 u26 26) u90 90),Z2009,Z2009⟩,⟨(R u49 Z2706 49),(R Z7089 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3758,(R Z7842 u118 118),(R (R Z404 u68 68) u88 88)⟩,⟨Z1129,Z5070,Z1129,Z1129⟩,⟨(R Z2135 u97 97),Z6085,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u113 Z2940 113),Z7194,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z619 15),Z4130,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1414,Z5235,Z1414,Z1414⟩,⟨Z2342,Z6640,Z2342,Z2342⟩,⟨(R u108 Z3113 108),(R Z7312 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z758,(R Z4758 u100 100),Z758,Z758⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z5394,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2530 113),(R Z6955 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,(R Z7515 u88 88),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R Z7533 u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),Z4769,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,Z5402,Z1765,Z1765⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6970,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3550,Z7711,(R u65 Z226 65)⟩,⟨(R u4 Z989 4),Z4930,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2024,(R (R Z5570 u26 26) u90 90),Z2024,Z2024⟩,⟨(R u113 Z2739 113),Z7098,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3763,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1155,(R Z5078 u100 100),Z1155,Z1155⟩,⟨Z2155,(R Z6096 u118 118),Z2155,Z2155⟩,⟨(R u113 Z2953 113),Z7201,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4197 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1428,(R Z5272 u100 100),Z1428,Z1428⟩,⟨Z2348,Z6660,Z2348,Z2348⟩,⟨(R u63 Z3126 63),Z7331,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,(R Z7553 u88 88),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4792,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1817 u97 97),(R (R Z5424 u26 26) u90 90),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2596 49),Z7012,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z275,Z3602,(R Z7774 u118 118),Z275⟩,⟨Z1048,Z4962,Z1048,Z1048⟩,⟨(R u38 Z2041 38),(R (R Z5586 u26 26) u90 90),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u63 Z2815 63),Z7121,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z463,Z3828,Z463,Z463⟩,⟨Z1194,(R (R Z5113 u26 26) u90 90),Z1194,Z1194⟩,⟨(R u98 Z2180 98),(R Z6163 u118 118),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2997,Z7223,Z2997,Z2997⟩⟩,⟨⟨Z682,Z4310,Z682,Z682⟩,⟨Z1479,Z5310,Z1479,Z1479⟩,⟨(R u38 Z2366 38),(R Z6887 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3175,(R Z7395 u118 118),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,Z7606,(R u65 Z126 65)⟩,⟨(R Z914 u90 90),(R (R Z4821 u26 26) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R Z5514 u26 26) u90 90),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z2653,Z7035,Z2653,Z2653⟩⟩,⟨⟨(R u15 Z308 15),Z3677,Z7799,(R u15 Z308 15)⟩,⟨Z1082,(R Z5013 u100 100),Z1082,Z1082⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5786 u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2863,Z7152,Z2863,Z2863⟩⟩,⟨⟨(R Z511 u90 90),Z3864,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R Z1282 u90 90),Z5195,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2272 108),(R Z6388 u88 88),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u63 Z3037 63),Z7261,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z714,(R (R Z4406 u26 26) u90 90),Z714,Z714⟩,⟨Z1510,(R (R Z5333 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6906,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3222,(R Z7442 u118 118),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u4 Z162 4),Z3519,Z7659,(R u4 Z162 4)⟩,⟨Z969,Z4891,Z969,Z969⟩,⟨(R u38 Z1948 38),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2686,Z7070,Z2686,Z2686⟩⟩,⟨⟨(R u4 Z359 4),Z3715,Z7822,(R u4 Z359 4)⟩,⟨Z1101,Z5053,Z1101,Z1101⟩,⟨Z2112,Z5865,Z2112,Z2112⟩,⟨(R (R Z2910 u88 88) u128 128),Z7177,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨Z562,Z3886,Z562,Z562⟩,⟨Z1371,(R (R Z5222 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2312,Z6604,Z2312,Z2312⟩,⟨(R Z3094 u44 44),Z7280,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4737 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5360,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u108 Z2498 108),Z6937,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3257 127),(R Z7488 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,(R Z7538 u88 88),(R u65 Z20 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4777,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1783,Z5407,Z1783,Z1783⟩,⟨(R u49 Z2545 49),Z6986,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3561,Z7717,(R u65 Z237 65)⟩,⟨Z1005,Z4936,Z1005,Z1005⟩,⟨Z2029,(R (R Z5574 u26 26) u90 90),Z2029,Z2029⟩,⟨(R u38 Z2756 38),Z7104,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3769,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1174,(R (R Z5088 u26 26) u90 90),Z1174,Z1174⟩,⟨(R u108 Z2165 108),Z6135,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2961,(R Z7206 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z647 79),Z4243,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 Z1439 96),Z5288,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2352,Z6691,Z2352,Z2352⟩,⟨(R u63 Z3138 63),Z7373,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3433,(R Z7561 u88 88),(R u65 Z67 65)⟩,⟨Z864,Z4797,Z864,Z864⟩,⟨(R (R Z1839 u34 34) u44 44),(R (R Z5428 u26 26) u90 90),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R u49 Z2610 49),Z7018,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z285,Z3644,(R Z7780 u118 118),Z285⟩,⟨Z1058,(R (R (R Z4969 u26 26) u90 90) u100 100),Z1058,Z1058⟩,⟨(R u38 Z2045 38),Z5650,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z2834 127),Z7137,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z481,Z3832,Z481,Z481⟩,⟨(R Z1203 u32 32),(R Z5156 u100 100),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2211 u44 44),Z6199,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3012,Z7231,Z3012,Z3012⟩⟩,⟨⟨Z691,(R (R Z4369 u26 26) u90 90),Z691,Z691⟩,⟨Z1483,Z5314,Z1483,Z1483⟩,⟨Z2377,Z6892,Z2377,Z2377⟩,⟨Z3194,(R Z7402 u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3488,Z7612,(R u65 Z130 65)⟩,⟨Z935,(R (R Z4825 u26 26) u90 90),Z935,Z935⟩,⟨(R u38 Z1926 38),(R (R Z5518 u26 26) u90 90),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2664,Z7042,Z2664,Z2664⟩⟩,⟨⟨Z323,Z3684,Z7805,Z323⟩,⟨Z1086,(R Z5020 u100 100),Z1086,Z1086⟩,⟨(R (R Z2082 u100 100) u102 102),Z5832,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2874,Z7157,Z2874,Z2874⟩⟩,⟨⟨(R u15 Z518 15),Z3874,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1287,Z5202,Z1287,Z1287⟩,⟨(R u108 Z2280 108),(R Z6399 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3056 127),Z7265,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z718,(R (R Z4411 u26 26) u90 90),Z718,Z718⟩,⟨(R u96 Z1529 96),(R (R Z5337 u26 26) u90 90),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6911,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R (R Z3229 u118 118) u128 128),Z7465,(R (R Z3229 u118 118) u128 128),(R (R Z3229 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z167 4),Z3525,Z7674,(R u4 Z167 4)⟩,⟨Z974,Z4898,Z974,Z974⟩,⟨Z1990,(R (R (R Z5547 u26 26) u90 90) u100 100),Z1990,Z1990⟩,⟨Z2695,(R Z7080 u118 118),Z2695,Z2695⟩⟩,⟨⟨Z369,Z3721,(R Z7830 u118 118),Z369⟩,⟨Z1110,Z5057,Z1110,Z1110⟩,⟨Z2121,Z6032,Z2121,Z2121⟩,⟨(R u49 Z2917 49),Z7184,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u4 Z579 4),(R (R Z3995 u26 26) u90 90),(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R Z1389 u95 95),(R (R Z5228 u26 26) u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2326,Z6619,Z2326,Z2326⟩,⟨Z3099,Z7289,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z747 79),Z4748,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5377 u100 100),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u49 Z2515 49),(R Z6946 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R Z7500 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R Z7543 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z791 79),Z4782,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1788,Z5414,Z1788,Z1788⟩,⟨(R u113 Z2569 113),Z7001,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z249,Z3577,Z7727,Z249⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z4942 u100 100),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R u38 Z2033 38),(R (R Z5578 u26 26) u90 90),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2768,Z7110,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z446 65),Z3793,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5103 u26 26) u90 90),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u98 Z2171 98),Z6143,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2986,(R Z7211 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4259 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1464,Z5294,Z1464,Z1464⟩,⟨Z2358,Z6699,Z2358,Z2358⟩,⟨(R u127 Z3152 127),Z7380,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3449,(R Z7565 u88 88),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z888 u26 26),Z4810,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z1879 38),(R Z5466 u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2624 113),Z7023,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3652,(R Z7785 u118 118),(R Z295 u102 102)⟩,⟨Z1074,(R (R Z4974 u26 26) u90 90),Z1074,Z1074⟩,⟨Z2049,(R Z5767 u100 100),Z2049,Z2049⟩,⟨(R u127 Z2846 127),(R Z7143 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z485 u26 26),Z3849,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1208 u32 32),Z5178,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u108 Z2218 108),Z6219,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3016 u90 90),Z7237,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z695,(R (R (R Z4381 u26 26) u90 90) u100 100),Z695,Z695⟩,⟨(R Z1494 u95 95),Z5323,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2386,Z6897,Z2386,Z2386⟩,⟨Z3198,(R Z7408 u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3495,Z7620,(R u4 Z149 4)⟩,⟨Z949,(R Z4864 u100 100),Z949,Z949⟩,⟨(R u38 Z1933 38),(R (R Z5524 u26 26) u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2669,Z7049,Z2669,Z2669⟩⟩,⟨⟨(R u79 Z335 79),Z3696,(R Z7813 u118 118),(R u79 Z335 79)⟩,⟨Z1090,Z5035,Z1090,Z1090⟩,⟨Z2090,Z5849,Z2090,Z2090⟩,⟨Z2880,(R Z7168 u118 118),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z543 79),Z3878,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1357,Z5207,Z1357,Z1357⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6571,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3063 127),(R Z7270 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z723,(R (R Z4418 u26 26) u90 90),Z723,Z723⟩,⟨Z1536,Z5344,Z1536,Z1536⟩,⟨Z2454,Z6916,Z2454,Z2454⟩,⟨(R u63 Z3235 63),Z7471,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3538,(R Z7683 u118 118),(R u1 Z201 1)⟩,⟨(R u4 Z980 4),(R (R Z4907 u26 26) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2004,(R (R Z5559 u26 26) u90 90),Z2004,Z2004⟩,⟨(R Z2699 u100 100),(R Z7086 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z394,Z3735,(R Z7838 u118 118),Z394⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5063 u100 100),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R Z2131 u97 97),Z6072,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u49 Z2929 49),(R Z7188 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u108 Z610 108),Z4058,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1394,(R (R Z5232 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2331,Z6628,Z2331,Z2331⟩,⟨(R u108 Z3107 108),(R Z7293 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z753 79),Z4752,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5381 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2526 113),(R Z6951 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),(R Z7509 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3395,(R Z7548 u88 88),Z35⟩,⟨(R u49 (R u1 Z821 1) 49),Z4786,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z5418 u26 26) u90 90),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u113 Z2576 113),(R Z7007 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3589,Z7731,(R u38 Z262 38)⟩,⟨Z1025,Z4949,Z1025,Z1025⟩,⟨Z2037,(R (R Z5582 u26 26) u90 90),Z2037,Z2037⟩,⟨Z2775,Z7115,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z452 65),Z3814,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1186,(R (R Z5109 u26 26) u90 90),Z1186,Z1186⟩,⟨(R u108 (R u98 Z2176 98) 108),Z6156,(R u108 (R u98 Z2176 98) 108),(R u108 (R u98 Z2176 98) 108)⟩,⟨(R Z2990 u26 26),Z7218,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z671,Z4282,Z671,Z671⟩,⟨Z1470,Z5304,Z1470,Z1470⟩,⟨(R u38 Z2362 38),Z6708,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3163 127),(R Z7386 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3455,Z7597,(R u4 (R u1 Z91 1) 4)⟩,⟨Z906,(R (R (R Z4816 u26 26) u90 90) u100 100),Z906,Z906⟩,⟨Z1897,Z5484,Z1897,Z1897⟩,⟨(R u113 Z2635 113),Z7031,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3661,(R Z7794 u118 118),(R Z299 u102 102)⟩,⟨Z1078,(R (R Z4978 u26 26) u90 90),Z1078,Z1078⟩,⟨Z2065,(R Z5779 u100 100),Z2065,Z2065⟩,⟨(R u127 Z2852 127),Z7148,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z506 u90 90),Z3860,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1259 u26 26),Z5186,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2225 108),(R Z6227 u118 118),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3023 63),Z7245,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z706,(R (R Z4393 u26 26) u90 90),Z706,Z706⟩,⟨(R Z1499 u95 95),(R (R Z5327 u26 26) u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2396 u102 102),Z6901,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3203,Z7422,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3501,(R Z7630 u118 118),(R u4 Z158 4)⟩,⟨Z964,Z4886,Z964,Z964⟩,⟨(R u38 Z1940 38),(R (R Z5528 u26 26) u90 90),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2678,(R Z7054 u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u79 Z344 79),Z3704,(R Z7817 u118 118),(R u79 Z344 79)⟩,⟨Z1094,Z5049,Z1094,Z1094⟩,⟨Z2107,Z5857,Z2107,Z2107⟩,⟨Z2885,(R Z7172 u118 118),Z2885,Z2885⟩⟩,⟨⟨(R u79 Z551 79),Z3882,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1366,Z5218,Z1366,Z1366⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6591,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3082,Z7275,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z731 15),Z4710,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1546,Z5350,Z1546,Z1546⟩,⟨Z2478,Z6931,Z2478,Z2478⟩,⟨(R u63 Z3247 63),Z7483,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3543,Z7698,(R u1 Z212 1)⟩,⟨(R u4 Z984 4),Z4919,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2010,(R (R Z5564 u26 26) u90 90),Z2010,Z2010⟩,⟨(R u49 Z2707 49),(R Z7091 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3759,(R Z7849 u118 118),(R (R Z405 u68 68) u88 88)⟩,⟨Z1130,Z5072,Z1130,Z1130⟩,⟨Z2136,Z6087,Z2136,Z2136⟩,⟨(R u113 Z2943 113),Z7195,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4133 u26 26) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1418 u26 26),Z5246,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2343,(R Z6647 u118 118),Z2343,Z2343⟩,⟨(R u108 Z3117 108),(R Z7313 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z759 15),Z4764,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z5395,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2531 113),(R Z6956 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,(R Z7518 u88 88),Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38535 ok38535)
