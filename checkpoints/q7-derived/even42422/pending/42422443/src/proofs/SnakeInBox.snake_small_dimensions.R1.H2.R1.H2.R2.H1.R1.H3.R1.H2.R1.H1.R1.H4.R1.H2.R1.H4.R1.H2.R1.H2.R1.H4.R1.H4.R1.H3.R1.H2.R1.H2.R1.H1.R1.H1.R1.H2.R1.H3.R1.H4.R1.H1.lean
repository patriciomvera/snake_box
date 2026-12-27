import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s32978 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 57349) (lf 57349)) (node (lf 123156108116112) (lf 95667175669776) (lf 123156108116112) (lf 123156108116112)) (node (lf 15906463941) (lf 8855401020266358947884) (lf 15906463941) (lf 15906463941)) (node (lf 136905372803241) (lf 1062964968028889170) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5033517067) (lf 3342673) (lf 5033517067) (lf 5033517067)) (node (lf 11745452175) (lf 819749693805658136) (lf 11745452175) (lf 11745452175)) (node (lf 133605092925651) (lf 123157785346106) (lf 133605092925651) (lf 133605092925651)) (node (lf 8657969257) (lf 118757188632596) (lf 8657969257) (lf 8657969257))) (node (node (lf 936836693155233932) (lf 963877532305375248) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3825655849) (lf 9297933718055750565916) (lf 3825655849) (lf 3825655849)) (node (lf 66526426882133) (lf 8855401042256591503444) (lf 66526426882133) (lf 66526426882133)) (node (lf 9150697582724241866934) (lf 134153036005436) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698127515) (lf 14228676692) (lf 14698127515) (lf 14698127515)) (node (lf 139100905906333) (lf 1134999473396121640) (lf 139100905906333) (lf 139100905906333)) (node (lf 12987084341976450662480) (lf 12819300408) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 139105067180221) (lf 9003074065242245660740) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1597579) (lf 3440927) (lf 1597579) (lf 1597579)) (node (lf 3825541129) (lf 1008885487811166224) (lf 3825541129) (lf 3825541129)) (node (lf 1695823) (lf 11677466670) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 103363220307976) (lf 16846250155) (lf 16846250155))) (node (node (lf 95117487743115) (lf 3408225) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583670313) (lf 1135002771930857496) (lf 7583670313) (lf 7583670313)) (node (lf 64327403610181) (lf 963886874261880896) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153054011597586640) (lf 9002893894868871446548) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14161436819) (lf 123158389325848) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023577) (lf 954848888547180572) (lf 66524816023577) (lf 66524816023577)) (node (lf 123159866687700) (lf 9298240000213807661152) (lf 123159866687700) (lf 123159866687700)) (node (lf 136905775456441) (lf 129755928952906) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361557) (lf 1080980471888609364) (lf 10537361557) (lf 10537361557)) (node (lf 1597507) (lf 9150666016837537234984) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 14966980688) (lf 1990885) (lf 1990885)) (lf 1007735))) (node (node (node (lf 882786900221427845) (lf 3359035) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 102815948431499) (lf 8043735258429244735504) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 8855364992568851546158) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091621) (lf 7969930263337716285448) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3154255887) (lf 3342701) (lf 3154255887) (lf 3154255887)) (node (lf 133602945163411) (lf 14227767320) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470319253) (lf 117661569302606) (lf 134704470319253) (lf 134704470319253)) (node (lf 2007157) (lf 108863060230186) (lf 2007157) (lf 2007157))) (node (node (lf 116558232961156) (lf 954870334661230632) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001394393259) (lf 8265105201110486532124) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003407855771) (lf 1004421473286946824) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302006923448) (lf 8707800044979138199594) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 778267) (lf 1135039060579942512) (lf 778267) (lf 778267)) (node (lf 14295801989) (lf 8264961094718503436332) (lf 14295801989) (lf 14295801989)) (node (lf 15906709733) (lf 1004418177570586674) (lf 15906709733) (lf 15906709733)) (lf 1958111))) (node (node (node (lf 9740061028098481635332) (lf 3342661) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926403964941) (lf 756690501989793816) (lf 59926403964941) (lf 59926403964941)) (node (lf 132505178595473) (lf 927841584031465526) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194343) (lf 129751768203276) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973581) (lf 3416479) (lf 1140973581) (lf 1140973581)) (node (lf 7852236821) (lf 6346436651858344083484) (lf 7852236821) (lf 7852236821)) (node (lf 103367511432038939215151126) (lf 123159932829786) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1117027414004498644) (lf 108863999754296) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 48932092846089) (lf 1116999921649516590) (lf 48932092846089) (lf 48932092846089)) (node (lf 33539064438813) (lf 95668786282536) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980385949) (lf 14966489108) (lf 16980385949) (lf 16980385949)) (node (lf 16846119099) (lf 8707908139066776682552) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826959) (lf 9150287701274697891856) (lf 1826959) (lf 1826959)) (node (lf 58829979639883) (lf 1116987273641459756) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023655) (lf 1004418178912763974) (lf 2023655) (lf 2023655)) (lf 17249050849)))) (node (node (node (node (lf 548869) (lf 3375385) (lf 548869) (lf 548869)) (node (lf 11745435783) (lf 819734301314039824) (lf 11745435783) (lf 11745435783)) (node (lf 15906463885) (lf 8855446056262632734764) (lf 15906463885) (lf 15906463885)) (node (lf 1117020816129425576) (lf 1062968266563772504) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13624254603) (lf 3424597) (lf 13624254603) (lf 13624254603)) (node (lf 3154485289) (lf 963864884028997656) (lf 3154485289) (lf 3154485289)) (node (lf 8929206034056162730178) (lf 8855364999165921312826) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507192107241) (lf 7231952420594004721684) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1812111379) (lf 1135014318145765392) (lf 1812111379) (lf 1812111379)) (node (lf 35737953558553) (lf 8043564128240474112028) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526426882073) (lf 9298167936022699835476) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528305946681) (lf 118760409858116) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111115) (lf 16107724912) (lf 14698111115) (lf 14698111115)) (node (lf 1135011022429847708) (lf 123156577386536) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 106390194929471083827036192) (lf 13154902084) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 141304224719037) (lf 9002983996548232970314) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 872488965) (lf 3506473) (lf 872488965) (lf 872488965)) (node (lf 12416524425) (lf 113259361976336) (lf 12416524425) (lf 12416524425)) (node (lf 61028197556295) (lf 1080959575597252654) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930661) (lf 118756383326216) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11610988683) (lf 3514795) (lf 11610988683) (lf 11610988683)) (node (lf 4362412049) (lf 1116992771199516696) (lf 4362412049) (lf 4362412049)) (node (lf 12544182333624451366932) (lf 1135023662652096576) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8255332435) (lf 8707800032884510294036) (lf 8255332435) (lf 8255332435))) (node (node (lf 1946361877) (lf 878296495806578716) (lf 1946361877) (lf 1946361877)) (node (lf 16644513974) (lf 1134992876326354972) (lf 16644513974) (lf 16644513974)) (node (lf 136354476007636) (lf 1826879) (lf 136354476007636) (lf 136354476007636)) (node (lf 141303956283577) (lf 134154378182736) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88521223348365) (lf 1008923977362178134) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 783720897457799212) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 14497079384) (lf 1892547) (lf 1892547)) (lf 115457138689183988937637950))) (node (node (node (lf 10134560903) (lf 3350935) (lf 10134560903) (lf 10134560903)) (node (lf 129205167055019) (lf 9298113855443775946768) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843434513) (lf 8855392014166615818286) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091565) (lf 81373255860236) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5301985295) (lf 3277173) (lf 5301985295) (lf 5301985295)) (node (lf 133053122240658) (lf 16107044888) (lf 133053122240658) (lf 133053122240658)) (node (lf 119311307415701) (lf 136353267253326) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566549) (lf 129753781469226) (lf 8389566549) (lf 8389566549))) (node (node (lf 3691192343) (lf 13087637548) (lf 3691192343) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 6420241649148895789096) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980386011) (lf 9396019212) (lf 16980386011) (lf 16980386011)) (node (lf 8389615723) (lf 9002857885863061717048) (lf 8389615723) (lf 8389615723))) (node (node (lf 1319063) (lf 783705503086870544) (lf 1319063) (lf 1319063)) (node (lf 12027736550504854511682) (lf 837764092986343468) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906676933) (lf 1062972119954849848) (lf 15906676933) (lf 15906676933)) (lf 8658067577))) (node (node (node (lf 92918464454789) (lf 3260743) (lf 92918464454789) (lf 92918464454789)) (node (lf 59927477723149) (lf 10469212184) (lf 59927477723149) (lf 59927477723149)) (node (lf 132506252353681) (lf 1116992771199598646) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040943791) (lf 8707691942095406694412) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957261) (lf 3359103) (lf 5435957261) (lf 5435957261)) (node (lf 11437260579666835947542) (lf 7822176177757792567324) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 119311441748119) (lf 131956428636256) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 118759604551736) (lf 8121147479) (lf 8121147479))) (node (node (lf 84628054252196339615170568) (lf 954870335600754742) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362575901) (lf 8855220874082240544808) (lf 4362575901) (lf 4362575901)) (node (lf 2072733) (lf 909808494965243924) (lf 2072733) (lf 2072733)) (node (lf 70926889558125) (lf 7969930291925018607676) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 2214830097) (lf 756683906530738192) (lf 2214830097) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 117659287601196) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66528037642281) (lf 945866978798223434) (lf 66528037642281) (lf 66528037642281)) (lf 1157563659344281824)))) (node (node (node (node (lf 1106053) (lf 3244315) (lf 1106053) (lf 1106053)) (node (lf 12282355847) (lf 837748699823554576) (lf 12282355847) (lf 12282355847)) (node (lf 1941713) (lf 9298239971626505338924) (lf 1941713) (lf 1941713)) (node (lf 7315742763) (lf 76974940848136) (lf 7315742763) (lf 7315742763))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362461225) (lf 1135001672419213336) (lf 4362461225) (lf 4362461225)) (node (lf 8929206034056095482002) (lf 14362001472) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507057856721) (lf 8560117993903508357140) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659219) (lf 107214866432024) (lf 10134659219) (lf 10134659219)) (node (lf 4362543145) (lf 9297942725255005323292) (lf 4362543145) (lf 4362543145)) (node (lf 66526963769369) (lf 9150566962934502342742) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950812216) (lf 114362497499206) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 33537050976269) (lf 963883583041880142) (lf 33537050976269) (lf 33537050976269)) (node (lf 516155) (lf 7822347321140702724136) (lf 516155) (lf 516155)) (node (lf 9445746397715736690848) (lf 13288333382) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 16980549869) (lf 9002984000946279481426) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4630618117) (lf 3309873) (lf 4630618117) (lf 4630618117)) (node (lf 127555698237576) (lf 123154966773776) (lf 127555698237576) (lf 127555698237576)) (node (lf 131405666967751) (lf 116559910174766) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788191944845590572) (lf 7674611221371986198536) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95118293082253) (lf 3178857) (lf 95118293082253) (lf 95118293082253)) (node (lf 11216124825265393434640) (lf 113254932676632) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 119311307530437) (lf 1008926169741606976) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662547) (lf 8560262109091584475156) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704458261) (lf 13087506460) (lf 5704458261) (lf 5704458261)) (node (lf 33539064487979) (lf 123155772080156) (lf 33539064487979) (lf 33539064487979)) (node (lf 12765570287405265141786) (lf 12818907144) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 141303956185305) (lf 129756868477016) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537312397) (lf 1008926176385433690) (lf 10537312397) (lf 10537312397)) (node (lf 1728707) (lf 8264925065921484406828) (lf 1728707) (lf 1728707)) (node (lf 1089999768121016514) (lf 15570108511) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 2105567))) (node (node (node (lf 13355835527) (lf 3506497) (lf 13355835527) (lf 13355835527)) (node (lf 1053944579064430763) (lf 8265123208911926280208) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1513271052884099088) (lf 8265123225404600696878) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 15906676909) (lf 101164465455116) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892722831) (lf 3424633) (lf 13892722831) (lf 13892722831)) (node (lf 3825623061) (lf 1117009263874179096) (lf 3825623061) (lf 3825623061)) (node (lf 16443416725) (lf 123159530176596) (lf 16443416725) (lf 16443416725)) (node (lf 139104664576213) (lf 108863597101106) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642899) (lf 981891932693938220) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 94569274638376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2072795) (lf 936825694683004940) (lf 2072795) (lf 2072795)) (node (lf 16980599027) (lf 9002893914660080746552) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269911) (lf 954842291477086224) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 9297996777246626889772) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 1004413780731969604) (lf 7047274567) (lf 7047274567)) (lf 8658034801))) (node (node (node (lf 92368641532038) (lf 3293515) (lf 92368641532038) (lf 92368641532038)) (node (lf 130304812884109) (lf 783718697226534936) (lf 130304812884109) (lf 130304812884109)) (node (lf 63227757764691) (lf 123157516910646) (lf 63227757764691) (lf 63227757764691)) (node (lf 8855513644349823500462) (lf 93468420816916) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114908697059465) (lf 107213926793251) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639155) (lf 6715389547731715719196) (lf 12416639155) (lf 12416639155)) (node (lf 118211661586583) (lf 138554572243056) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 107764756545596) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946378251) (lf 13087752250) (lf 1946378251) (lf 1946378251)) (node (lf 68723839311901) (lf 102265856147496) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 1004421474092253204) (lf 778331) (lf 778331)) (node (lf 14020102025499227619388) (lf 8707908141265799938108) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 4362346521) (lf 6715389541134645952528) (lf 4362346521) (lf 4362346521)) (node (lf 13893197963) (lf 136350985551916) (lf 13893197963) (lf 13893197963)) (node (lf 13282196226605860044840) (lf 1062960569982378058) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 1138823) (lf 1138823)) (node (lf 126455515512966) (lf 927820693310537744) (lf 126455515512966) (lf 126455515512966)) (node (lf 1613965) (lf 9297978763947629002798) (lf 1613965) (lf 1613965)) (node (lf 15906726059) (lf 81372987424776) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887652997286160605194) (lf 3440987) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583834159) (lf 927837185984806936) (lf 7583834159) (lf 7583834159)) (node (lf 48933972369429) (lf 16643981376) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153054011731837160) (lf 7305793440084505690132) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013723795) (lf 113262784528408) (lf 12013723795) (lf 12013723795)) (node (lf 8120639529) (lf 102265050841116) (lf 8120639529) (lf 8120639529)) (node (lf 136903762043093) (lf 9298167937122211463254) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905775554793) (lf 134153707094086) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10478020867438799962124) (lf 963886881576763476) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564855) (lf 9150539916047970631720) (lf 1564855) (lf 1564855)) (node (lf 876611) (lf 14966931530) (lf 876611) (lf 876611)) (lf 9445872513900345131196))) (node (node (node (lf 13221568645) (lf 3359031) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 8855364976076177129488) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125297862) (lf 131953073193006) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873069) (lf 8707691939896383438856) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11610988677) (lf 3178861) (lf 11610988677) (lf 11610988677)) (node (lf 3959873587) (lf 131948912050200) (lf 3959873587) (lf 3959873587)) (node (lf 16443416787) (lf 1117024657037197376) (lf 16443416787) (lf 16443416787)) (node (lf 16846315731) (lf 9003074038853966594068) (lf 16846315731) (lf 16846315731))) (node (node (lf 117108525670533) (lf 1080971123422527516) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399648939) (lf 8043708243428550230044) (lf 103916399648939) (lf 103916399648939)) (node (lf 16846119123) (lf 891817738707189768) (lf 16846119123) (lf 16846119123)) (node (lf 9445854497302812360920) (lf 134156257230956) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270363) (lf 1117015865977405536) (lf 270363) (lf 270363)) (node (lf 1459221259480481796) (lf 819749694476828716) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047258181) (lf 15839518828) (lf 7047258181) (lf 7047258181)) (lf 2056415))) (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 9150593946049359642640) (lf 1417261) (lf 1417261)) (node (lf 16174948559) (lf 9150666020136072118318) (lf 16174948559) (lf 16174948559)) (node (lf 7584211023) (lf 111060070252556) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 3187075) (lf 13892706439) (lf 13892706439)) (node (lf 7852154901) (lf 1117010363385823256) (lf 7852154901) (lf 7852154901)) (node (lf 48934106587207) (lf 119861129461846) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664461525) (lf 129754318340146) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 963870385950048390) (lf 13087653934) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738222026781) (lf 8855211866882985787432) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980386005) (lf 1062926485121916940) (lf 16980386005) (lf 16980386005)) (node (lf 16846315739) (lf 7969939296925250109496) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237135) (lf 1116971880478343184) (lf 1237135) (lf 1237135)) (node (lf 1035941177349128326) (lf 963864884029161516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908967) (lf 1062957271447494724) (lf 1908967) (lf 1908967)) (lf 8657969217))) (node (node (node (lf 1812045835) (lf 3539279) (lf 1812045835) (lf 1812045835)) (node (lf 1062952877763674252) (lf 963862685005709336) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102158438020456222141603906) (lf 9150666024534118629430) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129722695761) (lf 107762072190996) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114909770817673) (lf 878304191582781456) (lf 114909770817673) (lf 114909770817673)) (node (lf 16577388723) (lf 7822194192156302082076) (lf 16577388723) (lf 16577388723)) (node (lf 9076798002144061472918) (lf 9298140911126400680014) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 115461338054716) (lf 16577880247) (lf 16577880247))) (node (node (lf 85232590957988797898440714) (lf 1597504) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570745373) (lf 954855485616947240) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827035) (lf 12819185706) (lf 1827035) (lf 1827035)) (node (lf 139105067245805) (lf 7969939303522319876164) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6510092321) (lf 8264916043329066860560) (lf 6510092321) (lf 6510092321)) (node (lf 1712331) (lf 8855392013067104190508) (lf 1712331) (lf 1712331)) (node (lf 136904835915945) (lf 1004421478118785104) (lf 136904835915945) (lf 136904835915945)) (lf 3178761))))) (node (node (node (node (node (lf 90117) (lf 3293453) (lf 90117) (lf 90117)) (node (lf 352291) (lf 8855220860888101011472) (lf 352291) (lf 352291)) (node (lf 13624713357) (lf 8265123224305089069100) (lf 13624713357) (lf 13624713357)) (node (lf 1117024664621465828) (lf 1062972121699680338) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9597722763) (lf 3162451) (lf 9597722763) (lf 9597722763)) (node (lf 16040452267) (lf 94562295316504) (lf 16040452267) (lf 16040452267)) (node (lf 118211795902611) (lf 131953878499386) (lf 118211795902611) (lf 118211795902611)) (node (lf 7584161873) (lf 127553281785876) (lf 7584161873) (lf 7584161873))) (node (node (lf 936836693155233928) (lf 981891930814890000) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3825655833) (lf 783712101364776988) (lf 3825655833) (lf 3825655833)) (node (lf 48934106603545) (lf 8265123246295321624660) (lf 48934106603545) (lf 48934106603545)) (node (lf 2039929) (lf 108864805060676) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 14362894422) (lf 12550627475) (lf 12550627475)) (node (lf 103916332482716) (lf 113260972589096) (lf 103916332482716) (lf 103916332482716)) (node (lf 12986944728738332016672) (lf 14966784056) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 16980598973) (lf 9002920943954426413126) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1597587) (lf 3490079) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 1080943082922835984) (lf 7046897705) (lf 7046897705)) (node (lf 44535523139655) (lf 954858784151830574) (lf 44535523139655) (lf 44535523139655)) (node (lf 15772246187) (lf 107761266884616) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731940491) (lf 3440993) (lf 9731940491) (lf 9731940491)) (node (lf 4362444817) (lf 100059853537304) (lf 4362444817) (lf 4362444817)) (node (lf 48933972254741) (lf 1008922871206674496) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679251) (lf 9002902902068126203924) (lf 7852679251) (lf 7852679251))) (node (node (lf 7748434236364146507923) (lf 131954482479128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279021593) (lf 1008892084880932892) (lf 66524279021593) (lf 66524279021593)) (node (lf 1117015867454570708) (lf 9298276037806919712880) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905775325369) (lf 118761215164496) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 103914386186381) (lf 1117009268907638868) (lf 103914386186381) (lf 103914386186381)) (node (lf 565315) (lf 9298239969427482083368) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 14094426194) (lf 1876163) (lf 1876163)) (lf 1007727))) (node (node (node (lf 1105927) (lf 3391803) (lf 1105927) (lf 1105927)) (node (lf 129205167038635) (lf 8265096187314162008080) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 9150512897748741242926) (lf 1712209) (lf 1712209)) (node (lf 16175177957) (lf 8707800026287440527368) (lf 16175177957) (lf 16175177957))) (node (node (lf 5301739535) (lf 3285391) (lf 5301739535) (lf 5301739535)) (node (lf 133603213598867) (lf 14362001432) (lf 133603213598867) (lf 133603213598867)) (node (lf 14564368581) (lf 119860592590926) (lf 14564368581) (lf 14564368581)) (node (lf 68727597867093) (lf 114360618450986) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954848892909928580) (lf 107213926957100) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816351084699) (lf 8855446047466539712540) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 1062924286098661384) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854496202495295672) (lf 7969822200036403380274) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 778263) (lf 1135043458626453624) (lf 778263) (lf 778263)) (node (lf 1026937276495052932) (lf 8855256905078282829868) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443580645) (lf 1004417078461595704) (lf 16443580645) (lf 16443580645)) (lf 1958079))) (node (node (node (lf 9740061028098951421958) (lf 3162439) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 4094009357) (lf 774704900767711256) (lf 4094009357) (lf 4094009357)) (node (lf 16175079633) (lf 954863182198341686) (lf 16175079633) (lf 16175079633)) (node (lf 16175194319) (lf 134149814779916) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973577) (lf 3441021) (lf 1140973577) (lf 1140973577)) (node (lf 11363716799950966112276) (lf 6420223628153316507676) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 103367511432038939215052822) (lf 131956025983066) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135041812513980628) (lf 111063023042616) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 84626873552489231146975240) (lf 1135014320159031342) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570860077) (lf 7600842277067709333544) (lf 68723570860077) (lf 68723570860077)) (node (lf 2072789) (lf 828743701672427540) (lf 2072789) (lf 2072789)) (node (lf 9298289549712696230074) (lf 7969885255928744820796) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8191210140627507527822) (lf 9297861653864642740240) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081278475) (lf 1135001672419377196) (lf 50033081278475) (lf 50033081278475)) (node (lf 1892551) (lf 1062958370959122502) (lf 1892551) (lf 1892551)) (lf 17249018097)))) (node (node (node (node (lf 90119) (lf 3424537) (lf 90119) (lf 90119)) (node (lf 15503581353) (lf 100065222246416) (lf 15503581353) (lf 15503581353)) (node (lf 1712325) (lf 9150593961442522431532) (lf 1712325) (lf 1712325)) (node (lf 1117024664621465768) (lf 1062972122102333528) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 11476787339) (lf 3539285) (lf 11476787339) (lf 11476787339)) (node (lf 4362461229) (lf 1008900880973791256) (lf 4362461229) (lf 4362461229)) (node (lf 8043744303020015894674) (lf 8043744288718243676218) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107217) (lf 7305739396888977145876) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3422724115) (lf 107212852920344) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 8264925057125391384604) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769429) (lf 9150666041026793046100) (lf 66526963769429) (lf 66526963769429)) (node (lf 66527500640313) (lf 127556503011396) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698373275) (lf 16644595832) (lf 14698373275) (lf 14698373275)) (node (lf 1135011022429847708) (lf 131952670539816) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15101272273) (lf 13154115652) (lf 15101272273) (lf 15101272273)) (node (lf 17249050861) (lf 9002956978249003581520) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 1409359877) (lf 1409359877)) (node (lf 15637881001) (lf 116557896908816) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644900102929465358) (lf 1116988373153087534) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930605) (lf 127552476479496) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 86321394720901) (lf 3539297) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583834153) (lf 102258876825624) (lf 7583834153) (lf 7583834153)) (node (lf 12544308436063486623764) (lf 981902372551442496) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7718199347) (lf 9002947938064399990804) (lf 7718199347) (lf 7718199347))) (node (node (lf 46731190542357) (lf 878297595318222876) (lf 46731190542357) (lf 46731190542357)) (node (lf 136351858475176) (lf 113260167282716) (lf 136351858475176) (lf 136351858475176)) (node (lf 67626072694859) (lf 122609640030271) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905641238745) (lf 118761349382226) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805813397) (lf 1080981565829988387) (lf 10805813397) (lf 10805813397)) (node (lf 1614019) (lf 95669054717996) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 14496292952) (lf 1990891) (lf 1990891)) (lf 2105595))) (node (node (node (lf 1122439) (lf 3375425) (lf 1122439) (lf 1122439)) (node (lf 129204361715851) (lf 8043744265628499492880) (lf 129204361715851) (lf 129204361715851)) (node (lf 62128917192721) (lf 9298113871936450363438) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177901) (lf 6789068428839538032652) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731956875) (lf 3252619) (lf 9731956875) (lf 9731956875)) (node (lf 133053390676114) (lf 16643981336) (lf 133053390676114) (lf 133053390676114)) (node (lf 134704738771093) (lf 138552290541646) (lf 134704738771093) (lf 134704738771093)) (node (lf 112434676557187077582389332) (lf 101167015591986) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838675991) (lf 927848737165393964) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029098) (lf 6715389554328785485864) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101288605) (lf 14966423564) (lf 15101288605) (lf 15101288605)) (node (lf 8389615707) (lf 7674728341350577111096) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319055) (lf 819734300642705424) (lf 1319055) (lf 1319055)) (node (lf 12027664488512300269574) (lf 102266124582956) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443547845) (lf 1098983324787834936) (lf 16443547845) (lf 16443547845)) (lf 8658067569))) (node (node (node (lf 756683911430455428) (lf 3162443) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 103915460059277) (lf 1008892084880637976) (lf 103915460059277) (lf 103915460059277)) (node (lf 1080987069898670224) (lf 116560447045686) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040911055) (lf 9002839847275296391180) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957257) (lf 3383707) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544570728498) (lf 8264898035527627112476) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 135804250415303) (lf 136354475212896) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 127555697705016) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252200188107210760) (lf 981891933365026870) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389140541) (lf 819747495453573160) (lf 8389140541) (lf 8389140541)) (node (lf 1135030266031145116) (lf 1004413777510744084) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 68727329366077) (lf 8560226102284798001212) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 4362346525) (lf 92368640737296) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519691862294538) (lf 119858310889516) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13282196226605860044900) (lf 1004418179181199434) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162371)))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 1138821) (lf 1138821)) (node (lf 15503646895) (lf 102264245534736) (lf 15503646895) (lf 15503646895)) (node (lf 1712269) (lf 9298276000423524368428) (lf 1712269) (lf 1712269)) (node (lf 7181262891) (lf 6789032397843495747592) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 3211609) (lf 1155085) (lf 1155085)) (node (lf 3154452497) (lf 837765192095219736) (lf 3154452497) (lf 3154452497)) (node (lf 1744981) (lf 14630469696) (lf 1744981) (lf 1744981)) (node (lf 141303419347153) (lf 9002839851673342902292) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10403094675) (lf 13086752792) (lf 10403094675) (lf 10403094675)) (node (lf 4362543129) (lf 819740898383806492) (lf 4362543129) (lf 4362543129)) (node (lf 12691900407449987498068) (lf 9298140915524447191126) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113643491687329514818043960) (lf 118760544075846) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 85835946946058649289785356) (lf 981897981551394894) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516151) (lf 7896161319033439420456) (lf 516151) (lf 516151)) (node (lf 843877) (lf 14966898758) (lf 843877) (lf 843877)) (node (lf 139104664527037) (lf 8707908156658962727000) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630683653) (lf 3326257) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 131951059927056) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 117659421818926) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314358828) (lf 7674647250169005228040) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10537279629) (lf 3211625) (lf 10537279629) (lf 10537279629)) (node (lf 11216124835161132302352) (lf 116553870213144) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 134704738771155) (lf 1080987063388209216) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443662515) (lf 8707836061681529323540) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704491029) (lf 927848736091652124) (lf 5704491029) (lf 5704491029)) (node (lf 94902964506261946789871642) (lf 131951865233436) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12765696389844703002650) (lf 9127583752) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141303956185273) (lf 134154915053656) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12684861589) (lf 1080983770423492698) (lf 12684861589) (lf 12684861589)) (node (lf 1613893) (lf 8855220876281263800364) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 15571083368) (lf 1876069) (lf 1876069)) (lf 2105535))) (node (node (node (lf 1237127) (lf 3522881) (lf 1237127) (lf 1237127)) (node (lf 1053937981860438154) (lf 8855419019271705673744) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12396716473473078771728) (lf 8855446057362144362542) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16980484269) (lf 103363488743436) (lf 16980484269) (lf 16980484269))) (node (node (lf 11745222795) (lf 3449251) (lf 11745222795) (lf 11745222795)) (node (lf 7852204083) (lf 981902372551442456) (lf 7852204083) (lf 7852204083)) (node (lf 134704470204565) (lf 131955623329876) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028069) (lf 114361155321906) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159239) (lf 1008913530458210348) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 7822194198753371848744) (lf 1548349) (lf 1548349)) (node (lf 1794205) (lf 1004418175020449804) (lf 1794205) (lf 1794205)) (node (lf 16980599019) (lf 7969930289725995352120) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269903) (lf 963849490866044944) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 11543248940) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040927463) (lf 936856481008582724) (lf 16040927463) (lf 16040927463)) (lf 8658034785))) (node (node (node (lf 92368641532036) (lf 3359055) (lf 92368641532036) (lf 92368641532036)) (node (lf 103365704237196) (lf 92363272028184) (lf 103365704237196) (lf 103365704237196)) (node (lf 47834460741651) (lf 131953610063926) (lf 47834460741651) (lf 47834460741651)) (node (lf 1974385) (lf 97866467393556) (lf 1974385) (lf 1974385))) (node (node (lf 88520417976457) (lf 1597475) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416639127) (lf 6862963500321660567580) (lf 12416639127) (lf 12416639127)) (node (lf 9076798002144061571270) (lf 138555109113976) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 108864268189756) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959660571) (lf 1135014320964337722) (lf 3959660571) (lf 3959660571)) (node (lf 4094009373) (lf 8043618178033072422952) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 1044916484390510612) (lf 778327) (lf 778327)) (node (lf 14020102025499227553852) (lf 9002902928456405270596) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 6509830169) (lf 774698305040252944) (lf 6509830169) (lf 6509830169)) (node (lf 14698504331) (lf 138550008840236) (lf 14698504331) (lf 14698504331)) (node (lf 13282196226605860028456) (lf 1098989367538040895) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3227907)))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1204359) (lf 1204359)) (node (lf 126456052383878) (lf 954842291477413904) (lf 126456052383878) (lf 126456052383878)) (node (lf 15906414733) (lf 837765192497971246) (lf 15906414733) (lf 15906414733)) (node (lf 16040943819) (lf 93467615510536) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887652997285959254020) (lf 3490139) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7583686673) (lf 1008901980485435416) (lf 7583686673) (lf 7583686673)) (node (lf 64327135158341) (lf 16912449600) (lf 64327135158341) (lf 64327135158341)) (node (lf 1085498367919587536) (lf 7748515297854340235284) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161207443) (lf 116561319460888) (lf 14161207443) (lf 14161207443)) (node (lf 8120639513) (lf 8855274910680699322396) (lf 8120639513) (lf 8120639513)) (node (lf 136904298930391) (lf 9150666042126304673878) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775554777) (lf 114362765934666) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10478020865789331144716) (lf 981901280086278228) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564847) (lf 8265105207707556298792) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 13959299135) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1056891))) (node (node (node (lf 10000375941) (lf 3424567) (lf 10000375941) (lf 10000375941)) (node (lf 102816082665643) (lf 9150512881256066826256) (lf 102816082665643) (lf 102816082665643)) (node (lf 8191291231262545068174) (lf 136351119769646) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484331) (lf 9002839845076273135624) (lf 16980484331) (lf 16980484331))) (node (node (lf 11611119757) (lf 3195245) (lf 11611119757) (lf 11611119757)) (node (lf 92487031319406406267060242) (lf 136347495432216) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14295916693) (lf 1135039055815114816) (lf 14295916693) (lf 14295916693)) (node (lf 16846315699) (lf 101166478721066) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771907383428) (lf 1116999920441557020) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399648923) (lf 8855364982673246896156) (lf 103916399648923) (lf 103916399648923)) (node (lf 14698569883) (lf 1004413776705437704) (lf 14698569883) (lf 14698569883)) (node (lf 9445854497302812360888) (lf 7674674290458467172394) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270359) (lf 1135030264486920288) (lf 270359) (lf 270359)) (node (lf 11953940565910645915652) (lf 100067101294636) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852630117) (lf 16376127604) (lf 7852630117) (lf 7852630117)) (lf 2023663))) (node (node (node (lf 13745036271623) (lf 3227973) (lf 13745036271623) (lf 13745036271623)) (node (lf 4094009387) (lf 9298167898639304491024) (lf 4094009387) (lf 4094009387)) (node (lf 14027448465) (lf 9298276001523035996206) (lf 14027448465) (lf 14027448465)) (node (lf 7584210991) (lf 114358605185036) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 3219847) (lf 13892968591) (lf 13892968591)) (node (lf 4094107669) (lf 1080987063388209176) (lf 4094107669) (lf 4094107669)) (node (lf 48934106488855) (lf 123159664394326) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298276040563618513108) (lf 134152364916786) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 31337759285257) (lf 954870335063883822) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311931) (lf 9150359772062875484200) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101239453) (lf 1098983321835044876) (lf 15101239453) (lf 15101239453)) (node (lf 16846315707) (lf 9002956965054864048184) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564823) (lf 702640711002193936) (lf 1564823) (lf 1564823)) (node (lf 1035945575395639430) (lf 981879282807078956) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 1099000917779185732) (lf 16040911047) (lf 16040911047)) (lf 8657838145))) (node (node (node (lf 2885787659) (lf 3178833) (lf 2885787659) (lf 2885787659)) (node (lf 129754989961356) (lf 1008898681950502936) (lf 129754989961356) (lf 129754989961356)) (node (lf 102158438002440724053245970) (lf 12482773050) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584194665) (lf 108861583835156) (lf 7584194665) (lf 7584194665))) (node (node (lf 720655664502898824) (lf 107212047908880) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651925142) (lf 8264916049926136627228) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 9150593980134220103758) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 118759872987196) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 123158389325888) (lf 10537361555) (lf 10537361555)) (node (lf 103916399599773) (lf 1008898681950699560) (lf 103916399599773) (lf 103916399599773)) (node (lf 1827031) (lf 14966669354) (lf 1827031) (lf 1827031)) (node (lf 16980599029) (lf 9002956971651933814852) (lf 16980599029) (lf 16980599029))) (node (node (lf 10805813393) (lf 8855211853688846254096) (lf 10805813393) (lf 10805813393)) (node (lf 15906513099) (lf 9150539918246993887276) (lf 15906513099) (lf 15906513099)) (node (lf 136905372803301) (lf 1099000918584492112) (lf 136905372803301) (lf 136905372803301)) (lf 3211529))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 155653) (lf 155653)) (node (lf 417827) (lf 9150368766067990708240) (lf 417827) (lf 417827)) (node (lf 1941707) (lf 8855419034664868462636) (lf 1941707) (lf 1941707)) (node (lf 9150666052579048063144) (lf 1098993765584617535) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10403029131) (lf 3277139) (lf 10403029131) (lf 10403029131)) (node (lf 16040452239) (lf 11543085080) (lf 16040452239) (lf 16040452239)) (node (lf 133605361377491) (lf 136351925076026) (lf 133605361377491) (lf 133605361377491)) (node (lf 8657969233) (lf 129752305074196) (lf 8657969233) (lf 8657969233))) (node (node (lf 936836693155217544) (lf 1080971122617221136) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 8120639543) (lf 95667980976156) (lf 8120639543) (lf 8120639543)) (node (lf 66526963769431) (lf 8855446078252865290324) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077785) (lf 114362363281476) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698111123) (lf 14631329882) (lf 14698111123) (lf 14698111123)) (node (lf 138551150198956) (lf 116559507521576) (lf 138551150198956) (lf 138551150198956)) (node (lf 12987084341976450662432) (lf 12819333180) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 141304224719085) (lf 9002956972751445442630) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 873778601320824964) (lf 3522847) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 7046766601) (lf 1116971880478670864) (lf 7046766601) (lf 7046766601)) (node (lf 61028331806795) (lf 981880382318706734) (lf 61028331806795) (lf 61028331806795)) (node (lf 9224444023324234301610) (lf 111059801817096) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049483) (lf 3473761) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583834157) (lf 12214255640) (lf 7583834157) (lf 7583834157)) (node (lf 64327403610133) (lf 1080980466318344256) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679219) (lf 9002920916466635718676) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 136352529055768) (lf 1220629) (lf 1220629)) (node (lf 136901614297257) (lf 1080949679992602652) (lf 136901614297257) (lf 136901614297257)) (node (lf 136354006221012) (lf 122604673818632) (lf 136354006221012) (lf 136354006221012)) (node (lf 141303956283625) (lf 127557308317776) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361549) (lf 1135023667417153620) (lf 10537361549) (lf 10537361549)) (node (lf 581699) (lf 6715398563727063498796) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 14093639762) (lf 1925351) (lf 1925351)) (lf 1007711))) (node (node (node (lf 4764803079) (lf 3440955) (lf 4764803079) (lf 4764803079)) (node (lf 129204227498123) (lf 8855391997673941401616) (lf 129204227498123) (lf 129204227498123)) (node (lf 62128917192783) (lf 8043735274921919152174) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823917) (lf 7969939270536971042824) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5301723147) (lf 3457393) (lf 5301723147) (lf 5301723147)) (node (lf 102266796662930) (lf 14630469656) (lf 102266796662930) (lf 102266796662930)) (node (lf 16443449557) (lf 123159127523406) (lf 16443449557) (lf 16443449557)) (node (lf 8389599349) (lf 118758665027626) (lf 8389599349) (lf 8389599349))) (node (node (lf 116558702747780) (lf 11543085091) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001260109995) (lf 9150666010240467468316) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101288661) (lf 1098983321566609416) (lf 15101288661) (lf 15101288661)) (node (lf 2056315) (lf 8707800049377184710706) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614215221262) (lf 702640708586242064) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 9150404810258172526636) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 1004418177973239864) (lf 15638241477) (lf 15638241477)) (lf 9445859000902036996286))) (node (node (node (lf 9740061028098951421956) (lf 3211591) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 7315365933) (lf 783712100156669976) (lf 7315365933) (lf 7315365933)) (node (lf 15101206673) (lf 963870381587300406) (lf 15101206673) (lf 15101206673)) (node (lf 16175194287) (lf 7674674273965792755724) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140957193) (lf 3506557) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460931514388) (lf 756690503600504860) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 119311441748167) (lf 136354072559706) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135043461982748884) (lf 114361557975096) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 84628054144109948558278664) (lf 13087719478) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723570860061) (lf 7822203205952626606120) (lf 68723570860061) (lf 68723570860061)) (node (lf 1745053) (lf 1004410478975811604) (lf 1745053) (lf 1745053)) (node (lf 2072701) (lf 9002902924058358759484) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 6346436645261274316816) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063694914) (lf 113261241024556) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1908841) (lf 1098987168514752575) (lf 1908841) (lf 1908841)) (lf 17249018081)))) (node (node (node (node (lf 155659) (lf 3490073) (lf 155659) (lf 155659)) (node (lf 12282306695) (lf 8264961079325340647440) (lf 12282306695) (lf 12282306695)) (node (lf 15906513093) (lf 9298167914032467279916) (lf 15906513093) (lf 15906513093)) (node (lf 1117024664621449384) (lf 1098997069152944216) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 11476885643) (lf 3359063) (lf 11476885643) (lf 11476885643)) (node (lf 3154485265) (lf 1080958476085461016) (lf 3154485265) (lf 3154485265)) (node (lf 8929188018558074372242) (lf 13825065024) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192074449) (lf 7748461254658811691028) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5570207763) (lf 107213926793240) (lf 5570207763) (lf 5570207763)) (node (lf 31339772715033) (lf 8855220867485170778140) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287332377) (lf 9298239993616737894484) (lf 53332287332377) (lf 53332287332377)) (node (lf 113643749955258445950943320) (lf 129755526299716) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8043618171440365453450) (lf 16913031292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138551150084252) (lf 136350717116456) (lf 138551150084252) (lf 138551150084252)) (node (lf 15101272225) (lf 14966882372) (lf 15101272225) (lf 15101272225)) (node (lf 141304224653501) (lf 8560262142076933308496) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630585349) (lf 3309867) (lf 4630585349) (lf 4630585349)) (node (lf 15637749897) (lf 117657408552976) (lf 15637749897) (lf 15637749897)) (node (lf 100949364644900102929432590) (lf 1135002771931004974) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429734148749317144620) (lf 129751499767816) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 95117487743109) (lf 3162467) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583637521) (lf 12482723864) (lf 7583637521) (lf 7583637521)) (node (lf 12544308436063486509076) (lf 1008923970718318656) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16577896691) (lf 7969939277134040809492) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677893637) (lf 878301993364799516) (lf 1677893637) (lf 1677893637)) (node (lf 16644513960) (lf 117658213859356) (lf 16644513960) (lf 16644513960)) (node (lf 50033349713947) (lf 127556167467103) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641238713) (lf 134154512400466) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 103914654638221) (lf 1080981571400237142) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630403) (lf 7600842279266732589100) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 14967046232) (lf 1925315) (lf 1925315)) (lf 2105591))) (node (node (node (lf 13355786375) (lf 3408193) (lf 13355786375) (lf 13355786375)) (node (lf 129205167022219) (lf 8855401004873196158992) (lf 129205167022219) (lf 129205167022219)) (node (lf 1513271053890756686) (lf 8265105211006091182126) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980484325) (lf 93467883945996) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956871) (lf 3375481) (lf 9731956871) (lf 9731956871)) (node (lf 1089973376620322962) (lf 16912449560) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16443416773) (lf 117661971955796) (lf 16443416773) (lf 16443416773)) (node (lf 139104933028083) (lf 103366038880306) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838921751) (lf 954870334929666092) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 6862963506918730334248) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794261) (lf 860280996711710732) (lf 1794261) (lf 1794261)) (node (lf 8389615675) (lf 7748515317645549535288) (lf 8389615675) (lf 8389615675))) (node (node (lf 1564833) (lf 79169132363792) (lf 1564833) (lf 1564833)) (node (lf 12027736546106338197510) (lf 8855274919476792344620) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1099008067021611204) (lf 972880879981101116) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 8658067553))) (node (node (node (lf 79174032212100) (lf 3195211) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304812884139) (lf 1080949679992307736) (lf 130304812884139) (lf 130304812884139)) (node (lf 1728595) (lf 117659958689846) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 7674692288364302270476) (lf 16040911023) (lf 16040911023))) (node (node (lf 79724190736521) (lf 3408255) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 8855193845887406506012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 138553498501216) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 129754720993336) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107194376) (lf 1008913531129298998) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35738221912093) (lf 100066832859176) (lf 35738221912093) (lf 35738221912093)) (node (lf 1826911) (lf 1004417076045676564) (lf 1826911) (lf 1826911)) (node (lf 14020102025499227619436) (lf 8707800054874742849596) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 6509830173) (lf 8855193839290336739344) (lf 6509830173) (lf 6509830173)) (node (lf 14698537163) (lf 123156845821996) (lf 14698537163) (lf 14698537163)) (node (lf 13282160193960349040680) (lf 972888576562495562) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 1204357) (lf 1204357)) (node (lf 100067236446342) (lf 9297996761853464100880) (lf 100067236446342) (lf 100067236446342)) (node (lf 15906513037) (lf 100067235512366) (lf 15906513037) (lf 15906513037)) (node (lf 16040960235) (lf 6936606350433440595976) (lf 16040960235) (lf 16040960235))) (node (node (lf 24740957921293) (lf 3277145) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583686697) (lf 95661806960664) (lf 7583686697) (lf 7583686697)) (node (lf 48933972369477) (lf 15033172032) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303419314385) (lf 8707709960891962720276) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12013707411) (lf 286744) (lf 12013707411) (lf 12013707411)) (node (lf 8120705081) (lf 100066027552796) (lf 8120705081) (lf 8120705081)) (node (lf 12691900403601495457816) (lf 8855446079352376918102) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 113643749955258445145505848) (lf 127556637229126) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10477894764999764770828) (lf 1008919579315667022) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516143) (lf 8265096200508301541416) (lf 516143) (lf 516143)) (node (lf 876645) (lf 13557555274) (lf 876645) (lf 876645)) (node (lf 16980549821) (lf 9003074076237361938520) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 9463472261) (lf 3162419) (lf 9463472261) (lf 9463472261)) (node (lf 32438747504683) (lf 136349106503696) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813078204559) (lf 119858445107246) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091627) (lf 7674674271766769500168) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11611021453) (lf 3228009) (lf 11611021453) (lf 11611021453)) (node (lf 11216124835160998084624) (lf 117653516058648) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 119311307530389) (lf 1117015860944044096) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880275) (lf 9002983966861419020308) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980732527781374738436) (lf 954870333855924252) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665754) (lf 136349911810076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696389844702937114) (lf 14966390792) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141303956054201) (lf 129757942218856) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12684861581) (lf 1135026965952036954) (lf 12684861581) (lf 12684861581)) (node (lf 1459221260487139394) (lf 9150368781461153497132) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7315726437) (lf 15839256684) (lf 7315726437) (lf 7315726437)) (lf 2056439))) (node (node (node (lf 13355901063) (lf 3547567) (lf 13355901063) (lf 13355901063)) (node (lf 1053944578930204810) (lf 9298140877041540218896) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1513271053890756624) (lf 9150593962542034059310) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 9298240007368016167084) (lf 107761535320076) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13892706443) (lf 3506553) (lf 13892706443) (lf 13892706443)) (node (lf 4094058517) (lf 1008923970718318616) (lf 4094058517) (lf 4094058517)) (node (lf 9002984002601856041108) (lf 136353669906516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104933028053) (lf 118759201898546) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429642887) (lf 1135014320024813612) (lf 14429642887) (lf 14429642887)) (node (lf 4362575931) (lf 7895981175048344272936) (lf 4362575931) (lf 4362575931)) (node (lf 16980336797) (lf 1004421473555382284) (lf 16980336797) (lf 16980336797)) (node (lf 16980599003) (lf 8560226100085774745656) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564827) (lf 1008885487810838544) (lf 1564827) (lf 1564827)) (node (lf 1035945575865442498) (lf 927836086473326636) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577798375) (lf 1004418178778546244) (lf 16577798375) (lf 16577798375)) (lf 8658034753))) (node (node (node (lf 1138699) (lf 3457359) (lf 1138699) (lf 1138699)) (node (lf 129754989961386) (lf 11274616856) (lf 129754989961386) (lf 129754989961386)) (node (lf 63228026200147) (lf 138550679928886) (lf 63228026200147) (lf 63228026200147)) (node (lf 62129856913489) (lf 101165002326036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114908697043081) (lf 878287698908119056) (lf 114908697043081) (lf 114908697043081)) (node (lf 16577405111) (lf 774704902110019612) (lf 16577405111) (lf 16577405111)) (node (lf 8191327264458147414166) (lf 8043735292514105196622) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130743) (lf 111063291478076) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107144219) (lf 524323) (lf 6107144219) (lf 6107144219)) (node (lf 8389107757) (lf 11274813480) (lf 8389107757) (lf 8389107757)) (node (lf 778319) (lf 1062930883168428052) (lf 778319) (lf 778319)) (node (lf 14020088513050675347516) (lf 9002920942854914785348) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4362346513) (lf 94567664025616) (lf 4362346513) (lf 4362346513)) (node (lf 129207314800843) (lf 7896161321232462676012) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803303) (lf 1099000918181838922) (lf 136905372803303) (lf 136905372803303)) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 1597575) (lf 1597575)) (node (lf 126456052433030) (lf 963849490866372624) (lf 126456052433030) (lf 126456052433030)) (node (lf 1941645) (lf 9150422825756193669166) (lf 1941645) (lf 1941645)) (node (lf 16040943787) (lf 97865662087176) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652997286160605188) (lf 3318163) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4362444841) (lf 1080959575597105176) (lf 4362444841) (lf 4362444841)) (node (lf 46734814781461) (lf 1080977167783411776) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011731837136) (lf 7969876226739257507860) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12013756563) (lf 117660831105048) (lf 12013756563) (lf 12013756563)) (node (lf 35737953443865) (lf 9297996768450533867548) (lf 35737953443865) (lf 35737953443865)) (node (lf 136904298930389) (lf 9150593986731289870426) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775554745) (lf 118760812511306) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10478020867438799912972) (lf 1008922877850550356) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362575929) (lf 8855446054063609479208) (lf 4362575929) (lf 4362575929)) (node (lf 1892581) (lf 13960208464) (lf 1892581) (lf 1892581)) (lf 1056887))) (node (node (node (lf 13221601413) (lf 3506487) (lf 13221601413) (lf 13221601413)) (node (lf 96218878664843) (lf 9298086833846011674640) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125297806) (lf 138550143057966) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127639725) (lf 7674692286165279014920) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6346382602072256233604) (lf 3244397) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102816619585683) (lf 138546787123224) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470319301) (lf 1135043453861691456) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 103365502009386) (lf 16309182643) (lf 16309182643))) (node (node (lf 954848892909928580) (lf 1135014318951071772) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001394393267) (lf 8855392004271011168284) (lf 138001394393267) (lf 138001394393267)) (node (lf 16846119115) (lf 1004417075240370184) (lf 16846119115) (lf 16846119115)) (node (lf 9445854497302812229816) (lf 7453331375972059414570) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 778273) (lf 1117024657037197347) (lf 778273) (lf 778273)) (node (lf 11953940565910645915652) (lf 7822239236948668891180) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693637) (lf 16375513183) (lf 7315693637) (lf 7315693637)) (lf 2023647))) (node (node (node (lf 22541666230281) (lf 3260741) (lf 22541666230281) (lf 22541666230281)) (node (lf 3020251149) (lf 9150666003643397701648) (lf 3020251149) (lf 3020251149)) (node (lf 132506252353743) (lf 102266795671606) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449731119) (lf 118756651761676) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 3375485) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852236857) (lf 1117015860944044056) (lf 7852236857) (lf 7852236857)) (node (lf 65426781003847) (lf 131955757547606) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043461982863588) (lf 103366441533496) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 48929945329673) (lf 1008913530592428078) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094124061) (lf 9297933724652820332584) (lf 4094124061) (lf 4094124061)) (node (lf 2072801) (lf 12819005460) (lf 2072801) (lf 2072801)) (node (lf 16846250203) (lf 8707836081472738623544) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826967) (lf 85771570872336) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 1008900880973955116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958119) (lf 909835982755938374) (lf 1958119) (lf 1958119)) (lf 17249050873))) (node (node (node (lf 5033271307) (lf 3211601) (lf 5033271307) (lf 5033271307)) (node (lf 1433647) (lf 1080956277062172696) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 1080966172667019322) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8657969261) (lf 114359142055956) (lf 8657969261) (lf 8657969261))) (node (node (lf 7674566190327676371080) (lf 13087408144) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1515577) (lf 8855211860285916020764) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 9150666037728258162766) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 127555966140476) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361547) (lf 136352529055808) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021037) (lf 1080956277062369320) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827023) (lf 12819251250) (lf 1827023) (lf 1827023)) (node (lf 139105067245757) (lf 8707836088069808390212) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15100813469) (lf 9150359758868735950864) (lf 15100813469) (lf 15100813469)) (node (lf 14027415693) (lf 9298113870836938735660) (lf 14027415693) (lf 14027415693)) (node (lf 132506789388457) (lf 972892974609006674) (lf 132506789388457) (lf 132506789388457)) (lf 3293449))))) (node (node (node (node (node (lf 286725) (lf 3326229) (lf 286725) (lf 286725)) (node (lf 12282355881) (lf 9297942718657935556624) (lf 12282355881) (lf 12282355881)) (node (lf 1663117) (lf 9150566939844758159404) (lf 1663117) (lf 1663117)) (node (lf 1080992019110461608) (lf 1044953867785855064) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11476770955) (lf 3391829) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 954857684640038936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605092909203) (lf 138550948364346) (lf 133605092909203) (lf 133605092909203)) (node (lf 111225898279995991999184976) (lf 134150351650836) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1204243) (lf 1116999919636250640) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 7822203199355556839452) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348761) (lf 9150593983432754987092) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528306077753) (lf 115461874925636) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627467) (lf 15033983072) (lf 12550627467) (lf 12550627467)) (node (lf 138551150198940) (lf 117659019165736) (lf 138551150198940) (lf 138551150198940)) (node (lf 12987084341976450596896) (lf 14966816828) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249050869) (lf 9002956974950468698186) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1089541) (lf 3424553) (lf 1089541) (lf 1089541)) (node (lf 1333122668064743432) (lf 1134986279256588304) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 61028331806791) (lf 1008901980485582894) (lf 61028331806791) (lf 61028331806791)) (node (lf 1941613) (lf 114358336749576) (lf 1941613) (lf 1941613))) (node (node (lf 10537246859) (lf 3490145) (lf 10537246859) (lf 10537246859)) (node (lf 7583670289) (lf 1080963973643681816) (lf 7583670289) (lf 7583670289)) (node (lf 64327135043605) (lf 1117009263874179136) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896979) (lf 8560226080294565445652) (lf 7986896979) (lf 7986896979))) (node (node (lf 46730922074131) (lf 138551552344088) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416630952) (lf 1116978477548437532) (lf 12416630952) (lf 12416630952)) (node (lf 136354476007638) (lf 105013293342740) (lf 136354476007638) (lf 136354476007638)) (node (lf 141303956283609) (lf 129756331606096) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12684861595) (lf 981902379597906006) (lf 12684861595) (lf 12684861595)) (node (lf 614467) (lf 6862972516317008347180) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 14966997074) (lf 1990887) (lf 1990887)) (lf 974943))) (node (node (node (lf 9597689991) (lf 3506491) (lf 9597689991) (lf 9597689991)) (node (lf 102816082649227) (lf 9150539902853831098384) (lf 102816082649227) (lf 102816082649227)) (node (lf 53331750412305) (lf 8265096203806836424750) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980517101) (lf 8707836055084459556872) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301723143) (lf 3482023) (lf 5301723143) (lf 5301723143)) (node (lf 133053390700723) (lf 15033171992) (lf 133053390700723) (lf 133053390700723)) (node (lf 14564368533) (lf 131955220676686) (lf 14564368533) (lf 14564368533)) (node (lf 8121131093) (lf 127554758180906) (lf 8121131093) (lf 8121131093))) (node (node (lf 1237015) (lf 11543273516) (lf 1237015) (lf 1237015)) (node (lf 138001260044443) (lf 9298239962830412316700) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843419) (lf 12818939916) (lf 1843419) (lf 1843419)) (node (lf 8389615731) (lf 8707709980683172020280) (lf 8389615731) (lf 8389615731))) (node (node (lf 1319067) (lf 774698303697911824) (lf 1319067) (lf 1319067)) (node (lf 47834057990151) (lf 9297978762848117375020) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443613413) (lf 1062950674377728056) (lf 16443613413) (lf 16443613413)) (lf 2105473))) (node (node (node (lf 92918464454791) (lf 3227975) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315234829) (lf 85766202163224) (lf 7315234829) (lf 7315234829)) (node (lf 16174948497) (lf 1008906378532094006) (lf 16174948497) (lf 16174948497)) (node (lf 16040943823) (lf 7969822179145682452492) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361882121) (lf 3539325) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 92369446043676) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 138553095848026) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 115461069619256) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107210772) (lf 927848737836482614) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4362575917) (lf 8264925063722461151272) (lf 4362575917) (lf 4362575917)) (node (lf 16980287645) (lf 1004411578487455764) (lf 16980287645) (lf 16980287645)) (node (lf 68727732084845) (lf 7969903270327254335548) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 2214830105) (lf 6420223621556246741008) (lf 2214830105) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 116559775957036) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66527500738601) (lf 936859779543466058) (lf 66527500738601) (lf 66527500738601)) (lf 17248952545)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646889) (lf 9150404794865009737744) (lf 15503646889) (lf 15503646889)) (node (lf 14027366541) (lf 9150666019036560490540) (lf 14027366541) (lf 14027366541)) (node (lf 7315742795) (lf 1062977062656868447) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624500363) (lf 3424599) (lf 13624500363) (lf 13624500363)) (node (lf 7583686701) (lf 1116987273641295896) (lf 7583686701) (lf 7583686701)) (node (lf 8929206032956583854226) (lf 14227767360) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141303419347177) (lf 7969822183543728963604) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5570453523) (lf 107214597963800) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 9150368772665060474908) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426865689) (lf 8265123247394833252438) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955258445950943288) (lf 134153572876356) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1286173) (lf 954876383787122766) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 138549740404776) (lf 532543) (lf 532543)) (node (lf 17248821457) (lf 13289119814) (lf 17248821457) (lf 17248821457)) (node (lf 17249050813) (lf 8707836094666878156880) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160329) (lf 119856431841296) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912858300615) (lf 113261375242286) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788193594314407980) (lf 134149546344456) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9731940485) (lf 3195235) (lf 9731940485) (lf 9731940485)) (node (lf 7583834129) (lf 524312) (lf 7583834129) (lf 7583834129)) (node (lf 14564368595) (lf 1117010363385823296) (lf 14564368595) (lf 14564368595)) (node (lf 16846332147) (lf 9002956945263654748180) (lf 16846332147) (lf 16846332147))) (node (node (lf 46730922074117) (lf 878304192388087836) (lf 46730922074117) (lf 46730922074117)) (node (lf 1531963) (lf 119857237147676) (lf 1531963) (lf 1531963)) (node (lf 67626072694811) (lf 1004384089891045384) (lf 67626072694811) (lf 67626072694811)) (node (lf 136905641107641) (lf 127557845188696) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 103914386137229) (lf 1135024766928781398) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663171) (lf 7822203208151649861676) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 15570821224) (lf 1990851) (lf 1990851)) (lf 2105583))) (node (node (node (lf 1171591) (lf 3440961) (lf 1171591) (lf 1171591)) (node (lf 837765199746654346) (lf 9298122862643030704144) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1513262256791076880) (lf 9298122879135705120814) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 139104127590573) (lf 97865930522636) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745239183) (lf 3408249) (lf 11745239183) (lf 11745239183)) (node (lf 4094107699) (lf 1080980466318344216) (lf 4094107699) (lf 4094107699)) (node (lf 14295802005) (lf 119860995244116) (lf 14295802005) (lf 14295802005)) (node (lf 136905641320661) (lf 107764085456946) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159251) (lf 963877534184423468) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 774711499179786280) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14698586269) (lf 1004403881369075724) (lf 14698586269) (lf 14698586269)) (node (lf 8255135803) (lf 7969876246530466807864) (lf 8255135803) (lf 8255135803))) (node (node (lf 1826977) (lf 9663873040) (lf 1826977) (lf 1826977)) (node (lf 12027736550504384708614) (lf 9150422824656682041388) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 1004411581708681284) (lf 1892455) (lf 1892455)) (lf 8658067521))) (node (node (node (lf 92368171745412) (lf 3244363) (lf 92368171745412) (lf 92368171745412)) (node (lf 130303739125901) (lf 774711497837576216) (lf 130303739125901) (lf 130303739125901)) (node (lf 50033618231379) (lf 119858981978166) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040714415) (lf 7969930265536739541004) (lf 16040714415) (lf 16040714415))) (node (node (lf 114908697059469) (lf 3506559) (lf 114908697059469) (lf 114908697059469)) (node (lf 11437512784544570728470) (lf 6420241642551826022428) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 135804116164807) (lf 136355548954736) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 134152767569976) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269787) (lf 1135014320695902262) (lf 1269787) (lf 1269787)) (node (lf 68723839311917) (lf 9150404808059149271080) (lf 68723839311917) (lf 68723839311917)) (node (lf 794719) (lf 1004418175557320724) (lf 794719) (lf 794719)) (node (lf 114852675792889672658419772) (lf 9002983988851651575868) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2214797329) (lf 6420241635954756255760) (lf 2214797329) (lf 2214797329)) (node (lf 15772278987) (lf 131952938975276) (lf 15772278987) (lf 15772278987)) (node (lf 13282196222757368004648) (lf 1004421477716131914) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195139)))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 1597573) (lf 1597573)) (node (lf 126456052433064) (lf 9664200720) (lf 126456052433064) (lf 126456052433064)) (node (lf 1941701) (lf 8264961095818015064110) (lf 1941701) (lf 1941701)) (node (lf 16846266603) (lf 7969624018563054534664) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887652990688889487364) (lf 3391835) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362461201) (lf 11677319192) (lf 4362461201) (lf 4362461201)) (node (lf 64327403610195) (lf 16107044928) (lf 64327403610195) (lf 64327403610195)) (node (lf 9445818464107210014928) (lf 9002857866071852417044) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14161191059) (lf 1597464) (lf 14161191059) (lf 14161191059)) (node (lf 3825541145) (lf 837755296893321244) (lf 3825541145) (lf 3825541145)) (node (lf 123709622509781) (lf 9150593984532266614870) (lf 123709622509781) (lf 123709622509781)) (node (lf 113643749955257345633878072) (lf 129755660517446) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10478020867438799962132) (lf 1135020368882270286) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564859) (lf 8855392010868080934952) (lf 1564859) (lf 1564859)) (node (lf 876647) (lf 13556768842) (lf 876647) (lf 876647)) (lf 16980484285))) (node (node (node (lf 10000343173) (lf 3424565) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 138548129792016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532684431) (lf 123156980039726) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177963) (lf 7969822176946659196936) (lf 16175177963) (lf 16175177963))) (node (node (lf 95118293049477) (lf 3309929) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 123151745286168) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 1135030259721961536) (lf 14295916741) (lf 14295916741)) (node (lf 16577880243) (lf 8707908119275567382548) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670547) (lf 1008913529384468508) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558541550600218) (lf 138548935098396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14698569931) (lf 1004403881100640264) (lf 14698569931) (lf 14698569931)) (node (lf 136904835801273) (lf 134155988795496) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6936696433977169445004) (lf 1080987068958376032) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1459212463387459588) (lf 9297942734051098345516) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7852597349) (lf 15838576735) (lf 7852597349) (lf 7852597349)) (lf 2056431))) (node (node (node (lf 1630343) (lf 3178821) (lf 1630343) (lf 1630343)) (node (lf 1053944579064422538) (lf 8855446040869469945872) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 15101206735) (lf 9298167915131978907694) (lf 15101206735) (lf 15101206735)) (node (lf 1957999) (lf 108861046964236) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 3539321) (lf 11745222791) (lf 11745222791)) (node (lf 7852236851) (lf 1080981565829988376) (lf 7852236851) (lf 7852236851)) (node (lf 1761367) (lf 138552693194836) (lf 1761367) (lf 1761367)) (node (lf 136905641205973) (lf 127555295051826) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429905047) (lf 107214061174830) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026797) (lf 8264916056523206393896) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843413) (lf 1044912086343999500) (lf 1843413) (lf 1843413)) (node (lf 16980598971) (lf 8707800052675719594040) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826971) (lf 1080943082922508304) (lf 1826971) (lf 1826971)) (node (lf 963883583311200390) (lf 954857684640202796) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638257863) (lf 1004421477313478724) (lf 15638257863) (lf 15638257863)) (lf 8657969249))) (node (node (node (lf 1006739467) (lf 3490127) (lf 1006739467) (lf 1006739467)) (node (lf 129753983303820) (lf 954855485616750616) (lf 129753983303820) (lf 129753983303820)) (node (lf 63228026216531) (lf 8855446061760190873654) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584211049) (lf 103364025614356) (lf 7584211049) (lf 7584211049))) (node (node (lf 114909770817677) (lf 878297594512916496) (lf 114909770817677) (lf 114909770817677)) (node (lf 12282388631) (lf 94568469331996) (lf 12282388631) (lf 12282388631)) (node (lf 9076798002144061571222) (lf 8855392031758801862734) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 114361826410556) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107389979) (lf 548928) (lf 6107389979) (lf 6107389979)) (node (lf 8389107741) (lf 927833887450071080) (lf 8389107741) (lf 8389107741)) (node (lf 1843423) (lf 1062972117538930708) (lf 1843423) (lf 1843423)) (node (lf 14020102025498824900668) (lf 9002947964452679057476) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 6509830161) (lf 7822194185559232315408) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 8265096202707324796972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789404841) (lf 1004418179583852624) (lf 132506789404841) (lf 132506789404841)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 981863889644290064) (lf 1384489) (lf 1384489)) (node (lf 1062963874826322060) (lf 9297996778346138517550) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16846250187) (lf 101164197019656) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720907) (lf 3375457) (lf 86321394720907) (lf 86321394720907)) (node (lf 3020234769) (lf 1116988373152940056) (lf 3020234769) (lf 3020234769)) (node (lf 64327135158293) (lf 1117005965339246656) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153054011731804368) (lf 8707745989688981749780) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14161240211) (lf 119859854393368) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023593) (lf 10469507100) (lf 66524816023593) (lf 66524816023593)) (node (lf 1117015867454570708) (lf 9150666047623862812768) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905775456473) (lf 127556905664586) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86322065875085) (lf 1080980466318344227) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 9298167911833444024360) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925349) (lf 13959422032) (lf 1925349) (lf 1925349)) (lf 1056863))) (node (node (node (lf 13221666949) (lf 3522871) (lf 13221666949) (lf 13221666949)) (node (lf 129204361732267) (lf 7896161305839299887120) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092566125265038) (lf 8265069182209072152622) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906726061) (lf 7969903241739952013320) (lf 15906726061) (lf 15906726061))) (node (node (lf 1171471) (lf 3309933) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 13825064984) (lf 133603213631667) (lf 133603213631667)) (node (lf 117112149942421) (lf 116562057658446) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 107763548586026) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 116558702747794) (lf 13087604776) (lf 116558702747794) (lf 116558702747794)) (node (lf 103916399583387) (lf 8043744272225569259548) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407855819) (lf 1004418174752014344) (lf 138003407855819) (lf 138003407855819)) (node (lf 9187586568371679461560) (lf 7674692304856976687146) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 221207) (lf 1117024662070427760) (lf 221207) (lf 221207)) (node (lf 15369674949) (lf 7896026213243641315372) (lf 15369674949) (lf 15369674949)) (node (lf 7852564549) (lf 16376389748) (lf 7852564549) (lf 7852564549)) (lf 2023615))) (node (node (node (lf 9740061023700435124228) (lf 3293509) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7315234859) (lf 9298275985030361579536) (lf 7315234859) (lf 7315234859)) (node (lf 123709085573265) (lf 12214337590) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194347) (lf 127552744914956) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 7852204053) (lf 1117024657037197336) (lf 7852204053) (lf 7852204053)) (node (lf 65426780905495) (lf 136353804124246) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135043461982863572) (lf 107764488110136) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 48932092846101) (lf 1080971124630487086) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107771) (lf 783718698434543656) (lf 8389107771) (lf 8389107771)) (node (lf 1843357) (lf 9932890132) (lf 1843357) (lf 1843357)) (node (lf 16846250171) (lf 9002983986652628320312) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564815) (lf 8264843985735028801552) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 1080958476085624876) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 945864779774967878) (lf 16577781959) (lf 16577781959)) (lf 17249050865))) (node (node (node (lf 5033385995) (lf 3244369) (lf 5033385995) (lf 5033385995)) (node (lf 11142328850567594852366) (lf 783720896249823256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120410953392339) (lf 116560715481146) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584194641) (lf 115458653700116) (lf 7584194641) (lf 7584194641))) (node (node (lf 936828446616682632) (lf 954870333050617872) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362543159) (lf 9150359765465805717532) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348821) (lf 8265105231896812109908) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 129754989428796) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550643867) (lf 13826023502) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021021) (lf 1116985074618204200) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843297) (lf 14966734898) (lf 1843297) (lf 1843297)) (node (lf 16980599021) (lf 9002983993249698086980) (lf 16980599021) (lf 16980599021))) (node (node (lf 15100813457) (lf 783705504295010320) (lf 15100813457) (lf 15100813457)) (node (lf 1663173) (lf 8265105209906579554348) (lf 1663173) (lf 1663173)) (node (lf 136904835899561) (lf 1004421478253002834) (lf 136904835899561) (lf 136904835899561)) (lf 3326217))))))
set_option maxRecDepth 524288 in
private def p32978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf0e1d583c2a0e30e5c838508587624212811c5e3204508e63098238a0531af48144fe187463f82806c391201913262e284c8888315f422043f7875e0fda21dc57d087510e62be8438887f15f421f4489876212221a8c39706a10d2e1cb834a86930e5c1a4449187621242245c3b109150f6e1d683da89f715ec27d44f98af613e227bc57b09ed0bee1cc82fa87bb0eb41ee43d9875a0f621eac3ad07a90f5e1d683d6891f0ec424744f38af613ca27ac57b09e9150e2bc8542a1530eb4854507b876241ea7eec57b1fb93fa61cc8fe8a187199434f50c1816640ea85fc103009e086285ec1672177228c405c8d310150a1e10a821b0bba0a1a40fc81f038942e601983baa16f169c36e482791a6209a448c8a9112120ee469883aa16b013c0f150b38cca1a62858c17f036d42be2f085d90e7542b631a86410b6142ae3e2828503c542a602b85e307b9429606b80d300490eee1d183ba9f4f16a400e82189ef315bc3ed85849d5b061c7d34e9d853e0a845114e9b9d3a125c25284a11d353a76756849f09363a72756cead094e3de2836d0a520da429e53a830916d941b618e906ca14b2abc62f830d16e912361d8848ca147032c0f150a18b82182284fc7d30a16423c84ec1ed1156065c40dc8551035426e84d89e5054a27b284dc2a3055e2d6284cc1770e9e11bc29945898ade16221e1c0390785425e2ec8608a12b143c285850115a9424e330865f0b61424645188d191a62342847c56f03da1612846c5d90c093a867508f7f09323dea246c6bd0919422e3ef86490f3142262bd8b6f20fa1bec27c448d82421232843c3af0c4616c21a6c397069901ae025806aa10b045c2475083a0f241f2840c01b00d541fe2bd85770a4541f6025821aa0f715e42bd8488a0f317842ee87c4a0ef08ec1a55075853630aa839c3b1022e1232838c757069940263ef9008a0df0ec4246506d954a0c1c557506b916e1ff644e87fca0d300dc0375067875a175c1ec4f739ee63dd42118f76a0cb176410b434f872e0d3a831c3970eae0d3a830c623011e095282fc7c90d8a1dc282ec1fb0162040282dc5b90bdd41664f389e9053227b282bc66d0cd216c228ac4d90a290ede1d183b6a0ab14242838ceaa0a716e41dd50518a12413e61d8c99052e28d2709c0e901d6384a826c7b50f561d02825c3970d5e1acc1a8504980620ef211cc203010208e21dec5bd0779217e44e885ea08f1e54822c4c50dbd201e4248806a08716942d38762a083167c2d0876296df178c5b7503f8266065a81ec50b0b0940ee0678100a0731f3c1cf5037874616f41dc50358ea21f743e2503383fe405a818c7210e661f1241ac081046d041646c883481ff04140e580fea05f0a5415589fea05b034407e502b9e1a16ec787502982421242176c39305d9409e3fd8858a04b00b41dc502385e22dba160c0251f660b0417d50218af63ed4012817b03c520be475882ea03f15bc2c38195203b228480dc8e11029406628881448ea31d4c3a885b0a02f033c081501582ea14d221ec57d01b610f2809c0cf01fd404642888a79152229a807c03b1f8a0092806c74f02ee0cd2805c3970ebe402632f87c4a00f15e41cb87610f89401635e812105911fee46d87faa007199434e500180761d0e0d7813a8e7f1d0c3d6873e9fff063c09d4ffd8052039c04b4ffb8cf618b27fcc6791fef183c3164ff5817a067c0d481e29fe70cfc0f14ff1877218c47f7c85b117b232c45e4fed835a03cc05e4feb8cf617b27f4c6ff02ae0bea7f3c339059521ae43588d910ad3f960728e369fc70064009806c9fc316fc01984a707793f7e34786890f893f7637f815709ed3f6e0f681c50b0a2074475889e9fb3071444b88e1103d3f5e38c87250f893f560b587151fa7203445488d49fa3132c09f4fcf88b23f36331869c828b0e4c0a486eb05de1c5441c88eb119904fe0a28015027d01ce70882671c5901c6039801100e116462bb85909f971c7c39887c49f93176411582f30c67014c10d462f8c66165431746a19f8a04ea34dc69b0f5e1a827e3c5b10ce21abc3e24fc5822604440f1488584be221221ec66f08793f0e1cd82869f7b00240018fbc90e315f421e482b90e220aa431c8d910d51fb63f688629f832364415486590ca21b2442c0070006184411b47f58fea22127dfc009000222ce2e883cc8fe31fc445948658fe221927dec60f07d13eee318886b10e3236445c47f78fee21c2264c4c91f730eac1e14fb7822e12d40a14fb582a205540124fb382a6053c0124c698d3a170434f4b6f80ae086a5b5c11505911b96033806900491b7e37285a10dbd0c06180831505fe0c445b7430196d631a41808b7e96d70c1418c8b6a95532aa4551cfb306360c145514fb3955231a41818aba95530c5417f831315513ec679882671cb92b66286850b09fe2b627b0c6830cfe3d827d7c1151f5b1acc1644fab803a16a410e4fa985e20ca27d2c5a7057e0872482cfa31f4a24147804fa78f661eac120834e9f473e8c16e82cf1db5257e3d987ab02fe0d32482c2d31d9923de47b895f052e24127d2cedd1f473bbc16b8eca9ee319fc3418f709f430c4c18a892491ef0a6415788f69f3f013c02981e2940b0a641578a049f3b00ec0a14f9b8746128c1db4f999f323e6c0148e489f3738647ccc02b005e38427cbc1f9073d) (ReplayFast.packedGroup 6 0x475e2228b32a3ab13f4288850509e62b0a8e9c1ed02ea434e8698584a3730c3c8dc51d188b60f628e7c30f239b052437582eea397099c72f51c984ce39428e3cac720ab415466d51b3a3662b2a8e2c62b0eed470e0ab84faa21707cc88551c183e605aa8dfd1bd19be144456151bd8a0a141c56551bb8dd21c425dfc14902962efa8dcc149235d047e08f811b03c546de01c806ea36b143466a51b38a162b028d8c013003201ba8d7c7d303e6144488551ad83e20dac3e78313073d46ae1cb817f03c546a60bf834e99fb1eac3ad875f18d216c267dca25088e327a664c445199128ee51d8d1f14ba111c67e4a3b9476112c2248cfa947729642228a3aa34f19bc06d843ea2f305348bc51a5a30624128d1c0872341456e8ad83b8a3431864129519f84a6022c0438100a33b28d42238cc8a3370e0432980bb04f546660bf9070a27b1acc370460d82ea40fa305c60b0b3a1832409c17f2279204601a80bc81c711fc27b40e182e60e440f480e30326038407288111016058a071c8171026202c3f980e302c5465e2e386dca32b188412a5193832e46460df8162a31f04a40f381968ee71d2c3b950eda1da06728c6c03700d9462e023806c90eb21d44525189817606da8c3c2b92019461615c8334a2ff07cc8bf5183822a0b128c0c15709f145fe286917d8b0a45ee81787709887030c0608c42a0731f3481c51798dda0bb28bbc43d20c243128bac89f0b0d21e600d813a903b207443c517391ce06628b8c80b102145be2dc83b8a2db239c3b8516b807602f229ac23d1f850cde19b85351092211a8b4c5e300ae0f6a8b3c23b218b036c862516580fa00c48b1c3b922c3025c8afc80510c14576208827aa2b717bc8acc7f110b140b6059902ca2530e5c8945157a05e16128aac1d30205454e324869ca26307b4286812b2262423a8a8c4d31f71453e08a8140a29b167c2d586e0a27f090489f514b8c9609ea8a4c81910a13fd63f38ff4a28f1f7c3249002a28b1edc8785143911a227c2c45141842244fe15e802482f705ec0be86e4a27b08ec831513b813e44e60559020a26f05ec0be8024a26b02d413d51338b1244c685d816ca25f2014460512d8dee1f12895c65d085544a63ad834d224f1adc3e2512590a2448e4538588a23305fc88c51218ebe0d3a88fc23b21e2074c831511d8f9a161a88dc23b0f561ebc1a781d321e1446611d90f1222f1edc1a7511582e61d3419b51138c320942888c773221f22bc426510d90ee2092885c589217605aa884c7f11175441e03480ad01fd44161cf90cb02d5440e064842ca2031d842a150ff8c8a16c287ec0ad01420092877d0ef09f543ee325869aa1f3081c55450f58eb643d287bc0cd020543d60c182c306a143ce06790f184763f0a877d00506a143b640b880b02cd239e40d88e6a1d7095c13b50e9819e4172873c04b0431439633180d11f9e04042048870a07340e42c350e38bb20862870c14b02d5437e32c842aa1bb1d2c29a50db87da10f286cc12b032d435e0f68586a1ab033c7e150d3a03a0662868c0cf218d433e8088586a19b170c30450cb901a2142299c1750e9611bc29950c9819e08ec863c6651f8543163378fc2a157176483e509988ca164283bc7f510b9414e3a58532a07b22bc3d450398ee640be45788a0a04b208c44f501f898e04fa023c0470092078a80cc1c5104940562e0908ca0131f342c24ff58c96400a7f8c84106693fb609086bd05953f6e008801b02853e6e45787769f2f024c07f4ea1873642aa74ec03b1fe90b061cc82c091df15bc7ed48ed87463fc2475c1ed203d23a674d8ea091c31f4c81e4145861e051246fc30f2031236e14e8e9c91b315c484c48d3805a414a3a9c7532011232e1cd907691930ab481748c7871e40e21dec3a3077923161d19024906b184c41a48b38ae24052454c3a51165227601a8fec846f080c11b45878ade161a1e4c3a507910f3e1d283ce85df0e4c17743e9874e0fa2175c39305d50ba61c982e884ff0e5413f42bb840a0aea44dc38f1f2d0e7e1c7839e87730e8c1dc485580663e6a1dac3a3076911ee1d4847a87970e941e543cd874a0f3223cc3a908f114c62b885308a6b15c429a442b8aea10aa40ec8551039214e42a8852907f215441f480f90aa203a0e2c8a903892066454881890ef22a443b48499152226a406c8a9101920ce4248832900b212440247ff90921ffa401c89d1005230e46388c490eb231c43a488991a6222241bc8d3106d223e469888e915f238446f489791c2225a443c8e1110d210e4708842904723ac41147f391d61fca446c8eb111921ce4758872908323ac420483991d620e2456c8c311912256461889482f3232c0bc487f919621fa437c8cb10dd224e46d889290fb236c43e482191b220823f5c8d90fd5220e46c88828f5323b43d4482591de1ea2411c8e90f51166e457859a904322b42cd41c59046071240ec8250389204641081c48fe720740e24179902205e2007c7f3001d1fbe3f7800e8fd71fac007481583da15bc2c388a111c220540b9819711be1d343b8889f11d6210416c833486670e44199433587220cd219bc391066d14ce2b8853289c315cc27044e38ae6138a216c57508590f9e1d383e687d70e9c1f543e5874e0f9223ec3a908f916162b785848b0315bc2c045838ade160a7bcc1f91ef1)) (q (ReplayFast.packedGroup 6 0xfa26c2d077077535f629b90849af30e7c6aecc9d0e21353639790469a8f043c355847c9a8b48f44124d398f2234c62e386e2993b214c46b4c89822e12ec0a14c418b3e16ac36d4b3b877622de7f7862c916b41dc23d48658ba201142f6805f08920f32269c5d10d0617b2264c07d07d111c62648daf1a8a11c4308860f24e111c643283990736012c10e85a7188211c46a3802f1aba496c6be80311b1216746a280591a7216d400480071a9a22e441086a50786134c6dd486588e2310469880291a8d166e2118fbd10ca3efa238c4711a8a189c6208001099248e41cb87c303be1ecc6d78d8f24de3624706840f080635e421f8d9d0d2e365491a826b0cf2108c05d8d85191232741ac8b3a88e335146208003099248e41cc839b2406012c10f821d1b5e363c2e784711b12103c2018d9d1b2a183c2118feb07d221bc45a4471a40635142648daf0cf616d41cc839b009608742e785a72472363c10f86271882002400080070066357492785ed1b7622c445b87f10fda217c1e783b509ae494c6d184710b36183c2038d949a8b310426492391b5e363c6da85d11a8a36a4204841524de16e46ca8d9d2406108c10f8fbf0d061fb445885ec9a8b31046da92391b1e13246d787c303be1ecc0e68d470062372c6c44c419a8a41646208da99b12106c6da4c418f861ecc26486270d3241646d4821f1a8a48e40ef839b1b5e363c6c4867b081e100c21f8d9d1b2a108c3078c41193a0a2c92a524d851a0a8c6144d4d8b6a19ec316825904be099c91a8d4ca48319ec133862c9fd716d47f551098ba217b282cd05909921f0c3d9839b1b5e351c6da85b5221235e4308826104ee1a6433d8bb317be18b414b924d117d44262648daf0cf636a410f84c91b5e48e46c7923504b249046ca860f0b6a1744884525f8096463292ac5b50ba219e4884c5ed221218b2926c803248541666a284c924721f0c0ef87b3039a36bc6c78d891a8e372e2068401087e36746ca842314731a7c080868301d228e26d4cd45099248e41cb83990736085410b80430032169412b8daf1b1e35e46c48e0d1a8e01ec6d4840d080236746ca84230c26372a6d4c39707360e6410b85a5042a006412b8d451af2010c2648daf2472363c6c492031c1a34c46d787c303be1ecc0e6926701f61a646d44e0d881e100c20d8d9d1b2a36d430784230102372e454886507d136a61cd822520b135161d984c924723514901821f24be36bc6c783b910b21fc490a870324a9360614d8d5b855e30826a2c3b3099248e492f8daf1b1e34c42e88045044a231443088590ffe1fc402f85ed24ce03ac33d8d9d082a36d2264c3990736419411584c91b0249346ae4a118d6241ba264ca110d820e641cd85d9043a010c0089065043e08ac11687b30f7e34c46c08d451b12132439e8da90e1205845654d459a6216fc93783b910c21ffc02f926701d6104c6ce4a11942210641cc839b20ca08b40ef81cd01f608ac2ec821d00222844264801b1b9649b46a28e0d1ab6058407289cea4db006c008926c9b97372c936c4d3028128466c4839907364194116926f0bb2087400d80430022087c6988dbb1422499c02f87ff10c249b41db4a1187320e6c7d78d7d0bb2087400d801114221d0c6c24a1187320e6c832822d1a6248e46c7822b1b020e5c3e181df039a0e74209843f1b3a040c0758a1114320cc421192719af249046ca526f805a34c2936c493028149ae62f830f193149a63958602a49b0b449268d7ca4cf03946a35265805a0eec813805ea4c70c3c1908bb8a4c30cc45e45235872e0e641cd8251246a093a92fcdaf0b72362292ec1b30279496e1cb8399022a0b3292cc14b2376495e7e98166a4ab0e6455483291b0101860228060a4a7045c260906ea4a3004400d8140a49f1b043e187b30f7e480c11486991b021cec33d870719dd49361cb83990736492e16382c50b4e492600d821ca48f095c13a5245810e095a921c07b012d34e691c83990736173c2e8821d009634e2920c397073648fe311808f04ad448e30983e8907b448c41e523d8aea03240e2523b93960c2c4e6523987320e6c91bc5e300ae087291ac5a500320872919c5d1079148c633c862ca45f01341ed522d8b161482915c83d101a059a914c6b10db5489e09086bd059948962c58528a4472f841848bc4a2270e5c1cd9112a443119c080521f8b6a3fea90ec1b1027d486e00f8140a2a300fc8a846e18b861b827cec1b11f3948663c886dea42f174402283cea42b174482d507389ca41ca909c4e52423175c1ed520f8d56043c23d520d822e05028a8c5cb22a1482e2699209807e3ee2903c5cb078548161cc8326a4070e641cd9201809608528f0c50923c147fe1b588c6a3fb0e443a68822a313072c0e99188a3f70d7c1b58c7aa3f320e442551f7a3ee47e46628449146147e62258445145147de5198cc7088e33a28fac5a707b2121c27d51f38fc6180434c51278d76449a29ac025214a14d28f8cfc3047e082c2d851ef83fe11a43f38590a3db07442a1512b819244aa8f5c7ad0f761a628bec7cd22f947a63f2873ca3cf032c0668024a3cb0df483151158dda0534177423586f208d488a51e386f20d945e651e182961ba427051df907621128eed02f0eed476e70f82251dd520fe41f88aaa3b312cc27d500f810e403a664ccc919dd) (ReplayFast.packedGroup 6 0x18469d8d8d091616e401983bb10b21fc443087ff10ae220c3f685770af6041c0ae8d3f09b204340628cda820f1fb4019848b0b72031c69d8d41044a3ef44328df8818b07cc1e289bd0ada1ef48ea815d0a0e17ac69f8d25079211ec32c84450fae1a9c354882322e901860638d3b0bca363424585b900660eec43087ff100e215c3d885770af61ef42bc857d15862b1455f8ac7122a16640308107021a042c6ff8dc1237a1acc6ca874080c30f1c1d28135018a1fac0f6817507c6136c6a0822500c1136e2b684db09b234ac7ec85309aef1acc36e4b9197222e542228b96818f13140634d6b8fa6474a6b2cd7f05aa361a69ec23b23c9122e2458d3d1b1a129c6df4d3d9a7a124c9298da69a7b122c249849d09324a72245c493091616842e5907b1b7e127c6d3448b892615ec2bc848b0926369c24c80c71b59122e955848a9a7715ec2be8d64998f04540a14c0180223ee2529c01b0591291601c92a4947708a483e4a39807606c409d49bd8af615f46b549ab810e094a4cfc007083a352a260c4c1249d22ee02591b6916f0bc41634803836604fa318c3130b37059c23bd0cb073d001e003928508ee1004318859b1af518c60188d8c8b370fec6d084011b6636348b78861100a03a412e92428b3312e492944779b72001c6d992851af6184413085b507fe363401883b910b622f41fc92311b4111d68ac905a87d721844029242874f191c1c64009822a04ea003ca39074e00c445b8db30f821ec434c8631005200c46b68db9000e37ac6ea8d3f250e102c6f0859b1bed001e04981e1039e001c2678803081604042cc8df8800f16d401880090006001c2bd8dd11b9e183c33d82671ff622e4431882107d61a8c23b84751bb6134468048038b6a00a400085770af6366469a860f0cf6099c9438ffb1b26174426c88bb1a29166633c80e90af615e452243a7874e16646dc4631898e031a2ccc5990d8228e40498db30f821ec42bb87bd0af218c492082631b0e06cc3cb856b098e1ce440181e10aee073c2be8411020228ec6d046319472105c2cc8d8d1b6616dc6b68da71b32126c03e8411077618c46d0480388221a7a2ccca39074e36e44cf8db3116e200c2cc8df4933f098c6df92811b0d200e40188b7882e3632401c07d1b6616e42cc84111bf60ee4318c0e922c116662dc8cc71aed0ea62dc80e522c50e9e51c8db30f821ec43138699074e0ea424984cf09a237d46ed867b04ce41621d4cd6d1b32166433d83a88b33183c2da85770afa099c7fd88bf1006383406f80e908d637da1d4c627012615ec2bc8dbf04ce4a0413d8bf9180211bc60243a794720ea41338d991b6616d46b68599074e189c6b6840b14a50e9e307807d074e1f043d886270d3236cc2da857b077237546e786a30cf63fec45c886310420fac4cf846f13551666307807d0aee15e4430885b100a18c21d4cdb31472124c26784c70b32099c1d445998b6a165c2cc860f1ba237bc33d90490e0a4a6442c43a99472133c2498db30b6a35b44de8deb1ba20ea433d88b7209126f63de86c10f6228e42638739099e124c3e086270d3236cc6b683a71a7616d46ea8dcf1bae1a8c3828ffb0cf622e44de88209a7719ec82c4a539b6616d43e087b11b421a5c7fc8d3d1a7622e44318da3084629369438d928c6322f404d8631031e1d942b54a45948a294c2378a4c9a7b01f42da8ff9225e3ff269dc5b50aee15ec69d8d3f1a7a01f430786791ff222e445f88631006368c1f58e0d088e34142378d14a50306cc2bb857909a24a02920c7030e0a4a346d6515f8c3209526bbc5770af21e44268856b031e026c03e8d989adb12ec9274d6b8ba235968548d929a731acc2688d38998f457c1dc4a399ad64ab46638d6d084635b40498db30f8207843d881cf0afa28e2663ccc71aca00c46d985b90772216c45e84111aee183c9204cc78816331a45dc8b911761fb43f883cf0a0a17aa663cdb30f821ec42be8d6d0846105c6bb86970cf2331a956c57d0af642a46b352ab802a3ee2954c5770af633ac8de8cde903b20742154dcf8af615f42e890a91b9d3ef602285d10b7215dc2be8fbd01be4992953c037254b08a492d52a38aee15ec29352a18b923ee294fc57b19994a760638dd6a537186432a52998fe217aa94bc6b3252b04541654fe78d663f9a949c5770af64a4666d844519b94a3e355847aa51b131c83f528ba17a1612944c4bd24a54a1e2bd857d24714a162bc857d2507023c31183f6a5031e542b5527f8d660b2a93eccc919d5031e2bb857b0a41031606280c70fd549ee2b18569027d49e6887876ea4ef15ec2bc9028a4eb191c34c489391262162939c5770afa15ec5168cdb088e3302938c4670d3d0ef61de915f1c1949be0fc87db0e960dac8ff926da21e1dc282ac7030aee15ec2889054a4cf00dc92dc04b00dd49563398654a49f15ec2bc924ea4a71ac483d524f822e122a814c3b1205148e602683d6a3af1f343bb50598c1e2cee2de8b3aa08f15bc36188e11fd742443884b2ba3ae2caa7dfc7e30e813ef62dc846b0ce60ed42f6d1590bd93eee2ec8d9c9c3b387416c8e189c1b01f404b4dcb8e6a1f126ddc5291b5e1f8c3e241818302150a6d7c5290de614826d1c07d1b4536a62e880450799368e30783e89b3b0bc410d4d9585e20b226c7c6ff2385362603e860f1f76))) (q (q (ReplayFast.packedGroup 6 0x36a62cf859d045238b46f088571f821fb485c8671084210c46d48f16a17309f414188351d91426e77f90958cf62fba1d4c3a92107104c7a0cf4120e709941318e609e83394c1338efe9b3b167c2ce907297030a945c0837915c92f3e42f900c8753104c17e87b70f5e42e47a087990ac61b4c2e583f90ad215741d482250bd219ec5a6cbf9181e2bf460487d3210517a62cf859d1c5a012c8738d9d05063d1476c8ec906622f342f48bce87532d6433d8e61169a3c347908e2d00fa0ea27a0c5a10b3e167484d8225223219ec84a8f40a233167c2ce8e2d0096439c6ce82831e8a3b647648f4106620aac5e4509b8826167c2ce8b590cf639845a68e2d01ca279422d8671050a03ec0fd909a969b167c2ce804b21ce36741418f451db23b241988b4ca1cb07ec07d50b988261674415ceff1ca619ec5ac82251c42439c13e82831d7a184403d882b243d426e5ae8ae106e22d3a84acf4514a70bc45298d9c9c870aac5e94e3185522f7a035c06b1dee38c41328f269c6338c47215083a2622a3283dcc1106d62f7a721c22901fe389c7938e5b01ca19ec4fd4e319dee024c72182291e4e389c33d8c110ed63ca42e584071e0a3c6c6f0860f10b622f490f406b80d638c279fc76b182138c62cf859d1c623cfc839c283043200641294e318b3e1edc3d79073044a3bdc8418f451c621e642e5841f1e4e3b4c830867b20f63b0a841c7b70f821ebc1788fbd1c4d3d163db834b069a0a0c719c08d04a538c62cf8e3121063bdc719828304a138ce719867b1e8330445e6835b17bd38ce7a28f41066238cc5e6508396b22d745a6867b1eda0d6c5a7406b8126390c0355073a1062d62721c7b70f5e1e642b186d30ad215742a88f271dee19ec1328afd180a2fe46078c0902ea1f4c09988ea80d7167c2ce87b700d6085c10c82f10032094c79f834b20e62eac14a8bee80d716743db87c10f5e0a0c142806b06960d3c8d482f11b3a071c0428fbd0022040c05e406b85063cfc839822500d600d4713406b85063cfc839822500d63bdc72190838cf63c9a721cafd23c63042719c67b055649847a2406b9c620a0c79f80b300d63bda718c5a10b3a0bc46ce801b059901ae0358e311c8638cc33d907b86622f32839d05b20e53cfe79f826504b63d0279fcf6d04be3cfa839cae116b22d745a6867b06ca3db282dc0b321362df44f482a7169d0ea601883a8a0ab16e48ad50498a124962823d05723e140b60f9913299fb1edc67e42c18b5e0b02476c5bd11d9403601883b89b8b1f246e24ffda3963cd27fdc7cb23893fe63e6917e9fb3119c872481586be20527ded203210539be2508dda9a9f174c6a748b5a12a22d2083c505020d39062dc90b89c1700c41dd4e03872a48f26ffc511236923861bd911891bf15bc47042618fa6237a03dc26100f512ce37f84b28a2b116c28a4dfb896a41ca409c37d102537e60f6911c87470e8c8244835840620d244dc7db113537de13791a29beb071c0e981009bdf03a40758e109bd70e141c6817f06a137862dc88c4846f476c1118e2a80f701ec30882369bb716fc1dd4dd79f8a050a6eac0370281374637f91809b9f170c39590969b93174c2ea87c49b8b142c8234dc38dd60bb26e0c08701063f0a43ac58710ea10b26bdc7bb0f6e1afc8494d55803605448fa4d538c360fda6a7c6150b8216c26a0c5db07b134fe02881e29a4b3494695c0eb01d2385a692ce4101ca39ba68bce8105aa3b5267bc1fb019a078a664c2a7055e2f4a596d12705952c862be80d103c52b760f8816695b30eb42f187508967470c0ab84b309f1247648e85b0938b07ac0fa81f11389267e38191c68217141408549158ade15cc68b48d391a604cc0948ab291a7299c0988b20916b2b6456e8ad90a06345a432c6670b61201e3db88708e17021c12a46a98fba1ce2353c17306ba1f4c0f685851146227c45088d11082406c38b900d05b2065a298c1ff08d2040228ac1fb2059122e0ba848a898307b40cb448b83da06621e4c1e1039e4882085c7d32375041e3e981f322864782063c2d91afd018669d85e5018e0184083810b1aaa001c24587c10f6215f42f284cd07fe105c2058def1c161a5c1e48df88217041c03092891a761f043d8857d0bca042c6a98007099a0ffc20b840b091637ac70186971bee0f26211867919ed042e03085cb241634ec03084d90af6358424584cd1999041e20c8061818e36b408585e500c2358426080c7133e36342f280071ac234ec1d28107254e35fc6d383c909b21aac08784951169136e26c920e879334d46d3849511a5042e2f280611ac213040638d3b133e001c7d782f1020f1ef42f287b10e8236b408392a90e16104c6a741078f821ec42bb857b0afa179434b81070e16337c6758cc909b237da083c7c10f62179434b857b1b8a37246e184d90cf23372030cd8d00c2136c0839277091616e401983bb10ba225469d83c5021649dc2bb87bd0791041e69d84db1b1a122c2dc80330776215c44181071afd136e0638dac87934754563410b8a2a369a083c10b0b32369c26c928e80c301840258d8d0916031c69d85b900660eec42c87f10af615e408386b1092200546d6905500de087c90a4135809601b2083c0c71b5a34ec08384d91b4d041e24581070af615940948b2c820f15dc2bd80c5999a141c66840618b32) (ReplayFast.packedGroup 6 0x3c528f8c72f065917be79a8e2d0d0208948f885ef23f319bc44245ef9c5a3cd41a9859f0b66167433882070412350478b804517a62eec19485d105fa1c0c2f78a85116207c43f6839f079e213c41d9114a3eb27bc78b51f19e6a38b41128b50999333244fa51e58cf63c928d1cbf117a60a6418591cb17550ef633e85c51dbe170c777821f0b66387c5f883bd0cde08248d1906709423b8466491e3808a49921dec67f1dca167c2d9859d0ce20ef421880df13de3b828d1c5e523961bac38a91a317a547865f8832117a547568e791f9073d472e1038bbaa38b3bb433d8eeaa387390c5a851bd88ca40ca8dbc4651cd307fc2cf859d206639a28dac1ff2131468e46688d71072214c17781bb073d460619f82549e9307c47a4517f85562a0a8bac305062a2ee28b7c1fb1e3d45960949159a17a1622876ca83055e271a841c13102cd2d26841829905562d22841cb4f052a2ea2835c167202306fc0c94f498a222ff278fcf1f1e7f076407d4e69820603443384e399ef2404444d4bfd8fb6449444d4bcfa0d6017a4f7c04520b522fe71c80e51cd11d9e15789fc835b0a0c3db87c10f5e1eec1c2838d02fe06b43b38ea0914b2ff43628bfa910b2eac14c8bd2906b04a43b4c1e721d91d9e4428350877b0ef414d829913e50ef65d482af13dd0276059838c80d7167c41a90830f5e01ac41a809d0f6e0ef45ef8767073a3bac2e187991e7e3bba3b3c7af17be1edc77e85c30f3230443b38b590bfe3d2460747679dba0c445ef43bd8f5e02743db83bd0ece170c3cc8bf30b861dac8ac8eee8ecf0ef404e8eeb073a19fc792859f0b66167420584131e16397c3b3827d053619c422d89f28ecf2ea41418ec700f62f3c41643bd8f5e02743db8efd1dba170c3cc83bd0ed22f8c2ff8766877b171477885c31e020ef42ff88a50cfe3bdc14c82af117e104c729803107f2119477a8e0d100a21841d18493094214a477d43bd877a3c028adc31b15051d9e18a8c12813b02742e18efd04ca1d9c5ef85c31dfa0dac60883690ad22bf2898c13115f11d9e3b3809c9e3f167c2ce87c3213603ec59080cf0ce11d9e89882290b863bf433f8f2504ca172c78585b31c5600b420983f91cbe3c7c0728766a263170c77e82650b8619fc79285cb1e1616cc8ad841307f2397c8b28f1e8ecf3834402886120191a1e07289f4813b1edc3d787990ece1a1c3b5809ca0f71bac38a409d84ca1edc3d7879917e5026604e800301311a1e343822b1e6d1a1e132907b04ca1a1a415c36b17a51d9e3db87af0f32167c77e8f010ece097c415505b805a416a602c04d20cd27de151829f16f91d9e1158766917f27f44f786c30cde27dc459c55708d51d9e3b38c110ed32d741558be28ecf171417e87690ece45bc5ac8bdf05520a444fd8bb3019e22cc22184651812226c0fc90ce91673bc445f80ff083e040402c83df03ca07ec0ff839f151a2bf46048851226221245fc88b30a9a301245fc5b30126101c0598ef515fa183c0f5862d073e22fc428885f10323f840ce516f8b8a3bc41dec67f1dee456c364841307f2394c77a8031077927968ad89f3055627928adc2ad055e2d3a82dc05f204e23127a2d0910b1136a606781fb016603ea461cc110d8a303a41ac06b1dfe230c41a8eed1b3b0b7479c4b8186462a0a461c5c31e6920d6035883504563cd2452c6c517c120d63db87af0f323bfc41a8da91e820a8482d8b80906b1edc3d787991dfe41ec77f868797a60aac1b58b5c88072294461868680d720d4035840304be09942cf882b90563d025a6cb4d062a0c4c56f4b4d99720c6c55c44038cf617945ef915b22de3b74201823100b20dac5a68c1088072f7c8b78edd1b3a3d14201516f86262a328b1c2971765456e33d87af17be17943db87bb0f321cec6088c0f1e920e743b58eee9e931b1418a8f48906b167c8ad88351dfd2e861ba8c9a96ff2e841528b7ea2b701ac77f8eed22b30e745e9514397a60dac5f95133850619c25e8d13306d60d545e8513397920d7c5f15119819e07ec0814f458f6e46a457e836917bd2f362d0859f0b3a1edc7a282f10592006c0c1821d05060d3a201c4031799426e0e381d301f5221608c82c888070d545ef43a983f606da035c59f00d60ea4201888521073d04132825f105720ac75e4a4588323bc2442c68317dd100e2cf8eff080620d612d8f411d9220ae043828304a517a602683d888071a0c3db87af0806172c1df87991e722fe43648c1088071a0c77f821f05fa17942d985cd1e1a41ec2b48b4d118a2bf4075886106d220cc15a43a980d61a0c3db87af0752100c1328b59044a17a42e5879918221dac5228e2e8bd3099434182fd0bca44ca201c40304be367475e44038d0616745ac82251c4220ac6ce90e71d7a09f4308921f117222fc7e0885f110a20d477a8403206e3bc21d4c6831dfe0ea412d8d9d1d910ea677f87b70f5e2d6411291190bd21b4c3cc406b80d6420c1d44da986ea0d9c65d462f8cde35021d4c3a90bca426c6d4867b0c5d44ce2e6907b169b158c36985690aba2d32460c0310bdb17b41dc462f843e0bf420585cd20f61d942b186d30ad215742a8862f17f2303c57e8c09180a23043e9836903da04cc28588df02ea20cc45188eb056a202c072816d151936a61fc840b1e4236a4786511d88b619c285cc4311a81)) (q (ReplayFast.packedGroup 6 0x1044035513b8b4644ea918c36915e12ece97f806b0b820a1411882fd0b8e1ebc3dd8e69020607ec5d9873909fa2f4c5f691f915ee458e1b48f0a97674bfc142810303ca39a41038bd317da2a145dd91f917e21f6441ed1cf0a2220f25acd16317bd2d265ac923116922f7c1488bb2a5ff493497ec88517dd4bee5418a7f05322a3297cd2f715910a3e97c828f054a2a5297ccab905162a7297bc2a5155d34062838d00a5eb0114979cbcf22114bc67e2815898cb0d0c0f14c63a05a442c0a381490296319409884f90a32318a977c51119314bb61528445251a19bc64644038fae100c2c452eb8a1a14445fd5171a2e2059a23bc1f102520da423b8168a5d3432c0b452e7823a078a7cdcf9b10993f5637581491fa93f4e7e9816aa5cb14a423f8526a5c70da471c52e185322ec28fccbed088a47e45f252df8316060c24752dd8a221f4c0b58fd30e214b4e4ff92d2a5b7131c40152d9803601b296bd23d19914b5691e92d399922fba968c20706514b3e41c82ee8677047419d52cd83d60dc446352cba3862fba964c89710992d669188b4916b106e68fa81b8a58f07fc2328100a2df1cdc8b752c582ea45cc3b952c38252058a960c55d18214afe2ae838ca56f1cdc30541b9a3862d620cdc19b037206720b6c71711aa20340b4c16d037605a2959c133213d40760f48df91a36228c45080e51016406c8c94e31837e065a68dcdf9203a06724fdc4131d4d279646d89e516b238c44fd4c798f9a2052317d2bb00ae18ba1decd1f15be141c68d406b877a01ac63c8e2e9a1732641528cee886314a429384af09f501ae9598431045a10c403580f525660ef4685867d249a081c1419289017b325c6398309159101ae03580bd08614a3e15282a714494a26776825f1d7549860c186e4a4833b2c16c8e74a4771f548824f0d9e1a0c6c91d4f0d941e0c0c4ec4c7985064932553cc7906360c145534c7998f20c0c56f49f79e520b7c73e44319a160ef4959821f04624904926859d086217142d98283250a3c344fb8045247a037c82d52418b8a167c9309289249a087c2d9859d0cde082414183d9250a3c344f789f693ff490415282a7051e27fa7aacf611eae19ec7aa4e6186462ae25bfcb7f053a0a8465c4e2f9c5e39828c5c4650a4d342e6858229256544160f891049e33149c2ab85249da30efc2e64e7b9e3239ec16c8ed09e1b4adc78649f79d82097c78b489d93ee3c3205ecfe3006a02f47f187c30f8200d444e918a93ef099c72a48db93ee236c94752bd9e4e099c72d52b784be3afa926d24d251b0a941478c209a170ef49468d0aa54b1544649528d845647d2918d231051e0a845b051f5a55e4ada88eccdd19d2141c5644f1f85422dd2685d2a5077a01ac78f92b282f305e456f8d0b0a1a347a78fd11d249a4af42ce928d0862447410f80df0b660a0c94e91f50f763c7c0e481ff159213e495f8ce8a3eb4a1420791f504be3afc4f78ec0a57b13f49468443223a0bf41a9846519d23c2c64b528da23a0bf41a992bd249a39a43dd866f019e082494681031a8233a40e484f915924afe2838cdca57b447417e835309fa4a367348ce91c72325a88ec67d0b3e167488e859d0cfa10c410f80df0b664a3295ac18b06a147d620791f4a5674acc1de92b525662e2a918d23116fa0a2c5b452bb80ae086295cc29d17154ade5c592b5853a325a959d2af07794ac68138064a55f0a841528b74a55b2b24955ccef0a2233a2952c3bd254a47f451952a98a22275a944c0eb25120a0c94252a5877a0a8c8fe8c96a53b3cc412f8ec4a5333cbc33d8f30a51b0a0c9429299081e4a348fad1f51e194a667fe867b1cc33b2412e8e60a51f0a9c4f5528d8cf6097c76352899bde03ac4d592859c5a097c70d4e2f84ce097c7264e1d9c3a38ba930cf2724b2099c14189ab1cb547563ea81f123a94966793825f1d8548f68fe923ca4a70e7c64e8714a3fb0a9c1528a169fd71b1c098850f1d6905e60bc8adb0a162b3a0bcc5110a1e3412096c6c51fd61622084c6eb1b89016e36287c9018615d40f7871111aa23344068877038a47f4411816702d610ac084807f0e9604a4096805b02f2003a927c05509da0f6a19dc33b059546ce6ff91b2a49b325c1458c38a3a71f6c8e9521583e64852920d24d14460a2c50152158a221bac0a487d3242948f651982a3192d48c614e8289185127de4fb88db13d948562c488a31f1f202c41d88d11b86059c16c87109d4f3aa47534d07933e341a7c6cf8d0cf63e3a75bc5630a513aa6341867f1d6d3a9e754867b1d4d482e0fd80b31e3d479609886c705c947163e486c50e21468e0748e5ca2eb1444604516f8e5e173278ace5b01ca389a2f7c7d303e614442c443bd97de17bc1de8f15045a470a1dec06b0bde3c541a991c30bfe468c1de4bc5a2ea2f1417f8be0877b17fc1de8eec9e6b0c4c5a74f15a38a38ae5e98313150902f60d180bc8cfb19f433f91e48cfb3cd43418f268bdf17bc11591c2835b16841c681ad22dd17be03585ef0452470a2f7ccc90bde19ec715867d23853c2e0fc8bfc8cfb19ec33e80df06a62f4c14c8bab040e3c2c2e58f3717762f4c17e87af0f762a1419481f102921ce41cf84fd109e202c41d816705b20ba2785c67b0b663c5478544318862015c1ec4f15843e19ec5e98299175619bc1048d4113de) (q (ReplayFast.packedGroup 6 0x3f728dac51726b542ee3dd888ca1331f24361871099930c845ef46ed8dda19945f7490d8256160c85d81648ddb1bb42ab86ed0f5e243427e91b51991243654286ed199207fc3d7890d21312b765e98bf31776052456e490d8dda4d8c4864dd78f861f046eb53658626166a9b1c51b17a62fa42ae814b17e62b761898adca6c30dac965c37715e92436376855700d64b2c3768cc926c207fc06787af08ca4b1c2c89033014624349afd35f0a494d86332866d00d64b2c3768cc90c0607fc06787af08ca43e4963855f0b2240cc05180af0a4a4d7c0118929129a04f40958ea6a6bf19bc3dd90571aaa1b928fccbf1150a143c5f3459b83e2166a8b1c1310d8e495a4a7c2ff22c5223628c935a901305240f9830322c91bb64a78bec8b3704a41b4859a89c31bb40a487b70f7620244058839111a213c17684e1235a0adc2368c0d0d9a1afa4a7ca85129e4d4c8fc494f8cd219b4337806b0f7647e427e894f0a1a16c45f3935b89024d6627b84f302aa0f628fcd35926ba47e49ad535d86262f4a9adc1f3179a22ac42987d7177605248ac8bd3235a04a40988bf315ee159c5f3526387620eb42795223a4c6488a9acc20725954d5e1aa8bcaa6ab0ec435e85b0a6a7141c5f4535197da11145f2534f8e2e4bac5435341806a01ba447c6ed029a1edc3dd888f10764d029a6c2bf06994d2e1708f32a6930b6476a50bd8a1a07cc09590bd211d4b2e33292ca820f14340a581072376127c8ac53478d621ce24a9c4810a51253e1d883ad12a613cc283894ea68b44c4543813314c54d0e7da84f8a68313848bc846d056e1afa38bc50f0a162a2a389c7170f3a1c4a99fc7950dbd4cf619c82c4846f08dc11091da985730ac616533b976a0a2c9994bb598420a3450b49fd93fa0a5c5da533997560a5c4fa4bb1976227e299bc64326594cd606e81e2a66728041518c20914b1b1c45253319146228446888af0e221e8482f51b789f246dc279532f8116094a996c4670d354c8e2a181d109f52ba60988ae8a6371d2c0ba93158ee2239c0cb4c2b98561b0c6114843a07a1dca40fc843103d01ae98d932300d64c54035866505114cae1b78321118d470e46888af23853d261908f48a3871b148e1532990760bb2144d329053a0a24610532996c20a2c5ba4add97ce04c456e91aca62b17f498a532786d638e27cdc7c9235a0dac3628f9aa2b70c548ad5325896213ea991d32300d617f498d9314a64701ac332932196a22f4c1488baaa6374c6c233806aa17f439c85f53138bfa4c4a98fc1f31b8a1b0c3d08ff8a6374c6c03589f50cca4c7a4e4c9c90516273298fca170516280298ec40b0b994c6e035866526364c725d6cbd5052e2eb298ecbd3052e2eaa98dc2a3051a30825dbcbb7052e2f8a415cbb114fe0c6c4158f4917a529fe53f829715052ec65ee82971761495e92b8710a61704a498553198a224c5e3e98588a62b190c34d53138c86118c34d5311a17a160a987ca01051227aa986c12906ee37e445188a11016406c0b281bf09814c2e1bb8d1aa3af079c3e4851122af455c8eb53058fa61b148eecdf906ee477296bc12902622cf2898c12922614ae60f985891142406c0949159205a06fc0728192a13b42742c3523ba4161a0c76bce831dae3cda905cf291cfa0b6476951c38ede1e8438851c19ca2097475d4ed785b23b5a631c1490fa246e48e08683101a235483d406b80d6318c63bd1f517dd06b60d68ab880d7318c0358ac8835b0a8c4eb406ba386318c0d6806b24160a8c63b92b92476470c035859f0b3a19c471389fea57317042e387bb0f5e1ce427e873b05fa0c9402c8ce918e61f6c1b38149220931de8e1920b05460a2c631806b18ee30e4955923ba3fa28ca89dc50f19a531de90591c30546318c519806b2572033c87c92b92386482c63181ad18ee33bc19082291dd131de067806700b214a4293820719de1f0c1908c7718e605248dc923b08860db489d8b3298ef0c8463b814924760dbc1b68d210ace2d0a95cd20b23860a2c6318c38a417318c64b51c398c62fba78fc3711c71318e78f82a518c6470a78fcc631e3e470a89dc1fb22760402201c44503e6100a631d2d718c601ac2cf859d1c4e19c48fec0cf21f146de0a8848ea1f310749634e2783fe034422f841d0201318e71382a518c64bb464a4c639c4e0a9464a81ad1c4e0a9402c806b0b82171c2ce87af0f761f5c87c873b064a1ce417e84fd251a19bc2f48c63155d43e6152924d21f22abc3eb82a500b24bbc8858149040e317a87cd0f92499389e8fc806b0b8e17040d687af0f76389c114873aa19f05248854e2797e206b44428bed00b22a148dc91ca835b389c86781ad2572433c5f748eb837e23aa713d0cf035a47d45ef47fb9e4a089471347ef80be1fec3f750cf835a47d48e150cb86ce3c2a734c7db219e226a5d9c7d3107906b65d9923d00d6170497f823105fa081c5d981ad260a171c3dd87af0e7213f464b84111cd2482c5648c7319d22ccc0a483670252226c56ed0cb15b906b65d981ad23f920f60f9883c979b1f5c2c448158292059a0d6c06b0b8208c45d992ff040e19340d68bcd236e1934152866f241632546468b1f18f6326c3eb844510294c260f38b1e97672ecc5f75307a59e20225d9cbb319914c1697f806b0b824c0e1039301865208c25d9cbef1766) (ReplayFast.packedGroup 6 0xde43158e311969059e035807f09560a841528e3302ce033c332936f1d2a2ca4654812b26c60e545ed4e9580d619949b7807f0c560a941c688d3027e0dd474a4167996a2c8c5bd8cb71946079c1bc850f02561b0c7fd88e311ca202c40c8197037e059c187820718cd38ce035866526de01fc15382a5251e279451389db0c560de4718c38d06364b447a34dd7809205625edc4651d4d2f663e481e70a1e04ac3618af2977f1d2c81e4a518a9a2942255c4ab0cca2b242558adda5ee01fa4a9c445157d12ae255866519de12ac03f82a5193115864a984fa895701fc2b08add0cca31cc2558c9695bb081c33291f500fd158603f92ed054a2b742b08c5e95bb01fc10392ae928b052c64848998d621b442949358911f199491e807e907b097c75e4817a3923bb2376c7b70f5e10743cc45618fae20f2299d0bd037e1386095909e89570c3c28881f30fa612ac1b3884f113512ae0a486eb1f1d041e4be82a5137d01fe08384ab00fe417c7198bed00d6041c2558dd700fe1804330865f0f5e1eec2708f6f0e75138625586610cc6375c083807f00d6180417e83251c6242ec3dd87af0d9e1ce427e8bd30d9e2eec5f4888f11463de203fc06b020e12ac6eb86010f5e1eec03f905f09c21d0439d8e310b5e1acc35885610a6614822b0c4690d36157c87c841d1fa2074c0ec80cb01fe048c37245338c021bb2270ca8509c213f48f78bec89c3180417e83251c621bb45f384e123de1cbc29981f115ba2eec5f485610a92223c57b8beb102e18361b4860c8a672ee45ec888f0abe15742a3889915ea2f8c2998bda89c32efc5ee8bc117fe07c409884e102cd1bb6330866317da1ebc3dd851b268e4d6203fc06b0dda041c2558dd720be2a1432f86630cc225142bf86010f761ebc3a0852117562f9c27e935d00fd2eae3dd820d1fd2055c6a0935509f525165f38945128f14345424945950a0bf41928be700ff2f4c300807f08861a6c993864717e501fe3ed80df043e198c32b81f317ca2eac4a389451776052403f4e318cc2197c718505f8dda0d2a7b7c6cf1c6138ce28e91ee9c6325242d84dd78dda4c826aec7cd26f504be3c986e2824f158c290407f8a1a15bc2c491592216227c093812f00fd33262e9860697ab07ac1b4839e976f121435f4bb183ee111c2c44ba583d60dc44638c9d2131041e542810717e10d2e99c8bd2820f041c2af834a93fb169c2d586708697041c2ab834a914b04a41b4888583ce22121a5c1070aba0d2a442cba5073d0d2e08388850cc2197c376806b0f6e456c1c6813f22621b7c4528e971d262f44194834b26c227f2442c88517be2bf46648bf90a1e4b045d3c12b03e20dc44638ba5909e214440588191c612be68da909291cf05d43a5819711ce417a579c1490dd6495a083ca85020e2fc24a1c1c909ed041e5d2810717ba250c2b48afa92870c843ea856303e20da41cf885110321c5c5fb859b037e40fa083cba50ad2041a255c88517dd041e5d2810722b6250c25585630fa614440f9913115f248c40a4928a89571f4c57a85630955250e8ad85110fa62214376806b12862e9c5d68af306a6197c3db834b21260da44944bad8a2238e2579c36906aa2bca57cd1310a2207cc7a4889b0886213c428880b106e20640b38169037e016407f80930326479457c4ba7a5c62bf24a1c7b717be250c57a865f212604a49b5835306ba0d2c5e44ba597da456c5d28565174d2ea617d815304312e9e5f9851103e62e9c78f8af686970afc1a58e3306992e9e3e9936915e92e965d292230a220ca436f88a517512e964428ba5020e1bb40358ba6975314a47af4ba78f6e197c5d381fb114a1b7c8ad86610a222ea41a9838502fe2eb45f189fd1e920afc221919f06a12eb698f8be69753440c5e885291edd2e9e45286df0a2204fc89885291d692e965ef8c1117f20c841b5931e96b31f349ba4aef83b2040a53fc1d9020127f64aa85b092a7254c27c482b88ce03fa083c10713e91fce19091ad0d8a3572083c6ed105622245d8888516b2198c5d68447020e1fcc5d982971771041e8ad86ed020e222653f89c6905727f45f047f38fa620f45d244ab97ae1fcc5dc41078dda2ec46eb8aef020e1bb42558567176d12ae376888516b2198c5d684471055041e376888516b2198c5d6844700d64d3c08383532205041e376888516b2198c28887d303e6195c98c88a3113e22244688873269e2e9c14b80c117ae2f5409886c7020e10b45ec83c51b1e11b42554ba7974e0d545d4534f83e64c6445188371e9247945eb51038cbe1edc0bf91a9069a094c15f91029baf1bb44428b590cc614443e98dd725d70da45e94aef95ea0a5c577512b890213da881c0212125375e95c844717c91c5e38b8a8f25d6302a38bc717269e2fda3f9c14921791fbe3e481ed26d10e560ff8dd700764b1a03fc39510e60324881912b0fe6011403f87eea6ff0d6c78548858dda22129bec17306ba40fa9bdc1f30a1a04c4945537983f60344059937788b604029bac12926d54dce0f98dc4a6e300ec09d536f8c2a19529b6c61d135542468488712a6d30ddc9b4536b83ce161445188a11016406c718ce3102cd4da63629331a662161244bc8dd0ee11ea62b985330e96225c3d453678abe04fa9b1c5d30c052ebe14c8aee90cb2ebc14c8bd68cd719ac432535b8a52))))) (q (q (q (ReplayFast.packedGroup 6 0x27ba9aec05316113e4e24184f69f1b3e34341867f1f254d6e0fc81ed03e6299a9a7caa91dd14d1e65d837716492c1e9579231160d4d0e2878509199914065608ac30a022b2a99cc61d04ad48c69578b4706ee326a583d1bf23ae48c4583812925ed4cce0ff8590a66337448df532b8b864d8a990c01321d54c3e0fd80b101f5475e8df91d719294bde3eb936aa5db176c1ea4f3f83923cfa960c31315bf4b0456f4feb8f6e1ebc3cc8feb06a64b8e7858c66a46333c464b923115914b4662f829918293fce7f98b26a5832aec14c8a9ea55f44c458f528d955e0a6454b5099820e02d484c810701fe09dc30e928b88b6467a8e3c0571a8146fe8df91c698db052c0a48c6c9f43498c9a149139f4225f418d8912a4631f3c45251e58faa229258ec35506d20dac58e45618ac2149a577c1c915dd15863dd84fb0ac20ec48494b0795962c1c566483184ee09ec1bd82568ffb1ff441851d9956e079c59151d7958e33ac5988cdb0faa47260a5859a9a0f22d48d98d069fd7323c5578feb19310e5629485270f7615841ca84fb09621734849519f8bba19c28b1cffb193145566338c9486eb0dd46594c6798ce33a289dc7d50fb233ba898cb3305322c12881ccd3053230c285dc0b501fd06761b48bd52292067284cd099020d427e13c834d04ad426605a882a9a3707b468d505f98760a646774ffb853230ea7fcc5c126c53fce587829916893a5674a8b429f2f1f0c3db87c10f5e37249b1859f0ce13a5614c8b0a9bff2c7c64d87ef192935ae1b48b36996316f482d419383d60da45ea914903252c6e1b4835516352d1e5a3829916230da41b58b10968f0da41b58b4696131f0c3db87c10f5e2c22654cd1f196a0a6462a4c67853230da622c97906d224c2616c0850106078a255c7c30f8212ac9978ff2985701441ec428d9d2a0a349874c2588ca03fa60dc61d04a52ca604681e2961341e410e437599761fbc592410780fe0dd40838aaf05162a5a583c7ef14d12b760e3915486eb0dd403f8107249929fe66a86c919e50e568ec852686eb0dd403f8395051632624ebc02321ea424a270cdff19d50dd61ba856906ea158c27049399dee096c76144e1827e01fc1ca828b11a60dd42ae89d70a523a021bac07f072a0a2c270893906ea15945944375927201fc1ca828b09c215941ba499f8a22267a1bac557164614440f9837506362dfa49cc07f072a0a2c64d807f072a0a2c53f855f06ea24e253fc07f072a0a2c4eb86c51ad5275e288850f194525ee2118c8c89c313842ab818f00fe0e54145837312f632a40958ca9071a1b7c09f86c71d2d25ee03f83950516063c1b98939871a1b7c469813f0d8a3a5a299c30f17b1138603f839505160dcc0f384e1127232dc09488e70a9a32c2270cffb08ce079c03f8395051601ac2708cb712f6328c3e486c3212604ac98d8cb106362f648248c67195a12149ad44e180fe0a2c28884e119520c6c3f744e18a221f4c0f3812b211e138445188a1037e202c80d816513ae06721cac395020e14cc61c49d780b23e5a447c12b0f9a14349b54395820e30ec4478107072a15a45824395911e15740838c3700fe14441ca832106da38e21cac56318461f4c03f831b0729223e083888f1875255e0e48a7e911f223c083807f12ae157c2ab854716222c0c5838b090f9207c41b7932b0d861d2c9364957820e275c4ab8c3c93af041c61b4957911e041c03f851112ae275c190836f1c71275e2b28b0292af223c7fd810700fe01ac4ab832106de4c7c618495788ce197c3db89571856308c581909303f602cc8cf8df5020203fc06589d7183646a487a835106a61b9415f8301263d275e3a683631ff1223e7fd810700fe2b7482f91ef09fa155c2a389d7185a312c3ea8321111d275e0f387c906f230946118c45265605d4428884d103222bc4eb8198984b1f240f3812b0d8640f498d8c24a0bf01fc6138c5706da40f462381e70252239c2a68c50a07b0c8481e4add820e30f428887d303ce01fc1bc8585114222ac457885315ba4cac612854d03ce1f4c28885851156214c99588a120360de46158c2323ae04ac133819a9393272414682a315293fee083807f1ff60a341458a16a07b143c5d34ffba66601fa7c7c5b920b53dbe28693109e8f198433187bb0a1e142447e8a2b15f228b2753c4851af53a56500829f16c139c657c8c329c6704a40f387c90d8a2bca4cfc6610cc61eec27e850f133e4d644c38cd11c6312048494d6b8dbe14a47994ba38a2207cc5bfc6c50fa64cc256ec7d31ad6275e1338772938339c412f8e8492730c6c03f85110fa60dcc9ba49238a221fba299c107251a01fa255c61d04a10e5628881f30a6604ac84790bd04c622840df901b0329041e03f806b0cca12ac083839515722b6c151829d13ae29f42ab8665124638c21cacadd020f041c2ae8394911f0db40b3c12b1109041e332807f00d60e544478167020e2dfc2ab8e3082cf0e542ab806b0cca01fc0b38395111e38cc14e832122762e8c332855f1c6224e44d08ba713812e8e1908ba3172e2e9c2af8aec9c67199464b4e3183fe033c3d78465258e028c819935f0b212f6e287831b22c50e560b384ab0cca33a20b3c1670aba01fc15284ab1929059e03f82a50956059c2af8c9482cf01fc15282a1095601ac0b385570cca4dbc5918b7b196e) (ReplayFast.packedGroup 6 0xccc54f919d0ac23d4a8cfcd5b0cc62aa42f28333020e467c05d91d713b628244e68e33144d467e05d919e98b3360462c51c7852e2a5a0a2cc5f19361f240a24d2ba0a2143c73849cb939a3c3469589ca9ff307c49298f47146e282c7fc89dc9c6300d40364bab8ba617f432f8663175515862fe8663238e4d742b04a058cc617f42e987bb140a13848df92631c624d62929c321061e282283dc7cd10e941d636286c714913e5e3e9907b191a23544538bb0982b0a5c5888c14982f494c71c86eb182d30665828f970dd6305c78f8c18941b467c71c8a0d20ea277a4f1c36b06d2278a918c663020e467c50b87b70faa475c84586c10e26235446b88a710a63de45ea89dea3af475c51b89dd03d63c7c92986eb1419475e1b58a36a33f28944f08a0f14b246744a74c1583ea0a5c92986eb182925f614b81f5251629941b88aa092c325f414b896097b328245138a1b17b2276a8b2c959052e25e2835c1e7025241aa404c7d71011458e0fe8590a2bb2a5c851c297155d2be66478af9192139c633187bb12b239c46185099866628d26adcffb1ab60a6c84c4d5b9ff6356c61c4f9783d63e5a83ac1eb0dd63e5a7fdc33318b13fe6375837124a5316650b8c59146528162e98333140a17f44e786630f7646fc93193591ff22a6e55b829715353fe671891b29edb326462ac29718752a7e62a82971969295e55d8297153d28165028a571b0336048514a579eda4aa452b4f6d942e316614c8a00940b3db45028cb9052e3162502ca0520e93db67b68a5c9fe3153424884d49fd73fac14b8b109fd70da44ef4f9786d2494a7b6ca05144913868d984e10a1e3342695c6eb24a52c1e288850918991da63b48b070c96041a583cd2b04623db41a987691a561a6c221833305fa2c1a7b6c1071eda09ea583d1bf160e475c0f78bfd19322c7c3e992b89edb1da46958e3788261a6a695c7690d1a46fc2938333160e08ac7f88e3701d63d4a583d1bf146a27745168a31142e052c3e9831b0b35251661b829714611da60838769237e2512130c68304c11da67b68769160e46fc29383331f1a46fc2938a3319de33746748b3303de34ac3e9814b063645927b6c769160e46fc08387c30f6e1f043d78dc91f2e3fe413d82771fd60df47b64feba47e4ce400c808b26c51da68df81070ed225163298f6c8ed33fac1a98093237e4abc8aa8ffb02521da471c89449fd72c1c7f591bf0a4e3e341998a33214730e484cc297192d3fae8df87b70f5e4cac3cc8f6da2aa3fec7b692312581347e3e187c104ee08c419482f31a3e078a583c1071fd63fe4329823105fa2c1a7f5cffb2132110c8df8527160e1e542b1813f1fd54266209915d020d3fee9308b4c9fe30c6c7cdc3131931389e26381b699531edc3dd9322866742641998ca9020d347e19f93869953119c11690fa98c717f4322869a968f07ac9294b458f9232da4dfc467083d254e4a98ac686670ccc564833325190dd615e838686670ccc1ba86151c4e467a353c35d18f50dd684c83330c2a01640838c6325560dd40588b4d0d4e428c4df9361168a07ec03480670f861f043dd82fb233e034459091ab1d2a05f416082ca937f07ec95580590f86347c4df8cb902f61f6c7fd92a4968b3fec8aa46a7a132019c58443758666041c329909918c62d345a29361255601645a383750d4e38e41ba4b4598c642645a28d1f2556016465c87db169a11da631c333020e194c8518ca924c2458c9ba91550fa2041c05883330c2a189c84c806900ce01643dd8c631ff64b4417d82b7233e3e6c068835306f641742218ff0a54b2c848cf4ca99952498618d9162a14708a484c4ff183e6442c7a49319037e326c63d889f0e9a3fc27cdc0b103f61edc1398f9b21453fee0a389571fe7110c8854f9b82fe0d3489f89791f362632654c333213201640838ca926ea194c3e892af08ee37fa654cca91fe63fec9c04e958f861f0408c92e686670ccc08393471d290cce9bc8332a35f090404850a38f861f0499c938721450cce9a38333162e3a54083502d830e498274ac2770c3a467a58bc1ff01a2117c0804adf8fb20e7a199d09900b22b7c1998b4d162e4ab45648c9726c238e43534b17820e4d1c589c35304f50cce946833306362b7a199d28d21322b7c9ba9347020e4e0c9c2835306fa46bc4ab827704664ce4065810103ca0ccc8aa46a788ee3a52199c7d10f7638e41998683255e31ec35392a486670164816858922162c4c44f81bf10822c5c19982b7271308a417d4b1782522c5a8d7c0590f861f0422180f101f246bc0f18277270f023499c538584f6041a9c1cadf26ea041c9a3915504f60d4c960ce391bfd2c4e5898129242a2c8a8d7c147235e455256fd09900b232a456f8ff325822d3465c92ab0fb611da960d09915be32a402c8ffb27024b0464c53818fae11dc64c537b8a523ba29bad1550a224a327fdcadf19523fec97752dd83e64b729b4c11d0dc94d8e1ed843aa5171f541cf5099a1324d1c07f868b0c2a4a2a174c14905d14d1e05a81069edb33cc59a8f1f19310ef61de93471eda2b6a9a3c5110a1234527b6c50515ad3dae7b6867b1ed52c4e0948b129db33ce474282d91db12d1e5a3934698fb034421d4b1b963631f41ae8b24a6c31f4c3ea8cb2a4a71f54929535f8f6e09ac1a69338a5830c5496049ef8b7a)) (q (ReplayFast.packedGroup 6 0x30dc0c982971ab6198c4ed8333032605b40fe4333832607bc6ad8663066630748ce8923140a1f342c488ab10a646b464c41938666273c1998a17066628d45188333028a356c288819308861a6c2f28a3704ff1b1440691ac83270ccc0a2816d032507f60f793191156214c288832117f9064e3ea8511142905b6052810706f623ea052c82f0c8a05b40528a570ac2271413f817306ba471c55b92b30ac62aca052c907063619140c98d5b02da041c3248645120e0ccc10089c503fa02941a9899f0cc625f464a87d325721da62238c8c814b041c0528d5b02da192433186610cbe0ccc3db87bb211609e499c80211fc616c444c876883fb356c052810710ee07f2483c645020e02940b68d5b0c92198c32f8333120e30748ce89c52642258417e8aa9041a3504036876917560e560ab83951ba125865028961193127166ad810702da19241be88fa8c8b1914417c55d02d9191619989cf066627741998d5b020e05b432481450c8a28d4100882f10ee285c4becd5b133e479243bcd5b014a0ccc08385fd04ee4ce40458fe31a3d20be1998107014a356c0a281fd133e479450b464582da157419989cf020e356c0b6837d014a07f41998145146a267c50b87d5114a27720fec64504f505b60b6915d03f9203664e87128c1b32748e2456194ce0a5c532427f95560a5c54941fd957a05b60b6833313ba064e58f8297160905b66ad81070c9609fc2b088fb06a60ccc6ad866110ee064c306827f12fa07f4083882f0f92118c87d85e50d8a04a4389816d11aa039440c880d20d523ee08380a504f5239e73280e51c6921de4be882f04fe064c6ad8297262640f43308e7106421f2460b482f9ab6064c4be827f1936198c330865f0f760c8414b87d51622258c60b8bd5189e213c428880b10324c4c2d891b51896143c23b80e520d509fe4be81e70326356c33186610cbe0ccc3dd8145138a09fc3e4860d105e23ec2d886c50252239c8248a1f143a12148da8bd90dbe21dc6bd82bf070d20be3e489c5028a40f441783b1002e0eac01185af11fe04ec36e8c1709aa145c480482f83ce231c4278837207a1f2433186610cbe1eec2d886c50252305c17188e7056e20bc8da86df1d4e2902417ca3f0a8a292a306c1932626356a13fc333138a05144be81e70326356c33186610cbe1eec5138909140e28f43ea928b019204a460b884f10a2212c5278837103220bc13f85b1236a1b7c83a8a4905c6183415b8ea714a921de83a887684ff356c05281070cae191413b823304fd27164f18377144d25f664c8c552131248e5068a5e80b70c6c28486e90296016a43bc13f0dbe3a5a43ac31b124510ae7f68d8e8327356c3318333138a21d454d83331ab6198c4e28875153e2d1462b8c95063607bc60f82971fd62c1c8d68b0b187e213c428903d0252202c43b8c4711ce314423f842b01d203ac8c881928857195c216842b078a0f7c65448758666356c33189c50cae21d44ef8aa1155e0c5414b897d14ca2a644288447114e37e24efc6570666356c33189c510ea14444ef831b1bfd277e14b8b2713b7111c6174875a6b6295c5078a0d188604a41bb87cd13b6327c67d930b10ea407407283c515524c3427e85071ba232ba4edc7cd06ee04a4189819d01d240724e2c9db144229644ea8a5b13be27144f18129207a239c5288a4293b705149ad89cf13c2276c5138923144927864f187db073e214445389e1189a28da4f0c9e114be46746fc4c57996e0a5c62b4c5b82963f4c8dd4c4d8f9214442c24c178a12472255ec333139d2a86550829715792c1e14b8c57189a2c1c60b4b458faa2d1260fc0c3018230fa60eca9f14b130667d091be814b041c6ad80a5082643ea0cec1290339305e36287c903ea0c548ff8c9d237530560f881e713b52c9e18a8b2697fb07dc14b8bfd23fe0d5460f4b2783ee0a5c5888bfc942b07e489281f917fa47fc1aa8a14961f193c2d84af9915e1db24b0c2971e160d5460e490792c2241a50cc7c30f824d7485a821c826b08c401a8134941f2c9c14b8b0e941b316c14b8cbc940b315497749cb822a4dc22b0c5611f36295a052ca0d0456029410685fd140a1eec0839165139528366c08a058456029410683331ff617f43dd810711fa272e84980a901720b022cdc121091d158618a81a586362aba0a2c145144a0c6c4e6414586260c544ec40a58ba60ccc6ad85fd014a13f40a28a05034a3db455781fd8cc61eec828850f22ca2be20d2c29718aa34ac54b4145828a28d47a389ce828b273c4cf8a34814b02942ae8145014a356c3318689155217942b08f970f6e1ebc0fa8297182e0d4c3cc86c10e2623544538f79186d05160528d5b0bca0ccc2ae8aa9020e02ec50b866324620d4c50640a5834a02947b685e5028a2aba0d2caa9014a3db408380bb0bca3052052cc191ab6198c5548333020e195c2cd80a5141227345138a1907261bac3e48e330aea47144ed88cd0a96208c3a58a1e814b1ebc08383331ab61a343318c190b36197c2fe86890ba617943e087bb1f56272c05b80a503fa458c2ad81b5034a149413a924526be3ed480284fb185646aa4e5c9e3138a3fe44e5459b955228944ec8a0f14be05243e7859b0176278260ccd5b0cc62aa42f28107233e158460c8f9798be3e5c64a4c19852e02ec60c45619ab6198c3468aa90456) (q (ReplayFast.packedGroup 6 0x43fc6ab4d5f89764212013c001009a010c22785750ae6129c24d8d5f004e215a6afd0371abe36940188a951a910006000918d1aad35f624984a11bfa35f46f650ff897635f26abc44f0aea15bc6af8fe110b221f433f844c9a5b126c8ae444f9aae36c2000c0df0002010c02685750ae615bc227887b004f1fb41e58d908003037c2d085750ae615bc69684a1094e126c013844f10f621f43f68859206e00041e58d911abe36946fd8daa804f037c2d985750ade009c87f83b89a5b037c2d98d2ca2bb0eec83b84789ab335642038df088f315c42b986a308f1009e0138d578b8236da696c5750ade113c7af83b4804f00cc01880270b4615b46968d571ae603cc0768fc5014600921f2c5750ae2183c1f2488180be1ffc440514381d6113a89ec5750ae648ca899c07d07cd44ae33c844ca24b15d42b78cc4a24701141e550ff9ebe113a85ac01b041a0b12856c02900bd39a60fc8e68a1331b34369866aa1170e6437a87c485df1b9c17750758c7243fa835c665191141462308ff980ae3fe2824c5fb0bea16c280ec6f30e753fee0358c689f3f3e7c10e4ff98bc60f627f5cbf30d8a2fc27e9c6fb09f13eae1a091949d9f39e416c8ece938716942cf8608934b449c16349a39346269436389c293471b2436289a29f37006410d4f978d721ad43e24f8f8dee1f1435c84fa9edf015c8334f6d8bb2086a7afc87f10b53d1e231869e9d4f1abc35687c486f308ac84b41998e5a4cfa04ac1e906f202540cc4e978eae0d4274ac74b0ed939fe3f190029ce31f34364874d22f61602737c5c10c0539ae324869a9c6b1bc437785b0961f19248f9463d8c7a2c3a719c7e3215a1bbc366873a9bff3d647af849b1e9d37e637985190e71370e3f3869e9ab71f5c0fb844b0b112df672482d91c9d2da636686a889e313c402a83da80cb1bcc27c406380ca00040314477862611da4f6c5a50b56123c00d83d893cf279c5b489ed052e2df25afc5df0f8929fe8fd8d5a93d329fc36386c519ad279e4f482af0532279a4f4cb5f053627a26c0c04b0049356e64d8355190d35562ec86029a57169c3014a5d94ba0a8c6074d1f97c24a3c65c4d01a2862e861b38ba099f72524012405187b601444384cd586d61f3c93691ac997b1edc3d5869899771edc3d5869c996f17ec2fa8750995f17dc2fe875080c301846d94c9d8fca1642644c60118af1f8c34f4c558bae181a576c22b256d2b96022867b0b6a08949794ae395c62bb414c8ae498a7174c9344c1d875a3072628cb7115ce0d645ba4c4f85062a7a52cc7d70f9a32ea52bca5914ad31366768c9506e22cc2625c5bd20192d8e30e8b62952b06c454a4a1d8c4e287260ac1ef1829312637b912a988f1f449b04c438dee355261fc02d1cdd30e62f192ba98570dfc8cc481d8aea2072613c03320b118be2ee862e94cb1a245324c1f89f6149a60ec5db0b6130663e98584982f3fbc1da43eb80620fac1dc4bfd81ea1a6a5fbc015003601ba5faca8717ee141c5fa4a8989fe14345444bd981ea09ea5d5c827109d26b64d689b308de26825cdc04d1a812e5e4748e9b094612547574a7d94fa3412527ca4f172e30e41488c96972f0a541558c20953f012c54f4a99972e2a647434b978936129c73f4b7985220aac6244b7382ea05cc5b94b67819e03ea567c5dd042d29f653e8acf15af13fc56b4a7d8a1a340252cca5905220aac6294a7396ea2e341908a7494af295c5bd4a7194fa29cc14c8a7096cb140c5cd4b638bba44ca5a2d35117dd2c9e5a78a6f06422d6a588cb4b16ae29bc8dc8b5a96170524583c1ed02563dba579c1f32621254e4a98ac8957b02048914ab396ca2de414c8b96955716fc79b4aa19d123a4c24d8e8c953f177410c4a9b9536129c24e8f5a95373d4424f8f4c953312747964a9580763222549cf071cf2127c7874a6b85162d8a533ccd3197e11146684a658ba6297e2e0860694b70a5454a4a5999660a546134a57973a0a645b34a559b1e149a528caef15ba040c5908c2a949f2d845ba82991715292e2708ee89487336c2818ac694832e345c48505170d28fe5c68b890a2229d251ecb8d170a142c5c44a278506306a512ce8102b63ba250fc8c5005a4ac22cdc6bd0b3528762de902a941b38bc03f4361943a2c7c5e9836118f5226644c8a0c943b28741b683591795287657b83571631285629493250a4d283e1878af2941b4d6c8ec45018a024d0c66a850319bd281e0fc81f1158d28168f08a8493c707c40f58a6893c305d4260499f992a267c64b49df808a3e3a270d1b309c22b1a4edc4f9237d27160f88164933f1114646497d89c246cc55b49618a22325207ec41d01f9248e1f6843a920f131c29448fb97da1444542489f847a028413b4899a6b607c40f58a6a90ef02d420f48738a52120c293482f82421352406c23b02fe0dec1a7476984760df413a46458f6e060c74a83508ac302d4963442d89fa30621e2ce3b01ca39aa096c7d302590e563e985051e8a042a199c7c30f82187412b93870116078a0fecdc3037e0cd20c9c563227905b6361850b22f90296052855f020e356c32580a50ad2064c8ae816d192a05b40c98d5b0cc61da4199851102da064c0f78d5b0cc6195c98c88a3113e2344439831b242a326c362810b0e26179464680c3085a0f144bc8c5f072a32420b6c193052e) (ReplayFast.packedGroup 6 0x151c0e1c5710ade33842b8857319b206043f3857119c606043f081c30e06000c00083d10a2e1b6c2e385c30cfe1a0c70743d1800600042b883d10b96171c33f83e50aae333a1e8c1810fc2070c38180030002155c36d41c38baa06043f2857119c9000e0c083f50fc21f9400080030d821acc1e884fd0386145c36f41c38f4e15c40de879f0ae6344c6558d11086e070c6bc400387a210d400144378ae215cc1a9837106b62cfc4af8c8a886b06041fa87e10fce1f941e880010d6216842d38fdd0c06155c00086c10f4e1e942b8879f199e33946718ce718de2b14187850f0e22381c467867915f10fd62ea83d180021ac40c087af0f56110c1f68439086a21c20c0c3f507a206042b784338a9a33421fac5d507a3155c0c085710a8e333a0e1c5710ae632ac1908ad28303070c2ae818083b70c2c5d241c38002124c0e187030dbd06060e187030926000436f85710ade15cc0c085511a1d070e0e181810ae615bc56a8573038615bc0c08001122a076c5a085710aa6343a0edc5730ade32b4095818f0ae615bc4d485711a1e124c3d2856d038206f43cf81db1a321d5484c813f0626349c6b1871d0f890676189819c83b71b041e841c38a8e000c0c0c571088606040e581db038617542c8851b19c9070e0ed85710ade33840c081cb0886164427e870303b6070a1e5c0010b860f2a0edc1db07da06042a8854703be15b40008ea709260fd427086db0a52171c2e183cb1c110fd60ed855100021e940e081bd0f3e15bc37990070a8e1b042a9848483b706040ec80010d821e940e081bd0f3e15bc3dd843709f2076c28d8ac70aa615445988ced07a30ddc1fa41db8f7606040ec843709f613e42a392e483030f442218da507a21edc0ed85c90cce13942198d090302000436087a5038206f43cf856f0aa212166768ac71662121464046678886248a2e4c54707a112161b283f5a2da43620e1c57103850f460ed84fd0ae221bc1e88ce503872b1418d81c28537170c36d41c38ae2339400086c10f4e06f40e1879f05350f4624981db10de14a214dd2570256157c59741db800215c42b784430536076c3dd83d10d6213dc0e4859119c10f463dd92630cce124c00091b708660f442e58c1c87a3000433585c70b860f2c1f241db853600042b8856d0ade110c438843f03b60f4424283f50c4e17242e1869719c2458c2ae8443092615c45628c93165e338c673812b0cf240f46b98ce5210a250a2e4c3af1a0512161d785cb1a050fd620283e58926376470484a3092a35d48428e008537110c14d8da483b73a9c35886ad03b613da14dc29b07da0f9214dc00108860a6c35887bb24c619aa1f2c0010b860fd41e5c3cb07ca365a1e5c86d10fa0f2c6d843f58002171c6db429b8f76364427b8433100d00066ab8547000106160c28024800315d42b78cc51aae17240008dbd0ada15bc22189cb0762336c23f848519a219ac67f84ef07a21d742d883f5087a21c461b81df01a21f145188d2d053633a2696c56d0ade1d4c3f18ced0d8633aa67fc66b087210fc1fa81d91fa616c266dc5730ade336a4e5c5730ade36ac6ab8dbd1a5a272c3648cfe900f07440ec88070a8536ae6ab85c9088636446d587bb0f6e10cc8f684f69b57110c6ab8dab03b236926d5c4430b9236446ab84f70f6a10d46d2c3ed10e110d60e984350a85364627a84f303b21eec21f4943993a1bcc4a14d7da2220e7a67ac55719e935668a4839e9aaf17542ab85d50aba36f42b88ccf0ae21b246734d0387de16c22e4c5c90ae215bc6818ce0887710e421d87bb03b213ea699c7550a85340e2e48d030ade15446764d2d8ae615bc2a88d189a07340c68ec6c91b7934260c591009a0734b468e8d030b9215bc68485191a6534262a88d089a6734742e4854d0a5134762e485d49a0717246de85710ade34b46998d030a321b1468e4d338a9a17242b78cd09a5b15cc2b785c919b5272e2b9856f0ae2153468745c98a8e000c6de85170a3615742b885470b911d763ac875d0b61224e331887090f7034421f486f8ae215bc28d8ce090cf16fc69645d58ae215bc67045c9999e339c3618ce48b67175437b85b0897f1f7c34e444f807e12fc7dc403d807a3ee2226c031004e21ac1dc40018002113c22644798de61ce2227c5c90b8a110c34d86830ae215bc674854719c5113600085c51b610f9e2b8856f0aa6157c67040018002362a0d7c1af13950f2e2ba856f2255000e2b8857319b100060008dbd0b4216cc0018031079634b41dc88570fda218c89e80271b4a36446cb8dab0a6e13942578488800736f42d98003093611e4021c7f510ba0ed2001cd49083a36f40008d490b4216cc2ba85730ade000c89e83cb0086129c7f0885910fa113433c8e011c12378c27284af0912151c67f43cb8ae615bc2508705076a224c28940438b4216cc2ba856f00860ed442c887d0795000e2d985750ae215bc43387ed10fe21bc42b844d077219e400183e71ab1010e2d085750ade010c1e5c44d0cf238046ba8e091bf6378a021c5a10b6615d42b8887b10fa218c42c83b900060f9c0218d7d080e37a46fd8ddc804f15d42b89132800300040138d3310b221f42ba856f2285010e2038d68804f16cc4628d32800336f422785a10b6615d42b980010086013401383b510ae1fb4431888307960f9423c8ddf1bba)))) (q (q (ReplayFast.packedGroup 6 0x2fdc0ab85e707363fa452e8b2101f221c401c84f71fda43cc56a8a3f1dd247d45934ad59ae61cfa01cc62f07ca3fe48b48b6f02ae30e41cd8a5d164203e443881fb1fd201341d69287218a467c9a08b1700de00e42f18ad5194a372c8bb4ca587360afc1a290870f8a32943f44ad59bc23ada52ecff9009a4d0422d8df48bcf30e41cd9287009a0eb47fc91690bc618bc5b7919f02ae01c49a08b170bce13dc6868f371bda436c66d832d1fda43cc65c8ad51cc2205c52e50db875a4a1c61c839b1ff2178c5b7919f1bda45a40ab84f7218a0f9486d839b19b631947f650db80e203e433e4f379a1a45a45b78157233e179c27b8ff900e201349a08b1700de00e45fb8c39218a18bc2f183e5167a04040fd887121b635cc2b585cd1892421a686cff900e218bc1f28d0c9d071e2c3bf87c49a1b116c20288709a0b09b41c64ad98b8e44aa2f3cff900e2179c31783e515b22cf622d8ff895b321c4202867c8bcf0f947fc8071009a4d049bb83ad250e30e41f28ff90bc618bc5b7919f22d2055c038804d268201bc01b803909ca179c28c8d0d09fa2c5c5fb839b03f62b647f48de124fe2cf41118e8305be3cda59ecaa1167a34126f0c7dd1bc2407256ccc391ff2431431783e500e203e44388623075a4a1c2f18b6f233e45a40ab804d268201bc01c84e50bce1464686917703f60e6c811872f1b9640d456c916e9b970e1c202827a9a1b43141cd82491a1a078c63283471b962452686cb1701f207ec4388d0d122a1cd43e290070eae15aa686c2bf068a16c43e28ca58e4e10142e64b3d954234346528f1f1679179e8b48ff900e201349a08b1700de00e45b7919f1872431431785e307364a1c1d685290bce092466d82bf068a16c43e287e90db21e2c2e64cb9a1e6303c14e8cb88bcf45a45b78c3919b633bc5b782f11ff201c40269341162e01bc01c80df084233a48db8ad51dd6179c76f8e51201a3d7e7af8450a36f2b246418c9706aa3d22730ce611dd146d61c3827a891f3e5c2474b6196ea0a5c5b051b38d3a1a7c2eb90a0a1630dec85851af9e3e2b9a8d1c5650a51467e2ef86ff245d46760c391ae970711145c1509d83da42726e1c4691b8546660688461020140e60f69038a32b1f7439d87410daa14828bdc5df0de648ba8bac6210682095a8b9c387120945b691d8b8a9737198c5cd4ecf9d9e3c3a64ec1ff1939458e2e38738a2c3185430b87c4a2bb30b499a4f638cca3d8a8abc6c90a1a10ca8a1c5c70d621b8a89ec6510c7e16c2899d1a31e4544b61c38272a257415c2d886191f85319617b8c6494db4b5c0998a6ca24b2cf46528d051e3e3432889c7ab0d7d2b662f183ad0c9e16c456c86bea22344dc0fd81e30202027c7d951018fba1d02520c3bd054229025adc6150c324352570ca6f16ae2d3c5708b5b16ba144478f50ffa1e209ec11f83871ee21aa286cc24b0cd24352866c1211fb942167848f2b093a3a0268ac50d1a29411618984ff264d40de3ee86e29f271bcc7c94f958f761ebc3a04f718d9a1b4c2d84d1f83fe040252ed17515191d9e68f8a5d251e1d9a7b5cf711ed53d9e7a684971ea13ae67b38eb309423ae27b3c4a3094e3e52614c0e903220262611c6f309ed2de65bc8c23052a3292511c7e30311280e13691a09193232450182930522288a501ca03055230a27b1c7df0d3d3d6633280a49e9f09ec04382749d1f1eb43dd869e9cc3088c7974e079fda3fa26fec0d10cc611844384dfb8c8e1a726f6cde10d5137a630c826f0e15378684c86d32069377e0e18df89bbb07dc98b4dd58c8e1f7c8594db796a227d402e8a8488eb11d46f04db186be0ae48c391df22f135ce25c8d729b57078c07c80709b4b17ec71a4d918b4e16843014d79809608b40374d738d6214dc2474d638cc60f4c21f442b88563fa26abc59f0b561b8a696c1f922f9349e0308ea69a3315ec8964d138b4e16843044d11819e343e0fd80b324410b3689382cc9a071f9c32584630d3933fe067853119cf1f9c234841d0d393396067856099b73fa466cc2070659221e7e28140895b1614256888711410cd63d08334998b101421e4acf959e419434f4cab8b3a169c37141fd86be07f2594c24f01162ca2645c6f50e812a8654d8aa098df166c6c74c1d8c021a6a5d2c5f90bfe16c25a0d2f103c52aae2dc8aaa967f3d3c7ac849d1d1d2b5618f8e6095a73d8c7b484231ecd2b162d2859f0c05272e1cd87e70cca1f124a1c6010fc60c943a049238732053c97389158dea0bea467d137036d225e849869890df00bc0c8809a90db2f0c1848a8c9073007c009813a900f09b488947e18fc61a723d3c72b21991db65fe8e308d2f3f146ea466783e207d44ea45cb8c7a1e622e4c22d117512168b088c4886f136490b44358f9e0c54463884f23862132219c7cd22ad0fd636a86a883fb0c1415c874d0f921b1444b8839108207f21f2cc3901b63fe21e8c1ed22f90f2e37984f283871b5c36785b0832b0e6c33687c48313424c34f40038bae0f52000c0010aea15c46618547000506160c48184830345cc3b84003a24a00060e183ed07ca000c1e88443030215bc00085c70b96070c36087a5038206f43cf878708660f2c6768553083e38243b68dd91662024c47284a310320652001c1810386000c00087870a9a1b8a1f2c18100021c9c3c3904487a3) (ReplayFast.packedGroup 6 0x3c4c1d78f1d07563c2404082590b5e168c2d683a1076e1e5474086dd0e5a3cbc2dc85d11c82215c42c88210fe2183c2f592551e610f1e16982cf05a23bec7408f33076f13443f5433182fe0d2211cc4d10281020611c8efb010225e41b5809b86d225542b48928810308e41988efb075a3c4c1d78f1d07563c2401180170102397403e809b1002201443188610772165403e83e9084611cc791409b90de026c7ff8e8081030204762823906623bec1d78f1d07563c242d785a304de3cc42de860f077223b442d87650ed622f4799862d0dba4a643968f7f1dd10cc677d83ab1e12008c00b8031006639747408331017604ea198c3ab1e1200cc74080311cba25e41b481b1125108e60408ec507563c24011801d0042005c11c80311cba09ac67d42398406020476283ad1e260ec479583af1e3a0eac78480210b5a0e8411c826b11e2094c12a8ae11a120ce44a589511daa0f8c1f083c684730ebc78e8e5d00fa0eac7848203076e2184402809701be215c431823901023b14899894904da3cc42ab90591b4619cc210846a84732604101c0230756005c1d8849324ba4212040c3ad1e260ec479583af1e3a0eac78485af00460e8410180810c2614b44168239065e0b2c76a83311df61d0c1e38493210a1fae011801724b90f1e08783b710ae218c44187eb07d20f1c907474387563c240118017006200cc72e87431d0114b61d78f1d0c2602041d68f1307620eac784802310be1fdc1f484231e4611cc1dc83b50062124c8428f9d1cb911ce2de84111e61039e1d580e71e11100e189897881cf25e4073847312923bec70b83ad1c7e039c2398f13129223f405a840288e70eb41d782a3054a0a2c47e898912b237f423380cf12fe2b4c687836d1261039e71f821f08e60eb47148f131cba01140728cb101ce3cc2239c47318320d4c1d783b111e6252405a80bb1c523c7479588fd126214b472248f381260a8c15288fd131202cc8f7893123a6261a239c47312620d4c1d583b1036615942b4855f130226344c38e9b0e9a34b2239ce2902e6063c197835311e60e841d683af0762391447e902304b202d479b8f3f1e3a3cac78984f500fa01142398982a047008c00e80210b5a005c67d825507120a9494e864713113cde05a8e5c9c8b07ac79b83af05460abc07580e5129226243258f1d1e623c8c231860f11da261c3e690d29c7f0eac1d7893f05520aac14e8fa711fa26244a490d1019e4324987897112620d6477d826d04d626fa70bc97922ca31141b58355131a204c4b84403875a0ec447e8f3f09ea260c07f88f307420ebc22d897f078e100c7228e1708e601f471f44738062025c40088050fd6218423983b6880723f407f84671312116c4bf865908ca261c10f8cb120b616e420189169eff0e744bc40e7875a3c4c1d78f1d082210747918e5d0846039c4bf8c7d11f911d62e8847492871bd44a14f37805a38a275ac5bf24c937b63da87ab0e7937861d583b11d363dfc6efceb5093a3e426e5c73b1b571ed43cc4d7392de363c4d74d33875e0ec46994b9789fa2e5a686c459075a0ebc4e54cff88b631f265cc66519fd24b6497893d03fa24b2652c373207d31de17a821a923f008c00e8021002e33ea488c91f1a12244260cc3af076225c46848984981b25b46c789a8975714645cdc6f324c52c9e09986c926292bb6379851b24c52b8633783ad075e036c2204ad5875a0ebc33184409397198c21c4969875a0ebc32b86590882263a354c3ad076205240a585e792d2363c4cc43238d36162c35442278b3a169c2fa8896831b1bd48578ba880734a1c61c839b00722e6c0c68323044e1f8c57687c4844f30e4113803917360634038905119fe3fe48d98ad50fbe46640fd85e710532c9c57045e7987200e45cd8071019e45a41f28b6f0bc641447fc8ad510e206348bb832d1fd20afc19c90870c863d02191d19f16dd089e01c8b9b1ff2179c61c839b250e2dbc8cf818d15da1f1434a87e322ee17943ef87c7139645a41f2815715aa343402c8071233207ec0f28323053a3d0419c82fb05fa089c41488a7192a326460c8827a5de2aba191c8271516302c57d8bdd181a0c8c9668bab044d209e5f888fb0b0a228c413915b044d2bb65cd83e50c422bb22f3c0391ff234342f34c5593ea0aa45e94aed97360f948b4839b250e0eb457643e587ca3f0a576c3e50bc62dbc0ab91b104aa33f41a38daa95ab01349a0418d987200e45cd8ff9031a2b5422c91b295ab30e401c83e5173643c40268071268241448a583e520ba1f7c1c345e788b21a6a29fc64b2165063603890510c9639fa01ccc3907364a1c02680390c16175c6028c5522f648bc06d866f0b4217048558157236206e4878807126822fdc13d82cb05f62bb481884f7031a2c840fd8783070d06362a0818d070241020dcc1b918ee0a84721403980e245a45b78c390072408c66d8ff9007214fc3979023009a01bc01b85e708b645b229fc0391ff201341d68c3907ca18bc5b790c5233e4d042f1853f167a0404438917703f60cb420290fe94bb297474382d71ce5297616a82e11db514fe8b48b6f02ae467c27b90231ff201341d6928707ca18bc9a08bf70bc6116c862824921e60e6c6fa810110e207ec1968ded071a0d343d5853f1bbe123a01ccff9009a30e41f291690c5e2dbc8cf9341162e)) (q (ReplayFast.packedGroup 6 0x30c4c385af0b4614b436d814313161b0c0d885af0b4614b436d813d0286008c1d580170762162c7bb8f8b093a050475540c3878e262c09e810b018622ac42987f312f1042e197813d13160f1c06188a311a2042c18d892683630f1c79941438a5a260209ec52d1302110c2d785a30a5a1b6c04a898b03760d940d881c5046a04f42118142827b12742968023002e0eb409e8ea2846b262c4c687c9075a07142d785a30a5a1b6c1d88f850376108c70281b1088602541d78391183225fc498898308721ba432b87a8838b08d44c541b18a5a268c2af81bb088616bc2d1852d0db6262c1e383ad075e0ec40d88f911f0a108c29184d7087607120d8c5530abe0d940dd85af0b4614b436d898b093a06c4213846f07c506c62af844307560eb41d784231bca3a8c0d881b3083e3d943138425136a26c422289b30c9625e41b78950884b1094295898d00020f1c3e48e9511ca2374453882312523de44bc436586ca154c29689a30b5e168c29686db07560ec47bd8365075e110c1d68f73084e11bc4c5855f07c70f8c68681c5932e21bc4ca81c512310f8e296897f08860eb41d783b111e610ec48083e31351109e221852d075a0ebc1d889930abe23cc686843b1362240c1f1c44b13590d962d785a30a5a1b6c4c583ab07620d9411a8f7a86cb0eac2d785a30a5a1b6c1b283af08860eb47b980951316050e0a18391875a0ebc1d884d7087621bc4cb89330a6624621b2c1bb088616bc2d1852d0db602544c58023002e0eb41d783b10d86127c4b98d09136a11bc4d7843b132e04f424d41bb8b5e168c29686db07560ebc0dd89a31ee906ee0dd85530376157c2d785a30a5a1b6c1d7832f03760ec47c3849d1d4a06c41d68f831be60f1c7c484430756107c31380010886262c29683ad075e0ec42918d8f08760d943e483e3125226c41c8899487c7262c3e483e3121e25ac0f98e95205e237a1f1c98b0f92000404a86eb038a246445e8391884e2efc74a41c58dd607121b2c3c71376249c4b787d303e6283a197c52d134506ee4c581bb046b1b0c4c641bb8b5e168c29686db0046005c1d783b11f0e127409e8ea48287260c2378c1881871f4c2c040958186157c4c5852d012a24d42d785a313221b6c19783c70046005c1d683b1028637844968d8f0a49030e061874d012a262c29681bb126e24d4361835f100107161879372837714b44c085531316030c11a80c3131606ec0fe896c8377262c06187c90e9a0e4429683c7075a0ec46c78911038a179c4ce899b133205dc1b2898f03762144412865d12b625e41ad889b063e081c4a041bb914e224442485850b0243740dd842309c50d961e38ae111e634344ad88ff1342356c32d9024838b0eb41d88d8f1222262c06187c90e9a16bc2d1852d13221b6c1c883af0d8607144d489291362236423788491f0e3e14412842907c6265468689b6838b030c4c583ad0762363c3a6836506c607121b2c52d078e147c040423586be1d340e2c16d03f225e2061c991131902564c8898d0a5a1c4448d87110bce0d944c587c90e9a05cc1c8852d03ce1aa404a80c312b607144c7823511e6030447f4235878e0eb41d783b111de267422b8547087610e44888657203107162ba885e818714b435481e713160f1c5708979131e0c8471c88f10aea267442881c519ca030a04ac7110bce262c3e4874d065e0e4429680210b5a09544a6809512b62b844bc898f11e20a8c2ba884b11fe208c067896921a2268204ac6a903ce05cc11a88471032380c04a898f11e623fa388c36513161b0c3e4874d0ee2239440c88e311a205cc1e3918f1226247438849918aba26420b3c7d50642059a2f3c98b0a5a0eb41d885e693730eac1d780b5137d26464c3852d130215a4498898b078e07b44c8890a934f07b484789919142406c9be45e78dd21bac2f3449b88460eac1d68ea309363a624b3c12913c125760f9915892ab23f4223844b12fe2496686898892433d6434c490b8fa6423a46bc06d01cd22960fd80b116cd14b62b1852d13191fce1b58315113514b64bc87cf122625541e387f3124a46b442888a7114a14b47bc89b8914b0f1c45247f38f9e0f1c3f9891d238a235c4298bd51136242c490491d8b5e168c2d685a9075a0ec437486eb123a363c48747f38d8a1f3c1e387f30f4233524aac36b12f1252e145895892770c7c78f4929875a0ec437486eb181924462b98571134d242e2ad890a91e70eb41d78cfe8c5718ac70648f186424b3245ec3af07622442437c3ad0762259c6c7899082171f4c1e383ad07621c4408586eb1ae5217e32e8d4490b70f1c94e8080905b2be44504801878e0f448be81f312151fde0f687cd26351fae99488448acf25e43ed81f90b0e22ac4298e6923fe31142b3898c8e870eb41d78443088a31f44bf46139ece128424a8f5a8b2b0e3c4bc43c78b2a0f1c4c343e38cb2196c4ca8ae112b90f1e1e383e28b2b0f8c2ab89170a0626021f1c98309fa2e6c1f18917130e14444c543e38aae0f8c4c040c3818623fa296c55b127511ce4c0855b12610f8e27e8b9b122e143c4c543e186e2463c8a491ac878f141c48b43b78e961f3c3b843a1825224c211cc1d70f89080e15b8023002e080c77d82d71a2e08e4799420387623cac35583c71dd20814011801704063ccc16c8e81036604ea101c203075a) (q (ReplayFast.packedGroup 6 0x23c311825285b33c0416c8ecc908b2114488c83b05d1243e06c802482db07dc0b6490d82ea414c96492cc921701140758bcf09a524262798dd10dee0b2223ec10d08f9240e2038d0892033fe421548ff8f761ebc39d45f38bb2170c3928fd71d4e18842d841c58bb207122f8c5f30b2617c22edc5db16bd183618a860d23fd005e00b8a2291fb005c89548f9802e444247bc01715b123d600b8f7091e7005c89e463d802e18f2113c017044d23c600b8da491df005c5d241c3802e070a2e5c0170b951d7600b875c8b67005c2d94897802e225a0c2c0170309233e00b88ce8313005c0c448e9802e3602471c0172271237e00b913691bb005c65748d9802e32da46bc0171c65232600b8e34917b005c84c4891802e4122446c01720e921be00b913e90bf005c816417b802e05ea335c0170cd5216e00b8d7a908f005c6a74535802e14d241fc01723cd20f600b9046904b005c8074823802e415a40fc01719f9204e00b91409003005c87e47f3802e424a3d4c01720691dde00b90208ea3005c3a84775802e3f1a3b8c0171f651d0e00b8fb48dcb005c3724025802e00922d8c0170b611c461af91868d73143484142ed909e212c41d884105d91aa6761825d1cb514e65be8e6289231ae429c84908ccf005c7eb86210385197614182771419196e3648770884b109420f46578f6e1a7a11cc1d5047112fe28684be876f0dc41db45e783da4df22d7c37d223d16b62388d268b53170c62944738dde11ca13cc18304f1168e28c8f928b2b03646b1458183f2199a2b3c6ef16d115563ed8a588723021c1c840018002374a296c0011b3d14ae0008d508a1700046f344e3802e429225fc1e7121912ae0f6930c833b07c40ce449b8c3a12aa239c5a7111911be1bb8b588877079c98544398f9a4772160c6f9058110a62ee8a18884f0c248ea44258aa60fda201c0d110e10f8e20e8272878f142c80443b19d2e0e0a1d7c54707ed0eb641e8efe8757394c12e8ebc874309d4139862701264b121b2cc1d1eb10cd628c80e285db0cd41764085802e03441cc81570dfe4e245909369010a0402197c7770f361dd213cc2bd06a108d62ec822d20f906c61a683490c4226aa0a1c51900c9039e38d87270f89037634586931d4d03263dd87af0e7102fe6678c7f19ae33346d88c6a81373a6c4748b971bbd025600b875b0ebe4122040c8c913cd008e0ab86ff0862374200ec0170d9e1b5c823401792f2005c152801c802f0f1c040809b002e00740a183c71306151c4c380bf0a42245c2a7814b07422bca00bc09b078e02040a180950046005c1d880c90a3a260c4c289810282245c098846f1d1a1cbc75786c90aba2632064c987003a050c06480bf0acd032604d83c70a42020205fc74312a9026e04d83c7003a050c04a83ad075e0ec46c78aed175610ec4b2898112fe261c48b81490fae111405f409b878e02042c5809b130d02fe098895c8137247c04d844312f200743398143078e3c2c47b82af06d60da41aa890911ea204c47c409b92f2110c00e8143078e3c2c14c835306d60da41aa809b017e258c49e8973019e238205fc0b50ca615a413c892b047624ba010c1fb1c4d007648b8979003a24944bf832f046a25940a480e7028602541e381f1004226341b587cf235a44149b2863110a201644988131114e4c3c4c088fd0a3a2ec44c3402183e224944bf8575046a25940a489890362256405f85af00460b241f1893118560eac1aa8970803b24944bf857506ca26240d88959017e0cbc11a89650292025430085af00460b2400e80210b5a074c06e897903e203244c68b0f0c920f8c73587b7126203bc1c0909e819307c40a183c706d61f3c9b28631026211cc71c8986817f02fc0648ad512fd0f8e2ca8143078e04a48b8816f02ea34cc4c243ab846a25942ca85af00460b24615855512e226140bb881f230d0cbe0108023003a005c67d81b1129625e20d8c09506ca26240a183c700460074010801712f241ac22181b119f6432c19741b1931202540d8836484071f8c85940e7846a16bc01182c9012a1c0c1e3820301ce0d940a182291e850d9611a801d0b52086a1acc83f222908d604a83c7046a0c944bc836500b2039c39b873513120eac02c83e31f4e430c332844302860f1c4c390cb06b10f8e65c8fa686cb025411a8325002e00740378095046a0c944bc83ad0762363c0a183c701ce1cbc39b873505e23e9c1b2851d130e262448b89830fb619940a58ff30d3d0d9601180170282387211ac989046a25e41b2893f055223f21d5c8fd127e017448b4365846a25e41b2801d002e01bc7d3866519720d660678143078e008c00e8021002e33ec4c3930f21e624c44b883591c710e461358faa86cb08d44bc829d127d08d64bc8235040e252a197c463130d08d64c4801d002e252411a806d08ce025430090fa846b02543008230838b08b430341bb8c9647ca0d8c7e30c0214fa0a1c403122d04f623290ba8217218c55e40c383f6430204ac143027a030c0d88931012a262432381ba812b030c04a89490ca61da44bc829912b102561e3898b0216261c04a8c191216228480d81ed0a5a26040ba8ca48377042c29680210b5a119c4dc81bb0cca14a4129885a837712fc06141b1812a25c20a1c569018504f6085852d078e007400b852911ad042e2ae80c3931a) (ReplayFast.packedGroup 6 0x25b61238187222e3f0a4b5c3391fd925a6349895692cb014c02781e28d47048435e8d94893b1a8c24e462f8686078a1f2c62f07ca30e24b1c03708f9207e2ec82350d1e207c2d886f908f1253604681e2929707ac18992c292930a0c99c415f9292057c0b0815d1ce9057e70f815f1c3125265128e2880ab1b6c02a86ad0d5e1a3434a847880ab34ac36d4007800e01522f9c0070be5176e00385da81bb001c06e4667800e199a073c00701cd250600389a49253001c8ae4923800e4582247c007091d23e60038e82915b001c6324887800e23e2440c007168121e6003888690d3001c7e54843800e2ca2166c0070599065600381948d2f001c34b4825800e248a3e2c0071f1d1f060038b2c8f7b001c61647b1800e3e5a3d4c0071d4d1dd60038f9e8ea7001c84546cb800e33da355c0071b911a860038dba8cf3001c8934675800e46aa315c0071049047e003811e8b6f001c8944047800e011a2ccc0071d4115f60038e9c8af7001c3a94579800e41e22bbc0071f7915b600390308a0b001c3d444ff800e3f5a26ec0071fbd1366003900a893f001c3ba447d800e1a8223dc0071f8911e600387c483c7001c0f144378256143c50743dd956e13fc55a43c987920f745ca850717250f762868b64879329dc53c84ff14f50ef6464873c8777001c0cf86a08717108c022888108a10036003805507b100160068005012d0b3e3f2851b08f1085e01a925a83bb012c11690e2821b0dc473440c78b4e168430340618b421812021ca4309fe143456140339922141c5574007800e010c96d804300c2001c1a980c70af234ec6df8d61093e077438187371b6616dc0868da10066102c6c64033937a25242bb857d00663904430885d10b2201445687f10d9617ac339846b01be104c20883f91a9636e43158d98821b26f4086849f1a5225241678d8d1c82215c42e8859110622b43f8847d08f61b2c2f584dd042d0b3e2be84c307fe32fc2118d98842f1f2c3a5856d0cea19e442141dda546010e69d8dad03ba01840038dbf1292369c26c84970776363402188690fea11ec0868d6103c3133c40140439b5a0e2c69a804503ba369c26c80431afe001c06387c103c210dc1e78db30b9e0bc411582cf042e006c99e8fc2877736b41c58d3503ba369c26c80431afe01846df8949000e031c61f88570fda220c21b849d1b66358416781b30f710e2e1c58d61000e010c0d98037001235fa1c5c1dd00c215f40928da71b5a0e2c60283bb09aa0ef426c8d92877b07746d38499253d0eee2be81dd1b4e15ec20c840b1b42293426c8cc124e60f24949438b8f6201843de8739129a36b2030c007018e1e541c5892900c10e2e0218d7e85ab15941c641938b8e252a003c19300c2001a0c9c007018e010c39685c31afe064c4944007800e36fa134c04b059d001e6c3804305c235fc6b0811504d2001c51c8d4a84d3010c6bf80c7059e004413442cf84563eea134c2e11ac2010c6bf82690aca0022134c2e11ac2010c8a78d7e83bb11b42cc8d6d0af1075e12a85ab0595073e00f825483330ce41c540c783ae360a021c1d700860b5c16a8dbf1b06031c3968199098a41fa0ccc0c70e5a15dc2bd8d611b5a134468340c79ac2001c268921d1a95010e15b80431aca075c6c18043024a0adc0cc8061018d066609282b7018e35343ca872d0b8636b436e819904d2352c39681e10aee15ec0e78d3502ba03ec07289d513a614144ec4199833213346c680330b32369c3558493083a36e42de83bb10ae220c0ee849c8087361c0218d6084d308bc6894043a5020b3c6df81b31ada369c13484970086352c40184cf1b1a16fc01887b907ba0ef46c947b9802221e2021cd6d1b4e125c20e8db90b7606cc6b68da710064dc4267801b1b1a0f746c9804309b50ef66c284da859f001c0d98d4b04d21ec494087bd09fa1ce46d987c10aee15ec2098da10d3e1a0c1de4269a03e36b20eecda709b234ea0ebc1d712ca36fc16e8d870366407c0eb89651b7e34ec6b68da705fa1ec42bd87bd1b5a1cf426c870919bd075e03089630b3215ec0eb8dad1b4e34ec0af896883af018417e87bd03ba0b3c2ec85c305f61acc2d887b90aee15ec0eb8dad1ac213449408115252e34e46c38f9d069e36e46a5824304d22462167c0610b3215ec2be82cf215208d44a08d711ade359c69784d902c22b0a4a0c061046a0bf42cc857b1b5a369c69d894112d3136456149659b7e0b7c6b042cf9f5e4a046bf82cf1b0d258e39592a287bb15ec2be85d707b9256e13d827704860e1a4acc959062e0c44557495994ea0c4c5ba4955806e04ea4a8c5d90c0d25362bb857b237d252e30c879304da19522bcc5790af6031c8148da692931a8c3528da724ee35fa4a0c15d02be34da0fcc1f90a0a1ba4306493f8e6e0cb249ec14b12b9031e6b080c71b7d16de2db8dbe911b1bc437787bb111a47ca13fc31b04fd062663187f303121a742fb888c926f1f7c8a9493586b638e2499c6370c8616c2498c63b0c9a2322497c1f30252464a496c1f10faa3f52495c5d30b8a4bb41ec8c4918011276086849d08f52426484815109e924a62e1872d1aed249e3ef8dfa924b05d48c7491f8d924c6a1b2c4630c960d94681412f8b8e04ba48ec5c30dc5246e2e0865492332fd45448a8b0a062ffa02ac0551a7d245e3eb90d69227)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d8c5d0410b8b8e23dc0858654840b1a4496a410f8b82186412d400f9e8210441c58e211e820eac30c82250b8217642d8806f073609640078ff922d245dc2d9875b09ba4b52007cef71ca600a40728f411de60114007805f0ff21ffc3f6886310c2043c2cb8593201a3bc42008ef511621322087cef311ae0f32007cef3008a0e94729802901ca3d041d586190b8217642d8806f05060e6c10f82a104423b741f486790f623b3477c8405040a043c77a88b100fa114443f800e87d31704399868f21190e2e11282b39e820eac03782830736096423092d4844b01bc7298f4104b20fa471082b31de2103401480e51dfa089477b8683080210f477a838b12250ace71080e51dfa089413e82b31dee277c7798ff908b24b52159c5b901ca0894341900d143e218442c88330fe221f415985f108aa0c845d643e99ca63d0403783e91de2103477b80e9080210f45148ff911610fa677e8e531e8209644858ef712720fa477985d1006223021f4c0310b720fec7fc8ef5084201f41dc885710c60fa42cb88c09273087c038490b8b721a0c074900d10b21fc443e84510842242c88489139ff23bca485c21f0072235e20288b0918317b433992d490233364194457d810e15f40d480530c550a7e0ac81e2853b0a7414f8a168f0b323c1518a2a88c3170430c8691045a207c8d8825488372dd415189ea8807334c1528c8e84b71954126c39b0506176430181b191921412085c7850f5103ce2e885ec80df093403789b9267501be03780f2810b096c1328ec880df23040378df70836100c238933b01be042c12d8ec71c3616e4112802d249a19cc04284611ff24bd4760408584b6386c112808504b224e456e890b1d82178c91b8a5105e207ec0d88360821723040378df70836100c99d80df1dfa38842dc8225005a4934339810b08c23fe497a8ef282172304710806f1bee106c2018efd26763af411289391022042a460c08504520a22458cef508463bca037d33b00de26e407f44ed86e62c7a1ebc4ed07ad17b62dc85ec80df096403783aa8813105c77843ab8756096c1318e4c88073bc412d8ebe85173bf41318e5e849f16e4460424d810a08ac144406fa342004c00c8085045201ba079c69b2499021612c824f134a0214489933b01be03cc710824d1bee3bfc145840f1de249346fe8ff913de3bca145c259010a09349b6824f12263bd499d8ef708063fe41458ef2849b021412c8f41116225ec079c259010a244c1278ef5267626944d688d71bee4db44d5808701e603d40768eff0806169477b85e90cfe3bcc2118409049a1b948f989ae91af3d0499d897f13720964042861904a2468404680191226093c77a933b135a3bdc9268dfd13623fe464488d71de525fe04282591e8246c48d0428b884630bc1458c8c92f708c414448d792f60a2c14648b18bb2468430c85c10032023412885b11f4a1d6c1a6440994d62dda12fc2df1e01021612789a505123af412f825d1dfe394c20d8ef12676037c04282311c4200b492686730d223bdc4088ef308120e2c77a481192fe3fe2042c1dd01090a366108a97064230ea042c24f1d7a0974729933b01ea3bdc079825f1dfe106c7788289134a3bf4085808522d1042e779810b08123bd2042cff9010a48da085c5b909a6108c08588b0849f096c1328263049e3b24726828d051220449268601046203d4644866111ae2e82408c9ad073a06960d28c98888315e410e428d935a0e745da424f84b2244c146924d1bfa093c1318df71cb226b41ce8ff91cae25ec2338e5a851b096412791a1051a27fc2208601102126ce7df873f0b8e23224d8c7b700d61fcc9a68b0888830a344ff8259049e186412891a1011a041c22088119fc608c2220c5f70b821a3c2db85b0849f0a2412c9073010e093c4d586210b4a4db44d68265122626c4408824d088200ec4d9444184ca3c84839839d04b226d4066820d00ae110478b89b7020626e6233924c936f03dc7938423193e31841878ab0936b009410e8183057a06c2126c087049e26ac01a806710be09340d8481184b241cc9b680871356188412789b1135a26d4408803502fe06c4025824d849a2aa24dac25920e6021c12789ab0b4a09946da89ad1c5a26d44e4815b1d0a45ac01d819f036225941268774936b0964839808704ca36d40e481cb0afa26ce16d8e84936347cc4ff91f304ca36d483989ad136213fc6ce49b1846203cc07a80ed0dca19f44d7c825017926b676e825b04ca098c75d8eed1bee39424d4c1150049269676e8221044638840ee8efc9347119c32186371122005a4d0c5bd182e18b20c0c1750e9606024cec5ab058d093615e824d0049111e22389f4930307340ef810080db17dc499404980922604036499b8f5a1eec34e4999823205624cbc277067e09ea223cbe5088e2fb24caca2d052e32424c9c74309e9264644a8512931f1efc3d9873c877b070c1de47e184a6270c8d08253183616943f08606931b2e1c5c4850714e9262e5008a17052227aa4c4c6790591150630f83f68473150411c4347868e095204ac397012a11e21f9c18507e602424c3c187004926165f88bf317d22f4c0fc8bec9307061c0c18024930302d44ab497f881237f24bcc1fb0ce90b6616c8e7692e72e2c4f58b8910f62e0a4b8c50d02620c4c3ed836926d525be8438619083d) (ReplayFast.packedGroup 6 0xe1410380bd0cca08c41a0842d04160ca48f987e308ea1ce437789328ecf317c64c91cd155d1bf60f989cc8cdb46fc2938fb08cd31f9c7a34615a1ea0d442f6c75f0b6117863ae8bb68b9f14dc94144d38aa24a0a204c78f08f1048e3d88122874b1bf437c85b086b319b433481c3019106563ee871d032a23d2177c61f08f1042e286810382623a0205ed23d05de040c08583590452081c05e840b207502f640b8ffd01f24af434180bc86b31064177c2ef06b2081c0858409102d0d66114810285df040c1778359001e096486a820b040e28ec3db806b104623fc35986cd1bd50d6608180f505de042c061839b001e09641058283071a0e0c12488f509a50bbe081810b0416081c51d82ef1552205a177c2070206082c51d810b01ea003c1a983a525f2342c7aa85ce854b3ae47be410382160d6432e80930cde0a0c20980cf24b2040c57790332232267c0f282a505dd0d661188207019e042c1cd800f04b20d6407d90e503fe0e341c183290fba1d5c20d84791f621bcc23042679c92099c74244d38b9a06c2245c4d30b9d0d661ac800f21aa0e44118820702160e6c194841b0bc2103c00790d50722024c30a44758e3a1ca423c4359801e43541038231021609641ac832907220e6c3f284790e3a06d42e68383049223221acc209040e08c4085800f21aa0e446e0809305fa033c1cd82590652106c30a844301ee0d6437985ec86b34be42c981f308c2122c23a8c5f06b2324230ad2f90b2607cc1cd800f04b22bbc88c82ef071a0a947c687dd006617c637984788bdb11e447187dd0719178620790328b9f31cc2138c9689a70a941308c5e881b3c2c62f428b8c9a134a112c6190b61042e12c92d5021610341cd800f04b22d6c114822504160a2c326838d0b2f10440614593992a0a94674410b84b24b54206820b040e28ec12c8107019e2d6c085800f1552342c77786c50f2e33c41528c9a8afb007c0ac40f380621a0c079425d9cba097476245398a1e04c40b444558f2e0e32206c259083a115496a840d01fd134e1cd861905060a2a22ac25908aa4b52264c0e50a710cfe19f81e288ab107411882fd040e082c10f800f04b2033c5ad80ff01f6439422181ff06520e3447a878d08aa032427e848b192e325462f8aaf10122c7a245c2a5219633a223acc97179a325222ac00f019e439412c838d07061d5c194870301f607fc1cd842d08f21bcc8b4845508c300cc152911c806700cc64a44559e5e3c4c71484751e1109861308bb288a34b5c5368ac0885b0ca420dc7230e6a11e2204c401054a02f2200cc5f06062aba1fdc67b192e31cc677842715910fa60e681df02050f36372883f01210eb63d987c30d310eae4398c1e874b2a9c1528aa2866b3c341518aa28617232439d41619c8e05847ae42a7854e39b2112c66d04490ace47f91f2835b06b48f98aa8854f03a40728e3c8543178463b429d8fbe1a6403581070fe61b3447f428b836219520d6c0bd035a0a941538303141106b614582a5035905860b0815b1d650a2e4e682a71571099623881e30ee21dd2037c7dd0f31003e007841300dd088e14e841a840b086c46f877103c5021600d88e880df0acc007808500de1a6c116821680df003c0428035056601bc6bc867c80df081403791f5192e081c1148ac918e60c2476e4205856609948fa8c9704520e74776408585660214037828304461a6c34e8e7f0fbe081414e828b1c423bdc0758a35142e27ac103822b14160c2c76e428b84ca38b479380eb0541081603791190566021406f822305061a743f387df0f5a39fc339800f06da388477f8ef7040a29142de8f5f1189081600782b3010a021c12c84211ff222c431183f7040a02bc972842d0515088e91e806f22320cd4159808500de47d4103822b04463bfc77b8edd0cfe02f2111d1f50456081c12c826504460db41b08eed054a0924557824d0bfe49aa19ac2b3010a01bc140810303ca44648198aef001e024c33e82efa3ea33a41118c9715922ccc10382310fb631cc17e839f084e0524427885119de42f441d881919a64454177848b19ba0cd4671438b8f6a1eac39d436d89da0dbc1b68b3685671074007428b9e62099477d4085810a0eb212dc0870afa45aa0aec15d10aa409c03142258f761ebc03581070c2a4dbc47a873a840b021c311906112060fda007cf410822003c1d58f4100de0e6c12c80ff040a0e947a0820500de0eac12c810e840b003c03780cf020207ec14582051ca6396c341822504472ccc1b68c96840b088c03786650d3e1f8c3d5800f04c63bdc1458df501be3d041d5825908121a0c2dc900d10b21fc443e845108423fe47798205043e134a111c28b04c63bdc00780ff01be3d04204868304c616e4018900d23ea216410f87f110fa17b426984510b9e3bcc21085e8840b3bcc2e885b9049e403411188591dba21f4195845105e222c41a69060801f3d0412c825b040a3d0400782630566105c72a42b3801e098c72d8f4104b617041d5861900de0e6c1598e1101d60e2c332868f0bb216c43d486791cc60b5c72742b38566096a1d2c66508c10e2e12c8f4104b617041d586190caa003c131806f07360a0414185d90362042c46d8e63043e081c11585bf143e3944929876684b73d04208825a82170e6c08542a1946e0dbc50b425b801e01bc12c92d5044b)) (q (ReplayFast.packedGroup 6 0x3dc23292f908c24a74141800f253a0e44067839b043e037c03584ff0ada082424d862b02c1094e035810b053a49342ff80a3016602bc007825904120094129838310460a0c87a4253853a01cc035810b249a45a464e839b043e037c86a85f30832118424d8f3082bb1eec3d7873c82170a7492684132066122a039c06b045a01cc059829d03f603ec067924c80e701ac116825300d601cc085829d001e096407f81cd08b61c7c5b18e2e80e701ac116825300d617fc2fc810b043e037c007825901fe3cfc0e6845b00ca419c7178fb100e61e4c30e88ef0f7224ac133815d1139094e085825301fe1194245410b80d608b4209810b0b261464057806b0bfe1cdc051829d001e09641f48add0e3e1edc1c18a27250a0d449448cc71382056c147882304120b0c012471f8bfe1c7c2fc850510d20e243afc75b0ebe23ba2c9c00f04b24afc2454403a19a3fa2085c78d08263274051829d015e1d0c3c68c23001e09641c68563152a100c2c9810b25f11e4e379850507191e3614e848b08ca40cc926448b853a003c1a98d0b0b264be49268207091518962eb8fd28be30e5c23c84d989b2235a1d3c6250b650a7614e80b304b2003c1d3829d0166119c298c25900d61804083800f136e1a7224dc49b1c520114789449b943a3c2482d8e28867f1d6c1a8429d9056094e116806a817b0cfc421406b80d602f4144409d91921ce2035c9d304b2003c4dc89af04a601ac083809c84a726bc12c806b020e094c12ec7df24e9094e4d7932d001e1e344d7829d23de01ac4dc8069017a003c0fd82530f5a1a4c4b481010196280c24d84f7107e120c270825c893702f400781fb0202032c50189af053a47bc03591bf04b9027607a869f0fbe027214ec25900d6041c4d7800f053a1f7c3cb8698853b0964007838d00d626bc12987e72345094e4d7825900d6041c93842519fc241dc24e406b937226bc00782590fc6094c0358bfd01ea1a7c4f380c880d7096412989af04a2159c32391f300d61fca128c0bd135e26e4033825304b2003c4a1838d03f646641288e2f23e61eec03586610192126c60d87f3003e1ac49ac815884a326bc00780bd1372019c1298259071a07ec1c2839712861f8c29882512342007c06581010cea1a2c2f8815884a726bc99689af0c8e0a74391872f064a26bc3f189b900ce02f40078259070a0e340fd8253016614c2129c4d9072e09441298339265e11e400f867500d6216a298c00f04b20e340fd8385135e1f8c4dc80690a621a7c7fd810113ae20fa298c467135d0a764d787e31372019c05e800f04b227fc2988793053914c612c89af017a26e403387e313fe1c6c0078385071a217c26c81fb0166268c997853108e2094499789ad0af219d40ab81c30a41268e717904b134528062328c9c93ff42bc39d86f50439279e3c9809c84a3188412849e195b604a45a149df81461d0a3b0c761256927663ef86988de31bc410e40dd8b8e037437149d58306078c08c835093a702f499d485b82b213a442d457d803215f24e6caab1d9d27267f4916884a30d0412849bf87e221c24dcc0bd13724cea4decc9b13771b1464c48099902202463849b9935e20ac05989af265a003c4d78259074d07360e681df01f526de3ef838c8caf1eac32b49b59c0e3f724d8c5530ec526be05e924c935b15e43ba41db8dd6076a204c78308111e0691a81cb0f0123a607b80ef03c51e0699785a50ee90dfe3ef89ad0f0215da05ec37f017a23a48688222935b19941cd86350fbe19043c089a5874a11e24bfc7b5067a0bea4bdc04f043524e62d2907c810b00640424913a4823bba180c32b0602205a485c04100491db65ba8b8f235e2e221bfc0bd11d20dfc3b6869a92132dd47858b8892071f743a948e9817a47d23c6c25907190dfe4748647001e096405e89e5019e1e341bf80b322be46c4872478d84b2003c1c1833911d202f432687810f1a18641cd890311920a0c23c490384b2191c2ae864d001e1e4c3c0878d0736041c23c8579074a16c446f8d190f722904293842c91ef19941cd87e3119211e2474c0bd001e09641c688e91a22088a474c59713c9238e27e933091bf15e410d48c588f215e41d2821a8edb088c23391f488473b9477084231dc50b568028908817b02f4007825905aa1db485987df07091db616a80bd001e0964323838485ab02f416a90c7009e231446f876d1c5d237e46280bd040e19948f99300918b02f416a82070416231451d90c7009e434471891c11552104483548c5918a237a3c2c09b0f09237e16a80bd040e082c86381d30cca0e6c11883290fc6237c1a886791265237e3da916311b5231605e82d50416431c0e98665073608c446288db06a2106c7d448db8c2e235e3ad85b0918b190c05e42d5817a375416a408580220212350cced0d4233ca460cd190df616c2350cacd176631d2096c6eb060a04b2216ce8126923cca16ac00f04b20e141a08249118210b405e86650416081c1048a3b1c6206b4350800f04b20b520d6c1ad102d1a860078259071a157c332839b0d4226cc5548a4a9183033c05e800f04b2343c1c648b18a524074290487f958232842838ca287bb0f742868503195921ce0f9915690ab124c6d7848f013505b60fb816d0f423712404c1fd19d51ece4ee8a37139e21d451a442d817a37541cd800f04b2) (q (ReplayFast.packedGroup 6 0x77407f446f8fc21c7c007846f0e3e19b4234d1a31dd10c761cc87e703fe47bc23486ff1fd2145c6c785d9217e166c35e85fd0eba1fcc23c42c1a0ce301487b40a388ce19b434d8843063a083c1068933046201a405182c1019643e2051c69b10860c7410789330c6e4cdc1068e8f0fc219b40078069058214c405183d912ae4e249aa84fb1309210e336831d04620c743f080671612370c38f800f178a2f4c503800f17e62fc45dd8bed08de04242b28be68fc3210c3f0489d81f203c40f1485b969e29bc5ae8b5316aa41145ab48438c020c72336c4670cd91e365e9878d0ca920ae4608478903f2f4c9ab86548edf23642b647138fc6089a385c47100962b744b2466d863a08ac34d82290921088e2f2869111ba088c38943e987d22a2a2f6c76f25962f8a21ac71f08dd0fa65418a911e3e298a1b0c36b08690cf65428bf117762ecc5f6431f950a2eec8678bec863b003c01a8b50853b232404e877908f109a619e82c6806b119c3d989270f66207c18e821f006a09a423380ff15ba02cc05789c3105632ec14e90d10e160e342f6429d88ce0c7440f803504d2087c07f8ce70e3e20ac65d800f063e028c0598add0bca0a7461c838d069e0fa46e883610cd920ae10f80ab8b82425a04fc09f01560092134c03503ba32e410f881f063a003c18f871f212e496c01b826900720fa2134c5c31dd209a4216403588ce207c38f80351b86003c07f8bf117e62fb45e9893b01662bda01ac467043e085c40f8dc31d1e003c01a89570bc610c47e98984806b003c40f831f043e370c38f90e724b6033c01a810103f611ba40fc4670fc6087c18e87e10916003c409c07f0d39122e34884910fc61bd41cc89230d1217d42fd91b10916457c02590d104311f8623387e0870b0e344bc83848fc31f8c34f87b3801e01fa18ec31d0657003c5e9431d88ce087c18e8cb90fce2b3a18ec21f063a0cac00783070f662dbc77487e10bb24284319899b08611f8610f8b6f1d1e476c92d80af12ae10c23d9c31d0f2f003c354431d88ce087c161c7e3159e43443328e7f16b6430c634848b05850c1e18e830715011e4e5f3894717d91e361b48af68f0b1ea437042238d82088a36ec6dd17f51dbe1b58369160119b65f8866d0dd22fa238fc00f09fa47bc35446dd97c22a3c57f8ba718250e9e3da83a68db72a149a98bec88df2a145f98bed08de2bda1d8c3b107190c7e18f8be1063a2a3a18fc31f17011aa647d8bf086132d3c5378309169519b65e98bf1168e2bda2bcc4710af119565e98f0b17d918be3e7876f221e46b22f6c34d048e204a25ecdf90a3212f4611448d891a026a14fc7610ad5005e3f18e8f002e171c39d4047808e0a7a1c4c9b10711164e3d486da8a630fc46fe4319862e0c4418c8aba8937199454f4491883a03fa245c8c9012911861cb81e2881f23d43cc43e98046149a1ebd0a716e90dbe00383d703c50d8e7fc88e286af0e640ab862f1fd10cd624884d4840b081464d836318f5088e3ef8798840b0dbc1ab8c86835b3f4c10e41a3907e4392087cab712c232d2039c2fb00e61eb43dd8c68801f003c0d64107a6b207644384073874a0bea035c1492456473a007c073044601ac11580730346497c035810f0c02081c083800f07d201ac348807306a6081419a8ee51c26285c51a84271415068e0d18417020d068e0398223021e0fa4083806b0d2201cc30081a30d5208ac11682071bde3c348e041a380d617dc087839b020e170400782590c3216c40d1806b00e6041c08785f70b8218642d8868f07361a243d887a902b61e120d1c6010d121a3c207855f0aae068c68c8524881f180429485270aca068c68c41238cf2048a1f4c41d020d0e462fd87e30bea1c84282809507090dfe0469180860300e46e88234858709542ec8f9a85471ecc5184107820e01cc11142898a8e4a0a0dac339058e16ac38541ad80e648f2083c259020e01cc96a410780d608ac0878207036a09640358601020e01cc0d641b5801e06d42098530840b01cc55782a3139d068e2fe85f70f6a23742f88388821f4cec039c10f00e647d2087c10f00e601ac007825905120e6c0678665034617043488b5b01fe040440f837f03f60e220d1c2890346119c73f41a380d60a2465c90d1021e01cc00782591386068c18080392362238c12a8fb10672336c29341a39056043e14480cf073601cc12c806b001e043c16181fb013e068c05585d912ca0812087c5c116b6299486a9097072223dc08742c3851201cc12c800f23ea119c4db9002853b26ac2cf87e0851301cc144428f8fa61f2469042678b7e287479c425386a21d6c2f641cd8b861ea436e41af9cf63b3c8f18e1c82c317643ba415b8f521ec426a410b882203fa039c07304b20a740ad806b0b82003c5ad87970ca901ce035822d02c2042c035800f04b207340ad80cf21ca38bc03982830e3d01ce085829d00e603fc23284611f610586035822d021601cc07f84650cd9042e035822d0215056e14e924c8217028c05980af00e601ac00782590216056c1cd81610bfe1c7c1c188230506082487a802482c3462c819852682b7042c05980af053a01ac0078259051e058439b84710e3e1edc1c1936d250a4a240ad89c1035e0d440e381d3077505860858073001e096405992bf0a4d042e039829d021649348b48253081e) (ReplayFast.packedGroup 6 0x46c45fb80df075e4a9c01c89730d0a13f46e88195061a1cb42e48cc90b423fc2342c0df12e628e44cf89531aa6154c4dc84770d0a1f6c5ce41959472037c4b9832d01920c9c6e8861b0f6e0bf44cf89531aa6154c4dc836914522e44186871f12e2065452b4a2986b2293a512d1a703b903160628ac08a830a841968327073201c48d883af0072003c4c580590a821cbc6e88a4f147626345a2899f12a643a415589b919d21f6c23b4541864e0cb4038898b2362255c1508399075e00e45128a3b0e6a1bd42a08a290a4214dc27d4a3b807228e68d38a4e94531cd42a68540944b0c9c1968071131646c495382a107320ebc01c8dd1131a0bc421649e187fe0a8230fc7570dc515062a08d530ea50ebe64e8b170c3e0eba45dc12902d1187e30d861f08350a864ac82a08edb3cd453742a1854222ec20f42a180720a844c580710eda3b94150832d0e5e0c9c4c5803900e226046fa895712aa1db4178920a910b07ec858476d98fa003c27e8a4f019e347c080899f168a07ec329876d055622124aacbf712aa01c2442c9b906d238e44f08d2115b61f3c4424a23a0fa26842bb823b208525e64bc8d8e943f0b5c76948f98ca61ecc47c4955a0d21b2c4aa42a180e20a844c58d1f019e293a042c7dd13161ecc5a4808521aa237c826862113820c9c10988f4854322ec1504a1d8096313c46fc75311bd286687489db84760e1a150c41f13160a8431ec5c112a10a8620f803924b600dc025807112ae276c0328df51302262c52780cf020207ec4c68a0f064e0bc410982a10f6e1ecc62783510c7a44b2150c2a121a9283e4ac8ee885430a8419388f905e2341468b8efa931b263401982ab2239283636985049413374484449db809601c401c89571302210c4d8c32d134b0c64774482f822a20ba421c84311c61eb43da88de934710d4165461d8c42187423a499782524c6a491c3990dea248a49ec72912790d1e310834692fb019436d496999a630c414c8c8e82f305e44be82ab147924e61cc89a48c7b159c31e429593460a541558ae290ff41bc04d437f847e265a184c89d12720dfa183c3070611181e2d2859f12d10f262d2859f0c0d0c361e4887e860f0c1c5dc830d15051c7e4cf8e390e3e0aac4d89124926b11943e183f90ad6276c65443dd87ba24d415587d916da2e248678a74926b326c64a8c5f155e1f2c86743dd992e33c4674893519050f2624983dd07920aac5048ad715b528262818d14940f1684664487f94fa21fc501c2ab079127de5bc8ab293cf334c5c282ab191d02360bf808c93b713a429d889c93af4b1c5f649d3809a42e24e0c7b50f561ce24d1c9a31649173e2e7841e80c3169c03049b996562cc24dbc6ef11e526c66598b4315b62e9c690429d8fba0a724d7c121244e09040124319863229ca4d5c2110a69268e571829116190a56571829516052686901804b2402033c1434997842616c24c7c0152101262e01a8070927f183c4d0448d8926123249ec71d1246070a12dd23504b502563f18094886f079c21b46b98a0e24f232dc7cd0cb507ce0f986b88bdb08bc49f436d86da17b20dac26b036914e618d8538860308b4180478185021e024b6c00f243d0ad600782b48563003c15842698d7609a2147c7d1051d07b60f6900881a7034c4b6498588c63fd22d1c1510b45121601684848c630ddc5934323a3d60c8a287c1f10c61059e2878166915b0e64456426384c630a21afc35f1ce125e67f4821326a925be4b78e8909323d324b7c49509463a324b4c5ab12dd25869378bea928f27dc772493b883e15341fb429393160a4c1548c20925b2c7449647718ee20bea496d1fb193524ae13d8997070d119e5578129163d0ace13b843504ad00d601a80b508ce0aca21ac277067209ea159c435056600d407f869b0936077449b90c921d246d2298c6bd25be3fb2159c0350c9600d405a82b3265a081c29849278636329a47dc31506262b4246bc3131595231e3d884f6918309041a8484389fa276a03fc6010c9201fa416c2ff06262a92414c1b111ea263a409c11d03c50b065c48e6916e90ace15982c0901338348978ff6856708d4159437195ce2e3c1b88b748fe71f8c39d47e183062002387cc95189a1c3a245c48b16691c3e3878cec8f9333b46688c951902281c3a686c90db91c7e5cf8a7b172a2dec5d38aea8e1f1f3c6be46dd8f9e49e4463466d8f921b14387459b901233b22c3c601044d15ee3a184f6891f01a43728743023e13ea113c7df044e1a6432f88f50191122e58c8b3703fa2c52237ccf3166a31e4642408d811a095a160c467058110d632580348567119c15943ad823e123a18ed17504ed0b0e3e6882d0b0d0b0685d8034856743ec01a40a391ba11e201ac467006a1f7c00788130c8e00d203fc7df075a47ac11382b30af623d201ac035001e01fc65c8d1101460b0410388288583003c03f8cb9014634445e284348147119c03f86650fc639fc835869f09160b0a03fc66d001e1f8405184670e3e11bc8f781ff0fce157c2ab8f191fb20b0418e8bc50dba01fc5418be315ea2f5c2998bb880ff003c23787e70aae1f8438f866d0abe028c8f78f1908ce07fc7ec82c1063a2f1436e85e50b361fcc496805901fe01fc67347f3978e2bc481e8bbc8b372a445408a6303b62a1a237c7e1001e2814237453188ce)))) (q (q (ReplayFast.packedGroup 6 0xd0e25084a31d250cf642e870513210cee31984f8862f011475a431196de18cc032430d8e4a1c6428287a912390c260078b51001e2a1418b8309006a36dc70f43099c862fba183c45b10f50c06067932e85e73bec16e8f3285b300e4165407980f21db2087c827021d0a261448c9b06ee2c7a148cb8f16ea0d6c5b8428986d635aa12acb3119c22434676423992a604a44dc4217933e0da44dc41dd95322a4a0ebd19d004907167878f09092e3c1a0caca5d05b105e6269841e8017085c005411983061852047c59d216d011e5388047153a0a4455c40398232204a005d2670016102c005807108ca00e2042c7e5191501ee19683270fca1bd439c40478556296a01cc00b00f6021401c8071008e14842f6823502f23fa2042c98b149e011c03d800b0a5201c4042872f0a422fdc11c8727236206542bb808f038a1de45ec41c5a0fa177404785ad1a622f620cac9a107361c9c3d987a901ce41f4310859d0c3e0952042c98b010a293a0bcc39902ae06546c740858736011c03d800b0a522fdc6d784fd00e2110c4c58059010a0c9c4d0873b11fe1f7483e85a70592279c0bc90f312b20f720bcc04700f60c9c2908071001e0c1c18484e9154102161cd804700f6002c2948daf0a4201c407c80f10072055c6c7889d0a623fa439a81dd0822197203dc085046a01ea047d07d0bba16b483e85770b3a0a2203dc085011e01ec0238327209a41f42bb859d0b4e40da042c08f131602142e181c4810b262c03d804700723744186808f1d0202144fb813114e239843948972810b01c4023807b011e00e44c58dd1061a3a0400580f102f204c404282f303ae1b4c411837f1f850bce358908483af04c469892991591021601c8dd10732003c4c5808510b6069e8bf8a8c82f3011c4c589e6811f023c11a808f00f60c9c39f408f808e00e44c58dd1011e031c5fb906f0136279a047c98b008e01ec01c8dd10e7e0bc4186842c80f7262c02381791361011e005807108ca075c11a898b149e0c44262898b060201c417983110dae1b3c411839b03ae2fdc36a800b01f203c401c808f067643cc5ec838700f6069c023433b801e0c1c77590951dd90cd632982768623075c11a898b149e075c005830105e62fdc39f85191bae23fc1c5807101f203c41cd89a1008e287483e87dd0b4e0b2418490f3066a2412184c00b061224120ebc98b0602075c36b81c50602075c038898b00160bcc0788a4f007212cc36786d70732003c41182131f86070c1bf86210db6039c7748e610ed9075e03883011316002c17991b101f203c44128039067a075c39883c906222d240c6841105650c464c5800b00e20c0417981d7079200e407880f9104a46c419e8731073207142e088df0cba3f0c19d90f317b2158c188433b84aa3eac456890483af262c52782f3060223fc37a898b001600e403880f101f220948d8833d0a3246541cc8fc303ae43cc1a182f706750d0e2b2917283af0d0c45681d6868715941c68904867b1cfc6e880c71fe10c462b2838685e7262c5278563001601c40788301062246c4193839905e6227419e87b308360d1c7e1433d87320cf219ac1a7070d0c464c58301064e0e6401c8dd117ee0cd4005807106860c4219ac72d066a3fc4503856c86871bd41cc83f5067b0bcc19dc89d08221594495431180720c9c6e8839913160c04038800f0f661b6c5a490d505e2084c2b2854d085a187447a430180e2002c23285631316293c4c587e9001600e4038832d0602149c188833b0a9a288a19dc0f901e20e647f481571b1e0cf435e889d067609ca188c3190602002c29384fd065a262c03880f901e2003c22187b316920c4486a433d86ae10aa188c33d06ae207a180c00b00e211941968301237e2692180c0590016110c4c5860b065a00e46e8830100e20c642088bd906a63bac1fd8eec8603003c3548e6116210a8613b89db04f50a263be86e284730e640ab8fe9113a49fc298834307ca363a0eec23907590656298889c81333eb4359811d02321184163408f8822002a03dc4b9079501e618b8311150501de60a8996801727844ac800a80eb1f7439d400b832a262c005807500e217b430589811bea255c3958955128d01d603a800b00720654150898b00ee39947a58f571ea6312c42b8fc103ba0c0413e91a700f63cec311808f051224ec1864077865a0a84193839900161c8439982ef00ea01dc8d883f70a7a237a03bc039144901d6005898b0c79002e01c800f032a0a841ef8ee5065a0c9c38183990a821cd4397807101be3c147928d9b1cb614b47888aab006217441dc885710c221643f688050fe2025c04c92430bd6002c03a807900ee063c76186810cee22a41e783af1132287440e90df0e8a137c8864541832a00e47728327065a262c6e88071193a2634791419580e200e40ca91a7153e21ea0cac039001e01c40ca84fd0542262c02c91b1149e033c68f8101133e254c5a2868503f60aac2a089b919d225c46694973a1ce16742d385790ef61b8a46fc04b03ba197446f48f5838623d42b548438626254a0cac0710072255c4c081951316210c64e80651411210e4b988431362155c2804a09931a283a421c0391362012c42149738072282238fc5cf04ed186e4fe87a885df186c1774541880a15349418276832b0a844c58059065a0c9c1cc854100e2) (ReplayFast.packedGroup 6 0x4de09c813700490dce3a8837306d22f723a8cafb06ce2c8a37cc11109f5073e0e78478858f0b24163811d20c50b862d386f917510b6e4118fc284bf0b8416d825f1ced0b6e16e82db1d0d0b8676e8eef05c239d21dcc7ad07711cc67728f2905ba3bda38ecefb26963a020efc1df0f8621c20bec17d012119ae35e81210cd51c3e00d84408e0b0c941418b088cd7035433588708e073ab401246b99cfa00bc72d4697882e01ea0d0c20903411a1610485348d0314d410e4677822e264a338c22f001501ee03d8671001512d625a8a548ceb1bcc7d04671845201ea333c01525b1138e2e8905486e30e5c1624279830a0dc2138c02501aa26fa0dbc697036d084e114800a84230a1491b407b883a042c14f822b00f5075e2b284e083430a0c29a4187a1361dd204bc6c9171d01ee04b807b04e2309462c80970ca6068403d85c704da09c40eb91f1065a0c9c2af838705e2084c108825311b609e433b8187027e242a0ebc39b04da09c4104820704160ca4479893d0abe0e1c09f904b21ea01044c341a180f609c404b8c2518b20a7c03d809704e2194c104820b11e6068496d804104da09c42af8405070e43d427181d68343081c04b86510c7e06841944613993633c414c8c3c80f7107403d8097184a31621f1c67504ad06863f2809c80f70f8c03d81a108e2194c04b8283065a1f9430987a91a6116360ff8b6680f701ec0d080970b1640cc14f407b834201ec04b41a188e2025c103820b06521f940d088f30f520a0c1f141a1812e081c19487e50412199c28e851b0b1a0f8c238823b05060a044a08195027e068444046678fca082c4db873887cb02e4012429f87ca0a7c51982ab142d193e84d868507511666137810a812f025c137810b0b3118f61058283036116662cc8c588c47159414445998b32104466286668b33204404b823b073609b410582830b3229fc2088cc523ee3bda2ccc6190c9e06c2246c325246d0cee09c833a867f0abc63942ad85e2492a04bc41d012d09568b48fdd246d077617a8328835f27340d740978216077412a80970e5e194c36f41dd84aa0ab419f861f18b243148fb920b0d46077219fc33f18b10ab6139835304aa025c313813f07020dec30f8c5909fa0bf486291f70f923c2c64d8873155d0a7e15682a9192d0a168628ff884ab31642b28273218a194c04b83870402131c020866704aa1a0410482070a321cd4142864502b2194486286670412082c34088f311b61eec87a89870b31068e10e8325043104be0e581b6812f025c0858c58812f12343298097025e0a7c86288a50c4632ac8a1871d08d64d640d14623914a431402080c91f86138c338820b082223cc62181a38086068a246c273012e200a1a8c3250ee90a7e36f84e10c4504be3298273012e04fc0208387053e04bc82590f52136061c0128351041231621a8c3270422020214fc2730ca60e1c31e8097027e01044e080c9053e0c94340923718b2426c79f835100ca12344b446818416082447990f50a690a7e3298097064e0bc4139829f070d18f61398097027e01043298255065914be7858c8e867f431423540978aca042c04b80410d0209cc329833f070e3164105863d21ea23ca19fc09700821a04139865304ab0ca4178820d041e0e1c32888f304a643d44c341a3a3ee3c8a04bc33f012e04dc09c863d0346316204bc681067e09cc1a98653070e042c62c8325024a11c431382fd06b243141058fc3127a074c0ec89c106a240145b58c230a9a19e43e391f704aa025c64a4255913239a4676825516623384563870f0a5e0f8219fc2730d02194c1948fa9041e081c0d98273070e316484d833f11e51a062b2832d064e0bc413986530d011a1609b813903451a061c38a4f0cef48141ac8fc30c26074c4e083508ce34314333c3e508d647dc3fd463d86b2138c7e14613927a084c193444599e233b42228cca812f2abc35c8c9080fb394c77880311ca63bc43098861100a025c921807c851f0a3c3e687d71a4518b6316847881ab0354487404f809e10fa24ac355163107162a181c5092a128479645ed8bda3bda0d5c1ab0342078a319c013243518b62bc86708c4b02443a1462393d23cca30fcc8f19a60abc515461da3062dac35d91a88a672abc58f8c990a66317a30ac7ad0f6a1eec41546139556382a03ec07d1e7918460188e5a8bdb287c79445439df60b5e79982d71da90ee63da87bb0f7e20aa1a2cf2905c239f2166c3b90c59073e3108345039e0b321b8c75d0a850b061b882c089671f4c7a287d30e190d5e2db84b306ad17ae3a88798800f001c0f1800d01aa0092153c2a701d203ac70a434b801e0d2a045c08b12990d5e2db8356817b4cbc05e45b3822a1f022d6cfe51ccd15de0078bc4880320b420045418fc602543e0453d898e15aa0d2c1a5062a235a298c00f13e911863088b3a87733fbc1dc429385261182282c6131bfd137e31285b10b66231a244c7b10911134e2e29096869b0cfc135834c8967090c2d8446196c227aa1fdc31b17310fde22c8ff8867704dc29a40c59ba20cea021c043018901462e292088007014400143e593d62dd41578b8a81fb104407e42f385e63ba21eec6670619088671482211dd1036621f80d921c50f3e70988e686870d0c74484a51ea10f263088eba875f1aac2d84357a24216c21a3cba920c9)) (q (ReplayFast.packedGroup 6 0x2a199c07106110c7636190912011096e300850084730a0412d404fa46e013c10e41c5932a30ca0c3ca972146273a07bc393071e317a059c07d0922104403ec239064a040c01a80b301ee0c740fd851516ce01f439b8733226a193c0078a010f2620742a189fd022a0dc203ec0b301fe0c742b480f7226a02cc18e81fb16ce08e4192810301be426c872800f030e1e0420584290b4a169c1fc85531abe18741a4876317a2106c0e2807c863b02cc07f80f7020608e405982fd027e44d422d84430aae3cfc0078ff902860b5a07bc103036608ac081813f0ac608e4081813f0dfa42ec22d844301663cfc2ab835305fa22147fc814301ee00cc2aa40f7806a39a48aa40b38472040c01d80b5016603dc09d813f0012168c2ab86fd0ac60db418e8737001e1b6c2a1431d806a3dac18e42d78db61e32156c7ad222508e6115823881ef00ec05980f685174a4466042398516042c11c428b883a08e619980ff08ca110c17e828b0a5213847d882391f520b5c276423985160ccc07f8465020600d489a813f0c6649442b490e506f622943f4823885170ccc07f845b1ff21194221810305fa0ca41b1820d096a0ab414583b0855b0ccc79f909b02060ab41d443b19f621e321d4c103066603fc232883906520bd4103845b006a44d413b8b6322ea1e3c23c433382060ccc00780b3027e02d401a86fd0ac60db47b588c31e010cce0598103007603de07780f708f90c760078bee85170a2c872423984ee0c744a48238855b1b2c987828b819604da11cc47905ea11020e7c41d021506d601a88a902522192093c00f17ba4b8460441038456040c09380fe835f00d411c41278166073c0d787dd064a049c05a86ed083206d40ca82ad06e21d5c38741b58fba00d410590d50516235a0d7c1af024f073c05a83a907061d5c3ee83250af20ec40da81270ace032416490d52491049e1d48325076206d43518103039e02d41c187570fba15e41998aef0e46084427d81268763040c1d48325039e02d41c187570fba15e41998add1d2e021c513841b08f224c42b1890c8753040c56e80b5039e0ca417882f50762021c5138408839f0ea42138103039e2bbc3518fa91846327420c84d500861c720e7c48d0e461cd419280b5084e00d497f87b3039d12367d48427832a0ea605a838c866707fc81988de84d3130c20f41cf839e4352130c7bb0ef1040e20881028363003c0d8424985aa2662121cbf117762f4c2138a848207104c08141b1806a2eec5f88bed150a09845f7410388ca040c007827b21360ea479f81af03620824105824923a2090a124c44305fa13f43c6424380ca1b6c38e41b1806a4bf20d7cfa90329040e0d781b10206033c87283830672197486a4103835e0bc41348fa92136040c0ff87e51359040e0d78fa905e21a8c13481b1091a003c79f87b3083613d4081840b09a9040e43280351232040c38041b19f5209dc0d88435070e42d445b87dd0e0a19e20d7cf3f213606bc1218333019e43941c283830762092498e863c8667163c121c1af06a63e64121845f1ff2037c19942438886003c4858ed70cf63b620d7c1af048606c42c7888584ee08fc11d83871da218f22c7cf9901be1234199ce1d1dae39ec5728ed884870ca417a820704ee00d412181ff08be03ec5b1831d0b1e11e2121c32905ea3cfc22d83631ff210c421641af8362102c0d741b184ee3cfc84d803503f643941c088a50f7e032c18e833311ce16943ba835105ea221423c41af8b9a09dc10f890f064a06bc105823f04760a0c0d88386835f09dc01a891d246e173413b8f3f08ca06bc49582430682232420d84f9008610b2495c3870fba154420487830e1e1de20d7c0df035d243e13b8035121e247622d8b62921f0ca417a8277121e0ca42e6803506fa090c1a0893908ca1fa2487c409070d22a600788a915e9243601a800f0f263e345f74865801e00d497d414d98da2b0c0a68aa48aab00d49719155163e119c557855526d51c0600788648a5f010c29744ef89de177c35a8700921700d45468c09181e3d245ef46e18e56018603086e091cf1efc87548df95ba1dd246dc7af0f6e1e622edc96f167d13b65f68bd30e2e3c2a1edc5db07b50c76065831c892b13b41b4849491af17342f548c7801e2f9a3c7c78f0fd101be3ab806e8a5f14bc66848ad98de3fa20b0c161046122a65d78afc90cb21945fc41db97ce2eec5e98bf115ee076c5f9426784ce40aa443c05700491a9e1dc84fa858f1acc16344ed8d4e2c7a1b3c36725d62bda1b3c36709d922162c787e8856710d44ce82b29103200479f46fd8ac60e322c0c5810df921562c0885503de288242dc5f10b6521562c086fd156d1f363e685888907007c241857a85ab374416a481f840e4b4a40ec54316d61c7237ec1f70df90dc61b88988902725ec8634811928e0b4c94a8ed28c5f1b1431747fba0960e1a3f8c64b00f51f262bc821c8df30ee427b41418282483437c4703857a1c0a3e3c6b311e50eee12f9295120907560ea83ba86370c6c5d147c3a34a097a1a6c75b069908161028bd0851f15fc14747bf816222123c0c1d30f011de63d688548ecf2aa43b343cd80d20f323b6c377125d1d461cc8886874f1eec1d34017802e1a6a02ac5c300a90eee0e383ba8a13142462d440f8fba103a317c36b0c5d18960e881d90c49) (q (ReplayFast.packedGroup 6 0x407c12f40bd87722324293408d8b2e37dc04680bd0215023630c808d1bee008413680cd265e4392066c565017b157c0aa86190a42033405e41558c32004c01b91a10f7e095a066c1fb003203340aa83e2817b14846fb81fb02d613a405e83b1119d02f630c826d100e02f20b5c5211b5e10446fb937912ae06b20a5c14b071e002c3c885c7045205ac35782a7032505964e2930902c9064e357904d232d05ae3c8816b0326188c69841938296171c0b582250bc617742bc81930f220c1c8cb87e5028207962088ef682d7064c0a5800b08e2171c3c8929b00d21ac4356816b047608f40678ce505061ea43f48727003a15ec8b483070282010c2cb892d08223da20b5c6ad0d66169c0a5800b0b8e1e4494d806700d208749c484110091052e2e385990f224a6a0a1c9590581050601a80c30cf104064ef8956818705040618101001601a40338035016a110c4ab898102960e3c7fc8143240e0f0c950859d04ee09ec10e8b63072614d40b584f9075601d450c416b8de636bc525414382860efc0b587ad0f6a1bdc22081af819e20f20b5ca1509f105060618101001601a405a844312ae37d40a5838f02d61bcc0a085650b46146423984bd0dca0b2409d83f50f561ca446083870329050601a8953001605ac4cf81f102961bcc17e80c3020201a403380b50886255c1c7920707864a842ce827704f617a41a984fb028226bc76b868302c6299c6748c73109e202c0f9416b82020ca2061c14b016a110c4ab800b00ce030c079805902d606b67fc84fa82d713f43798daf0aca11f2079c4f709ea177c1ec40c38202002c0348067043e02d4221895702960e3c0b581af0726030c0d68035133e02d427e84e50a32299c079919b088a4c9c8aa40f392a626e47db812b1d12392c74580f31d21030e1c98035016a110c4ab814b12a60e3c02c80c31ff226e40a1806514ce13f410b812b25d106be22180b5001604040338957029601640d780c31ff20a2c27c8fd30f761ad447985cf21a906be0d7856503ca0a2e27e847c83cb02d42218957035906be05a844312ae14a40d6416b8fe21c7a080cff9006a02d4221895702961bfc005938900d2019c4a980591ba2363c27e846d02421af441f81010ea2267c0f289b902d60ecc25892a104f60d4c533812b0952222c40d880f032e06fc4e2416b8e3e083c479414b87261a2401a8953133e07c430e814b1016213c0078b4502c60d4c13d84170851058e56f868e829700d44a9899f03e20a2c0a5805902d6058c0218565035d187601a86cb0c3a26e2365c03512a6267c145814b071e01640078b45042e213c405894a842f063c01a899f08864b3422286531eaa085c347c89b19d11a2601a80b50cf3003c5a2461d888600d4061895300b20a2c2b2899f008607c4870880b109e47fc2b486128c2b20e44d445e18bc21f4c3ea8c948bc333ac3ed8c988b7332542258c968b233c942dc8f048afb124c43f43458bc6469a0efc21f0015076e28d806482471f9c490406d883a000c03684c7027e000c300806d0abe241a06ac6f70bc101b620b806d045a0102036c06d080a1a24348868f03b621c40ef81d303b2048c06a41db8c8e192c00184fd0c020d142ab855f03b61a24036868f0abe192c22a86790f5206520edc399001e076a1a2c03500061a44300864b0c8e189c294854d0aca0d140078446868b003c2628af7068a2fcc2be8c03260a301a2bec74b20722fb20e6c72b039915de0ec82fb12f50a1e86382870d9608720d6d237035907560e981d4866f1f8c39e417782ee0cda1d4c035075114c6257922489e705fc30e834889bf45a48d343179c3e3b8418b8eee80fb01f4196443f816608c21c8c471016506660cc825e854f1314371422f82522ba2083c50d134d022e2be808a80e7451446540038c96107403982a7000608bc3008691006a0e442808557237d01ce15386fd0d221a3c34485c100da18dc20287b10dee041a001c64b0005013e8b491a7009d000e03982a70c021bf4348868f0d1210fc2c881c9000601b42ab87c504b615dc7744003887e1a44347859103920a9c2fb86fd0d12170431b840509be000a21fc405054e1bf4348868f0d12170403686370f6210fc30a8107820e13ca21fc689054e10142fb86010d2200d400189cb001e1aa42238f2280e70a9c30086fd0d221a3c34480350a62192c03686370f6219e47ee8073039207648b4822d0b2210fc1b1841d072114c611582a689bb185427942a78c9600d403882a70bb224ca1c8cd250a610a9e34883090dfa18dc26e86470d1200d4689875b083a29fc1c8800f054d137634785c109ba1aac47886088dfb0e6c01a86ed8c960d2a083c5d70006041c26f46cb8bee08c2351c5c324d1193e2d182708b7b1bd403a42cd8b7a0b32248c9e50822002c248429b8b861cac26283af053517ae56088fb124d164e3ee85f90bfe17aa2c7c7ad1b550ebe3c3877b0f520eba2b3c4e126f5155646c8cbc8a872d4410f800b046d14562d0859d14a513b62e1847911ba164a22ec45d1f9913563d991f325a512362388a0c854f0a9c4fa41f382920c0c0f9447d806a267c4a9927d1372311c23b4429806a01ec89a4427801603fa1d8c4bb24190ea61d48bde8013097c48280090aca453a1d4c03510d90e4e01a899f006a210a120c2771e9e09041c3438f845a) (ReplayFast.packedGroup 6 0x426a071d379006a38e4734850d0aca299a061c08d01da01fc01a91550c261f3c06081f1001e4bf452780c305322c1408581631c7239a4447884d09fa141c221867f186222bc619910702021dcc37980e31869042e03f803506260302061c00f00fe00d497e808d01da455430980c1149e2ccc18980351c7239a444784fd0a0e110c6698cdd220e42ec2d180c3071e019c0648270809f00d4027827a81db01fc01a836b0c25013e0278272811b01fc01a800f25fa02341c7813c811b0234076807f0e5e2802076c07f006a293c046861301820dac19282fd0f9e0e441678059029a441427e8a0081832a5c14c8ac8811b1f94007807f006a4bf452780c10462019c4ff85c7016a2c5c04640c180fe00d400792fd0182293a046c4710fca27fc046861b0a3a1b8a060c7e503fe00d41188067011a27fc238851d0e36355c655821d01822c5c13d82770c5a127c1a090410a960e1a060c80101da2092046c7e50e820214378407f82160d2c62c864b02aa13f403f904f18b20a4c7ac8a170696340c64a85e103ee023464d87df126e466c34c8443163e17942fe85f711ba37740b788a31142234480d80c10dce0426238847881831c5425982df05ba065a046cc5905260d2c03f8f59209e055427e8a171a0632540fb8c210bc205ac0608187163e02345548c5f02121bac0968c8f238a110c0b682690a9a23540df83df1926212486e41878d8a25dc4ba81ed06ee0f4421988a30f421e8c3a4874711a21c342f2896d0b6a1a6c45c844308b2208464685d120f505ae68185e1192a02ec58f816b193626f414481ed22fa228c3d088d10e1a179471b416b882624da0a5c69f00da1a7203fc15518b20d2c325816b0aa631641a58293183a110c27e8a17029632540fb807f19361f3445088af02d602ec0c381898aca323a0c3cc930e963254589865a82d73164149834b031201fc62c8293142e2c7c60e844309fa326c0c384ab01ca10ea03fcc59052618041a5864900fe2c3c60e858705fa0c9439788db0886061c62f83230702158c0a48c95163e2c1c647415586960a4c62c816b02aa326c324858682d70d2c1498c5902d606261b28c9482df05bc0b98c7b06fa0d5a0b5d04f0fa6285c0fb857f031231641498f590696192c0c381a5021e05ac2f78c9b114622843ef89372336202c468901b0d322c7c23388bb0446257407283532021062662c82931eb20d2c221893702d6326a0b6c6eb088643ec2f2866d259e23320b5c10b0eca05544de904f142e052c64a81f7030e06940878875163e023462f86eb025a052407592dc82ab042c0a58c9506960a4c62c87e3111a18044a18fbf0e72317c17e81870292357464786d70d9e192c44b414b86960a4c1b28c5882170d2c1498c5902aa0a4c62c810b1eb2413c0a5816b146e0dac18d818682d7052c1a58c59126e466c221816b13b9052e1a58c59052e052c61e89372336110c582816b86d23d240c3414b852e0c541b586c502da49bc6188c35029614440c3414b8fde153c582410b86960a4c62c87e3111a052c085818682970d2c1498c59029628dc324807f0b0e466c60e832509fa2774221894f1415052e62c829306d6052c60e84431cd20c4c0c3414b8dda316207ec2ff141502de3258cbc811b1d941a58c59137603f41a980b7011a29fa07ec34b18b203f43a68c7b06f602dc046c64b011903f664a8827142e07dc8be408d92be0af415f834b01fa023438140b787321d948278c5905263d641a580b7142e32544de81f7034a052c1a98a7f02fe16dc0c48443072a071437f84790e8a0b0c31386990bfa17dc2f8414b942e32540fb904f104e2dfa05bc399209e31641498f590696251405b83150d8a0dac0fc926f038a28bc37f84790eb2052a05bc297062a1b141b5926f02da02da0a5c189030e110c7a4410b86960a4c62c81bb03ea0c4c14b8c5905260d2c0858c3d23fe214445387cf0c02198432f8663185e052c0aac3651289052e5d884fd0a1a1ce40e18c3082171804324807f161e161c65e869b0e26197c3978443081e0c8c1a98e69186d03f61068292816f30c42a78c34811b02dc4d140098c3202340ff800902160c0407e410b801204f404640098216002c034808d04da052c2ab8651078601ec004410b811a186418090f8819b084c0e7408d809e02340e7814b04260e3c06640d181660c9a027c5990822002c03380690ca209bc136808d029618644ab804f074a4e244378fed1fba105c03d82070e6245a491f8c7d0185013e13789570ca209b4046814b0c32084c005910700961cc406180d1009e2c2491b887a809f0d1441e82830a6a013c24386f8819b1cfc0d287971dd1023604691fd01990236085865302aa042c04680cd019e05ac79f864d08b606b40dc416b882a0556085808d019a0e6c0a5865301fe1ecc6f4875702aa02cc20d832c82ab042c04680ff1bd21d5c06686530f66003c1cd815502d6150a0aac0cd021602340aa410b811a03341cd814b0c32042c13781f38822404a085c91b087e1242046c14b019a002c1098207011a09b411d87c2811b02340a58213021506b61cd8619041618f47fc88fd0a52149c24086a6832713ac8b4416b90d240520aac39b0296186405982310b820932066c4111bee03fc2138229019a02340a5810ba03e115412f40cd82960234136841700f6))))) (q (q (q (ReplayFast.packedGroup 6 0xcf6250833c8003105c00084051b7a16fc226841d07b5101620284110a150cf62b9856f06791026013886b1c150006208800087b71044295433d867a376a19ac5750ae6448a14ec5650aa622b429042539ca2387c0728edf1dc227bc776406180c21b7a0f4c7e70d3106060f48180849b01ec13d41ed8c8218d414e414b9eb2052a03ac075191e00d41558cd2836f02d42134075970a01d446340b183f605ec07a81b680eb30c403a8353016207b424a40b1819e07ec45280b1020206da03acc31019e323c103807503f62294058810120ba01a40f18443019e104444f8743105a15842974075986208241058409019e09341c78069042601d405a80c104a60e1a03ac38f019e095c03a873f0ac236ba129d0f10476260c47f8277209623ca126cc310412081c1058409019e0f6c2ff822b107a16ac20780b50b1a3cfc84d80c1049a0e1c878823b04a619bc6a0815d200a1a9c290424d806a093419a440f819e17fc41e8257057a02d484d87fb01810f6e2048c3107b6095c05a909b01820e1c11d904b1a6209da204cc31040e0ca467285eb0acd0fce1a08037007603ea1f1c035071e0e44305406180c20f7e3ef83a487bb101c78d40d188e20342045c47101150a1e238828687b711c421f407d88e201f21d7c471075d0a6e238829a87a311c426e43c788e213b2081c47102050f0e23883da82c311c40b043bf88e2216a0dbc471036d06ae23881aa827b11c409e43b188e215021d6c4710b650eae2388488874b11c43c241cd88e20732003c471000d041e238810685b311c416c407f88e201fa01cc47100710e6e23888f885df11c4177439988e20eb21cbc4710edd0e56238848e872711c444e40dd88e203721c0c47110550a76238829c86df11c41b7437588e210220adc47102b50986238826086bf11c4474435788e211d21a8c47108350d2e2388964869311c44b1405588e20152006c4710019039e23880e6868f11c4494434188e221e2197c47110d10c8e23887c0863711c43de430f88e21ec2186c4710f510c1e2388774860311c4355411f88e2047a175c4710ad90b762388776859f11c427f42c388e211ea0f1c47103c50afe23888c4857b11c414185f2818f11c4116898f05961f0424d80c6854f208c86a42978f6a1362149c1e710290a2e235855726cd09be1bd823b04e909a61bd807284af1b4c36681ae844b1e8417541ed819e07b2051c0a3070d088e3638436842f19248f580a388e219243ef80a30d3102ce3ee86d508e21bcc28c8df90e7a0e3c0594215802a0af43b840d98cc6469c06c41f9a2d2168c44341f7871e03fa0f6c23b1f8608243db81c50fc20d3a0e7c519079501ce11d834903a601ca0e2c23b04e506b60998a60833b1fc413b419b8bb20d1a0c4c3b90af5032e06585b0830f323c5c282a9145505de35486f30db505c60078c5516a105be00189b282db1d3c0bb416b872e27520b3c01509050596238862a82c71f9c22e415590aa15fc2c04009806a00220a6c21b0b4e167416d8214827b0d44118412d93a624d203bc37700ed042e3828230820f170c18640e3873618f206ac01907e501ae187806a8197169c06a407f8b860f72019c07f006600d400780c325f9013e03f80350066003c97e80b5009d030e05a80c0806701fc0468aaf006a003c97e803307020dec64d8c7b26f2157c8aa899f031214341af403380fe023401a800f25fa2c7c0198c9b06fa31ec03f808d155e00d464b855d22aa1f5c0838563191d00ce03f8035011a325c3e58aaf163e079c1a980330186119c065851d0a8e323c48f8c928197023403f800f006a0d4c58f803308ce13f464b87cb155e079c06f91552012228c450880b2036259c8c7819b192606fc0b880e302ca10cc31484850a9a12b464740c38066003c03f803525fa023405a8c970f961d945578b1f03ce293c64c80c322aa4b1c09e81d901960164372810b0a2e324464c8aaf034a26f4284410b8eca323c29285330dfe0dd49c4403380fe00d40468c970f962abc58f81e706a600cc64c80c322aa155c64785470d8604ac98d8c9281870d4c18d4033811a01fc01a8c970f962abc58f81e706a6003c97e8a4f01be28048aa803308ce1fdc649810b037e05c4061843b087218a42a68c8f0a1a12b424284be8187325c33f88730185042e3e5918f213a206433f88e5065d00ce58f835301c61b0450080b5006a325c3e58aaf163e079c23386c9231e4274647901b0886267c450910701fe16141c780670066032432740e382ea324c36480c38a9a323a060c03501c609ea046c07f006a030c30980c1011a417c0f891ad10a2229c085915510ea0f1c89885652205042e03f80350182030c30991ad109e202c046905f001e4bf42ab91030a72016409e40c380fe00d4046905f018215a489883690186059c63385592205038e0048272811b01fc01a808d01c6157463340ed83e20da41898d59207d038e046807f006a15a4898807f006a0304061c7db0afe07c401a8369062604a40ce81631cd2024c42788510886202c40c80ff098201648c8408d80fe00d4060800f25fa184c046915501da030c36080e3235a213445788511032213c4058313006a39a419784430cfe42ec59980590ed9038e03f803522aa00d407180c081870234076807f006a455406080c301c70c4c071410182f6) (ReplayFast.packedGroup 6 0x87c05340a98c020144270800f0bfa00ac0368673043e00f4053c22d05990036300806d133601442708f59001e17f42fb802b006a4d6405380f3022616c47918447017602a405c82011f4227b429d800c81e7266c9ac84e101e6044e35e842c81e7003c01a85b11e46111c13b823f009d03a613d879681b712dc9ac857b07e24d6427b81d91125028e78e8f31184e3a02044c1b304f5017e1c384350719010671782770d5100ae015869500da02247e78056805718040a587e7009e028c2b285f70056493c300814b0fce3d6426284af098e022411685fd006a3dbc8b480db0b2a0804020402b8c02052c3f3800f00da022405184c504ce131c249822d043e19cc027827d00560ed443088330562017c7938f15127e0f7202fc00f01d603a47168e11127e101c712402b82961f9c10f804f04fa19cc7118e791e063c14075802b008a0ac43fe805e808321c40f1840707de01042d88271023a0ab2051c6010145029e2fe8601078e1f7c91440a380a214a2044c60100a2130c294406b887a013a02bc4131ff2003c116806d043e19cc02b808908c60b34003822d00821a543008f59001e17f41bc806d0bee1aa427091bf04ee056c2d8824500d612e44c9408988c6015c7fc8601001e08b4036821f0ce6238c1664057800e08b40208ff90d2a18047ac800f0bfa0de42fb858b00ae14a4293802307f2158c2b280a30f6a10c4029862502a21a0404440a38c02162c294856500da0fe42b18ff90a4e008c7ac869500ae001c2fe8379045a04241c083a7001e01ac044cbc50332244a035c035047e091415989131e1a132470e4057898a0a2c0e640518fce118c0a54007801e001c27e81250c0200d40288a8513ea2fc40f7806b01062eea028c601000e01441b2852880a3131c003c05700a2001c30085fd06f208b4036821f0112094c7fc81631495020e103803280af022400780070c0217f41bc822d00da00d40518083099e09ec10f805704a5020e01a8082814709dc041c9f5010616b2044c6010349015e8b48ff900ae198c0439237067608fc11d83b90145021e7ee896b1fd1020e2ab86a8800f001c3dc8083000e18042fe837900da021c12d8557237e4d3c01d8035004a044c0888207032e1eb47e78201068d021e00f800726e1020e01d86010bfa0de4116806d0bee020c0e481cb014e03cc0438089050e0e9c6e88fdd1fd23fe433586630d2a0efa079c03b004a045c079857b037e116444940a7807601b400c80571f42104c4cd4083807618042fe8379045a17dc0ea803b0696029c04180870636055c14340a786961d0c4d4802503c63fa408b830701b603ca003c6010bfa0de42fb80a70176001a053c1a9033e0d2c053813704b5001e0cf81a9007600d414d82390806055c0034239842208e491b429b8352067c1a58dd105361994183425b80a208b4036821f0ce6096c8b4800f059b0bc47148f091e623c4c01682cd008a183c6588f1d01d60ff479142f19cba38a47848f311e2603944f7429b8076374410e8dc10cee0092145c7df0e560e92111c3df0dbd079e39585a9158a364414d41dd8f2a03020e0c329269d06fe1dc83ef01e503862bc8218809708c402587c88003000407041bd8f121df408441a784620d5c0ee419793521dc20b4c5550ea5049e27e897d0d51040e17e800f034e079c095810313f22c1c2868583037e228480d819706d227ca081c035034e04ac0f3810309260bf40078223064a081c38b81270b0625c445188a117be06f4405901b25ee024c0b4805921360702111c035034e003c111897117a5088e007828b16ad07060c78353001e0db44b885e717920bc483841a78206003c4e3800f006a2a3454188650556081c537410385fa003c08182230382271c0078035034d070600782fd0206088c0e089f9006a0a2e60482ab17b907060078b07029227c401a8bc305562ee2081c2fd001e0a2c0818b07029225c45dc4103801e27e45e0800f006a30240958493031e1ecc09f81c118160dcc73b8213071a0e0c081875706ad0a2e0078a8b05fa003c4e38035151a1f5c48b88ab10a62f54541422394de2d5c5858b4a837b0bf40de8bdc83831f4411141bd8fae23ac5834001800214b20c8c9c90421009e42385c31cde0cd42d84001882610241e8854700020f4429685750ae2115c67a400180020f4429685750ae2115c2af8b3880030f4429680010f4a15d42b881c1037a1e7c013879508ae18c467c40278a5a0f442c5828b067a35240c88d69004e218c2088857189635d20c8c33d1a9206442518dcc87a315c42b78ce107ce10142a6856f19a215443d281c1037a1e7c2b7863119d90a2e14583d107b50a2e2ea852d08ae1194231828a88130fe429643d189a2000219ec33d0a5904ce598813319a10f2e1e883cb188110162b8856f1662151c59743db8aa604fa19ac617059d0006296800108263522000c52d1b7a000419a833d07f216ec2048d96867b102c6c543359a3a00041fc8dbd0b7615d40078d891b2d000600083350816376219ac0011b7a16fc01883db1c12128419e84091c1e37c419a8de3080a219c7004335800236f419e8e0f094215cc2b78ddb10ae21743f68895066a144c6a187090ce2371a202c5750ae2175c21783d5198611fc65f43db806236f42df80010ae215bc22688671be238042c5853719c1)) (q (ReplayFast.packedGroup 6 0x1e4c76e813906d900a60e481d900720b2435d85a1000e180c3d9832e804f176402280a7008a170c00280070bb2180c04f802700c207640e481d1002a007c7dc801d04c9009e7e48005008a00a405f85d903920764116809f01e6170c003860301f6087c12980270d621b3c2ed861e81e700140888060817f00142e1800700a61764301921109e23f740634045800a08b4014821f00a63f242ec89130222387c01e8e51013e3b2c77780bf1dd20114770921109e23fe426b82551dce19bc24b8685241e00fc3fa8edf10ba30fa022ceef1d96244c02290ad0ff21ffc4418861187e3b7c2e2844f24123b9c24984da817f244c96d8904813f3f24002822d005200f400781c903b203ec4fa403d9c3e039472840299f9200f44898111005100f60ec81c903a217642e1809f002a007c132803d0f663f0c15e80a2807b3f2404f8111002a17640e481d903a2007c132814f02a2046c2e18005000e014c41e834d0c06029c07086cd007a101c2ed8279017d027e2e18005000e014c7e481d9039207442ec860301e604143d9810701c2027c18341059f3a40049b881650daa0cc41028edc813f39d440f809f036903ce00280618066176405385c3000e180c02981d9040e20f40708159018e1b3435883ca8053244c8008904800b3f2400285d900c2014c10d82f721c607640898912800b1764005806100a6086c17b814f05ce438c7e481d900da03cc70f8259120a400472880411f8626ac119826d007e3bb407280291dde3b2c3528fa309263b7c1d1885710c2041444188051c1a001415d816d0976351c77340418bb2199402040618bb2014c10d82f71f92018408e8803120901862ec805304360bdc0a7815721c63f2473a89131422018477386650dc2279c24c8ee880c317640838060823b176400580530436053c8718fc9027e3e742b486df0e56003415e830914be09da089c5c3212e03862e180e081e7014c8718fc903b2176426585c300061814070c2bd0d9e0b6a06dc5a50b3e028a063d237057a0842062c14f110102e62e08230814718240038602812b1f9c2c5900280ff1cdc00640038006001c00689a4805f0c641e74003800e002c03f800d00061eb43f385d9005e2dbc8b48309047626d203fc00d000e000c3d687e70bb20a14017c0c5237d000e0018007200600342ec802f1f9e118c03f8ee906c6086c0eb87b880ff003418c402f800e00bc03f800d0632244a03fc00d0b86001c84b402f800e1994017837100363db2017c38f000e0c24001800d0cca425c26982f705f2170c084802f047625fc13a402f875a26d41918fed013620bc28082211dd20fec53b400d8cca00d43f1802f000e000c2fa85fb1cfe104c00680a3077a01fc37a8753012a18848638577018e09dc18440a3805e001c036802f0cca1c8404a8397000639fc20991b50aca003601780db000e0c9c017800700da036c01785f50bf61994175875d0e5a3f240018e7f000e1f8c051800d01720a041d580e1035604fa070c007006a102c07040a3805e000c0518e7e81c3026c0c340db805e17ec00187e30cca01fc37a81690ea60cdc35786e280ff00bc2fd85f5000e199401a881300fe37b447b823f066500be3328c570fc600ba05dc5650fc642cc3328637013b012c62b87e30c86037404e40b99ba20c42054c00f1111029e35180070f4d01e60078a8480db05c401a81b8809707b4113402f882242ca00cc19b00360b2a00bc1a505fa01b43f18019002e169c2d585a102de0c2c3598401005e245200bc2fd00da005c208801985fa01b48f58019009608343f186991f7e1a6c85c858b0539012e03682fd0fc642cc65e804b003301b418c87e3014e1a6c65e90b30d32104c32f80e1003220c40078078814f0bf418c87e300da41b437a89230fe6171c20886f50fe6195c00b88f70d660b82051c41304ed01b6003895880d7236419740578012435202ac413006a116c20887b316c609da020ca5f0cb900c609f81fb07e500be927855f053900ae3da86f3078500363f187530c4222441878fdd22d1001e003800d00620f04300805500da266c02885f7005600bc06d91be805f00c420c802b1d02015401883b3001a003c03686732266397401780a71cba3cc478e84cd101216ec79940318c0201540a587df001a124c028800f005601b401a8673043e015c2a6841f00823cc48998f231cba3c2474083a30062218442c8461100a20cc43e8ec504c60ad4941842108a6051471c40418aca003c354804101d20e1c11d804e80af180402a806d133600340288f59001e00ac02b91bf0d52059c05c8685009d015e2498673080e003c035405588b2102c02b400d8c0201447ac85f7005601b410f800d0d2a015446e810908160154270822308b200d420985510146098400d866707b20bc202ac4e100aa02a42058f091d02129c79940a98816028e007867307f201ae0518f08801b02a4006860100a2101c03540a98c020144270802b015208b469240a98c02052c3ef805109c2179401a80a913a2291c524827f143502a6300814b0fbe014401a85e509c2055450b8a31139e28d451b83210639029e1ff8f08801b18040288035029605543ef84e10bee00ac00683d50152029c2e48d25142e28b45158a31139e28d451b86e906423712053c5f7001a0f54300805109c2003c015806d0ce6) (q (ReplayFast.packedGroup 6 0x176410e804b007602cc8b3823b04ee07cc23591f708023b92059c037015208c400380110bb2087401d80bb088603fc8fb90c5057a02cc3e140bb802a0b1405480370462001c00885d9043a012c01d80bb046609dc86281f308d63c542358ed314260ae450540bb806e02a411880070022176410e804b007602ec13b90c503e611ac76140bb809602a401b82310bfe00442ec821d0116001c040803b016609ec49681e4816700dc11885ff0096022c0038081070d00f601d8037007902a619380a9006a00dc01d80111eda08dc4f583d7007902be26580dc81530a7c0088033019e02a4004814c81530c9c8368037007e00ec0088f6d16de027611b82528103012c01b809d0112020204ec083009600dc14f8089914a00ca040c29f0026004409b804b006e00fc01d80a9011209ec139824d017202041418d55047603ac3e14089802200ec0098137013a022402540a98026004409b804b006e00fc01d82311006093204ec04b04da0272040c0810462176410e409d809600ec4018272811708fc071404b80da012c00392d500da012c003807925fd012e007804b006a01e497e404b806e02cc01b809d02721ecc01d808b09fa02a402592d481530db41c6800f1c421a1c729408b80da00dc118832505fa003c04e813915ee049404580a9015e0db41c68efa815f1ecc02583f5015e1b9c1498149260d02a6263809c81171ecc036800f011602a48f98647001a14741f4409d8f6601b40078037024a046c17e8121013a04fc2b4811301660d443a280bb01162a0c4e38a87152247cc0fa86c906d6189c36e40bb80da0c94007832b17e61f3c27e800f06d6143c0a48bba81670384036409d806e01b4059809d01c102ce0908112813b04840368111023604fc0908011013a02ec059409d8f6601b496984d50346169404e4121823601b401b803b213601e41c8813f03f615a465586df0e5a04f208dc11b023b01e4019411b806e01b4118811380da044600392d4820f0d0c7744105854a3ae474f84a51f01040e09f8633084903ce3088f0481d717e4083404389c219d40214051a37e149c7744017806a01b400789f517e62fc40288a8503de2f4c00b80c70c4e0d842ad91f8802f003c5e98a8500a2005c7f58bf117e62fb44b0800f17da2fcc680931f0a9e2f9a028c00f15ee2fc45f9806d150a21d40288bec81c34c0c01940b380f24b52057c00f01c227c2045c00f21da2a3203cc06d040e01e404581b080f301b43d9805701d601e404580f3001e15a457b803504fa2a147158bef17a62fb40a487d9217a01d405780b305ad03ce01a800f00b20e3c1098a851c562fbc5e98bed1ec21f6486784fd0f2605dc1fa408b8aba01e2015c7dd22d200ac246901c80f3022c0368207036246f4045800f00f21ecc03682072446082486a80cf00ae00d41c7806904262fbc5e98bf3048606c47aa835306b60db40ff80f51796233c12380fa8117003c54280f30aae022c081901708262d9a081c10501e6022c0fd80af0392003c22d8ff902050416079808b03f602bc0e480cf070a0db477b4103824e38ac1b68654815f1ecc007844301fe37042218035168a21ec05781f88117022c3d98213071e015c00781031c563d52045c7b3042601b41c7805901e6082c86a8207001e110c07c8103008a1b942d186db1c562f4c3ec831e808b022c12585190089040e01a8bee81e7033c01880f281f70b0c0b286e501f503ce13e807501d601b43d98209019e081c02b800f020a36a457b812b01e646f40078af70256040c08840f380da08ac079410381be003c75481031c5639d2088c03518122f7c60883a90a1a3c7a082c06d006a003c1c7806904262fbc5e98e2b1ec239d47aa812b01f203d457b88cf06a639a44eb40f3860639d2075c00f239601b2070cbb9055e2f0a063c007024502fe0b99184816305048fb40a78b86028a04fce771dba0b4476640658b82028a031ca3519de0abc64c40538f221e2c029863b0c9a0c2c2b1855d0acd018609f88d31ce9014e3c5877f060217040518931073500860bd80f101ea0084058404583861cfa014c0070006438a013c01b0bb23db410e8027005208d42e180070bb2029c051815f0e4a1c6415e80c7158243140e180e1157e0bbc06788b3084500a6014804508163b92022c01b046a3db410f8027005239d47778e1f1dbe3b940228053062e03942098e5080a73b7c8b4921309ae0944773404582be2b0441789128053110c013801b1eda001c10f85d9043a08d400f8015001e00a42e280a31f72155c0fc91a723ee42ec5a240299cea00a48b484d71c3e03ac7778edf1fc2215c43088830ffe12740318ee72426057a014c02901d6387a014c3171dbd009e0148e75008a171401340458052124c73a80151f72009a014c01b0b86124c2ec821d002a00140148823008a029c05180c70bb61c9416780650eba0eaa022c5c31f7100a62ec84930b8600543588fb9014e176a013ca9b0242244a002c005045a001c0298fc903b207240e885d9004e0bdc01c900505920264162816102b2168435d86b70052203411d90c5008a180c9ac85190a3604fc23591f7128d01164008b66805300140138fc903a2072411682f702c2014c2ec81d9007200a412482c90d6e16842d582c50132001c301821102ba47a44148339048e097c179800f004a) (ReplayFast.packedGroup 6 0x23d40969007061a0b64496809e802700742c58043245a028c6ab800b00d203c407c8cab0e5e1c6c393806701ea00d422d804d072a007c0098fe71fd22d8c10e80e7061a1a0412383888087131400ec213001600740518cab00ce47440228401003a0364774800b00d200cc03c8465047a010a022c08300150076232800b008a070c00e86e521b200ca00ec213003a03c407c88250801011600e800b041e100200ec2131dd20e3c06c8411001601a407a80f101f2205c019820b003a081c02280810b461b6a009c3f9002605f447a40d980160e3c01982291f2a4352055c4951ced028e07c80f101ea15a41a480a30daa07743ca800f268a0d9c73b40a38ac6486407a856903ba03d422184650a5213847d884e1140a1e32026c45b0016019c07880f907b20dbc2ef846508b648e40e8800b01ea04040268069030a02562b584b9098a13da03fcb3313ba0abc58f403f84761d82018c72d005b036c2e180a30ba600fc04740279b9e001c0f3401b992e112450b40198bb2028c01980058032001411585c104ee009c11585fb06590066002801905ea03641418374803300141158326800b03642e285c10eca096406e8019045a00141358e1f1dbe3bb401683c911d9001601980190b8209dc14180d9040e17fc116821f01ba171400d82531c3e39441ba85630aba039427780050a0a28aa00dc37500fe064c8d381788033006c2fd803501ba036405585c50b8216848cd80190d1a0dd40198003012a158c28f81870dfe139c5508fdb1ed900668a3899b0032438a00dc01b004f02d414f401b81b2182c00d827d0fba03742e285a10f060a7c2138055019e158c1ba8753065e01d401886f3004e15f206ec9590bfe069206cc0ab0b820364115859f04f609d492282070bfe466c24a8aa91db90366055919b0ac616841dd8515027e065206ac09b00e902ae2e0837d11b602aa00dc5a10bb21f742ff90e320ca063400d82cb0eae0df42e540cd8572211438840cb827e114473a40bf82e60c4c0f5836902920ae4176839f0f361e743f5807a817702ec32580bb0c8e104404280bb819a1a5c96a40b38fba164c6e540af86fa232a055c5af0065025e04b8b8481530c4c3648131235a213c41b82e4814f00448a7409d88ca1aa2023c035008e04a414a4065845e06b2002c0051a0e3ba2029c035255900161c780350df61bcc37f87bb0f5a182c1f180a300ca087c2e280532666117c2a481ff1ff22aa4129800501de0e6427a405389c2070201ec0530f3100ee489803d0075021e3bd856a810b01b43d98c89002d0206104802480ff162c75b407b86ba02fa03bc3771249017e3d582968027004c06a404b803e0852020c18f00ed00fe2e183ae807b0b4c16f8e7280773a1c76d82d1122500be32489d880531ee40088614802b03f450b4011805200cc0088015005e00ec66c803c80771c4c0d1803780fe080a017c03b0096020401f801500f600cc150824d007a0bd432e83748053029c00ac0a9007a012c01d8015002200bc01b82f90052438c02083b11a2602ac4d14029806e00a434d864b009500de01b803b005203fc054829e805f00dc01d802901fe02a414f804b005e192c043402f806e00ec01480ff0152017c11b802f13d5017e01e8fe9007e45a4054803b0026270c05580d91276040a014c0850052021c040813f007a1bd4025803b04f602a4263856309a20a8402f819b0e7d021e025803b04f602a4008871304324b6c0064029810a02a418c808707ee012c01d827b007a00dc01f8011005202bc09f852506f610aa014c029013902be01e84630969021e0548319010a00dc01f803b0c1608dc1298081009600ec042827704f600f48b4901f010d02160258651006e02a404280ab046e0c6401e804b0076004405780b3053e00cc5ad858d12f20142059d0b91872015c14f40af8c4e1a4c34586490c720afc3a28b7514ea2e3c3178b8c810b02a404285c10d222542042c03d0dea012c0578081027e02cc28e80848167012c01e86f5016602be3f98fbf0c9202ba059c081006e08dc01e86f5088602a40599101028502ce01e8037046e110c0548fd10b7a050a054c083007b012c01b803b002202a401e80b304621764003821d24f6019404082a081670ca401ec0b3009600fc3f88037015202ec01e804b0076004413b810b03d2020409f80330ab20a8205dc03d0152001c040813f0ab204fc059804b007e00ec0548007049a01ec390872d070e017c4ad875f11de12ec35f40b3807a1f94054804b006e00ec00882310bb2001c2ff821d010204fc93d851d054218fc1de40a7807e1fc4025408b8b9a032a01ec03d065200f4054822b007a012c01f803b033a00cc0548011006e042c01e804b007e00ec11d8281014e04fc00e81bb00f609342e6808b070d029e02580370152004408581bb010100f6054821f006e00fc01d82310bb202cc01e80ff1552029c59e8252814f02e4051403d814e110c01b80a9046202cc2ec806524f6004410e804b007609dc11d827b06a6001c04081250916166c147846f213a05cc5098c5d060a00f2053c011006e02a411885d9043a012c01d80b300ca09dc11d8007010249ec053859b0546384c2258aa6814f00ec01b80a9046202cc2ec80650022087402582770476001c6c880a71dca204479440b3815200dc11880070022)))) (q (q (ReplayFast.packedGroup 6 0x72014c84f10760ba4005400f855e4b5414f808d001e081c1ce802506d633c2012c0211a7a0df43ab81c703a601cc88d809900790076599856919e2002c8ff8911109d003e96a829f055e07d4046823b050a007403f800f040e31cc0128ce3031600fc69e9005056e33c417f87cf073e213c41d917919ba073c00580a90c3d009600e807f02ea0abc96a802506fa33c41f0800a804b007403f82af011a4b5414f823b03ea034c012834f038a060c10483e4804b08ec3ab8cf10f9e0e8200ec08d25aa0dec470826901a6035c00e9188801f44ec031808d25aa08ec142829f055e07d418a8bd5109e213441d88af001e081c639802519e216bc3ab837d0f5e02bc163803c804b1bac18a86c50c1a0edc27e8ce3007e0adc16a917919b9003e89d8063062a2f544278837031e4b54157808d01761da467882a10d8a024c0c08ce3007e0adc00782e2804315a405d800725aa00cc3b482fd00fe007e0058017802e00640008149067e317a00ccc7b055e320a00bca0b142e02fc509400f8252002a003c033000e199400c825d001e2f4c0198665000e021400b8d010886003427e820717760bfc33486548033192c01982070066199400382170406031c8f58cbd0d36110c55480330652014400f80190b35007e878823b03a6076414290ee80332aa43508a7f003239a462f81fd19310006094835d000100665568c8517663172005caaf15920abc4e74009816a004c07f801300123c1420b80131e4e0e3c0098f250026002478283ff00421ae41c780df04b216d472d8f1b0cfa2022004c01903be0064005822904b20e3c00980b5004a030400580690092019c1d9801f1ff245a42f19379162e002413b87c70321002605a80130012181c43b83ed0f2a23d404a919f15523b92012c0130766164406f8e5b1e4a3c441f585d11d86093c004867c803f004c05a80c1076603cc00f8ff922d2178c9bc8b17004a00a40c88fe90012181c10e85cd01160ee40d0889f0cba0dd408b853d031100960098946803f3ca47928ee51e221c1c2714019816a03fc009c0190026022408e40198066104408e801f05420064019401f816a047200cc019003e1b343698025023a095c153837f064d007e0128329065a081c00c801f229a00941968329006204742088013014a00ec0de802d04f500ee3da81a6805b047405080ad0032104400981bd01020d7c1068983248d007e012832d00321b6408e86d1003d009608e919b004a00b418c8563006a04fc065806113ce39d41558064805b0064016811d082200d43ca88bd16c609d2016c11d2336006436a802508ca00d401686f50e361bcc8368ee90196280c030402d823a466c00c86d50fba11940848755010d009600c80250daa01340224025803200b402240198ac6011c17e84110032009455480b320d9009620880190b1e011c17e811d08ca00943ee806f0e7a00ec2904025882200642c780470ad204fc17e811d0816119400983190bd6020417d804b004a3fb2025c52901350066023804b023a2aa418c8207051a17ac01a8b4d0ad204fc208840b08ca013c37f8523116a041414c867b11a60064758404f814a0dd2025c783008e0bf408e846500aa240c1ba906d1b5e1bbc39f85ff003d0096106804b0049011e2b1804f0ad210440098443008e0d4c03a807d01a21bd402a837480eb39a40304047823a15a403a804f0822110c01a856311b604fc04780cb00c239d41558e69008e43cc628408f823a004c20885630ad201d40278443006a01f4037808f1cd231441558b1a811f04fc46980aa80eb047400983912336013c208840b088600d42b180cb027e018473a82991cd201d41a98a9b020e02cc298404f88ca15a40478563009d023e009839108ca00d40478ab715b60aac53d408f88ca15a4208811d002601f403783910ac6154401a808f19d20aac64a408f97162dec5ca8aeb16e61f64076408182a60312037c37d00dd013e09f81331ce9013602a80ea808b004c118403b88b6240201cc66f21e500860108f05099e454405385ec804b2004060402183c23c1200ec0111351004e208801d01ea09dc01084fd003a004c078838f004a03247e18465009d0096010800f01390086109802500260e3c39f800b00d203c407c8021098e0d02010c0390aca009401c856307f2004c1c7838b00420e1c12f4039804a1194009838f0e7e002c00e806700d203d407880f911621f74022856b07f200ec0c2803907990116290801d0016019c03480f501e203e40bd82dd07f2024201dc0130075009623285e100b200940228c95158e11dc598404588ca009444c8213034a01442f0800b08b6110c02c85891156214c021910b219e051c1c9885f092a24042064043955e2f54534402588ca084c0d284688043007400580f501e203e442f816b0799007e0d78032803b102c08e80330016004c004838f0b9a116c232806700d203c407c827d047e08f40d7802501f600e408f8c43055a007435f87bb017a056c06a401d8026002c1c787b5040e084c39d8aa900a1004e05180130dbe159400e808f0822002c03480f501e203e41c6838704820a8442f8264803b002c03480a300261b7c26880f901ea019c46784c50512004c232841101ea03a477d40138146002c03480f101f20074393871b0e5e010c65583411aae48b42c580130042) (ReplayFast.packedGroup 5 0x1c2c40040038012033c00990e9006a2c7c5998ae714d2278c3ec820706260e7c58a884f1076000c58c80390ac226e2001ca6905720ba2000c001000e00cc001832d017600da001c00100661994003806d00160034007802f000a000a006c001000e002c18c8071006600342f28003004e13f4008801516ea3264557805d0d8a38ea00ac2a9171a09fc53a4011942e28d413f89ce801b1d9400a800d0002001c0058319006601b487d84430022006450b8a35139e043428889dd101a005a00cc0110002001c03690fb08860054006800b0632055400c8ff900363ba451f82a9021d006e18c85e1006601b427e8589114620ec00d82c112122034148401b80a20aa4011876680330004003806d08b243ea008c001000e02dc036400d8002001c0068a3080170004003803300da1f8c29f8001000e2564005400d97120aa464a400b80660004006866500d6003c19785fb0bea017c01384fd002a001c038806d0c9639fc2218413002e0f140058010802f285c518937f1425002e000800700da192c00a8071078a22fc3b589090552159464a800b163d0056000800700662614036400f8002001c0078b8e802300040038187012e1b24007cc9b055228da002c665005e425c0138004801731e463d4001801e006462f800100c61bac00a87d101ee285c96a8033001607bc0a4801117b6187c00b8c9b003607f42248c7b22ce323200bc29f003200040058aa925aa00cc2b48025002e01fa00dc7d112ee25d450b8c9b137a07f463d823b22ce0a14646865900b632442a2851719260b540208269163d004664a85b917650006007801118f6006462f8a170016052400d807f0802000200dc00f002231ec2b48c9b0016006462f8401019a154c6494011853e00cc105801925aa003c11d801b045617fc3af880d0802119c73a80110276045408c401ba5aa00cc11d829f0412082c00c800f003602ec09a8401003a119c73a8011231a04ec08a80b90231007611d837b02fe2384279812e8037006c01992d522ce006400a800f08023d54235855f0aae018200dc29f00664b540079167191a006c11d801905fa0084137800b04ee326c03f84670512024c68d8c95003a43c400f851d06b1007e00a800f00664b541378467027e27ea00ec00f0032317c0a4803325aa08ec14281d90aae076c30f8c910a0620d200cc083053d005664b800f8016003c00c829f25aa023400e8207002a009451b91ff10a22064427883b14160ba415b8269007e01fc03b8a2e803b003c00c8a33053e02345098355040e282c00a82b900522b7a00cc1f10015003e0078019055e07d414f808d040e31cc17f82b9003e)) (q (ReplayFast.packedGroup 2 0x2104112807a801300040198079019e1584000803300f2004c8748005070e0d4c00180070cde0d1486291a709be015c13583d303ee03fc02c802b000200cc03c8009006a06947b085e100a611dc64b40078012004c01a8006800b00240678013006a43cc01c823b000a001e05890ba800b004c0ff8d1f0c8a) (q (ReplayFast.packedGroup 1 0x1e4001821301fe40cc13590c5000d000e0008353006601e40018035000a004c8748009155a2b245578a750fb2081c2008aa500860ae4427884b1076) (ReplayFast.packedGroup 0 0x40098003043e06dc03640038002000c01980c300f1000e00080130066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32978 : (runProg 6 (evenMask 217) (s32978,get4 s32978 0) p32978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h26 h36 h76 h82 h83 h88 h90 h96 h100 h102 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have good : Claims4 f s32978 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z4803 u36 36) u100 100),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u102 Z1956 102),Z5405,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2691,Z6667,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z213 1),Z3696,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u83 Z1167 83),(R Z4939 u76 76),(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨Z2112,(R (R Z5668 u36 36) u100 100),Z2112,Z2112⟩,⟨(R u24 Z2877 24),(R (R Z7048 u18 18) u82 82),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R Z403 u88 88),Z4028,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1396 26),Z5087,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2245,Z5840,Z2245,Z2245⟩,⟨Z3068,(R (R Z7247 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4564 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1546,(R Z5267 u96 96),Z1546,Z1546⟩,⟨(R Z2475 u46 46),(R (R Z6186 u18 18) u82 82),(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨Z3212,Z7768,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z987 24),(R Z4855 u96 96),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1977,(R (R (R Z5454 u36 36) u96 96) u100 100),Z1977,Z1977⟩,⟨(R u113 Z2744 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z276,Z3759,Z276,Z276⟩,⟨(R u24 Z1195 24),(R Z4965 u76 76),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2150,(R Z5732 u96 96),Z2150,Z2150⟩,⟨(R Z2911 u88 88),Z7136,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4108 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1413,(R Z5141 u96 96),Z1413,Z1413⟩,⟨(R (R Z2290 u76 76) u100 100),Z5870,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3106,(R (R Z7270 u18 18) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u110 Z704 110),Z4664,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1659,Z5310,Z1659,Z1659⟩,⟨(R u113 Z2527 113),(R (R Z6208 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3237 63)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3589,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1057,Z4884,Z1057,Z1057⟩,⟨Z2029,Z5485,Z2029,Z2029⟩,⟨Z2790,Z6864,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z308 15),Z3817,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1277,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1277,Z1277⟩,⟨Z2172,(R (R Z5762 u36 36) u100 100),Z2172,Z2172⟩,⟨Z2965,(R (R Z7193 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4228,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1482,Z5179,Z1482,Z1482⟩,⟨Z2340,Z6012,Z2340,Z2340⟩,⟨Z3122,Z7472,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z734 15),Z4728,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1756 102),Z5348,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2568 113),Z6428,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3641,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1086,(R Z4904 u76 76),Z1086,Z1086⟩,⟨Z2066,(R Z5600 u96 96),Z2066,Z2066⟩,⟨(R u127 Z2837 127),(R (R Z6915 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u24 Z356 24),Z3875,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u26 Z1307 26),Z5057,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2212,(R (R Z5779 u36 36) u100 100),Z2212,Z2212⟩,⟨(R Z3015 u90 90),(R (R Z7229 u18 18) u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z585,Z4364,Z585,Z585⟩,⟨Z1508,(R (R Z5212 u36 36) u100 100),Z1508,Z1508⟩,⟨(R u110 Z2390 110),(R (R Z6104 u18 18) u82 82),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3166 127),Z7685,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4766,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1885,(R Z5371 u96 96),Z1885,Z1885⟩,⟨(R u113 (R u83 Z2635 83) 113),Z6580,(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3432,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u83 Z949 83),(R Z4827 u96 96),(R u83 Z949 83),(R u83 Z949 83)⟩,⟨(R u102 Z1960 102),Z5412,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2697 u100 100),Z6683,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3710,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1183 24),(R Z4946 u76 76),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2130,Z5684,Z2130,Z2130⟩,⟨Z2886,Z7108,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z411 1),Z4048,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1400,Z5097,Z1400,Z1400⟩,⟨Z2252,Z5849,Z2252,Z2252⟩,⟨Z3087,(R (R Z7252 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4580 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1550 u96 96),(R (R Z5273 u36 36) u100 100),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2479,(R (R Z6194 u18 18) u82 82),Z2479,Z2479⟩,⟨Z3216,Z7811,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3514,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u83 Z1004 83),(R (R Z4860 u36 36) u100 100),(R u83 Z1004 83),(R u83 Z1004 83)⟩,⟨Z1989,(R Z5461 u96 96),Z1989,Z1989⟩,⟨Z2764,(R (R Z6759 u18 18) u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u102 Z283 102),Z3763,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1199 24),(R Z4989 u76 76),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2158 u46 46),(R Z5737 u96 96),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u49 Z2929 49),Z7156,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u26 Z471 26),Z4128,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5147 u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5886 u18 18) u82 82),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3110,(R (R Z7277 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨Z708,Z4680,Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5316 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),(R (R Z6214 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u63 Z3247 63)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1064,Z4888,Z1064,Z1064⟩,⟨Z2040,Z5491,Z2040,Z2040⟩,⟨Z2794,(R (R Z6884 u18 18) u82 82),Z2794,Z2794⟩⟩,⟨⟨(R u15 Z320 15),Z3847,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z5018 u36 36) u76 76) u100 100),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2177,(R (R Z5766 u36 36) u100 100),Z2177,Z2177⟩,⟨(R u26 Z2984 26),(R (R Z7200 u18 18) u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4276 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1494,Z5193,Z1494,Z1494⟩,⟨(R u110 Z2377 110),(R (R Z6035 u18 18) u82 82),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 Z3126 63),Z7642,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4736 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1786 u36 36),(R Z5352 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2573 113),Z6488,(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨Z179,Z3647,Z179,Z179⟩,⟨Z1096,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1096,Z1096⟩,⟨Z2076,(R Z5606 u96 96),Z2076,Z2076⟩,⟨(R u127 Z2847 127),Z6980,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u24 Z369 24),Z3880,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1362 u19 19),Z5066,(R Z1362 u19 19),(R Z1362 u19 19)⟩,⟨Z2219,(R (R Z5783 u36 36) u100 100),Z2219,Z2219⟩,⟨(R u63 Z3024 63),(R (R Z7233 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z589,Z4444,Z589,Z589⟩,⟨(R u26 Z1512 26),Z5219,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u110 (R u102 Z2394 102) 110),Z6139,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3188,Z7713,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z760 15),(R Z4773 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),(R (R Z5376 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2665,Z6607,Z2665,Z2665⟩,(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3445,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u83 Z960 83),(R Z4838 u96 96),(R u83 Z960 83),(R u83 Z960 83)⟩,⟨(R u110 (R u102 Z1964 102) 110),Z5416,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R u49 Z2707 49),(R (R Z6714 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z244,Z3722,Z244,Z244⟩,⟨(R u24 Z1187 24),(R Z4951 u76 76),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2135,(R (R (R Z5711 u36 36) u96 96) u100 100),Z2135,Z2135⟩,⟨Z2897,Z7115,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z434 65),(R Z4076 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1405 26),Z5101,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2261,Z5855,Z2261,Z2261⟩,⟨Z3094,(R (R Z7258 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨Z688,Z4628,Z688,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5285,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2505,(R (R Z6199 u18 18) u82 82),Z2505,Z2505⟩,⟨(R u110 Z3220 110),Z7836,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4864 u36 36) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2009,(R (R Z5466 u36 36) u100 100),Z2009,Z2009⟩,⟨(R Z2778 u38 38),Z6786,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z287,Z3793,Z287,Z287⟩,⟨(R u24 Z1205 24),(R (R Z5004 u76 76) u96 96),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2164,(R Z5743 u96 96),Z2164,Z2164⟩,⟨(R u113 Z2946 113),Z7164,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4152 u36 36) u100 100),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1452,(R (R Z5153 u36 36) u100 100),Z1452,Z1452⟩,⟨(R Z2317 u46 46),(R (R Z5962 u18 18) u82 82),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3114,(R (R Z7285 u18 18) u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u110 Z715 110),Z4696,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5323,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6223 u18 18) u82 82),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,(R u127 Z3251 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1071 u81 81),Z4894,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5499,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u102 Z2798 102),(R (R Z6905 u18 18) u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3860,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1291 26),(R Z5040 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u110 Z2181 110),(R (R Z5770 u36 36) u100 100),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨Z2997,(R (R Z7218 u18 18) u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z551 79),Z4296,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,(R (R Z5198 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u110 (R u102 Z2382 102) 110),Z6075,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u127 Z3151 127),Z7651,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4744 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,Z5362,Z1808,Z1808⟩,⟨(R u49 Z2597 49),Z6540,(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3668,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1122,(R Z4922 u76 76),Z1122,Z1122⟩,⟨Z2086,(R (R Z5613 u36 36) u100 100),Z2086,Z2086⟩,⟨Z2855,(R (R Z7038 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨Z386,Z3910,Z386,Z386⟩,⟨(R u83 Z1369 83),Z5075,(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨Z2230,(R (R Z5787 u36 36) u100 100),Z2230,Z2230⟩,⟨(R u127 Z3049 127),(R (R Z7238 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4476 u36 36) u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1516,(R (R Z5248 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6152,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3200 u46 46),Z7730,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u15 Z764 15),Z4786,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1901 102),(R (R Z5380 u36 36) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2672 u36 36),Z6623,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u83 (R Z966 u81 81) 83),(R Z4851 u96 96),(R u83 (R Z966 u81 81) 83),(R u83 (R Z966 u81 81) 83)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z5442,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u113 Z2733 113),(R (R Z6731 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3737,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1191 24),(R Z4958 u76 76),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2140,(R (R (R Z5715 u36 36) u96 96) u100 100),Z2140,Z2140⟩,⟨(R Z2907 u88 88),Z7128,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4092 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1409 26),(R (R Z5128 u36 36) u100 100),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2271,Z5859,Z2271,Z2271⟩,⟨Z3099,(R (R Z7264 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R Z695 u46 46),Z4652,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5296,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2519 49),(R (R Z6204 u18 18) u82 82),(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3225⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1048,Z4880,Z1048,Z1048⟩,⟨Z2024,(R (R Z5470 u36 36) u100 100),Z2024,Z2024⟩,⟨Z2783,Z6827,Z2783,Z2783⟩⟩,⟨⟨(R u102 Z292 102),Z3810,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u26 Z1236 26),(R (R Z5009 u76 76) u96 96),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u110 Z2168 110),(R Z5750 u96 96),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u113 Z2955 113),Z7172,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z503,Z4180,Z503,Z503⟩,⟨Z1478,Z5167,Z1478,Z1478⟩,⟨(R u110 Z2327 110),Z5994,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3118,(R (R Z7292 u18 18) u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z726 15),Z4716,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5341 u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2544 49),(R (R Z6228 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨Z141,Z3633,Z141,Z141⟩,⟨Z1076,Z4899,Z1076,Z1076⟩,⟨(R u102 Z2059 102),Z5506,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z2814 63),(R (R Z6909 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3866,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1298 26),(R Z5045 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2191,(R (R Z5774 u36 36) u100 100),Z2191,Z2191⟩,⟨Z3008,(R (R Z7225 u18 18) u82 82),Z3008,Z3008⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4332 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1503,Z5205,Z1503,Z1503⟩,⟨(R u110 Z2386 110),Z6095,(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R u127 Z3162 127),Z7673,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4749 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1814 u100 100),(R Z5367 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 (R u83 Z2624 83) 113),Z6563,(R u113 (R u83 Z2624 83) 113),(R u113 (R u83 Z2624 83) 113)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3688,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1126 u88 88),(R Z4931 u76 76),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2104,Z5650,Z2104,Z2104⟩,⟨Z2871,(R (R Z7043 u18 18) u82 82),Z2871,Z2871⟩⟩,⟨⟨Z397,Z4004,Z397,Z397⟩,⟨(R u83 Z1382 83),Z5081,(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨Z2240,Z5831,Z2240,Z2240⟩,⟨(R u127 Z3057 127),(R (R Z7242 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z643,(R (R (R Z4516 u36 36) u96 96) u100 100),Z643,Z643⟩,⟨Z1520,(R Z5261 u96 96),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6174 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3208,Z7754,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z768 15),Z4795,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u110 (R u102 Z1952 102) 110),Z5400,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z2682,Z6636,Z2682,Z2682⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4810,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1957 102),Z5408,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2694 u100 100),Z6668,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3697,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u83 Z1168 83),(R (R Z4941 u76 76) u96 96),(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨Z2113,(R (R Z5669 u36 36) u100 100),Z2113,Z2113⟩,⟨(R u24 Z2878 24),(R (R Z7050 u18 18) u82 82),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z404 u88 88),Z4032,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1397 26),(R Z5091 u96 96),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2246,Z5843,Z2246,Z2246⟩,⟨Z3071,(R (R Z7248 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4568 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5269 u36 36) u100 100),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R Z2476 u46 46),(R (R Z6188 u18 18) u82 82),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u110 Z3213 110),Z7775,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z988 24),(R Z4856 u96 96),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1978,(R Z5457 u96 96),Z1978,Z1978⟩,⟨(R u113 Z2745 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3760,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1196 24),(R (R Z4980 u76 76) u96 96),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2151,(R Z5734 u96 96),Z2151,Z2151⟩,⟨(R u49 Z2920 49),Z7144,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z455,(R Z4112 u76 76),Z455,Z455⟩,⟨Z1414,(R Z5144 u96 96),Z1414,Z1414⟩,⟨(R Z2291 u76 76),Z5872,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3107,(R (R Z7273 u18 18) u82 82),Z3107,Z3107⟩⟩,⟨⟨Z705,Z4668,Z705,Z705⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5311,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),(R (R Z6210 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3238 63)⟩⟩,⟨⟨⟨Z88,Z3591,Z88,Z88⟩,⟨Z1058,Z4885,Z1058,Z1058⟩,⟨Z2030,Z5486,Z2030,Z2030⟩,⟨(R u102 Z2791 102),Z6867,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3823,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1280,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1280,Z1280⟩,⟨(R u110 Z2173 110),(R (R Z5763 u36 36) u100 100),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z2977,(R (R Z7195 u18 18) u82 82),Z2977,Z2977⟩⟩,⟨⟨(R Z510 u90 90),(R Z4272 u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1490,Z5187,Z1490,Z1490⟩,⟨Z2347,Z6023,Z2347,Z2347⟩,⟨Z3123,Z7573,Z3123,Z3123⟩⟩,⟨⟨(R u15 Z737 15),Z4732,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1762 u100 100),Z5349,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2569 113),Z6468,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3261 127)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3642,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u24 Z1090 24),(R Z4905 u76 76),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u102 Z2070 102),(R Z5601 u96 96),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z2840 127),(R (R Z6916 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u24 Z359 24),Z3876,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u26 Z1311 26),Z5058,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2214,(R (R Z5780 u36 36) u100 100),Z2214,Z2214⟩,⟨(R Z3016 u90 90),(R (R Z7230 u18 18) u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z586,Z4368,Z586,Z586⟩,⟨Z1509,Z5214,Z1509,Z1509⟩,⟨(R u110 (R u102 Z2391 102) 110),Z6123,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨Z3175,Z7700,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z757 79),Z4767,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1886,(R Z5372 u96 96),Z1886,Z1886⟩,⟨(R u113 (R u83 Z2636 83) 113),Z6595,(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3434,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u83 Z950 83),(R (R Z4828 u36 36) u100 100),(R u83 Z950 83),(R u83 Z950 83)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z5413,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R Z2698 u100 100),Z6684,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3715,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1184 24),(R Z4948 u76 76),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2131,Z5693,Z2131,Z2131⟩,⟨Z2888,Z7109,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z414 1),(R Z4052 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,Z5098,Z1401,Z1401⟩,⟨Z2254,Z5850,Z2254,Z2254⟩,⟨Z3091,(R (R Z7254 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4584 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1551 u90 90),(R (R Z5274 u36 36) u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u110 Z2491 110),(R (R Z6195 u18 18) u82 82),(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨(R u110 Z3217 110),Z7822,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u83 Z1005 83),(R (R Z4861 u36 36) u100 100),(R u83 Z1005 83),(R u83 Z1005 83)⟩,⟨Z2001,(R Z5462 u96 96),Z2001,Z2001⟩,⟨Z2768,(R (R Z6761 u18 18) u82 82),Z2768,Z2768⟩⟩,⟨⟨Z284,Z3764,Z284,Z284⟩,⟨(R u24 Z1200 24),(R (R Z4991 u76 76) u96 96),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2159 u46 46),(R Z5738 u96 96),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u49 Z2932 49),Z7157,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z472,Z4132,Z472,Z472⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5149 u36 36) u100 100),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2312,Z5930,Z2312,Z2312⟩,⟨Z3111,(R (R Z7278 u18 18) u82 82),Z3111,Z3111⟩⟩,⟨⟨(R u110 Z710 110),Z4681,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5317 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z6215 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3248 127)⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3614,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1065,Z4889,Z1065,Z1065⟩,⟨Z2050,Z5493,Z2050,Z2050⟩,⟨(R u102 Z2795 102),Z6889,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3854,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R (R Z5019 u36 36) u76 76) u100 100),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2178,(R (R Z5767 u36 36) u100 100),Z2178,Z2178⟩,⟨Z2986,(R (R Z7215 u18 18) u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z519 15),Z4284,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1495,Z5195,Z1495,Z1495⟩,⟨(R u110 Z2378 110),(R (R Z6036 u18 18) u82 82),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u63 Z3127 63),Z7645,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4738 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1787 u36 36),(R (R Z5353 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2575 113),Z6490,(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3661,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1110,(R Z4917 u76 76),Z1110,Z1110⟩,⟨(R Z2081 u100 100),(R (R Z5610 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2849 127),Z6981,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u24 Z372 24),Z3881,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1363 u19 19),Z5069,(R Z1363 u19 19),(R Z1363 u19 19)⟩,⟨Z2223,(R (R Z5784 u36 36) u100 100),Z2223,Z2223⟩,⟨(R u63 Z3025 63),(R (R Z7235 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z590,Z4452,Z590,Z590⟩,⟨(R u26 Z1513 26),(R Z5236 u96 96),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u110 Z2397 110),Z6140,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨Z3195,Z7715,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4774 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1896 u38 38),(R (R Z5377 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2668 u36 36),Z6608,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u83 Z961 83),(R (R Z4839 u36 36) u100 100),(R u83 Z961 83),(R u83 Z961 83)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z5417,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R u49 Z2719 49),Z6719,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z247,Z3726,Z247,Z247⟩,⟨(R u24 Z1188 24),(R Z4954 u76 76),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2136,(R (R (R Z5712 u36 36) u96 96) u100 100),Z2136,Z2136⟩,⟨Z2899,Z7117,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4080 u76 76) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1406 26),(R Z5116 u96 96),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R Z2263 u36 36),Z5856,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3095,(R (R Z7260 u18 18) u82 82),Z3095,Z3095⟩⟩,⟨⟨Z692,Z4632,Z692,Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5292,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2509 49),(R (R Z6200 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3221,Z7846,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3551,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R (R Z4865 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2015,(R (R Z5467 u36 36) u100 100),Z2015,Z2015⟩,⟨(R Z2779 u38 38),Z6811,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3794,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 Z1207 24),(R (R Z5005 u76 76) u96 96),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2165,(R Z5747 u96 96),Z2165,Z2165⟩,⟨(R u113 Z2947 113),Z7165,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u26 Z478 26),Z4160,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1468,(R (R Z5154 u36 36) u100 100),Z1468,Z1468⟩,⟨(R Z2318 u46 46),(R (R Z5963 u18 18) u82 82),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3115,(R (R Z7286 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u110 Z716 110),Z4700,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1712,Z5324,Z1712,Z1712⟩,⟨Z2541,(R (R Z6224 u18 18) u82 82),Z2541,Z2541⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3619,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R Z1072 u81 81),Z4895,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2054 u38 38),Z5503,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u102 Z2799 102),(R (R Z6906 u18 18) u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3861,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1292 26),(R Z5042 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2182,(R (R Z5771 u36 36) u100 100),Z2182,Z2182⟩,⟨Z3002,(R (R Z7220 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z555 79),Z4300,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,Z5201,Z1500,Z1500⟩,⟨(R u110 (R u102 Z2383 102) 110),Z6080,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u127 Z3152 127),Z7668,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4745 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,(R (R (R Z5363 u36 36) u96 96) u100 100),Z1809,Z1809⟩,⟨(R u113 Z2621 113),Z6543,(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3680,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z4926 u76 76) u96 96),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2087,(R (R Z5614 u36 36) u100 100),Z2087,Z2087⟩,⟨Z2859,(R (R Z7040 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨Z390,(R (R Z3934 u36 36) u100 100),Z390,Z390⟩,⟨(R u83 Z1375 83),Z5076,(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨Z2236,(R (R Z5788 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u127 Z3050 127),(R (R Z7239 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4512,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1517 26),Z5253,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6159,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3201 u46 46),Z7740,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4788 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1906 102),(R (R Z5381 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2673 u36 36),Z6625,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u83 (R Z967 u81 81) 83),(R Z4852 u96 96),(R u83 (R Z967 u81 81) 83),(R u83 (R Z967 u81 81) 83)⟩,⟨(R u102 Z1969 102),(R Z5443 u96 96),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2738 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3739,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1192 24),(R Z4962 u76 76),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2144,(R (R (R Z5716 u36 36) u96 96) u100 100),Z2144,Z2144⟩,⟨(R Z2908 u88 88),Z7131,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4096 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1410 26),Z5135,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2274,Z5860,Z2274,Z2274⟩,⟨Z3100,(R (R Z7265 u18 18) u82 82),Z3100,Z3100⟩⟩,⟨⟨(R Z696 u46 46),Z4656,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5299,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2524 49),(R (R Z6205 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3232 63)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1051,Z4881,Z1051,Z1051⟩,⟨Z2025,(R (R Z5471 u36 36) u100 100),Z2025,Z2025⟩,⟨(R u102 Z2787 102),Z6828,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z293 102),Z3811,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1261,(R (R Z5010 u76 76) u96 96),Z1261,Z1261⟩,⟨(R u110 Z2169 110),(R Z5751 u96 96),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u113 Z2956 113),(R (R Z7190 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4184,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1479,Z5169,Z1479,Z1479⟩,⟨(R u110 Z2328 110),Z6000,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3119,Z7427,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z727 15),Z4720,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1736 u36 36),(R (R Z5342 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2546 49),(R (R Z6230 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨Z146,Z3635,Z146,Z146⟩,⟨(R u24 Z1078 24),Z4900,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 Z2060 102),Z5508,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z2815 63),(R (R Z6910 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3868,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1300 26),(R Z5051 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2198,(R (R Z5775 u36 36) u100 100),Z2198,Z2198⟩,⟨Z3012,(R (R Z7226 u18 18) u82 82),Z3012,Z3012⟩⟩,⟨⟨Z579,Z4344,Z579,Z579⟩,⟨Z1504,Z5206,Z1504,Z1504⟩,⟨(R u110 Z2387 110),Z6098,(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨(R u127 Z3163 127),Z7677,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4757 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1815 u100 100),(R Z5368 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2632 113),Z6568,(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3689,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4933 u76 76),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2107,(R (R (R Z5653 u36 36) u96 96) u100 100),Z2107,Z2107⟩,⟨(R u24 Z2872 24),(R (R Z7044 u18 18) u82 82),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4008 u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1390,Z5084,Z1390,Z1390⟩,⟨Z2241,Z5833,Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R (R Z7243 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4540 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1534,(R Z5264 u96 96),Z1534,Z1534⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6176 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u110 Z3209 110),Z7758,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u79 Z786 79),Z4796,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1953 102),Z5401,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2684,Z6652,Z2684,Z2684⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4811,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z5409,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z2695,Z6669,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z225 65),Z3703,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u83 Z1174 83),(R (R (R Z4942 u36 36) u76 76) u100 100),(R u83 Z1174 83),(R u83 Z1174 83)⟩,⟨Z2121,(R (R Z5670 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u24 Z2879 24),(R (R Z7051 u18 18) u82 82),(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R Z405 u88 88),Z4040,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1398 26),(R (R Z5092 u36 36) u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2248,Z5847,Z2248,Z2248⟩,⟨Z3085,(R (R Z7250 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4572 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5270 u36 36) u100 100),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z2477 u46 46),(R (R Z6190 u18 18) u82 82),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3214,Z7786,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3467,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u24 Z989 24),(R Z4857 u96 96),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1980,(R Z5459 u96 96),Z1980,Z1980⟩,⟨Z2750,(R (R Z6756 u18 18) u82 82),Z2750,Z2750⟩⟩,⟨⟨Z281,Z3761,Z281,Z281⟩,⟨(R u24 Z1197 24),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2152,(R Z5735 u96 96),Z2152,Z2152⟩,⟨(R u49 Z2921 49),Z7151,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z459,(R Z4116 u76 76),Z459,Z459⟩,⟨Z1429,(R Z5145 u96 96),Z1429,Z1429⟩,⟨(R (R Z2292 u76 76) u100 100),Z5874,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3108,(R (R Z7275 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u110 Z706 110),Z4672,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5314,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),(R (R Z6211 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3239 63)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3593,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1059,Z4886,Z1059,Z1059⟩,⟨Z2038,Z5489,Z2038,Z2038⟩,⟨Z2792,Z6869,Z2792,Z2792⟩⟩,⟨⟨(R u15 Z315 15),Z3829,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R (R Z5016 u36 36) u76 76) u100 100),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u110 Z2174 110),(R (R Z5764 u36 36) u100 100),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u26 Z2978 26),(R (R Z7197 u18 18) u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4273 u36 36) u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1491,Z5190,Z1491,Z1491⟩,⟨(R u110 Z2375 110),Z6026,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨Z3124,Z7616,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z741 15),(R Z4733 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,Z5350,Z1765,Z1765⟩,⟨(R u113 Z2570 113),Z6472,(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3644,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 Z1091 24),(R Z4906 u76 76),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u102 Z2071 102),(R Z5602 u96 96),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z2841 127),Z6975,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u24 Z365 24),Z3878,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 (R Z1314 u18 18) 26),(R Z5062 u96 96),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2217,(R (R Z5781 u36 36) u100 100),Z2217,Z2217⟩,⟨(R Z3017 u90 90),(R (R Z7231 u18 18) u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z587,(R (R Z4432 u36 36) u100 100),Z587,Z587⟩,⟨Z1510,Z5215,Z1510,Z1510⟩,⟨(R u110 (R u102 Z2392 102) 110),Z6132,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨Z3177,Z7704,Z3177,Z3177⟩⟩,⟨⟨Z758,Z4768,Z758,Z758⟩,⟨(R Z1892 u38 38),(R (R Z5374 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2647,Z6597,Z2647,Z2647⟩,(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3437,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u83 Z951 83),Z4834,(R u83 Z951 83),(R u83 Z951 83)⟩,⟨(R u102 Z1962 102),Z5414,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2699 u100 100),Z6686,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3716,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1185 24),(R Z4949 u76 76),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2133,(R (R (R Z5709 u36 36) u96 96) u100 100),Z2133,Z2133⟩,⟨Z2891,Z7112,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z415 1),(R Z4060 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1402,Z5099,Z1402,Z1402⟩,⟨Z2255,Z5851,Z2255,Z2255⟩,⟨Z3092,(R (R Z7255 u18 18) u82 82),Z3092,Z3092⟩⟩,⟨⟨Z669,(R (R Z4588 u36 36) u100 100),Z669,Z669⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5275 u36 36) u100 100),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u110 Z2493 110),(R (R Z6196 u18 18) u82 82),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3218,Z7824,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u83 Z1006 83),(R (R Z4862 u36 36) u100 100),(R u83 Z1006 83),(R u83 Z1006 83)⟩,⟨Z2002,(R Z5463 u96 96),Z2002,Z2002⟩,⟨(R Z2776 u38 38),(R (R Z6762 u18 18) u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z285,Z3765,Z285,Z285⟩,⟨(R u24 Z1201 24),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2162 u46 46),(R Z5739 u96 96),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u113 Z2940 113),Z7158,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u26 Z473 26),Z4140,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5151 u36 36) u100 100),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2313,Z5943,Z2313,Z2313⟩,⟨Z3112,(R (R Z7282 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨Z711,Z4684,Z711,Z711⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5319,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),(R (R Z6216 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3249 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1069,Z4891,Z1069,Z1069⟩,⟨(R (R Z2051 u36 36) u38 38),Z5495,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u102 Z2796 102),(R (R Z6902 u18 18) u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3858,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1287 u81 81),(R (R (R Z5020 u36 36) u76 76) u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u110 Z2179 110),(R (R Z5768 u36 36) u100 100),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z2992,(R (R Z7216 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z531 15),Z4288,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1496,Z5196,Z1496,Z1496⟩,⟨(R u110 (R u102 Z2379 102) 110),Z6042,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u63 Z3128 63),Z7646,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4740 u76 76) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1788 u36 36),Z5360,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2593 u82 82),Z6515,(R Z2593 u82 82),(R Z2593 u82 82)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3663,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1111,(R Z4918 u76 76),Z1111,Z1111⟩,⟨Z2083,(R (R Z5611 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u127 Z2850 127),Z6985,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z380,Z3882,Z380,Z380⟩,⟨Z1364,Z5070,Z1364,Z1364⟩,⟨Z2224,(R (R Z5785 u36 36) u100 100),Z2224,Z2224⟩,⟨(R u63 Z3037 63),(R (R Z7236 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z591,Z4456,Z591,Z591⟩,⟨Z1514,(R (R Z5237 u36 36) u100 100),Z1514,Z1514⟩,⟨Z2401,Z6144,Z2401,Z2401⟩,⟨(R Z3198 u46 46),Z7716,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z762 15),Z4781,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1899 102),(R (R Z5378 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2670 u36 36),Z6611,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u83 (R Z964 u81 81) 83),Z4848,(R u83 (R Z964 u81 81) 83),(R u83 (R Z964 u81 81) 83)⟩,⟨(R u102 Z1966 102),(R (R Z5433 u36 36) u100 100),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u113 Z2727 113),Z6720,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z261,Z3729,Z261,Z261⟩,⟨(R u24 Z1189 24),(R (R Z4955 u76 76) u96 96),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2138,(R (R (R Z5713 u36 36) u96 96) u100 100),Z2138,Z2138⟩,⟨Z2902,Z7126,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4081 u36 36) u76 76) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1407 26),(R (R Z5117 u36 36) u100 100),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R Z2266 u36 36),Z5857,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3096,(R (R Z7262 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R Z693 u46 46),Z4636,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5294,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2510 49),(R (R Z6202 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u110 Z3222 110),Z7848,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3553,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,(R (R Z4866 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2016,(R (R Z5468 u36 36) u100 100),Z2016,Z2016⟩,⟨Z2781,Z6822,Z2781,Z2781⟩⟩,⟨⟨(R u102 Z289 102),Z3795,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u24 Z1208 24),(R (R Z5006 u76 76) u96 96),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2166,(R Z5748 u96 96),Z2166,Z2166⟩,⟨(R u113 Z2952 113),Z7166,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z481,Z4164,Z481,Z481⟩,⟨Z1470,(R (R Z5155 u36 36) u100 100),Z1470,Z1470⟩,⟨(R Z2319 u46 46),(R (R Z5964 u18 18) u82 82),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3116,(R (R Z7290 u18 18) u82 82),Z3116,Z3116⟩⟩,⟨⟨(R u110 Z717 110),Z4708,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5325,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2542 49),(R (R Z6226 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1074 u81 81),Z4897,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5504,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2801,(R (R Z6907 u18 18) u82 82),Z2801,Z2801⟩⟩,⟨⟨(R u79 Z341 79),Z3863,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1294 26),(R Z5043 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2186,(R (R Z5772 u36 36) u100 100),Z2186,Z2186⟩,⟨Z3003,(R (R Z7222 u18 18) u82 82),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z556 79),Z4312,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1501 26),Z5202,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u110 Z2384 110),Z6084,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3153 127),Z7670,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4747 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1812 u100 100),(R Z5365 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2622 113),Z6548,(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨Z194,Z3684,Z194,Z194⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z4927 u36 36) u76 76) u100 100),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2089,(R (R Z5616 u36 36) u100 100),Z2089,Z2089⟩,⟨Z2865,(R (R Z7041 u18 18) u82 82),Z2865,Z2865⟩⟩,⟨⟨Z392,Z3980,Z392,Z392⟩,⟨(R u83 Z1376 83),(R Z5077 u96 96),(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨Z2237,Z5818,Z2237,Z2237⟩,⟨(R u127 Z3051 127),(R (R Z7240 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4513 u36 36) u96 96) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1518 26),(R (R (R Z5258 u36 36) u96 96) u100 100),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6163,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3202 u46 46),Z7747,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4789 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1911,Z5397,Z1911,Z1911⟩,⟨Z2678,Z6628,Z2678,Z2678⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u83 (R Z969 u81 81) 83),(R Z4853 u96 96),(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨(R u110 (R u102 Z1970 102) 110),Z5452,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u113 Z2739 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3756,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1193 24),(R Z4963 u76 76),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2145,(R Z5729 u96 96),Z2145,Z2145⟩,⟨(R Z2909 u88 88),Z7132,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4100 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1411,Z5137,Z1411,Z1411⟩,⟨Z2280,Z5864,Z2280,Z2280⟩,⟨Z3101,(R (R Z7267 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R Z697 u46 46),Z4660,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u24 Z1617 24),Z5307,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2525 113),(R (R Z6206 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3233 63)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1052,Z4882,Z1052,Z1052⟩,⟨Z2027,(R (R Z5472 u36 36) u100 100),Z2027,Z2027⟩,⟨Z2788,Z6832,Z2788,Z2788⟩⟩,⟨⟨Z294,Z3813,Z294,Z294⟩,⟨Z1273,(R (R Z5011 u76 76) u96 96),Z1273,Z1273⟩,⟨Z2170,(R Z5752 u96 96),Z2170,Z2170⟩,⟨(R u113 Z2958 113),(R (R Z7191 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4188,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1480,Z5175,Z1480,Z1480⟩,⟨(R u110 Z2329 110),Z6004,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3120,Z7436,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z730 15),Z4721,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1737 u38 38),Z5345,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2547 49),(R (R Z6231 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨Z158,Z3637,Z158,Z158⟩,⟨(R u24 Z1079 24),Z4901,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2064,(R (R Z5588 u36 36) u100 100),Z2064,Z2064⟩,⟨(R u63 Z2826 63),(R (R Z6912 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z349,Z3873,Z349,Z349⟩,⟨(R u26 Z1301 26),(R Z5052 u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2203,(R (R Z5776 u36 36) u100 100),Z2203,Z2203⟩,⟨(R Z3013 u90 90),(R (R Z7227 u18 18) u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z580,Z4356,Z580,Z580⟩,⟨(R u26 Z1506 26),Z5207,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u110 (R u102 Z2388 102) 110),(R (R Z6102 u18 18) u82 82),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u127 Z3164 127),Z7680,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4758 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,(R Z5369 u96 96),Z1817,Z1817⟩,⟨(R u113 (R u83 Z2633 83) 113),Z6571,(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3690,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1129,(R Z4934 u76 76),Z1129,Z1129⟩,⟨Z2108,(R Z5660 u96 96),Z2108,Z2108⟩,⟨(R u24 Z2874 24),(R (R Z7046 u18 18) u82 82),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z401,(R (R Z4012 u36 36) u100 100),Z401,Z401⟩,⟨Z1394,Z5085,Z1394,Z1394⟩,⟨Z2242,Z5835,Z2242,Z2242⟩,⟨(R u127 Z3062 127),(R (R Z7245 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4548 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1535,(R Z5265 u96 96),Z1535,Z1535⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6182 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3210,Z7761,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z788 79),Z4797,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1954 102),Z5402,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2686,Z6655,Z2686,Z2686⟩,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3420,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u83 Z948 83),Z4812,(R u83 Z948 83),(R u83 Z948 83)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z5410,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R Z2696 u100 100),Z6679,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3708,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1179 u88 88),(R Z4945 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2125,(R (R Z5671 u36 36) u100 100),Z2125,Z2125⟩,⟨Z2880,(R (R Z7052 u18 18) u82 82),Z2880,Z2880⟩⟩,⟨⟨Z406,Z4044,Z406,Z406⟩,⟨Z1399,Z5095,Z1399,Z1399⟩,⟨Z2249,Z5848,Z2249,Z2249⟩,⟨Z3086,(R (R Z7251 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4576 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5271 u36 36) u100 100),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2478 u46 46),(R (R Z6192 u18 18) u82 82),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u110 Z3215 110),Z7807,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩⟩,⟨⟨⟨Z35,Z3510,Z35,Z35⟩,⟨(R (R Z994 u18 18) u19 19),(R Z4858 u96 96),(R (R Z994 u18 18) u19 19),(R (R Z994 u18 18) u19 19)⟩,⟨Z1983,(R Z5460 u96 96),Z1983,Z1983⟩,⟨Z2753,(R (R Z6757 u18 18) u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u102 Z282 102),Z3762,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1198 24),(R Z4988 u76 76),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2156,(R Z5736 u96 96),Z2156,Z2156⟩,⟨(R u49 Z2926 49),Z7155,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z463,(R Z4120 u76 76),Z463,Z463⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5146 u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5883,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3109,(R (R Z7276 u18 18) u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u110 Z707 110),Z4676,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5315,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),(R (R Z6212 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3242 63)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1063,Z4887,Z1063,Z1063⟩,⟨Z2039,Z5490,Z2039,Z2039⟩,⟨(R u102 Z2793 102),Z6876,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3830,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z5017 u36 36) u76 76) u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u110 Z2175 110),(R (R Z5765 u36 36) u100 100),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u26 Z2981 26),(R (R Z7199 u18 18) u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z512,(R (R Z4275 u36 36) u100 100),Z512,Z512⟩,⟨Z1493,Z5191,Z1493,Z1493⟩,⟨(R u110 (R u102 Z2376 102) 110),(R (R Z6034 u18 18) u82 82),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u63 Z3125 63),Z7641,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4735 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1783,Z5351,Z1783,Z1783⟩,⟨(R u113 Z2572 113),Z6487,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3264⟩⟩,⟨⟨⟨Z173,Z3645,Z173,Z173⟩,⟨(R u24 Z1092 24),(R (R Z4910 u76 76) u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u102 Z2072 102),(R Z5604 u96 96),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z2846 127),Z6977,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z366,Z3879,Z366,Z366⟩,⟨Z1341,(R (R Z5063 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2218,(R (R Z5782 u36 36) u100 100),Z2218,Z2218⟩,⟨Z3018,(R (R Z7232 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z588,Z4440,Z588,Z588⟩,⟨(R u26 Z1511 26),Z5218,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u110 Z2393 110),Z6136,(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨Z3182,Z7707,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z759 15),Z4769,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),(R (R Z5375 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2662,Z6603,Z2662,Z2662⟩,(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3439,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u83 Z952 83),Z4836,(R u83 Z952 83),(R u83 Z952 83)⟩,⟨(R u102 Z1963 102),Z5415,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u49 Z2706 49),Z6703,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3719,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1186 24),(R Z4950 u76 76),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2134,(R (R (R Z5710 u36 36) u96 96) u100 100),Z2134,Z2134⟩,⟨Z2896,Z7113,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z426 1),(R Z4072 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,Z5100,Z1404,Z1404⟩,⟨Z2258,Z5853,Z2258,Z2258⟩,⟨Z3093,(R (R Z7256 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨Z671,Z4624,Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5276 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u110 Z2494 110),(R (R Z6198 u18 18) u82 82),(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨(R u110 Z3219 110),Z7825,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1016,(R (R Z4863 u36 36) u100 100),Z1016,Z1016⟩,⟨Z2004,(R (R Z5465 u36 36) u100 100),Z2004,Z2004⟩,⟨(R Z2777 u38 38),(R (R Z6763 u18 18) u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 Z286 102),Z3767,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 Z1202 24),(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u110 Z2163 110),(R Z5741 u96 96),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u113 Z2943 113),Z7162,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z474,Z4144,Z474,Z474⟩,⟨Z1447,(R (R Z5152 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2314,Z5960,Z2314,Z2314⟩,⟨Z3113,(R (R Z7284 u18 18) u82 82),Z3113,Z3113⟩⟩,⟨⟨Z714,Z4692,Z714,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5320,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),(R (R Z6222 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3616,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R Z1070 u81 81),Z4893,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5498,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2797,(R (R Z6904 u18 18) u82 82),Z2797,Z2797⟩⟩,⟨⟨(R u79 Z334 79),Z3859,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1289 26),(R Z5039 u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u110 Z2180 110),(R (R Z5769 u36 36) u100 100),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z2994,(R (R Z7217 u18 18) u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z550 79),Z4292,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1497,(R Z5197 u96 96),Z1497,Z1497⟩,⟨(R u110 Z2381 110),Z6056,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u63 Z3140 63),Z7647,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1789 u36 36),Z5361,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2594,Z6536,Z2594,Z2594⟩,(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3665,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1112,(R Z4921 u76 76),Z1112,Z1112⟩,⟨Z2084,(R (R Z5612 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u127 Z2852 127),Z7017,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z383,Z3885,Z383,Z383⟩,⟨(R Z1366 u19 19),Z5073,(R Z1366 u19 19),(R Z1366 u19 19)⟩,⟨Z2229,(R (R Z5786 u36 36) u100 100),Z2229,Z2229⟩,⟨(R u127 Z3045 127),(R (R Z7237 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z618,Z4468,Z618,Z618⟩,⟨Z1515,Z5245,Z1515,Z1515⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6148,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3199,Z7726,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z763 15),Z4784,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1900 102),(R (R Z5379 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2671 u36 36),Z6612,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u83 (R Z965 u81 81) 83),(R (R (R Z4849 u36 36) u96 96) u100 100),(R u83 (R Z965 u81 81) 83),(R u83 (R Z965 u81 81) 83)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z5439,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u113 Z2731 113),Z6726,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3735,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1190 24),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2139,(R (R (R Z5714 u36 36) u96 96) u100 100),Z2139,Z2139⟩,⟨Z2906,Z7127,Z2906,Z2906⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1408 26),(R Z5127 u96 96),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2269,Z5858,Z2269,Z2269⟩,⟨Z3097,(R (R Z7263 u18 18) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R Z694 u46 46),Z4648,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5295,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2514 49),(R (R Z6203 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u110 Z3223 110)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,(R (R Z4867 u36 36) u100 100),Z1046,Z1046⟩,⟨Z2022,(R (R Z5469 u36 36) u100 100),Z2022,Z2022⟩,⟨(R u102 Z2782 102),Z6824,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z290,Z3799,Z290,Z290⟩,⟨Z1235,(R (R Z5008 u76 76) u96 96),Z1235,Z1235⟩,⟨(R u110 Z2167 110),(R Z5749 u96 96),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u113 Z2953 113),Z7170,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z492,Z4176,Z492,Z492⟩,⟨Z1471,(R (R Z5156 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u110 Z2326 110),Z5984,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3117,(R (R Z7291 u18 18) u82 82),Z3117,Z3117⟩⟩,⟨⟨Z718,Z4712,Z718,Z718⟩,⟨(R (R Z1734 u36 36) u38 38),Z5326,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2543 49),(R (R Z6227 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3632,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R Z1075 u81 81),Z4898,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u102 Z2058 102),Z5505,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2806,(R (R Z6908 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z3864,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1295 26),(R Z5044 u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2189,(R (R Z5773 u36 36) u100 100),Z2189,Z2189⟩,⟨Z3005,(R (R Z7224 u18 18) u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z557 79),(R Z4328 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1502,Z5204,Z1502,Z1502⟩,⟨(R u110 (R u102 Z2385 102) 110),Z6091,(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R u127 Z3154 127),Z7671,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4748 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1813 u100 100),(R Z5366 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2623 113),Z6552,(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3686,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4930 u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2095,Z5647,Z2095,Z2095⟩,⟨(R u24 Z2866 24),(R (R Z7042 u18 18) u82 82),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z394,Z3992,Z394,Z394⟩,⟨(R u83 Z1381 83),(R (R Z5078 u36 36) u100 100),(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨Z2238,Z5820,Z2238,Z2238⟩,⟨(R u127 Z3056 127),(R (R Z7241 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4515 u36 36) u96 96) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1519 26),(R Z5260 u96 96),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6164,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3203 u46 46),Z7753,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z767 15),Z4792,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1923,Z5399,Z1923,Z1923⟩,⟨Z2680,Z6632,Z2680,Z2680⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,(R Z4854 u96 96),Z970,Z970⟩,⟨(R u102 Z1973 102),Z5453,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2743 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z275,Z3758,Z275,Z275⟩,⟨(R u24 Z1194 24),(R Z4964 u76 76),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2146,(R Z5730 u96 96),Z2146,Z2146⟩,⟨(R Z2910 u88 88),Z7135,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4104 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1412,(R (R (R Z5138 u36 36) u96 96) u100 100),Z1412,Z1412⟩,⟨(R Z2289 u100 100),Z5869,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3105,(R (R Z7269 u18 18) u82 82),Z3105,Z3105⟩⟩,⟨⟨Z702,Z4661,Z702,Z702⟩,⟨Z1629,Z5309,Z1629,Z1629⟩,⟨(R u113 Z2526 113),(R (R Z6207 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3235 63)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1053,Z4883,Z1053,Z1053⟩,⟨Z2028,Z5484,Z2028,Z2028⟩,⟨(R u102 Z2789 102),Z6858,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z300,Z3816,Z300,Z300⟩,⟨Z1274,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1274,Z1274⟩,⟨Z2171,(R (R Z5761 u36 36) u100 100),Z2171,Z2171⟩,⟨Z2961,(R (R Z7192 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4216 u36 36) u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1481,Z5178,Z1481,Z1481⟩,⟨Z2338,Z6008,Z2338,Z2338⟩,⟨Z3121,Z7437,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z731 15),Z4724,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1755 102),Z5346,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2549 49),(R (R Z6232 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3639,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z1080 24),Z4903,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2065,(R (R (R Z5598 u36 36) u96 96) u100 100),Z2065,Z2065⟩,⟨(R u127 Z2834 127),(R (R Z6914 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z353,Z3874,Z353,Z353⟩,⟨(R u26 Z1304 26),(R Z5054 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2209,(R (R Z5777 u36 36) u100 100),Z2209,Z2209⟩,⟨(R Z3014 u90 90),(R (R Z7228 u18 18) u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z581,Z4360,Z581,Z581⟩,⟨(R u26 Z1507 26),(R Z5211 u96 96),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u110 (R u102 Z2389 102) 110),(R (R Z6103 u18 18) u82 82),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u127 Z3165 127),Z7681,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4764,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,(R Z5370 u96 96),Z1871,Z1871⟩,⟨(R u113 Z2634 113),Z6579,(R u113 Z2634 113),(R u113 Z2634 113)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3691,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1155 u19 19),(R Z4937 u76 76),(R Z1155 u19 19),(R Z1155 u19 19)⟩,⟨Z2110,(R (R Z5665 u36 36) u100 100),Z2110,Z2110⟩,⟨(R u24 Z2875 24),(R (R Z7047 u18 18) u82 82),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z402 u88 88),Z4024,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1395 26),Z5086,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2243,Z5839,Z2243,Z2243⟩,⟨(R u127 Z3063 127),(R (R Z7246 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4560 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1536,(R Z5266 u96 96),Z1536,Z1536⟩,⟨Z2454,(R (R Z6184 u18 18) u82 82),Z2454,Z2454⟩,⟨(R u110 Z3211 110),Z7762,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4802 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z5404,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨Z2688,Z6656,Z2688,Z2688⟩,Z3359⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32978 ok32978)
