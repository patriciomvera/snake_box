import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s29814 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293523) (lf 90117) (lf 90117)) (node (lf 1515687) (lf 927827290783072284) (lf 1515687) (lf 1515687)) (node (lf 131405532717255) (lf 1004418178778546244) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 134153036005436) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537279629) (lf 107215269134371) (lf 10537279629) (lf 10537279629)) (node (lf 33538661834773) (lf 1135012667535654964) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762974726248130400632852) (lf 7231925392399170682888) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641238713) (lf 7748479288848530505784) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3691175955) (lf 138546787147828) (lf 3691175955) (lf 3691175955)) (node (lf 35738221977629) (lf 1135020364117213262) (lf 35738221977629) (lf 35738221977629)) (node (lf 942183) (lf 120955675049996) (lf 942183) (lf 942183)) (node (lf 1056879) (lf 8560262135479863541828) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730843) (lf 8855220860888101011472) (lf 121508719730843) (lf 121508719730843)) (node (lf 5436399625) (lf 860290894329774122) (lf 5436399625) (lf 5436399625)) (node (lf 13429788193594314408036) (lf 9003056024455457079316) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3522845))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 11745452171) (lf 1116988373152989230) (lf 11745452171) (lf 11745452171)) (node (lf 663569) (lf 1004418179181199434) (lf 663569) (lf 663569)) (node (lf 68727329169461) (lf 129755660517446) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892706439) (lf 1080971122617221136) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 7084387493895012302902) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 7674692286165279014920) (lf 1777753) (lf 1777753)) (node (lf 8389615675) (lf 8117459206319666413624) (lf 8389615675) (lf 8389615675))) (node (node (lf 14563860617) (lf 1080971125435793466) (lf 14563860617) (lf 14563860617)) (node (lf 516155) (lf 9298276025712291807322) (lf 516155) (lf 516155)) (node (lf 13134604257418583777348) (lf 97866467393556) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 2023615) (lf 8117540278809540624454) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 9297996761853464100880) (lf 270363) (lf 270363)) (node (lf 12101532535098593296392) (lf 13289119814) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 7584211047) (lf 108863060230186) (lf 7584211047) (lf 7584211047)) (lf 3506479))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (node (lf 15906349197) (lf 8855301942174068244526) (lf 15906349197) (lf 15906349197)) (node (lf 102158438002440724053245970) (lf 1099000919389798492) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896951) (lf 127557442535506) (lf 7986896951) (lf 7986896951))) (node (node (lf 936836693155233928) (lf 1116999920441557020) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12953526455) (lf 864793388674187322) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675210) (lf 7969885227341442498568) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 7969885255928744820796) (lf 2072701) (lf 2072701))) (node (node (lf 972878685320413320) (lf 1117005970372755534) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1153027620231119008) (lf 1044940126038065160) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15503777959) (lf 8560090972305744085012) (lf 15503777959) (lf 15503777959)) (node (lf 17249050873) (lf 9003056057440805912656) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564823) (lf 9298239956233342550032) (lf 1564823) (lf 1564823)) (node (lf 15906463941) (lf 15839518828) (lf 15906463941) (lf 15906463941)) (node (lf 1974385) (lf 9003001993354556440618) (lf 1974385) (lf 1974385)) (lf 3359035))) (node (node (node (lf 13624270987) (lf 3539321) (lf 13624270987) (lf 13624270987)) (node (lf 63225878470707) (lf 864791188308672564) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995625029) (lf 7305676339897124077576) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077753) (lf 7231970451485188653106) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 105557411659811) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124557991190806554) (lf 1080969471202066496) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12839492372788973043740) (lf 9002983960264349253640) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067049149) (lf 8707755023276515573828) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1286173) (lf 1135026965952036954) (lf 1286173) (lf 1286173)) (node (lf 5839118407) (lf 1004418175557320724) (lf 5839118407) (lf 5839118407)) (node (lf 7315742763) (lf 8117459186528457113620) (lf 7315742763) (lf 7315742763)) (lf 3260685)) (node (node (lf 12953329809) (lf 1134992876326256668) (lf 12953329809) (lf 12953329809)) (node (lf 1062963874826322060) (lf 945860937456959544) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 141303419314385) (lf 114361557975096) (lf 141303419314385) (lf 141303419314385)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637880999) (lf 1080949679992766492) (lf 15637880999) (lf 15637880999)) (node (lf 8191291231262545068174) (lf 1062957277017636932) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16309182643) (lf 115461874925636) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 136352529055779) (lf 1171471) (lf 1171471)) (node (lf 64325524332597) (lf 1135020364117164084) (lf 64325524332597) (lf 64325524332597)) (node (lf 12617969311018801217558) (lf 8560090965708674318344) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 141303956054201) (lf 8707709980683172020280) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1237127) (lf 927848737836482614) (lf 1237127) (lf 1237127)) (node (lf 12953559227) (lf 981902372551442516) (lf 12953559227) (lf 12953559227)) (node (lf 1990887) (lf 7231952416195958210572) (lf 1990887) (lf 1990887)) (node (lf 14093889000144529899582) (lf 9003002007648207601732) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 103914654638221) (lf 837748699420852240) (lf 103914654638221) (lf 103914654638221)) (node (lf 5973352517) (lf 1004413778987139114) (lf 5973352517) (lf 5973352517)) (node (lf 1639378441600868452) (lf 114360350015526) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3522847))) (node (node (node (lf 2617434119) (lf 3539297) (lf 2617434119) (lf 2617434119)) (node (lf 15771984011) (lf 819750795330633774) (lf 15771984011) (lf 15771984011)) (node (lf 14027448465) (lf 1099000918181838922) (lf 14027448465) (lf 14027448465)) (node (lf 112434676543674628493180980) (lf 118760812511306) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 44531361882121) (lf 85766403686428) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 8855301946572114755638) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729173) (lf 8707709954294892953608) (lf 729173) (lf 729173)) (node (lf 8255266875) (lf 8560226100085774745656) (lf 8255266875) (lf 8255266875))) (node (node (lf 14563942549) (lf 105558753935395) (lf 14563942549) (lf 14563942549)) (node (lf 1564859) (lf 860264503768612872) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 108861583835156) (lf 7047274567) (lf 7047274567)) (node (lf 9445859000902036996286) (lf 8707908146763358076998) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 516123) (lf 9150449830861283524624) (lf 516123) (lf 516123)) (node (lf 12175328519692063694914) (lf 13959299135) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449927727) (lf 118758665027626) (lf 7449927727) (lf 7449927727)) (lf 3227955))) (node (node (node (lf 1187977) (lf 3457393) (lf 1187977) (lf 1187977)) (node (lf 11142328850567594852390) (lf 7896134300734210031662) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 120410953375891) (lf 7231754255613330292744) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 127557845188696) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 878304193596047406) (lf 3422724115) (lf 3422724115)) (node (lf 16711622839) (lf 9298023806540972556346) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 9002902895471056437256) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 8560226102284798001212) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959644179) (lf 131948912214051) (lf 3959644179) (lf 3959644179)) (node (lf 614467) (lf 14966423564) (lf 614467) (lf 614467)) (node (lf 7584161895) (lf 9002839851673342902292) (lf 7584161895) (lf 7584161895)) (node (lf 17249018049) (lf 8560280157574954451026) (lf 17249018049) (lf 17249018049))) (node (node (lf 8191210140627507527822) (lf 7084333436405832597532) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832771269) (lf 882810542271004722) (lf 14832771269) (lf 14832771269)) (node (lf 70926084186193) (lf 108863597101106) (lf 70926084186193) (lf 70926084186193)) (lf 3350935))) (node (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816619585683) (lf 864793387331960884) (lf 102816619585683) (lf 102816619585683)) (node (lf 46734814781461) (lf 103363220307976) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950812216) (lf 7305793456577180106802) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29139004465171) (lf 5637570595) (lf 29139004465171) (lf 29139004465171)) (node (lf 7010609527555859234970) (lf 9150548936441364922432) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353181) (lf 81373255860236) (lf 16980353181) (lf 16980353181)) (node (lf 141304224653501) (lf 9002920942854914785348) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51129237020685) (lf 6420169578360718196752) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023109831) (lf 1004400584578973734) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 9002920916466635718676) (lf 16040960235) (lf 16040960235)) (lf 3457297)) (node (node (lf 1368103) (lf 9150404801462079504412) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 990896933730746424) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837136) (lf 127555697705016) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3162443)))) (node (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 1908873) (lf 9298140883638609985564) (lf 1908873) (lf 1908873)) (node (lf 1712209) (lf 1004413780866187334) (lf 1712209) (lf 1712209)) (node (lf 66528306159701) (lf 129755526299716) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5301985295) (lf 107212047810576) (lf 5301985295) (lf 5301985295)) (node (lf 11363716799950966136852) (lf 138546787287092) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 135804250415315) (lf 7674674271766769500168) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812229816) (lf 7748515317645549535288) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14429642899) (lf 1080971125167358006) (lf 14429642899) (lf 14429642899)) (node (lf 16980091067) (lf 1080983764853276756) (lf 16980091067) (lf 16980091067)) (node (lf 1990851) (lf 8560172032700990390284) (lf 1990851) (lf 1990851)) (node (lf 2105567) (lf 8117477228414757322822) (lf 2105567) (lf 2105567))) (node (node (lf 121508719730837) (lf 963849490866274320) (lf 121508719730837) (lf 121508719730837)) (node (lf 5973254153) (lf 12819251250) (lf 5973254153) (lf 5973254153)) (node (lf 16980484331) (lf 134151559610406) (lf 16980484331) (lf 16980484331)) (lf 3326247))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (node (lf 1400973) (lf 7600896323561772761134) (lf 1400973) (lf 1400973)) (node (lf 1728595) (lf 1099000918584492112) (lf 1728595) (lf 1728595)) (node (lf 16645005554) (lf 115462680232016) (lf 16645005554) (lf 16645005554))) (node (node (lf 10035389081661512728584) (lf 878307490923020316) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35737953558581) (lf 981884780365381686) (lf 35737953558581) (lf 35737953558581)) (node (lf 16644776150) (lf 7748515291257270468616) (lf 16644776150) (lf 16644776150)) (node (lf 16980599003) (lf 8707908139066776682552) (lf 16980599003) (lf 16980599003))) (node (node (lf 14563942537) (lf 981891934036115520) (lf 14563942537) (lf 14563942537)) (node (lf 11806492703664705601592) (lf 14966390792) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040927463) (lf 118757188632596) (lf 16040927463) (lf 16040927463)) (node (lf 1056893) (lf 9003056054142271029322) (lf 1056893) (lf 1056893))) (node (node (lf 1319055) (lf 8855364976076177129488) (lf 1319055) (lf 1319055)) (node (lf 15772278987) (lf 14966997074) (lf 15772278987) (lf 15772278987)) (node (lf 16175194319) (lf 134151828045866) (lf 16175194319) (lf 16175194319)) (lf 3359031))) (node (node (node (lf 2885787659) (lf 3178869) (lf 2885787659) (lf 2885787659)) (node (lf 96218744414351) (lf 1080959575597416494) (lf 96218744414351) (lf 96218744414351)) (node (lf 981902380672499858) (lf 6567707497755597504520) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880247) (lf 129757136912476) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570453523) (lf 963877534318641198) (lf 5570453523) (lf 5570453523)) (node (lf 2039993) (lf 1135009369000935482) (lf 2039993) (lf 2039993)) (node (lf 6241869853) (lf 8560226073697495678984) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658419772) (lf 9002983988851651575868) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550643867) (lf 138551552344148) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 1004411577950584844) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 7453367392674450538516) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227907) (lf 9003002018643323879512) (lf 3227907) (lf 3227907))) (node (node (lf 4362346513) (lf 9297942725255005323292) (lf 4362346513) (lf 4362346513)) (node (lf 14832771213) (lf 1004418177570586674) (lf 14832771213) (lf 14832771213)) (node (lf 13577380161132323209296) (lf 120958225186866) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3473729))) (node (node (node (lf 1206973497100812292) (lf 3539325) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 102266796662930) (lf 1116994970222805044) (lf 102266796662930) (lf 102266796662930)) (node (lf 51133264076821) (lf 114358336749576) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905775554745) (lf 8560181060790966075442) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10182981046450943836164) (lf 119859854393396) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227823600260169882) (lf 9298140903429819285568) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 97865930522636) (lf 1827023) (lf 1827023)) (node (lf 139104664395965) (lf 8560226106682844512324) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127537679366701088780) (lf 702640712344371216) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1035941177349128326) (lf 1004413778718703654) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943787) (lf 8117513229723985657876) (lf 16040943787) (lf 16040943787)) (lf 3195157)) (node (node (lf 10847144907794593103878) (lf 9150422815860589019164) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 43435743043599) (lf 1099000916973879352) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679251) (lf 108864268189756) (lf 7852679251) (lf 7852679251)) (lf 3342667)))) (node (node (node (node (lf 1409359877) (lf 3277149) (lf 1409359877) (lf 1409359877)) (node (lf 58827831894059) (lf 837765192095268910) (lf 58827831894059) (lf 58827831894059)) (node (lf 7583965263) (lf 1004423676470984774) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867061) (lf 115462009143366) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892722831) (lf 927848735286345744) (lf 13892722831) (lf 13892722831)) (node (lf 65424767508519) (lf 1135026961187029044) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 8707691939896383438856) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 8707746009480191049784) (lf 2056315) (lf 2056315))) (node (node (lf 10134659209) (lf 927848738104918074) (lf 10134659209) (lf 10134659209)) (node (lf 139101174472861) (lf 1135039055815114836) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258181) (lf 8707908114877520871436) (lf 7047258181) (lf 7047258181)) (node (lf 2056415) (lf 8707800060372300988486) (lf 2056415) (lf 2056415))) (node (node (lf 8117414157133615939732) (lf 7084369458605781860368) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7047094281) (lf 12819333180) (lf 7047094281) (lf 7047094281)) (node (lf 1974509) (lf 97867943788586) (lf 1974509) (lf 1974509)) (lf 3309867))) (node (node (node (lf 11208417415) (lf 3178861) (lf 11208417415) (lf 11208417415)) (node (lf 15906201741) (lf 9297996778346138517550) (lf 15906201741) (lf 15906201741)) (node (lf 50033483997203) (lf 1099000918718709842) (lf 50033483997203) (lf 50033483997203)) (node (lf 8121147507) (lf 129756331606096) (lf 8121147507) (lf 8121147507))) (node (node (lf 720655664502898824) (lf 107212853379100) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1405158271937331252) (lf 9150548930943806783542) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 67626072694859) (lf 8707745983091911983112) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 8117450201319434911804) (lf 16846250203) (lf 16846250203))) (node (node (lf 972865490509791368) (lf 113262784577614) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 869299194305118368) (lf 1004413776705437704) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911047) (lf 134150351650836) (lf 16040911047) (lf 16040911047)) (node (lf 8658034753) (lf 8117540284307098763344) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269903) (lf 1080943082922999824) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 14967079004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 7453367404769078444074) (lf 16040911055) (lf 16040911055)) (lf 3211577))) (node (node (node (lf 9597722763) (lf 3375481) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260750) (lf 9150666020136072118318) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133264076883) (lf 8707529810309797806088) (lf 51133264076883) (lf 51133264076883)) (node (lf 9150697582724241866934) (lf 134156257230956) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161191059) (lf 1135014320159031342) (lf 14161191059) (lf 14161191059)) (node (lf 67624059232299) (lf 9150512907644345892928) (lf 67624059232299) (lf 67624059232299)) (node (lf 8389369941) (lf 8117513223126915891208) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245805) (lf 7674737355146901635140) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627467) (lf 1135024766928781398) (lf 12550627467) (lf 12550627467)) (node (lf 5704818693) (lf 12819005460) (lf 5704818693) (lf 5704818693)) (node (lf 16712081641) (lf 8560172037099036901396) (lf 16712081641) (lf 16712081641)) (lf 3326211)) (node (node (lf 10805813393) (lf 85767544537116) (lf 10805813393) (lf 10805813393)) (node (lf 15906414733) (lf 860290895269298232) (lf 15906414733) (lf 15906414733)) (node (lf 132507192074449) (lf 103366441533496) (lf 132507192074449) (lf 132507192074449)) (lf 3178821))) (node (node (node (lf 9731940491) (lf 3441023) (lf 9731940491) (lf 9731940491)) (node (lf 1089973376620322962) (lf 963875879145439284) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 64327672045637) (lf 127552476479496) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956283625) (lf 8560262125584258891826) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182981059645553156100) (lf 136347495333923) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 68723839311931) (lf 963883575726997582) (lf 68723839311931) (lf 68723839311931)) (node (lf 1585337443753328672) (lf 108861046964236) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 9445872513899808129212) (lf 8117513256112264724548) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86322065875085) (lf 6862972500923845558288) (lf 86322065875085) (lf 86322065875085)) (node (lf 5973270597) (lf 12819185706) (lf 5973270597) (lf 5973270597)) (node (lf 9224444023324234301610) (lf 9002983966861419020308) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3326229)) (node (node (lf 15503581351) (lf 8043645193033766928412) (lf 15503581351) (lf 15503581351)) (node (lf 131405666967755) (lf 1099000917242314812) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577896691) (lf 118759872987196) (lf 16577896691) (lf 16577896691)) (lf 3490127))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 155653) (lf 155653)) (node (lf 1368201) (lf 8043708243428550230044) (lf 1368201) (lf 1368201)) (node (lf 113813078204559) (lf 1004421477313478724) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 108864805060676) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537279629) (lf 113262784528419) (lf 10537279629) (lf 10537279629)) (node (lf 64325524299827) (lf 113255335444532) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726248130400518164) (lf 7305712368694143107080) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905641107641) (lf 7969840217733447778360) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5838659603) (lf 138551552344116) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311925) (lf 9150566958536455831630) (lf 68723839311925) (lf 68723839311925)) (node (lf 942187) (lf 127552744914956) (lf 942187) (lf 942187)) (node (lf 1007735) (lf 9002983993249698086980) (lf 1007735) (lf 1007735))) (node (node (lf 88521223348365) (lf 9150368766067990708240) (lf 88521223348365) (lf 88521223348365)) (node (lf 7047159879) (lf 882810541734133802) (lf 7047159879) (lf 7047159879)) (node (lf 1639371844329750628) (lf 101166210285606) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3359007))) (node (node (node (lf 1105927) (lf 3473761) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 1135002771930906670) (lf 15772016811) (lf 15772016811)) (node (lf 7583965201) (lf 1004421477716131914) (lf 7583965201) (lf 7583965201)) (node (lf 112434676557187077582389332) (lf 134153707094086) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892968591) (lf 1116999919636250640) (lf 13892968591) (lf 13892968591)) (node (lf 135801968418983) (lf 9150422830154240180278) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401685) (lf 7969840191345168711688) (lf 5973401685) (lf 5973401685)) (node (lf 8255332443) (lf 8560181064089500958776) (lf 8255332443) (lf 8255332443))) (node (node (lf 14564139159) (lf 1116999922454822970) (lf 14564139159) (lf 14564139159)) (node (lf 516151) (lf 9298276037806919712880) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 101165002326036) (lf 1892455) (lf 1892455)) (node (lf 1958111) (lf 8560262136579375169606) (lf 1958111) (lf 1958111))) (node (node (lf 270359) (lf 7600923328666862616592) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 14966898758) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 111062083518506) (lf 7584211023) (lf 7584211023)) (lf 3522863))) (node (node (node (lf 1140924423) (lf 3285391) (lf 1140924423) (lf 1140924423)) (node (lf 129754989936780) (lf 9150449847353957941294) (lf 129754989936780) (lf 129754989936780)) (node (lf 102158438020455122562727954) (lf 1099008064269221996) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986798647) (lf 129756465823826) (lf 7986798647) (lf 7986798647))) (node (node (lf 936836693155217544) (lf 1135014318951071772) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12953526455) (lf 8043645209526441345082) (lf 12953526455) (lf 12953526455)) (node (lf 8191345281055680184474) (lf 8117459179931387346952) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084829) (lf 8117459208518689669180) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1269787) (lf 1135020368882270286) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 1062972116733624328) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 6936804515414115024916) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249050865) (lf 8117540285406610391122) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826967) (lf 9298275985030361579536) (lf 1826967) (lf 1826967)) (node (lf 13624713357) (lf 16376127604) (lf 13624713357) (lf 13624713357)) (node (lf 62129856946281) (lf 101167015591986) (lf 62129856946281) (lf 62129856946281)) (lf 3391803))) (node (node (node (lf 11476885643) (lf 3187075) (lf 11476885643) (lf 11476885643)) (node (lf 92484965266054652776169490) (lf 100061195714612) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327672045651) (lf 8560054936911655288840) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528305946681) (lf 7305757427780161077298) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161436819) (lf 105557613084724) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648923) (lf 1116998268757901376) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353243) (lf 9003001974662858768392) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719085) (lf 9002902928456405270596) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 18143888187405) (lf 1117024662070427760) (lf 18143888187405) (lf 18143888187405)) (node (lf 6912860231) (lf 1099000914557960212) (lf 6912860231) (lf 6912860231)) (node (lf 7449960523) (lf 8560181044298291658772) (lf 7449960523) (lf 7449960523)) (lf 3293453)) (node (node (lf 319523) (lf 6863008536317934354460) (lf 319523) (lf 319523)) (node (lf 1062970472298791052) (lf 1004418177973239864) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 9445818464107210014928) (lf 115461069619256) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3375433)))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 15637733513) (lf 1116978477548601372) (lf 15637733513) (lf 15637733513)) (node (lf 8781650092566125297806) (lf 1062972120760156228) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224480056519836713138) (lf 118760409858116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154255887) (lf 138551552344099) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864341) (lf 119852807913524) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104419557713788950) (lf 6936804508817045258248) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 136904835801273) (lf 9002857885863061717048) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1499287) (lf 107214598209590) (lf 1499287) (lf 1499287)) (node (lf 106115557187741) (lf 1080981565829988436) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892547) (lf 7305739392490930634764) (lf 1892547) (lf 1892547)) (node (lf 2105595) (lf 8707908145663846449220) (lf 2105595) (lf 2105595))) (node (node (lf 121508719763613) (lf 864770297587728400) (lf 121508719763613) (lf 121508719763613)) (node (lf 7047094341) (lf 945860936517435434) (lf 7047094341) (lf 7047094341)) (node (lf 139104396091627) (lf 120957419880486) (lf 139104396091627) (lf 139104396091627)) (lf 3162407))) (node (node (node (lf 4765048839) (lf 3162467) (lf 4765048839) (lf 4765048839)) (node (lf 102816082649227) (lf 8855256906177794457646) (lf 102816082649227) (lf 102816082649227)) (node (lf 132505178595473) (lf 1004418179583852624) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104933028083) (lf 120959835799626) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907356971112272592904) (lf 107212853116956) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9076653869361651826838) (lf 9150449851752004452406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 9002857859474782650376) (lf 8120901717) (lf 8120901717)) (node (lf 8255135803) (lf 8560235107285029503032) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416360585) (lf 105558753960000) (lf 12416360585) (lf 12416360585)) (node (lf 1564855) (lf 1004384089891045384) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 111060607123476) (lf 7047274535) (lf 7047274535)) (node (lf 2105473) (lf 9003056051943247773766) (lf 2105473) (lf 2105473))) (node (node (lf 10551816850932691550222) (lf 9298023783451228373008) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 12175328513094792527882) (lf 13960208464) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449731119) (lf 120957688315946) (lf 7449731119) (lf 7449731119)) (lf 3309875))) (node (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852366) (lf 8043708253324154880046) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605092909203) (lf 7305541231908302716936) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130775) (lf 129756868477016) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570207763) (lf 878307492130979886) (lf 5570207763) (lf 5570207763)) (node (lf 1581241) (lf 981886979388637242) (lf 1581241) (lf 1581241)) (node (lf 1810525) (lf 7748569334452799012872) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 9002947960054632546364) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107389979) (lf 131948912214083) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 860288693293219852) (lf 680003) (lf 680003)) (node (lf 66528037642341) (lf 7231970434992514236436) (lf 66528037642341) (lf 66528037642341)) (node (lf 17248952513) (lf 9003002015344788996178) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214830097) (lf 783712102706954268) (lf 2214830097) (lf 2214830097)) (node (lf 15906513093) (lf 1004410480989077554) (lf 15906513093) (lf 15906513093)) (node (lf 111225898279995991999184976) (lf 114361155321906) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3375425))) (node (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 133603213631667) (lf 102260219002932) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158293) (lf 107761266884616) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445145505848) (lf 7748515314347014651954) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 46731190509573) (lf 5637693492) (lf 46731190509573) (lf 46731190509573)) (node (lf 9224227824150620029098) (lf 9298122889031309770816) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553297944732) (lf 8559955859918876213260) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224522429) (lf 7748569367438147846212) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51131384569877) (lf 702640710196887568) (lf 51131384569877) (lf 51131384569877)) (node (lf 118211393151111) (lf 1004406082137194534) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846266603) (lf 8117504222524730900500) (lf 16846266603) (lf 16846266603)) (lf 3490065)) (node (node (lf 30239724199943) (lf 7084387479601361141788) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535523139655) (lf 1062954527768805432) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731804368) (lf 129754720993336) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3244363)))) (node (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 15637880969) (lf 9298239962830412316700) (lf 15637880969) (lf 15637880969)) (node (lf 663631) (lf 1004417079401119814) (lf 663631) (lf 663631)) (node (lf 68727329415221) (lf 134153572876356) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731956875) (lf 878301992559493136) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 1080981565829988404) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 7748461248061741924360) (lf 135804250415303) (lf 135804250415303)) (node (lf 9187586568371679461560) (lf 7969876246530466807864) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12282159239) (lf 1116999922186387510) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021021) (lf 1117012562409111636) (lf 139100906021021) (lf 139100906021021)) (node (lf 133056612319426) (lf 9002893890470824935436) (lf 133056612319426) (lf 133056612319426)) (node (lf 2105535) (lf 7969930297422576746566) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730829) (lf 1080943082922737680) (lf 121508719730829) (lf 121508719730829)) (node (lf 7046995977) (lf 14966734898) (lf 7046995977) (lf 7046995977)) (node (lf 1941739) (lf 8117414160427787976742) (lf 1941739) (lf 1941739)) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (node (lf 1941675) (lf 837765193840148526) (lf 1941675) (lf 1941675)) (node (lf 50033618231379) (lf 1004421478253002834) (lf 50033618231379) (lf 50033618231379)) (node (lf 16913441010) (lf 118761215164496) (lf 16913441010) (lf 16913441010))) (node (node (lf 10035389081661512712200) (lf 927848736091652124) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 66524279136309) (lf 1080963973643927606) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 7969876220142187741192) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 7305793462074738245692) (lf 16980598971) (lf 16980598971))) (node (node (lf 14564139169) (lf 1080971125838446656) (lf 14564139169) (lf 14564139169)) (node (lf 96718788228421268288241696) (lf 860290892048072712) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577798375) (lf 120956211920916) (lf 16577798375) (lf 16577798375)) (node (lf 8658067521) (lf 8117513262709334491216) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564833) (lf 9150512881256066826256) (lf 1564833) (lf 1564833)) (node (lf 13893197963) (lf 14497079384) (lf 13893197963) (lf 13893197963)) (node (lf 16175194287) (lf 7674647268860702900266) (lf 16175194287) (lf 16175194287)) (lf 3424567))) (node (node (node (lf 5033271307) (lf 3277173) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971431) (lf 1116988373153251374) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089988771729391762) (lf 7231790284410349322248) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781975) (lf 134155183489116) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 981891932828155950) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 9298239979323086733370) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 8707800026287440527368) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 9003002003250161090620) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 981902379597906006) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 1044940126306500620) (lf 1728707) (lf 1728707)) (node (lf 136905372803303) (lf 7748515297854340235284) (lf 136905372803303) (lf 136905372803303)) (node (lf 3285391) (lf 9003056061838852423768) (lf 3285391) (lf 3285391))) (node (node (lf 270353) (lf 819740897712701468) (lf 270353) (lf 270353)) (node (lf 15906513037) (lf 1004423675128807474) (lf 15906513037) (lf 15906513037)) (node (lf 13577380161132188991568) (lf 127555295051826) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3506497))) (node (node (node (lf 1206980094371930122) (lf 3359103) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 133053390700723) (lf 1135009369000722484) (lf 133053390700723) (lf 133053390700723)) (node (lf 64327403610181) (lf 115457848393736) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775456473) (lf 8117477217419641045042) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10182981059645553156114) (lf 131948911951907) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1548349) (lf 9150666030031676768320) (lf 1548349) (lf 1548349)) (node (lf 6241853521) (lf 101164465455116) (lf 6241853521) (lf 6241853521)) (node (lf 9445872513900345131228) (lf 8707800059272789360708) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663781805736280084) (lf 8855139796094808195088) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035945575395639430) (lf 1004421475300212774) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250187) (lf 8560235087493820203028) (lf 16846250187) (lf 16846250187)) (lf 3227925)) (node (node (lf 10847144912192639614982) (lf 9297996768450533867548) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920481182758551566) (lf 1004410481660166204) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7852679219) (lf 111063291478076) (lf 7852679219) (lf 7852679219)) (lf 3359055)))) (node (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 10994736874783047434250) (lf 864786790262145070) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436465169) (lf 1044943978019749958) (lf 5436465169) (lf 5436465169)) (node (lf 66528306045013) (lf 118760544075846) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11745222795) (lf 107212048072720) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508503) (lf 1117024657037197364) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 9002839845076273135624) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615731) (lf 9002893914660080746552) (lf 8389615731) (lf 8389615731))) (node (node (lf 12416376981) (lf 107214866645050) (lf 12416376981) (lf 12416376981)) (node (lf 16980091037) (lf 1135043453861691476) (lf 16980091037) (lf 16980091037)) (node (lf 7852630117) (lf 91269397528596) (lf 7852630117) (lf 7852630117)) (node (lf 2056383) (lf 7969939304621831503942) (lf 2056383) (lf 2056383))) (node (node (lf 8117414157133615939724) (lf 819734302656217104) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7047159817) (lf 14966816828) (lf 7047159817) (lf 7047159817)) (node (lf 2072813) (lf 101166478721066) (lf 2072813) (lf 2072813)) (lf 3326251))) (node (node (node (lf 13355901063) (lf 3244397) (lf 13355901063) (lf 13355901063)) (node (lf 1548429) (lf 7600923345159537033262) (lf 1548429) (lf 1548429)) (node (lf 50033618214931) (lf 1004423677678944344) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147495) (lf 134154378182736) (lf 8121147495) (lf 8121147495))) (node (node (lf 7674566190327676371080) (lf 963877533110681628) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1405189058262908980) (lf 9298140897932261146678) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 12765696388745191374874) (lf 9002893888271801679880) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846250171) (lf 8560172059089269456956) (lf 16846250171) (lf 16846250171))) (node (node (lf 972878685320429716) (lf 963883583041880142) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1153027620231151800) (lf 1004417075240370184) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 6789203541226405904404) (lf 16040911015) (lf 16040911015)) (node (lf 1056881) (lf 8560262142076933308496) (lf 1056881) (lf 1056881))) (node (node (lf 1564827) (lf 1116971880478834704) (lf 1564827) (lf 1564827)) (node (lf 14832771275) (lf 15570821224) (lf 14832771275) (lf 14832771275)) (node (lf 16040911023) (lf 8560172049193664806954) (lf 16040911023) (lf 16040911023)) (lf 3277113))) (node (node (node (lf 10403029131) (lf 3424633) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664227982) (lf 9298239972726016966702) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972369477) (lf 91268592222216) (lf 48933972369477) (lf 48933972369477)) (node (lf 2039929) (lf 6936804531906789441586) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 100060054863924) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 9298086860234290741312) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820701) (lf 9002956938666584981512) (lf 6241820701) (lf 6241820701)) (node (lf 139105067245789) (lf 7969885260326791331908) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111115) (lf 1080983770423492698) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910645915652) (lf 14966489108) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136355549880550) (lf 8707745989688981749780) (lf 136355549880550) (lf 136355549880550)) (lf 3350935)) (node (node (lf 12953329821) (lf 981870486713958428) (lf 12953329821) (lf 12953329821)) (node (lf 15906611341) (lf 1004406083345154104) (lf 15906611341) (lf 15906611341)) (node (lf 141303419347177) (lf 107764488110136) (lf 141303419347177) (lf 141303419347177)) (lf 3227973))) (node (node (node (lf 10537246859) (lf 3506559) (lf 10537246859) (lf 10537246859)) (node (lf 33538930286643) (lf 981890277923356724) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995510293) (lf 129751499767816) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956283609) (lf 9003001997752602951730) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537312403) (lf 136347495456820) (lf 10537312403) (lf 10537312403)) (node (lf 33539064504349) (lf 981897974504915022) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585337443753263136) (lf 111060070252556) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 9335178535360133824700) (lf 8560235113882099269700) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103914386186389) (lf 7084333429808762830864) (lf 103914386186389) (lf 103914386186389)) (node (lf 7047012421) (lf 14966669354) (lf 7047012421) (lf 7047012421)) (node (lf 1941613) (lf 8560280123490093989908) (lf 1941613) (lf 1941613)) (lf 3375389)) (node (node (lf 12282290311) (lf 8855301932278463594524) (lf 12282290311) (lf 12282290311)) (node (lf 114912858300559) (lf 1004411581708681284) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846332147) (lf 120958896275516) (lf 16846332147) (lf 16846332147)) (lf 3539279))))) (node (node (node (node (node (lf 90119) (lf 3424597) (lf 90119) (lf 90119)) (node (lf 1908903) (lf 963856087936303132) (lf 1908903) (lf 1908903)) (node (lf 131405532684431) (lf 990899676335603775) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 111063828348996) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187981) (lf 117660831105059) (lf 1187981) (lf 1187981)) (node (lf 64324987412501) (lf 1080977167783411764) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 7748434226463977652232) (lf 1761367) (lf 1761367)) (node (lf 141303956185305) (lf 8117414170323392626744) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5838921751) (lf 878304194132918326) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311901) (lf 9298140911126400680014) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 129751768203276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007727) (lf 8560280149878373056580) (lf 1007727) (lf 1007727))) (node (node (lf 103914654638229) (lf 9297942718657935556624) (lf 103914654638229) (lf 103914654638229)) (node (lf 5973270537) (lf 1004410480452206634) (lf 5973270537) (lf 5973270537)) (node (lf 1639378441600868458) (lf 103365233573926) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3473695))) (node (node (node (lf 2617319431) (lf 3490145) (lf 2617319431) (lf 2617319431)) (node (lf 12550758539) (lf 7084369475098456277038) (lf 12550758539) (lf 12550758539)) (node (lf 7583965201) (lf 1004423676739420234) (lf 7583965201) (lf 7583965201)) (node (lf 112434676557187077582389300) (lf 114362765934666) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 7600842263877932630150) (lf 1135014318145765392) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010591510958326464662) (lf 7600923349557583544374) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729175) (lf 8117414143935113560072) (lf 729175) (lf 729175)) (node (lf 8255332411) (lf 8707755016679445807160) (lf 8255332411) (lf 8255332411))) (node (node (lf 10805747849) (lf 1135014320964337722) (lf 10805747849) (lf 10805747849)) (node (lf 516143) (lf 122607492390962) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 103364025614356) (lf 7449944167) (lf 7449944167)) (node (lf 1958079) (lf 9002983994349209714758) (lf 1958079) (lf 1958079))) (node (node (lf 270351) (lf 864770298930003984) (lf 270351) (lf 270351)) (node (lf 58829979639883) (lf 13557555274) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 114360618450986) (lf 7584210991) (lf 7584210991)) (lf 3162419))) (node (node (node (lf 9731907719) (lf 3375473) (lf 9731907719) (lf 9731907719)) (node (lf 1433647) (lf 9298023799943902789678) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222074355730) (lf 76974940848136) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 134154512400466) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 107214061076526) (lf 1204243) (lf 1204243)) (node (lf 1515703) (lf 8855301948771138011194) (lf 1515703) (lf 1515703)) (node (lf 9224371956933029675162) (lf 8560181037701221892104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889558109) (lf 8560181066288524214332) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 3959660571) (lf 117660831105108) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 1099000913752653832) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 7231952420594004721684) (lf 1908841) (lf 1908841)) (node (lf 17249050817) (lf 8560262143176444936274) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564815) (lf 783712100559470620) (lf 1564815) (lf 1564815)) (node (lf 15906611403) (lf 16376389748) (lf 15906611403) (lf 15906611403)) (node (lf 62129856946257) (lf 103366038880306) (lf 62129856946257) (lf 62129856946257)) (lf 3506491))) (node (node (node (lf 13624369291) (lf 3219847) (lf 13624369291) (lf 13624369291)) (node (lf 92487031301390908245950482) (lf 1080963973643681844) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995624981) (lf 97865662087176) (lf 51132995624981) (lf 51132995624981)) (node (lf 66527500640313) (lf 8117414167024857743410) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7748434236364146507923) (lf 107215269134388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001394393267) (lf 1135012667535818816) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853149) (lf 8707908112678497615880) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719069) (lf 8117477227315245695044) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537319477269) (lf 1135039060579942512) (lf 33537319477269) (lf 33537319477269)) (node (lf 5302181895) (lf 12819152934) (lf 5302181895) (lf 5302181895)) (node (lf 8255266891) (lf 9002902902068126203924) (lf 8255266891) (lf 8255266891)) (lf 3326221)) (node (node (lf 352291) (lf 7084369465202851627036) (lf 352291) (lf 352291)) (node (lf 1062970471896088716) (lf 972882535221231672) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1153054011731837160) (lf 118759604551736) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3424585)))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 1204359) (lf 1204359)) (node (lf 1515657) (lf 1134992876326518812) (lf 1515657) (lf 1515657)) (node (lf 8781650092566125265038) (lf 1098986074036666436) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007157) (lf 120959433146436) (lf 2007157) (lf 2007157))) (node (node (lf 5301739535) (lf 878287698908119056) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299797) (lf 131948912214068) (lf 64325524299797) (lf 64325524299797)) (node (lf 12618104419557713690646) (lf 7231952413996934955016) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 9445854497302812360920) (lf 7305793459875714990136) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1761431) (lf 963877534855512118) (lf 1761431) (lf 1761431)) (node (lf 139101174472891) (lf 1117010363385823316) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990891) (lf 7305793435686459179020) (lf 1990891) (lf 1990891)) (node (lf 2105591) (lf 9003056050843736145988) (lf 2105591) (lf 2105591))) (node (node (lf 103914386137229) (lf 927820693310439440) (lf 103914386137229) (lf 103914386137229)) (node (lf 5436383241) (lf 1004421475568648234) (lf 5436383241) (lf 5436383241)) (node (lf 16175177963) (lf 127554489745446) (lf 16175177963) (lf 16175177963)) (lf 3211559))) (node (node (node (lf 9597689991) (lf 3195235) (lf 9597689991) (lf 9597689991)) (node (lf 1053944579064422538) (lf 9150404811357684154414) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16174948497) (lf 1004421478118785104) (lf 16174948497) (lf 16174948497)) (node (lf 138555110105330) (lf 127556905664586) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10035389073414974177288) (lf 878301993364799516) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653868811560468630) (lf 9298023804341949300790) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 991321) (lf 7305793433487435923464) (lf 991321) (lf 991321)) (node (lf 16980599027) (lf 9002956965054864048184) (lf 16980599027) (lf 16980599027))) (node (node (lf 14563844233) (lf 107215269298240) (lf 14563844233) (lf 14563844233)) (node (lf 1564847) (lf 1004396184519131144) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 114359142055956) (lf 7986798631) (lf 7986798631)) (node (lf 8658067577) (lf 8117504252211544850506) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 927820693713305616) (lf 1319067) (lf 1319067)) (node (lf 12175328519691862294538) (lf 14966980688) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194347) (lf 127554758180906) (lf 16175194347) (lf 16175194347)) (lf 3375413))) (node (node (node (lf 1006739467) (lf 3506545) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 963865983540953134) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605361344659) (lf 8559919828922833928200) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130743) (lf 134154915053656) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570224147) (lf 927848737299611694) (lf 5570224147) (lf 5570224147)) (node (lf 16711688377) (lf 1080966172667183162) (lf 16711688377) (lf 16711688377)) (node (lf 6241869909) (lf 7969930263337716285448) (lf 6241869909) (lf 6241869909)) (node (lf 68726792364093) (lf 8117513251714218213436) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361555) (lf 131954482479188) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 1004403881369075724) (lf 1614019) (lf 1614019)) (node (lf 8121032805) (lf 9002857866071852417044) (lf 8121032805) (lf 8121032805)) (node (lf 1157563659344281792) (lf 9003056058540317540434) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 4362346525) (lf 8855220867485170778140) (lf 4362346525) (lf 4362346525)) (node (lf 14027366541) (lf 1004411580500721714) (lf 14027366541) (lf 14027366541)) (node (lf 13577312605488510992464) (lf 115460666966066) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3408193))) (node (node (node (lf 15944059559941) (lf 3441021) (lf 15944059559941) (lf 15944059559941)) (node (lf 133602945163411) (lf 963872580610506804) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133264076869) (lf 108860778528776) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905775554793) (lf 8560172053591711318066) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46732801187861) (lf 13086916660) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029082) (lf 8855419045659984740416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 91268860657676) (lf 1827035) (lf 1827035)) (node (lf 139104664527069) (lf 7969930296323065118788) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384569869) (lf 6862891436130552741904) (lf 51131384569869) (lf 51131384569869)) (node (lf 1035945575865442498) (lf 1004410480183771174) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906726091) (lf 8560226080294565445652) (lf 15906726091) (lf 15906726091)) (lf 3522833)) (node (node (lf 56628540203047) (lf 837755298235498524) (lf 56628540203047) (lf 56628540203047)) (node (lf 61028331806795) (lf 1062972119954849848) (lf 61028331806795) (lf 61028331806795)) (node (lf 1153054011597586640) (lf 134152767569976) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3260747)))) (node (node (node (node (lf 106662426919046) (lf 3490139) (lf 106662426919046) (lf 106662426919046)) (node (lf 127555698213000) (lf 9298275991627431346204) (lf 127555698213000) (lf 127555698213000)) (node (lf 7583965263) (lf 1004418178912763974) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867109) (lf 111063962566726) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731956871) (lf 878304191582781456) (lf 9731956871) (lf 9731956871)) (node (lf 31339772796967) (lf 1135024762163740724) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 8117396129536604045320) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302006923448) (lf 8117450199120411656248) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14429642887) (lf 1135014320695902262) (lf 14429642887) (lf 14429642887)) (node (lf 12953559197) (lf 1135026961187029076) (lf 12953559197) (lf 12953559197)) (node (lf 7315726437) (lf 8560181039900245147660) (lf 7315726437) (lf 7315726437)) (node (lf 2056439) (lf 8117504250012521594950) (lf 2056439) (lf 2056439))) (node (node (lf 6936696433977169445004) (lf 1116971880478572560) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7047159889) (lf 12819300408) (lf 7047159889) (lf 7047159889)) (node (lf 16980517101) (lf 8560172046994641551398) (lf 16980517101) (lf 16980517101)) (lf 3195179))) (node (node (node (lf 11208351879) (lf 3424613) (lf 11208351879) (lf 11208351879)) (node (lf 12684976269) (lf 8855274920576303972398) (lf 12684976269) (lf 12684976269)) (node (lf 63227757764691) (lf 1004423677276291154) (lf 63227757764691) (lf 63227757764691)) (node (lf 16913465589) (lf 120960238452816) (lf 16913465589) (lf 16913465589))) (node (node (lf 114908697059469) (lf 85767544397852) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524816023607) (lf 1116992771199762486) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398278219) (lf 8117450172732132589576) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 7674728343549600366652) (lf 16846315739) (lf 16846315739))) (node (node (lf 14564139145) (lf 1116999922857476160) (lf 14564139145) (lf 14564139145)) (node (lf 11806492703664705601568) (lf 882810539452432392) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257863) (lf 127553281785876) (lf 15638257863) (lf 15638257863)) (node (lf 8658034801) (lf 8560235120479169036368) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826977) (lf 9298086833846011674640) (lf 1826977) (lf 1826977)) (node (lf 15772377291) (lf 14967046232) (lf 15772377291) (lf 15772377291)) (node (lf 16040943823) (lf 7453313361573549899818) (lf 16040943823) (lf 16040943823)) (lf 3506487))) (node (node (node (lf 2885902347) (lf 3309941) (lf 2885902347) (lf 2885902347)) (node (lf 855780147877691534) (lf 1135002771931168814) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1089990970752647314) (lf 7305577260705321746440) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781943) (lf 129757942218856) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 1080971124630487086) (lf 10403094675) (lf 10403094675)) (node (lf 33539064487979) (lf 9298276008120105762874) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294557) (lf 9002947931467330224136) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672121417788) (lf 8707908141265799938108) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 1080981571400237142) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 1098983321835044876) (lf 1613893) (lf 1613893)) (node (lf 16175145191) (lf 7969876226739257507860) (lf 16175145191) (lf 16175145191)) (node (lf 3293443) (lf 9003056064037875679324) (lf 3293443) (lf 3293443))) (node (node (lf 532513) (lf 837755296490618908) (lf 532513) (lf 532513)) (node (lf 15906611397) (lf 1098983324385181746) (lf 15906611397) (lf 15906611397)) (node (lf 132507192107241) (lf 129754318340146) (lf 132507192107241) (lf 132507192107241)) (lf 3522881))) (node (node (node (lf 1206980094170578948) (lf 3383707) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133053122240658) (lf 927847081589604404) (lf 133053122240658) (lf 133053122240658)) (node (lf 48933972254741) (lf 118756383326216) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775456441) (lf 8560226096787239862322) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182981059645083369476) (lf 131948912074804) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35738222026805) (lf 9298239982621621616704) (lf 35738222026805) (lf 35738222026805)) (node (lf 1585337443753328720) (lf 103363488743436) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 9445872513900345131196) (lf 9002947964452679057476) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127663781805736280076) (lf 9297861653864642740240) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466157489704943750) (lf 1004423674323501094) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 9002956945263654748180) (lf 16846250155) (lf 16846250155)) (lf 3277077)) (node (node (lf 12282355879) (lf 864776895999770652) (lf 12282355879) (lf 12282355879)) (node (lf 12322920481182758518798) (lf 1004421476776607804) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7986896947) (lf 114361826410556) (lf 7986896947) (lf 7986896947)) (lf 3440975)))) (node (node (node (node (lf 1409392645) (lf 3375457) (lf 1409392645) (lf 1409392645)) (node (lf 10994736881380117200906) (lf 95663149187118) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843434513) (lf 1062972120894373958) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306044981) (lf 120959567364166) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13892706443) (lf 963877532305375248) (lf 13892706443) (lf 13892706443)) (node (lf 65424633258023) (lf 1135039055815114804) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061472918) (lf 7231970428395444469768) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615723) (lf 7748524324844804292664) (lf 8389615723) (lf 8389615723))) (node (node (lf 14563860629) (lf 963877535123947578) (lf 14563860629) (lf 14563860629)) (node (lf 1135012671898730652) (lf 9298140915524447191126) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315693637) (lf 8560036929110215540756) (lf 7315693637) (lf 7315693637)) (node (lf 2023663) (lf 8117513257211776352326) (lf 2023663) (lf 2023663))) (node (node (lf 8117414155484147122316) (lf 9150404794865009737744) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12101532535098593296452) (lf 13154902084) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 1957999) (lf 103365502009386) (lf 1957999) (lf 1957999)) (lf 3359023))) (node (node (node (lf 13356032135) (lf 3260781) (lf 13356032135) (lf 13356032135)) (node (lf 1941693) (lf 864786791604420654) (lf 1941693) (lf 1941693)) (node (lf 63228026183699) (lf 1062972122102333528) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147479) (lf 118761349382226) (lf 8121147479) (lf 8121147479))) (node (node (lf 936828446616682632) (lf 981891931620196380) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1405189058732695606) (lf 9150666024534118629430) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 12765696388745191309338) (lf 7674737322161552801800) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846119099) (lf 8707746011679214305340) (lf 16846119099) (lf 16846119099))) (node (node (lf 972878684649324680) (lf 981897981551394894) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9445602264933595545760) (lf 1004418174752014344) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781959) (lf 6936777493816350752788) (lf 16577781959) (lf 16577781959)) (node (lf 8657969217) (lf 8560280156475442823248) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826971) (lf 1134986279256752144) (lf 1826971) (lf 1826971)) (node (lf 15906513099) (lf 15571083368) (lf 15906513099) (lf 15906513099)) (node (lf 16040714415) (lf 8560181056392919564330) (lf 16040714415) (lf 16040714415)) (lf 3309881))) (node (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 9298276001523035996206) (lf 1466419) (lf 1466419)) (node (lf 64327403610195) (lf 93467615510536) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528440295481) (lf 7231952437086679138354) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161207443) (lf 107214597963828) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 963875879145603136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369885) (lf 8117540244724680163336) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245757) (lf 8117459212916736180292) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698373275) (lf 1117012562409111587) (lf 14698373275) (lf 14698373275)) (node (lf 1614018) (lf 1004410478975811604) (lf 1614018) (lf 1614018)) (node (lf 1925227) (lf 9002893894868871446548) (lf 1925227) (lf 1925227)) (lf 3178765)) (node (node (lf 1319057) (lf 1080949679992504348) (lf 1319057) (lf 1319057)) (node (lf 1062970472298791108) (lf 1004410481391730744) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 132507057856721) (lf 108863999754296) (lf 132507057856721) (lf 132507057856721)) (lf 3260741))) (node (node (node (lf 10537246859) (lf 3539327) (lf 10537246859) (lf 10537246859)) (node (lf 31339638579221) (lf 1080969471201902644) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672045589) (lf 134149546344456) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956283577) (lf 7231970454783723536440) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10470203538) (lf 136352529055796) (lf 10470203538) (lf 10470203538)) (node (lf 68723570860085) (lf 1080977167783460942) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585337443484827680) (lf 114358605185036) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 9445872510601273245884) (lf 9002956971651933814852) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121506572230805) (lf 783705505637187600) (lf 121506572230805) (lf 121506572230805)) (node (lf 4765294601) (lf 860288695306485802) (lf 4765294601) (lf 4765294601)) (node (lf 68727060930667) (lf 9003001981259928535060) (lf 68727060930667) (lf 68727060930667)) (lf 3391773)) (node (node (lf 15503646887) (lf 9150449837458353291292) (lf 15503646887) (lf 15503646887)) (node (lf 131405666967751) (lf 1004413780731969604) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662547) (lf 127555966140476) (lf 16443662547) (lf 16443662547)) (lf 3162451))))) (node (node (node (node (node (lf 155659) (lf 3359063) (lf 155659) (lf 155659)) (node (lf 12416508041) (lf 981870486714220572) (lf 12416508041) (lf 12416508041)) (node (lf 8781650092566125297862) (lf 1004423676336767044) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315699) (lf 114362363281476) (lf 16846315699) (lf 16846315699))) (node (node (lf 1286285) (lf 119859854393379) (lf 1286285) (lf 1286285)) (node (lf 33538930286613) (lf 1117005965339246644) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106587207) (lf 7969795155348894924808) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956185273) (lf 8560136028093227171896) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237139) (lf 878307492667850806) (lf 1237139) (lf 1237139)) (node (lf 68723570810909) (lf 9298239990318203011150) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925351) (lf 134149814779916) (lf 1925351) (lf 1925351)) (node (lf 974959) (lf 8707854102468317904964) (lf 974959) (lf 974959))) (node (node (lf 121506840682645) (lf 819734300642934800) (lf 121506840682645) (lf 121506840682645)) (node (lf 7047012361) (lf 1004411579963850794) (lf 7047012361) (lf 7047012361)) (node (lf 1639378441399517284) (lf 107763280150566) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3490079))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 15772115115) (lf 7600878309163263246382) (lf 15772115115) (lf 15772115115)) (node (lf 16174948559) (lf 1062972121162809418) (lf 16174948559) (lf 16174948559)) (node (lf 112434528969722038816768052) (lf 115462277578826) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1187857) (lf 878297595318222876) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 864791189650931766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901719) (lf 8560136001704948105224) (lf 8120901719) (lf 8120901719)) (node (lf 8255266907) (lf 9002902921859335503928) (lf 8255266907) (lf 8255266907))) (node (node (lf 12416458901) (lf 927848738507571264) (lf 12416458901) (lf 12416458901)) (node (lf 1581247) (lf 122610042732607) (lf 1581247) (lf 1581247)) (node (lf 7986815079) (lf 107762072190996) (lf 7986815079) (lf 7986815079)) (node (lf 1827007) (lf 9003002008747719229510) (lf 1827007) (lf 1827007))) (node (node (lf 221207) (lf 7896071233846752313360) (lf 221207) (lf 221207)) (node (lf 50033081278475) (lf 14966931530) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449927759) (lf 115460130095146) (lf 7449927759) (lf 7449927759)) (lf 3195187))) (node (node (node (lf 1122439) (lf 3408241) (lf 1122439) (lf 1122439)) (node (lf 25841409253391) (lf 927837186387722286) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361377491) (lf 6789032397843495747592) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 120960775323736) (lf 16712130803) (lf 16712130803))) (node (node (lf 1543675923) (lf 878301994572759086) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 9150449853951027707962) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 8707754990291166740488) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366109) (lf 9002902924058358759484) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 119859854393428) (lf 6107144219) (lf 6107144219)) (node (lf 581699) (lf 12818939916) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 7748461254658811691028) (lf 66528037642343) (lf 66528037642343)) (node (lf 17249018097) (lf 9002984000946279481426) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826959) (lf 6862972507520915324956) (lf 1826959) (lf 1826959)) (node (lf 14832722061) (lf 1004406082942500914) (lf 14832722061) (lf 14832722061)) (node (lf 62129722695761) (lf 107764085456946) (lf 62129722695761) (lf 62129722695761)) (lf 3522875))) (node (node (node (lf 13624500363) (lf 3375485) (lf 13624500363) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 1135007169977434164) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135158341) (lf 101164197019656) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950943320) (lf 9002857882564526833714) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1220629) (lf 113262784528436) (lf 1220629) (lf 1220629)) (node (lf 103916399583387) (lf 8855401031261475225664) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766813) (lf 9003056017858387312648) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719037) (lf 8560199085085080240196) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 33537050976269) (lf 1135043458626453624) (lf 33537050976269) (lf 33537050976269)) (node (lf 6912925767) (lf 14966636582) (lf 6912925767) (lf 6912925767)) (node (lf 7181262891) (lf 8560199058696801173524) (lf 7181262891) (lf 7181262891)) (lf 3375377)) (node (node (lf 417827) (lf 819740899725983772) (lf 417827) (lf 417827)) (node (lf 1062970472298741900) (lf 1004421476508172344) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1085498367919587536) (lf 120958627840056) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3457353)))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 1908921) (lf 9150566931048665137180) (lf 1908921) (lf 1908921)) (node (lf 8781650092016033906830) (lf 1099000917779185732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867123) (lf 127556503011396) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154239495) (lf 878297594512916496) (lf 3154239495) (lf 3154239495)) (node (lf 11363716799950966136882) (lf 136347495596084) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 119311441748167) (lf 7305739390291907379208) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812360888) (lf 7674728341350577111096) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12282159251) (lf 981891933365026870) (lf 12282159251) (lf 12282159251)) (node (lf 12685107357) (lf 1135024762163740756) (lf 12685107357) (lf 12685107357)) (node (lf 1925315) (lf 7748515293456293724172) (lf 1925315) (lf 1925315)) (node (lf 2105583) (lf 9003074065242245660740) (lf 2105583) (lf 2105583))) (node (node (lf 121506572181645) (lf 79170474770448) (lf 121506572181645) (lf 121506572181645)) (node (lf 7047159877) (lf 1004423674591936554) (lf 7047159877) (lf 7047159877)) (node (lf 16980484331) (lf 129753513033766) (lf 16980484331) (lf 16980484331)) (lf 3227943))) (node (node (node (lf 10134560903) (lf 3228003) (lf 10134560903) (lf 10134560903)) (node (lf 1548459) (lf 7084387489496965791790) (lf 1548459) (lf 1548459)) (node (lf 131955422773392) (lf 990906273405468735) (lf 131955422773392) (lf 131955422773392)) (node (lf 138555110105330) (lf 134153975529546) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10035389081661512728588) (lf 878304192388087836) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1515577) (lf 9150512902146787754038) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 7674728314962298044424) (lf 16711885015) (lf 16711885015)) (node (lf 16980599019) (lf 8560262128882793775160) (lf 16980599019) (lf 16980599019))) (node (node (lf 14564139157) (lf 963877535526600768) (lf 14564139157) (lf 14564139157)) (node (lf 1581121) (lf 12818907144) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 115458653700116) (lf 6912794663) (lf 6912794663)) (node (lf 8658067569) (lf 8560280153176907939914) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319063) (lf 8043708236831480463376) (lf 1319063) (lf 1319063)) (node (lf 14698537163) (lf 14094426194) (lf 14698537163) (lf 14698537163)) (node (lf 16175194343) (lf 129753781469226) (lf 16175194343) (lf 16175194343)) (lf 3424565))) (node (node (node (lf 1812045835) (lf 3539313) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943849737030778894) (lf 981880382318870574) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1089990970954113218) (lf 81372987424776) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880279) (lf 127558113624156) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570256915) (lf 107214061338670) (lf 5570256915) (lf 5570256915)) (node (lf 16711688377) (lf 1116994970223018042) (lf 16711688377) (lf 16711688377)) (node (lf 8389369947) (lf 8117504215927661133832) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419804) (lf 8560262131081817030716) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361547) (lf 136352529055828) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 882810539720867852) (lf 1630403) (lf 1630403)) (node (lf 8121098345) (lf 7305793440084505690132) (lf 8121098345) (lf 8121098345)) (node (lf 3162371) (lf 9003074072938827055186) (lf 3162371) (lf 3162371))) (node (node (lf 270365) (lf 9150368772665060474908) (lf 270365) (lf 270365)) (node (lf 15906611409) (lf 1004413779524010034) (lf 15906611409) (lf 15906611409)) (node (lf 13577380161132323242064) (lf 118759201898546) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3440961))) (node (node (node (lf 9887580933094851559428) (lf 3506557) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213598867) (lf 1080966172666970164) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672078421) (lf 111059801817096) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905775554777) (lf 8117459203021131530290) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10182836931262867980292) (lf 117660831105076) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227824150619963546) (lf 9150566950839874437184) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 93467883945996) (lf 1827031) (lf 1827031)) (node (lf 139104664527037) (lf 8117504248913009967172) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85835946946058649289785356) (lf 7084252365015470014480) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 963883583311200390) (lf 1004411579695415334) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943819) (lf 7969939277134040809492) (lf 16040943819) (lf 16040943819)) (lf 3178773)) (node (node (lf 10847144912193109418018) (lf 8855274910680699322396) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 61028197556295) (lf 1098983324787834936) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 107764756545596) (lf 1990771) (lf 1990771)) (lf 3293515)))) (node (node (node (node (lf 872488965) (lf 3539291) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 819750793317351470) (lf 1400875) (lf 1400875)) (node (lf 5436465169) (lf 1004421477447696454) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 114362497499206) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745239183) (lf 878307490117713936) (lf 11745239183) (lf 11745239183)) (node (lf 31339772698647) (lf 1117012562409111604) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 8560117987306438590472) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854496202495295672) (lf 8560172056890246201400) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14429905047) (lf 878307492936286266) (lf 14429905047) (lf 14429905047)) (node (lf 16980123837) (lf 1117024657037197396) (lf 16980123837) (lf 16980123837)) (node (lf 7852597349) (lf 8560199054298754662412) (lf 7852597349) (lf 7852597349)) (node (lf 2056431) (lf 8560226107782356140102) (lf 2056431) (lf 2056431))) (node (node (lf 8117288054694580748428) (lf 1134986279256490000) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5973352457) (lf 14966784056) (lf 5973352457) (lf 5973352457)) (node (lf 16980517101) (lf 7674737338654227218470) (lf 16980517101) (lf 16980517101)) (lf 3244331))) (node (node (node (lf 13355835527) (lf 3260777) (lf 13355835527) (lf 13355835527)) (node (lf 15906349227) (lf 9150422825756193669166) (lf 15906349227) (lf 15906349227)) (node (lf 63228026200147) (lf 1098993765584617535) (lf 63228026200147) (lf 63228026200147)) (node (lf 2023543) (lf 127557308317776) (lf 2023543) (lf 2023543))) (node (node (lf 114908697059465) (lf 85767544659996) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524816023605) (lf 1135007169977679926) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398278171) (lf 8560172030501967134728) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315707) (lf 7969876248729490063420) (lf 16846315707) (lf 16846315707))) (node (node (lf 828750302433935496) (lf 1135014321366990912) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11806492703664705568800) (lf 1004411577682149384) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257831) (lf 129752305074196) (lf 15638257831) (lf 15638257831)) (node (lf 1056889) (lf 9002956978249003581520) (lf 1056889) (lf 1056889))) (node (node (lf 1269911) (lf 981863889644453904) (lf 1269911) (lf 1269911)) (node (lf 14698504331) (lf 14765514844) (lf 14698504331) (lf 14698504331)) (node (lf 16040943791) (lf 7305793452179133595690) (lf 16040943791) (lf 16040943791)) (lf 3178809))) (node (node (node (lf 5033517067) (lf 3252619) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664260774) (lf 9298140893534214635566) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 8559955857719852957704) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 134155988795496) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 1116999921649516590) (lf 12013707411) (lf 12013707411)) (node (lf 33539064422427) (lf 927847081992372288) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725718605853) (lf 7969939270536971042824) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 9003056046445689634876) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111123) (lf 1117010368419266646) (lf 14698111123) (lf 14698111123)) (node (lf 6778691653) (lf 1004393986301149204) (lf 6778691653) (lf 6778691653)) (node (lf 16712016103) (lf 8117450179329202356244) (lf 16712016103) (lf 16712016103)) (node (lf 3318163) (lf 9003074085033454960744) (lf 3318163) (lf 3318163))) (node (node (lf 1319069) (lf 864776894657495068) (lf 1319069) (lf 1319069)) (node (lf 14832672909) (lf 1099000916571226162) (lf 14832672909) (lf 14832672909)) (node (lf 132507192107217) (lf 134152364916786) (lf 132507192107217) (lf 132507192107217)) (lf 3547567))) (node (node (node (lf 1206980094371930116) (lf 3408255) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 133053390676114) (lf 105558753935412) (lf 133053390676114) (lf 133053390676114)) (node (lf 64327403610133) (lf 120955406614536) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775325369) (lf 8560235103986494619698) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 83418980840616371454885892) (lf 131954482479156) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738222026781) (lf 9298276011418640646208) (lf 35738222026781) (lf 35738222026781)) (node (lf 1585317652275527712) (lf 107761535320076) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 9445872513900345000124) (lf 7969939303522319876164) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736230924) (lf 783705503489703952) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5436399685) (lf 1099000915765919782) (lf 5436399685) (lf 5436399685)) (node (lf 15772246187) (lf 8117540251321749930004) (lf 15772246187) (lf 15772246187)) (lf 3293461)) (node (node (lf 11745419399) (lf 7896071240443822080028) (lf 11745419399) (lf 11745419399)) (node (lf 114912858300615) (lf 1044940129527726140) (lf 114912858300615) (lf 114912858300615)) (node (lf 7718199347) (lf 115461338054716) (lf 7718199347) (lf 7718199347)) (lf 3457359)))) (node (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 12550791339) (lf 1080959575597154350) (lf 12550791339) (lf 12550791339)) (node (lf 925777) (lf 1099000917913403462) (lf 925777) (lf 925777)) (node (lf 66528305913909) (lf 127556637229126) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745222791) (lf 981891930814890000) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 1135043453861691444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 7305757404690416893960) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 7969885253729721565240) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416376969) (lf 981891933633462330) (lf 12416376969) (lf 12416376969)) (node (lf 532543) (lf 9298239996915272777818) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 93468420816916) (lf 7852564549) (lf 7852564549)) (node (lf 2023647) (lf 9002956972751445442630) (lf 2023647) (lf 2023647))) (node (node (lf 8117414157133615890572) (lf 7084387473004291375120) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12101460473105837752328) (lf 14966882372) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 7584211051) (lf 107763548586026) (lf 7584211051) (lf 7584211051)) (lf 3457327))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1941645) (lf 8043645202929371578414) (lf 1941645) (lf 1941645)) (node (lf 102158438020456222141603906) (lf 1099000919121363032) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 120960372670546) (lf 8121147447) (lf 8121147447))) (node (node (lf 936836693155233932) (lf 1080971123422527516) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1405189058732695604) (lf 9298276005921082507318) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 121510733439131) (lf 7748524298456525225992) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298289549712696230074) (lf 9002893916859104002108) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 972878685320429704) (lf 1080977173353726030) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1153027620231151776) (lf 1004423672310235144) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781927) (lf 7231925398996240449556) (lf 16577781927) (lf 16577781927)) (node (lf 1056833) (lf 9003002014245277368400) (lf 1056833) (lf 1056833))) (node (node (lf 1237135) (lf 9298140877041540218896) (lf 1237135) (lf 1237135)) (node (lf 14027415693) (lf 15839256684) (lf 14027415693) (lf 14027415693)) (node (lf 8855513644349823500462) (lf 8560199070791429079082) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3326265))) (node (node (node (lf 11476787339) (lf 3506553) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 837769590141796404) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972369429) (lf 7231889363602151653384) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528306077785) (lf 9002839868166017318962) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013756563) (lf 107214866432052) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 981890277923520576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 8560262102494514708488) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180221) (lf 8560181070686570725444) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8043618171440365453450) (lf 1117012567442522202) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 1004411578487455764) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 7748524305053594992660) (lf 7315742795) (lf 7315742795)) (lf 3244301)) (node (node (lf 1581217) (lf 1116978477548339228) (lf 1581217) (lf 1581217)) (node (lf 990906280788394124) (lf 909832140437930040) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 141303419347153) (lf 111063023042616) (lf 141303419347153) (lf 141303419347153)) (lf 3293509))) (node (node (node (lf 1155211) (lf 107214866432035) (lf 1155211) (lf 1155211)) (node (lf 64325255864371) (lf 1116998268757737524) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 6936777487219280986120) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641238745) (lf 7305757431078695960632) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1237015) (lf 138546787024931) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 1117005965339295822) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 115458116829196) (lf 876645) (lf 876645)) (node (lf 1056891) (lf 8117540277710028996676) (lf 1056891) (lf 1056891))) (node (node (lf 103914386186381) (lf 8043564121643404345360) (lf 103914386186381) (lf 103914386186381)) (node (lf 7047094343) (lf 1004403883382341674) (lf 7047094343) (lf 7047094343)) (node (lf 68727060930661) (lf 8707908119275567382548) (lf 68727060930661) (lf 68727060930661)) (lf 3490077)) (node (node (lf 1035927981531652230) (lf 9298023790048298139676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912858267791) (lf 1004417079266902084) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662515) (lf 129754989428796) (lf 16443662515) (lf 16443662515)) (lf 3277139))))))
set_option maxRecDepth 524288 in
private def p29814 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdca24fc4ef093d1276277849c893713bc24d42a986560aa27b5c09b1ed53dbe1948f6e86e30d3c1b8436d869e0db21b7c34f06dd11561a98454892f13bc24b449989de126219dc32706750cf6193833c86730c9c19c44c989da1322262c4ed0989130e27684c2898f13b42634375869e0dd283ac2c920e940f61a9903c9ff7076c7fd4fa789de3e9a7d9c32b1f65422e0bd81c8a1131424317480f904e203a3d9c85d0f65421e2d985e4a10b087c174508382a20652840c7df10a941fe0ed833ea0fb077c19f507b8eee215283cc53f0a6e1a3a1bac03d0a820dd283bc09f0136005283ac32b0c9a042c15450738e7e13e277bcd331bf6059c6804d559aaa117423b84731aa535be17b90709aab35bc23584671aa935be6b7847f1ded114e1a98452a0e3136c825506f828a05ca836c46b1df13bee23f846b1df541ae39b906308662044409887510d6207440487970346122a834c7370956136c5769067839e419641481730f031f5c3c0504b83aa412a831c14b0d56418621984baa0bf1acc175505d89de12c282dc5af0b5a144a152c32b02160a9282cc7370f2e415e33390559042216e42e885a95db073c26d84f895cf2b84573843315d9414e6be8f0908d23d2a828c70d0e2a1bca229c60908a5413e0a7807b032941367098d3908d23912229c0e308a5412e39f84f91fae0cd2824c3510aee144a176c32905d9411e0d681b7026d1e6e2b080510a0a086c41987c90f3541160da81c3026d410e81c904183ae06dc0cc503f81b2115281ec4ed09de113a81dc53f0a761ca2132c1e704c940e60eb8136a06f282c56782f715c540d61a980d908a540ce35982eca06315840f28fbc9f9f1d0c7e7502f86a6114a816c1dd027d40ae08582aa8eb70d3c29a83708beb3b8c77483eb1de914b6045824c853b14b42fa829d0a0a07cc3ad883285df0ca4177502986521acc177502782a2066a812c72d0c321b4a811c1d9010202fa12dc32d04b5408619381db0671406680c901ca03f095c2ddc5bb0b6e144a80ec1e500a20872791cf231e020e1c76d4f2387260df4791501b84020aa40ff43f987720fe41f350199f1a1d7280bc7150e161a5280ac72f0da5404e086849aa0230ca42fd85ff05e13e1e1a485671f0e4022807c01f200d40360d681b70271402e19485fb0bfe0baa804c1e500ae0872803c51d06b51e4e28e8561068a0794028801f043a1e4c1ad47df90361f7a802c1ad036e04fa3bbc81b0eed400e37886349f930d140b48fad1f921f843bcc7c90ef1338e66c8ce308ce32d2800c5070a121afa3cec0ed02e51e5e25584f88f1f1d1437c4769884a074c39d85a5064a022c169881d104621d442587830f3a21cc3b488491ffe093405780b10b9e174410b852b004a014400b85610a2a08743cc87971036215c3aa882f0f1e002428281f3020219040d5870902861a641774fff8b4a0c94045824a9ffb025c05f4ffb86323fe63a2833e9fef1ccc1994ff58e76109427d4ff383c20cfa7f8ccf7047637ba7c5c51b1f151e967f187410e511a1e1a784f109de0dd233ac6750d0e1ca20a0c0570435030e43187a4817b030c0d880bc827b04f40d781409fdf038c22b429f86460a7a7eac31f1fa93fb61a7803701460dd26d9c1e503ce36ca136c015021e09b41544feb90ea1e727f4c81f1fcf21ac3be4fe5821a04fa7f1c6af0d5a144a7f0c56f0b7d0d0619383409fbf07840614fdd828e12f2205c4f10146102a7edc1d51faa3f6627d8fd78fa6209641388249fab075419b4fd38d56052c16e4fd186521aec7e7c5ad0e513f3630480e304e93f2e0f080b8833f17e428986490c6106760ce81ad033d3ef62828fbd0b0d3f26142847f019203da7e3c0630a16141c116815500293f162d985e88d2f1acc39446938d2e1c343494fc38e861bca7e0c6c70b0d3efe2828fbd9072218c4154fbb8abe160a7dcc5610b053ede36484fe8eeb075c09d47538fba1d4c3ba80f09f6b1f6c41dc85710753ec636486288f273ec43c94fb38cae045c15447e98fd23ec643187d89f5f049408c81c89f5b147c010847f06b53eae30386bd04ed3ea623580cb01ed3e9e32b811709353e9642187749f471fa4431875c9f4319b433c87289f3f109c7cec5b10bd13e6e0d881af04b61c741554f998b66096a7cbc6b1098916262ad85858ce61a1439444ff8b1213fc2c24127824e17b608d81c88bcf179c38785ec9f2b157c2c340d381aa034c0e44f938f4a218c428440b8b7a102a12cc32d04b11bf627885bd081d1bee37d870b0df91e46278840a8eb71d6c3c847ef8fde1e4a7c8c7090ba221cc43a88449f1f218c3f44f8d90c61e4a7c5c6c90b0d3e2608681c88f7f1d6c3df4db98ac2157c6dc47ff8ea61ffa7c3c3ab0eae1e627c2c5871f071fa43f7c86310711e36432878c84ab0cb412a47578eae1fba3c5c8630f153e063c588630f6d0d761a6835c8f531ea47bfc8570f2d3df606c80fc9ef7208c7bcc84b0ed13dde08881150029043e089810f00293dd6084810700290cfe193833e9ee71ac40a984c49ee3022c0584f6f8616076c19f4335863e0cd27b6c0d704e93dae389870f044209627b4c0d71ecf17fc13a4f65835e06dc0cd4f6383ae042c09f4f61836206e40cd4f5f86f60e4c1c78cc09ebb1c4c385815105d93d6e6ff85c71bf93d6601a80390391) (ReplayFast.packedGroup 6 0x3e7c8598a7f03aa447a85ad0b50b9d437e2bd83e49f3f0c5415fc2bf21be44b454d87431f3d44b620f90df93be073c17990df21ea277c0e782bf05e61d1486fd0df14fd44ae7bd84fca25306fc09b5127844615e2892c3f50b562882891c10f0555448604883f4a23f0bcc85f511d839a43247ef511b839a13747ef51198e9643d288bc6bd099143d60ef90f4a1473de405742bf857e2a6c8519115885a0214889c0490179428e15f89df153e13740e78995214629fc1798421217d43e687c849ea22312941b0910f8c8a041424650a39536137439881cf05e623ec47c874b061229c42d490a2a21b16642f345a98d42051419084dd0e62073c40e881f0f823f9c42982df05ba05cc0ba86d50da621e402885610be603242c188391f1a030c415821b04ca190c2d4882e857f277c54f84dd039e0afc20f82f3217e29fa885c09722130124883c1dd01713f7e21290be857f0c245389107057e265404280491fbd0afe1848a71220e1a840a28321065e137439881cf05e623ec47c84251fea207440f87c11fce214c16f82dd02e61b5480a88790ac217cc064910305961edc3ec8fad057e0d7474751078d420514190832f09ba1cc40e782f311f623e420884fb103a207c3e08fe710a60b7c16e81730daa405443c85610be6032416591030f6e1f647d682bf1bce0f246ed510582160aa2881c0c31056099432185a1105d42f62d190bca203022c87fc33521a202ba87ec6b702aa09bc17850f78b4a43da87dc21f04b143e67e682f0a1ef435442785cea1eb0b2c1a047818f0221c2879c4dd217d43c60a584bca1df025c81150ed836206fc09c50eb8112026412585ab150d43a626586a10e62139454b8a8f02960b7c3e287c1104a1f2443384f90976117436950e788422652872d09709f5438e0a384d721c31a7c25e50dfa19242fa862c1cf2189437685990bea197432c1f950db876601a286cc3af02ba1af426345d3810a02fa2e6c5d30e02173286bc1cf09f543560e690d38e7a0cd2868c76b0fa5433e04b8258a19b1cfc19a50cb87460f92864c4db151d431e0b48d34a18b3fd4861cfe902e93e7e20f841315362a1c2ca8f9ea18313ec41287a0a17f1cfc7ec8334a17b02341f950bb9092174285cc5a3216f0d841fa508da11a02ba427c7d5109d42d685684fca167136454750b1811202c2830c1470d3e4182857c4fb215b209442650ab8b660962854c5bd04b1428e27d84112145429e2d5824ca14b12a454750a3883e104c54d8a870b323e72850cd552099427e3ff87dca13b0c2413b509b8d3e12ea84cc1bf027d425e36a909590a6207a849cff521233dec058508f8106065a846c08d150d42163ef8786a0d720bc40e505982a62a5a815c759103900be016802f03911d563aa8786a03f077c1a05007835620ca7fbc0af0b9e1db44274fdb8b6210327e7c08d01613f2639884dd09f13f062338d269f3716647e24f878b66095a7b8c7c7105121f6071860904ed21ee00680fc90f31b4c28d86d48ed30ca43b4479b83ca1e6a1fcc35107f109b6195826c90ef18f4835487589564162439c32b20550a760f1829c90d70cb480f47978e6e1e5a434c51b1f81219618f8fda90c70ca4842485d8d5e3f3a42bc0571f0d14b6192852c90970c7c7fb4827868a401a40dc0211f9105062b38140902b06cc7cd426383ce098a19bc31f066d092e192824a843b079410e421b83ca086a3ebc1d11ee107ce0f181f283df078c0f741f183c607c2126c32504990eae1a483aa849f0c941274249864a0922133c1e704cd0cce18f833286630c7c198435b868a0d6a220c34b088110fe1a5843e888b0d2c22247838fae1e0a3eac7d70fa91f1e3eb87c68f471f5c3d1476d8fae1db20d5c82703551dfe413877e8ff3209c3fc47c9904e20523b5c8270ed500263e480088ecb1f243b2475590361d523b1c81b0ec5200640d88009093212c42447f790961fda3f3c84b0fcd1e7e425879e8a432174290480590ba20123d7c85d0f5d202e42e880a8fcb21743f2485390d621a2409c86b1025200e43588028f8721ac3e1482f90ea20ba3acc8750eb1204643a8810900f21d440347f390ea1fca3e0c8750f811ec643a87b09087210c4294819908620623ddc8430f751fae42b87ea8ebf215c3af47b990ca1ee2415c86310551d3e431874e8ffb218c3fe470990fa1c2241ac8770e1120ce43d8708906321e4384482f90e61c22290c8350a4114164178504905b20b4282482b905614123c4c8330a091e1e418850483571e1c0d547858f0a06aa3c1c78903551d663c181aa80131d6400447558eaa00223a8c75100111d3e3a780088efb073c27d881f10d61df40a2817310d21a84369881d10ea1f0414282dca0e70ee41fb83e685c30c8417042dd86420b7216fc32105bd0eb61a483ac87530d241d444438696110a82fc1d520e540fe194905e9f2f13b47cb501389de404a819c329206540261a9903e9feb074c7fa4fd58e7e3f527fec56720113fbe0f08ffc9fa718247f74fad868a3eb27ccc3211fa53dce1968f9889cf139c7b94257865a095a207c4f1081d130627684c087730d441dc440989e21022203c4f1080d1036278840c854f0cac15342ab86560aaa156c32b0559113e1a9844e85e30ca417842eb86520baa174c32905d1115e1a9845688a30d4c2284373869e)) (q (ReplayFast.packedGroup 6 0x29fc7f78a210816078402282bf0ba63fcc6fa90eb0e160bfc10b8a8e9fef075c0cd4a979026207a543c33502ea1dfe3bf87d289cf0234057440b881626542738a86951f0bbc53848638422179a273c087008a0afc6fa8a7f11fa3fdc510886314e20be454f8045175a0afc2cd84e91c6a1bec5478631099a17f42738a969fef29fc39f804519fa074c15f808b21662a6c7fb87430b2e17a4121859d0e2e085c37c824b099643027fbc04519fa074c8598a9b057e37d454f85991c721b2431a8e3a9f8b165c7e24a8793be102c53f899503a6011415f8df5060a0bdc54f8a7120b201ac8648a21043e369481481b902ba056412c8a970b3a16cc2db85bd15360ee4543873d1c4a02341d28ffd015e3fdc7c6876b107221342c385150ba143264ca89df081629fc15f80451bea0c1454f82f714e2416403581d322723de4411873f219213ea82cc2bf008a37d44ef8cfd02ce34b407e815501ae40ca205c99508160afc0ed914b15363fec8a08a21223a29c40438a9f20b23fd440e8811008a38d454f86a1057e37d42728a97151e18d40a584bb1c76119c3648e0707aa38e2205c40b057e2a6c846c74b20f9102e4ca89df227e28848ae913f1442102c26e8a9f0b3644da205c06b03a601147fa8e3510460f1c7bc840b2119457615f80451bea1cec4ef81d319fa05b47fa881d10461fcc4088f791092457454385a3011a458e1fa85d122c30e1c058515d881616f405183a3075e43ec54b8a710d563f7289fc2bf0e76074c022808b227e01ac057913d1ef215ec4118ff5226a2a7c89bc745226d44fe6fa873b19fa44fc0b68ff485c3076400a814d01f60652022c2e1085a0112889c26900293e7e0a28f9ea21705340a78014808b01140e781d513be457453f4f9f85fe444a103c70f040e096a022c04505c210a45438091144223e6042910a808b2a6c7cf873b22ba29fc170808303b20afc47e88f91ec2066c05c814d029e011400a48f985c2020c2148a87057e132c27483cf09f62a7c121881d11f2085c7f58f651441457615f82cb2041456e1fa83830ba13fe60f08ff89f3f2a6c8ad89df05c20afc0428f9f14fe457454f9161219234028b0c2bf05c202142cd8243042e29fc2148a8715361cec8af8f65221628828afc7a11fd620943e584fb02da43328aec4dd060a37ea7cfc2e1057e07847cf515b85c210a454385a30e76132c1e484fb103a208c3f9884907ea17441bd8387009231aa8acc1530335455e25d845d0d9d45560a89028a2a71c3438a86f8a2a3161c873c7651081218e47d81b102a2218c47d819501ae41da170d0e7010e0b828a7c64f0e5145262d583f2a2371adc17690dd8c061ca2170c2bf21ce0b848a58a7f132a074c47e85992236452451090dd153e1d0c37c9087229b15547f1514b83b6440a8a4c2bf0b32090c10b8995084e2a1c04685ab1eca1e843fc83f3074644c61ae83e4a2370afc17085990486085c4ca8427150e02340e990e7099613a454f873109f620747f581d71eca288447c8a7f22071d2c19f4f658b56092a170c99503a63d941708a9f21ce0afc47e808722050b86170899503a63d9487386c1057e021c67a90dd14fe076c82c8d01079e341431a86c91a0d0b86035899503a63d9487382bf11fa0b8453f90dd153e440e274859b033a3d8412182210df603ec31880150d5a07dc37c870f04b5437615f88f91ec223ec53882f921b943a63e9882509f923ee0a8913091f30afc26583cf217e090c17c821f14e10b860358a9b132a074c7b290e7057e076c8108ffb067e2a7c387911b20b229c47fa881d103e214c1708f610402096a21cc7570f0d0b8640887c1153e1a84190806b0e76058415f88fb11f20f3c27283c904862a5c5478635042e052c25d84bd21d20b8421c843700a6440c36784671c21440e2be857f0d92440c709875d003e01d27b2cf651441451e7f58ffea28b15d411651438d760bba7b2ca9b132a439c0438f64a16701ac7b2d14114fe1cec04582bf227e3fd427e84cb1eca42cc54f91431ffe085c2cd8242a28712843d08feb0ed61f2c0588fd500820abc0eb813ea283021c7fd8a9f03b61cec15f9059227e3fd282cc2bf0996133c82c819aa27f169440e88231fd621247ff85cf042e15ec121513d811616947fb513b860a1ccc19a45a985fe16a289cc08b015d439e87389dea26b1374899c73109f544963a2907ca23b41f488dc21f0e161c3c17781b921f543ce182911aa1cf26548738a7f0e7e072c15f90f3153e447421387430b2a2a1c046913709f6208440e8823226a20143f98f7914e21acc37a860d151e12a485f80af0162059c241913306fa449289bc2bf0996134437c86b1152d44d617b81cb10521f54866511d932a072c15f88fb11f22a6c88e82f714e244cc510808b0ed23fd40b684d1015e2a5c3b3815d1fd640a410b8ffea2671acc2cd821f2052090c0dc83d121f61c3c37c511d932a447454d50f383960c1487950e783be439a898c21f223f43ec38b82eea2271a8416f50e7857e3e7e1658338857f439c15f8f9f0106444a873d11f085a3e7a7c4c4ef1f113e7e8738f9e8f9b214c3e6512f8fce208a852c0fb00293e7e4ca8f9f14fe1cfc0e982f3214a4332418c831225b202c246511f95361cec20f82bf223e0c6453f81d505e6434c852c7d3104a429427e511f953e) (ReplayFast.packedGroup 6 0x3642284fd386a63f4a918c03306dd1b5e39886d6a45f2834916c4cf140d48ae35e815d05dd48a62af92118a3a4842913c1df059e0d02912c4d90c2e1e5c911d0550cd148863a386948d2f1d0c34b521f858a0aaa90ec0dd205d486e01581f08ec33e943b051e58ef203c2400c8010f553efe7df91e4a4331ac4260521780a601c290ac133024607227d8c15309910eae029855f07553ea61468fb102ce21543bb8fa8a03b158480e52138a5645ba8c5c65723153e16029855f1f0a0eaa109c139042604ea906c68320052a1e0e68a86a3db03442fb8442a3b71bb4319404b809608b2621c0c901dd3026003826697ef15842c34bd98d0618c25e4c6830c692e2e39c833697070c74360858697030a145aa40f781ee3e943ee835a96ab147c0108b550fc20d6a5aac0c916a71de407a4b4fa3b621525a5c32906560c9c52f8a6105ee274a280c50104c92cce01080f69653483441f858683db482c5e181ed0c4b08ec5a341eda412482c5aa832b065209cc286832d04e2003c1168b2916b217bc062857b169e476438d87130dea07b45c18b8b17922e020f6c28b0ac207b43648b9883db2d940f1832b065a0c9c5118a8114ce24040f682b5105621443124b29a4122d64194832b04e203145aa920b169e47645ce8b2904762ccc5d74b29969608341078b2907262d4a599c57b0e361c4c37a8bc917b208341078b3307262fda5e4c47f00420ca4193828d0d923ec45398a8110aa0bdc8f64b55977e08fc5a34b4f96aa147c28d8b4f047e30225aac32906562f2428e91d116aa08fc621521186b63ed42c1520f88ce0d6a906c7df1f59482e194832b23a13ec623585f11f612f2612e8bc8a4130ca4195915ea40f1984313520588d20d6a434c56110d147f602984b507592cd659a801b002e2d3a59acb35003e2ca260dcb9d07b22efa5b2cb6506ba2e723ccc7990ec6472a5b2cb6504062cbc8fe8b6523d20e4c1be8c1aa40717f48175201819603d28ffc1c1036604fa8fec20516c947ee33f855aa3f319840224c0d8a1a18ba5e4c329065630348e88bc8a3ef014403851f58a0e07fa8f9c329065a47c62bb8067045947be2b0882aa3db1ddc07b51eb812206aa8f4c32b065a479e2a0803d03fd47962e38582a3c7123c8f0c03306e5477e02b8567075947760298074a3b71f7c1ad51d986520cac071860904f1475e2f583d30bc941ee07a907b0c4d475621680bea3a707040d98136a3a317fc13951cf85ee29ca8e6d0e700e9472e0288074a39304b434a51c78bfa18c28e2c18f01f9470e4eb89d505f227828e0c2b514d146fe2479034a37b123c8ddc53506e546e63608161063940262fe9008a36f1a3c097868c9fb710ac7ed484b8606212a8dac3210d4220ba8b4c1b1037245a28d9c2f9020a191412f82b1053e212c3d887caa3631cf487fc1d121fd46be28483710897112c24f51ad8e8e15642f250dd8c0e43728d5c6a10da9430600a9077218146a612c825b044607e428951a78b4a108c2e851a583621e428a4c0912291468e386871d0bc94686267869f0e62073c89a8307228145b6030805907c120360e9808d22da13f23fbc08303b2066a380c08d101a201c3fb881d07ea1c048c8519f83be0ce28cec15d0d7a13128a5c7312295466e0498095002943468688336a333051435082dca32f0c4481451958e62133c27d51938e7e4642273c1d30836139a8c8c1d3084213f28c6c2cd231920d626e81748f871f0c41a518f9c3e0df4707518d8e920d02861c1cf028e134486184f8a317045c24f50e585fe43928c4c69f21c9461e31e8668a30b05340ca40dd81c203740e45183865205440e4518182a20bba8bfc153076a131a40bc6b70d76144a3e3c69f0e7e052c25e881710221f543e3886706623e6413f86d295ff2bfc20d89baa2fb16f4051840ca1b7027486d515586264552866c1d5219945ee35590f09367108420989b2a2f30544819499d856226728bbc5ff0c6145d60a384d50f3945ce04681cb083644d48b8cf7b015d45be01281f2a25b16f48964fab8e2a3eac154515d89b245728b6c3f322d71fdc4115027810e0c3c8135169810e06528b3c25f1f31459612f82dca2bf035c138515da02a42547fa515b821a12728a5c4f92283425436950e58e62439289fd07704b544de1a98351098544b6051825aa23b09fc7cc511b876e056c26347678b461d9c3b587f3109a456a3fad12d0fe9444e02080b0a1d70b041a0870d0e1e3fba864c0250a561d523bec4dd0ef943061108258a17f1f243e250b3828e12ea854c1b9098d2a7e0fa825704aa1c7454f5059877613227f7c1f504b62a7e0df82aa95371ddc3cc4a7f8a8200f41b94a7181ce04f2510c3092239265610f88fd814642a2431c7650fc1174e02081e90a8a0852205c6bb044e0bba170c329223500be0178014808b011404282e0808b102c54d82e1008a104443180bc8817107c02242e1932a108402242bf83aa42fa022c2bf0ba6102c0408045204623f404a809305c1277e28686308ba7174c2cd840b010a277c0e78045057e3fe45d68bab1bea33f41218a7f05ee059c10b873f14e234b48af821f144203f487581dd01a5174e2e98a9e951f089488945d3951e06e40d680450ba6102a431c59910c52a3e4ef81cf151e02142054a8f93be44d42058045103a20a47f587d52276))) (q (q (ReplayFast.packedGroup 6 0x30fa2b2d2350e3206f460085f10bee303c5e584f305de497a243d2350a2a493c2438523970a10fc60081e50ac20d2c7df83bb17fd121e92784870da22e32243c345246a145492781e50ac21b446198259187e119c80787d9105614ac294856484b301ac2c7406f86ba493c0378b85249e2ef41bd9243170d01be1ae8b9f177a0d7491a86c504b2158428a8345003e01bc3f485ef090e30e423085f70f262f5c169925c890f1b0c3194259a49e2ef43938723038e070c38f84ed09e2148c2958529090e1b0c319850d0bfe0ee4005868716de096480d47e9803e0d142b081e50a0a20ac7de875f0fb2472c26f900e80df07945de84ed09e201bc62086c30c6617bc286850507721d7c00791cb02c203f2362c56103ca14543f483450d8a01bc61a84670be2421480747e98ac2079428a8c01087e301c1a586c70be23ef2368c37b0726490c0968b368d8b0d1423c88691f6a403a361c7190e221be418d91c88b1f13cc121456789a22c7a011c02306ba007c5cf443b86b6218c03a40238876008c5de8bc107aa2e7c1e784e088772d6c0118bbd0e461c442bd85e5087648d45d38bb10ace171c5d683c9173e0e3c5da8393025a2cc22b3c55f00a6145438884ef036a13b45e284f3067e2e6c5738583107220fc7c78763075a01d41808a8d08662a4a21dc02316b62e9c5de8515246a159c1ae860d177a145421d8b9e8acf157c02984ed0fc21f6c3b2883b00ea161c0b085278d8213aa279c19109da492a270c39306f60e2c6099255167510ee5de87110e3e46dc21d44438bfe476a21dc38f20ba10ea21ec1d50e7e0cdc7eb905e8877300c61f920f1865040e3a7843d1055033605385c1085d008e5de802306ba2d740668b5f24aa0e4c59540cd86f62d7205dcb1309a2282a011c023177210ec22180bb019a48d45de87110e3e13b4346810309c212d422c8b1289c31c6438884ed187211bc58984cf09e62c6c61583cb0de5040e27684f1164e30fc61984b516062574081855f082630f41e58c2c81772ee4011843b088648d429384ef09da02ec61f8c3908b2138205dc06b177a1c6438884ed0cbe30cc23184b501760f2c37992591879149e32d905c88872ef422180cd1845110e1cd838316724954608443b9772008c0358bbd246a2e7c1a28519003e10ec2218c21185211842f8835b0fb2149c41581e5171208cc1f2452789de13c4295852916e20dd46084443977a146491a8bb1003e11848fe87e906b510ee5cf8bbd088649a4096843a8a4b106c04681d3225602c2221c43b025a2e7c5de85670abe0e4c5968233168510fe27784f10a5614a45b6837517f5040e23184b50be2145c1a491fd0fda1d5c42187ff0f0e188c21f84430a4a149c29486c30d8a040c418443b9772008c5de87110e3e1a3421d8bfd181e300c237865f0b1e13b4589458f896a140e91a8c0088771c7c01187110d1a2ee45de85030876197c5da456589de13c45b98375182d140e5de838f187d138625a84a71611121e27784f116ee0dd460f443b887630a461f846d246a13b461c84b5162510ee00f85190e321c44276847906b61f74421843b1626133c26886231636282c2f785f30be21bdc189925d17a110ee23c851909de13b406c84570bde188c36386cb071e2fd411e8c3c819b1c4438f925280df13bc278852b0a522dd41ba8c1880472ef481e8b5b06ba01bc61a8c070046116c61d812d07262cfa011c06b177a2d6c1ae8bcf00de301c1f2801f0a32014c1ad87d91f1e008c1d685670199008e2708bbd0a3240f461a834909de13c421d894515f20e9401180d1087a2f4c41585ff0a4618cc2c7851280472ef43a7802306f6306221dc43b0e9e008c60c8487004e30ec0968b3e8047008c27784f106dd13860f280cd84662e3a037c06f019a033e2308b9e819b40f45d8406f979e40f403784b5176101be81e8bb100d60f940da81bd09da01bc11e819b17e605b4503406f89e213b457d806b07ca15ec5e780530c1a06d40de8519003e0d6c3ec87e10fba3e3c3fe8765103247f493085030aca110c06680cf184e281c270806f03361b04398808d03a60bcc368863310de17fc59281aa984f01ac93183e4984b42b42e74bcfa07a30846128bfd0a32007c230835b0fb21ff486f8c2724ce47b45e785ff0b3618ca933cc25207a30842309267184d49a61c98b38a4cf309403581b5037a133c268859b141a08f40cd50df80d6437a05dc4b5038e06d427684f115f6499c27983eb0836305c05d89b6a4cf13b42778b090e221c7c61684a7162649961688694a4c713b426d84dd0b362c52930c4b523d9497e2ff925d81ae09da3f5d1cb10c6209a3a8c7510fd60eaa92dd0550cd502ee92a80baa4b31b1c58a52578d06417292ac4ef09e248c2929c12f0d1e41725a9cb530fc149462768a0d09a22c528e4c1c7249e1c8c12c872703861c4438f84ed09e203f4007800d01ae0ee4283850d203618c416891c90429493e27684f1249b019c2bb83b8a4971bc427552498bfe09da923c01d01960d2c2348753201d491627784ed1fa5490e27784ed09e20db41b7850700160ee27b2c0911ec949060e7923fa47613ea91ec73b084a3fd491dd0ad0ba148e604291088f871aac3e19166a17742ec3e8523783aa1cfc34f84cf0606212c3e6c7cd0da548d627784ed246540f62fe903ca467) (ReplayFast.packedGroup 6 0x4a16178831c9eab3c247aa837b1e4d0b8e06f82e304e14a0e01b83708a7740ec0ff4177839e05da298c5310a760852940c413124d486e256921aa4ff186430b89d8a17342e45af527d86a646744b0527b88260d8427e916b22411fd604884130fe949e60e68301066549ae935813ca4ef151492c527583a6106c27e4f29856e3ca2939c5090a1a16fa938c59507b949be0d6833ea4db03fc24f478189be1e0290dc72d243549ae08684b0a437073c90d5269a01e065a933c14505f61e7290dc30709ba186490d84f8a4c714c42ad45b58b7216d2930c72d0c2e19a292ec1f7007d496e27583e4822b126c24b811506e143ae1a9834f092d20561a986090a250b0616090eb03ea205292cc2b500ed494e355814b0975492e0a98196a487185c369522781ae2fd290fc6190e6e487a912c1cf12dd488e31080ed0901487e90d84f4a43b104427a521b9042207c42d88530cd21c0c8124fe99fd213da832c145082612a40e784db20c947be24e91ef092d483e04887f5820a1fd23c0c6d30f0205ca903c62100891fd61b086450fe9481639b84fca0cb419427b51fd801e00340524177860e05da8fcc10509151f0e19187c2a0cf419c27d4fe99fd22a4a3fac7f507e947be0888454a3d7131c2608157205d3f6639f8fd917fd461e39d84fc9e471cec27a4ef39e46461a669cef319a5172e39d85cb09f9476e06f81c89e530c0486f4f1982ba055422a4117822e0aaa672cce51e160df47944ef39de60df478c51c98a5e486a865c8250ff213d427e84cb034a432a834c14501da41a20bbc4dd180e3fa40bb477d8e621df28dbc4c909d546be4cc82b31315421639b9084a353138c379405d813601728ccc619244613f28c4c63f179d461e66f8f5f196545fe6648ce706f632ea24ac03b092a0dca8b1c25f179544ee39686190cd144e67da8826a18707548615135a25e13f202ec05d04a944ae1868276a20306fc05c50f7870e0e4c77050dfa0be3f5c5ff50c38e7e43a45ff41e183c20d0285cc6ab20d54216256925b09f919ae0fa8c2280ef18fc335407380ee0004039506180661d6a82ad05509f9406e1e880b88b97208c42485caa01f06b40dc80b89fbf07640ca4fdb80660dc27dfc0df04e93ea61fe8b7a9f2b001c03a4f1783b202e2418c0c91061216642c86689687108c5a14ed9a07a48726cbc5bb23511f1e18187c68ecf10543b343f98ade0fe2136c51104d9331628b920696071334581425980a209623f4c51d0fd133060109204979f1cb45e74cbd8a363ea2380c4cf2311105e20b8700901b106c4064835839e20d2656c73d21ed31060e8910090ef129c43b477d85fa1df25afc1cf16bd2cee0e98b3a963f134458f469786521a5a61fc01f06b530f628e8f9498770c948f548fb861e23ea61ac1d1227130b620a90b89853074c7ef4c2789aa41825b8c74b0681044e0898b709847042c90f444b8c9e112a610c2ff23313066272917e9817073489d4c07839e44d2601c345201d05060f2814097ff1cfc198443f81ce10fa5fec0991fb52fee294852b1b2d086e028856104352fd60c880fc97e7034c07e4bd3876602742044bd18a6214cc3944bcf895648925e5c63f053d2f0627d916b07e92e8e0a984c4935f108420989ae8a17142c2ad44478d6a111a5c7c03b06dd2e365c6838d07023b6a5c6ccc106ee32ca5c4c1b7035e065a223c153088e13942624b87801a04448d74b858ade0ee24d8c421083e104c4d84b7b8a720dc25b9c03703912dc60fd82aa96df2dec5b78b73070e2dc25b7cb7b16de32bc1bf8cb696f72e145b98b7b16e12e165b78cac96f72dcc1cc8ed896e32dc47784b73871a2dca5bac52b03e12dce1c9837d1e2d2dc61cc83811dbd2dbe5b78cd106f632f25b7c38b06ee33125b6d0dd04ed2d9e278809903912d7e26884f892bb129c4ae4b438b4602343e987d10ed61fe44249162967f0c5c7fc45b58b6a144a59dc08b084a45c47fa48658e7e219259cc08d083a168c1fa4b378e1e1c5c3794b2d8e821a32595c749244d2c9e0ed833c964b168c91e445f88be11dc23a8c0f207a300258fc14715252c0e2519063152e13da57cc1cf02e52b9e0e9841b23292a4e0e7817492bb1cdc8c3486390521f547ea48318be6099240cc5ff0c5d1b0e361872786ba2e7a368c73721851b1657e841b13711b0e1bd868789de13c45d1837516cd163e06b80fc8acb0a2c8fc44e188d6189a150cafb09b22c12037c2a104e5008e21f8bbd004601bc1eb83d109c22d7221fc02300de0f6c5de806f00460f4427083d7177a163c605843f07ae48d4600834b031e13b411884eb170a159436090308b1f145428c83d71815159e2fb85291f79008e0118b488783079428a91ee80df008c38c871100de0f0437c823b16910f06037802307822d2411d8bc117361b345dc452384ea0bc21e0c06f00462ef439187110bca13b45a48bc1177208ec118851517362dec2918ba7077e021c1e08bac8a4715847ca805710723e347c78ffd075a0b5425a8b93248a2ec2243c39316610f062e38567142501be011823f1691008e011806f07820ef45de84e1173d09660b6807480df2d6c5de8bc10a2a008c927835d00de48d42438523177a2f04011835d00de0e3c12c448784b2493c1c7856484b348d492784870aca09643688c3284b3493c2f882590da2)) (q (ReplayFast.packedGroup 6 0x4d8e39d9362a6cf1d0437953658e6a10949b188211046216c42486670e0e17429b1c1d3084a13f29b0c64b09394d7e22684c8a6bb141c2868455001a0dc263ad2e518ea39241c98e0aa6b73934729846d1c254b96972839b071e31aa9acc1351ebd15b62b683b8a6af0db488093558a7a1ca2953cbd10ab53a9e9538ea6a6a70df4709535194fe096c9a7c5bd22014d3653f918ea69703ec19690770392053c852525d808e49729a4c351069a0f929a3c2fd06062b029a2c1d106694d0e2a791a6a683074439e8b4306694b8639a92e0a67f042c09b533d8ab64cee2848630a673381c71a847b1a594cde15b8a8ca66b14242ad5333a5f64c5e29a855aa60b36047864477a62e4c1423b53318a124a0a98ad3151c1a394c23f8d32a65f11ec704532d9c1a0e4c63b532b9c82383c2348d34a58f383471f84691a653fce18d859b0df51ece18a8ff2853f1f3c3e587b30f824b1c14f5125862e4492994c7170e1617928c3c735083e461a874c08703393f5639c81d51faa12b487453278e2e1c2c2f453258aa63f8a361c6c3177903e62ac80f38e8e17aa001c0f9000603ca920c73b248139ae06580c91cd54c8e0b4816d1a49431e8638d02a6370d3c98d4a1385f2284a57ac73b0e622bd2990c4db099a27e298fce4f1c3a0dec70651219bde37f41bd8df0997b007465e4877899a21da5c3c5ab2241112e3278b86822f195c08b41118222112a60cc6b9183145e6189917882070d2c081531d9bd2376c1bd8ddca63714e42895319a5ae198c3328e56a62f11dc23984751a714c0e4aa895b08662532826c03316f53d364fa84d115bd36067a684691b013f069818fc120994c5698a8d3908f2349a98ac47d08f6384a989c84109fd309639d8c251e454c4604b80b8a15f1cec85785cea05b123c0724e5f9cbe40b2776c53907fa16fa651ceed19454c3e72f8138909f213c869530d9bd2376c1c98c669897312c1bd8c4c9e570e4c1be8f2a909f213c96d475580561d526a3c01b245135166a28d4908ce351a985c3d70de54c2672c847f1a6d3ab6984847f08d23ab2984ce9b08d63a42983c0c901963212982ce4d08fe34c223bce131c1611dc6935303a09a11ac23f8e08a603210c97fc5f10c514bf62339228a5f74bf470392fb18d54bf697592fb06ee31b2975d2eb18e14bee1c0838d1c052e3697c8b8c9c37386c705837d18e94be697c8397071231aa97ccc7125ef0e4470352f1a5e238ca97ace1b18ea0e1c724523fa47e4bce6388e370726381a91fd23f07160e64635523f98f20e34707518fa31e31e4636837b18d5463e8c783870726380a764c4b11d6b043424f4a8785ee2a1a754c73b247d32467478c9107263aa2650ceb5194e32741c58ca09d6b3b241cc83931d693b2675d838d1d914bc663a838d1c1510062008fe0a5df3dd409f52ed88b611cc66d52a9803e4542304c609255145462b0805122a201c2975c37d1c2d4ba66ed8ddd06fa319a973ce111c420df463d4f5f9ebe4b9c70f83791c1d4b9e1c1838f1c053d7e70d8e0b06f63922779cef31ebe4b9663c83911c1d3d7e1cd8f5f18d50dfe972837f1c1e0ddc70f52e59c0e385c1bd8e36a1771cf485d90d4950f0514543526ba4d604da971c0dd08a1461e8c3854f24754b862a785d0a5bf1c7429c8115220135c66b884671aad2be60a384d115f14b7639e8336a5b71cf42e74fc19f8234ba1bfc37f0716380a856d0ad0b994b668748fd4a5af379472486611c9934561be8d14a16b1cec85a52d583aa4b4e39f84fd1fae4332968c84f21a54b3e04283e0a59b03643054f71980e3dc47cf52cba5960be418289f0a597285417b8ad49f7f0bbc7df82eaa3331cdc8cc49aba57a26aa964c1b7037e01a47ba4ccd8e4a1c8c2b8822d199a017c0e44bcb97964b1e0d382dca58b185c25584d922952636209898ca12b425481252c3893e24ba960c9ab060e262a95fc02b03e52b161818ac4a55b0c6c38b870f09d24ab295ed2bd12de0bfc4cf49ff85f60bf44ff496d86020bd44b652bd85f20c144b652bb95020acc55652b98d3e2b0a95bca4514360bf451752b583aa13f2959c4db1e514ac638b870f047e08ec37a478f862e1e3a562c2fd15894abe42986cea55b166c37c52aba3b600523c7c59b0f1d4aa60718454a54f326c1be8e9aa35f0adc15a8a16945b0ac4516499d933a46bc4d4499d933a0adc15a8986933b267402252a5a54a0c0c182896aa54b25d418089969d5f17549314e9f882626d2749ce9f1d5e0dec74952a386a20d34950c42d07c1476e392872301b6476a94fc22500d14a761068203055533360318ccca26b44d41d0529b8c621bca94cca7914d229ec8318a769e27026420449fba51629f456282fb13f5337677f8cdd06fa3c82776ceed071e0e6c64e4eed9d760e446534ca39d9e3adc1c98ca2999b15c41164b8d971a3334776837d1e253cee6668eed07263cea94bc1d9010202e2880c53906d9397e0d791009cb70a0472f4d439d16350c1428e5a84db044c136529591ca24d430c893693e70bd4180830313e54a4e04280bca523090c176822ca3132a7418289dc8eff46244e9416f8efe05ba947c301060628524f1c30105ea278a946c9c5060a288a4e3c30105ea271a945d28913ba0bdc537528986020bd44f7528786020c0c4e8453b8e4a1c5c391870f0a75) (ReplayFast.packedGroup 6 0x11ac6ab4d7b8a2218ca6b0c34f06a635ec1bd8f1d08d235826bdcf4908d235ea790ccdd06a64f747904cd9869e0d4c2338f1d06fa04b466c4f21999e3c8277fcf431dfe119c7a84f218a2218b41a78353069a043424c8f2126ea414a790c5110c5a0d341a78353025a338c9ba8f1b9e4e0df47844cdd8b2a3372782c34f06a63c6a66ec0872691333e75c834d06a2136426689610b2a30be04383e497fb3f2c1a8835317fa136426688c3243222f25fecfcb17fa223421081d309520d3c1a8835309ee207466e8f39185e3cb47998f15199e22cc6bbc5b1080d33767e584a9069a0d3c1a98f05084e22cc8108f431e42337423483611aee22ec08c8498a0433f2c7828bfd111a074c254842109ee208c7bc881d00260d3c1a990211e3a11a407e8d60a043109c459808d0842074c1a6834f06a20d4c1bd837d06c202ac45d806b23160f9445685dd06463d246678f2e9e0b3f2c5fe888d03a612a421084f7103a0d341a7835106a63bfc77c8edd1dca301466784271165333e1a7835106a60d841f788bb231612bc45688c11d921cdc31f8715105e130425c88bc97fb12a41a78bfd1166104c782842d199d35ae38a8ec8999f0d341a78f391e2a3bbc1be8d6b025a333a782c34d06a21364461842d24e135ae1a9842d1ad611a47994eb982a644da65ac34d069e3c1465a83871db932961a6834f1d723b0c1be8ca49f9722e4380c0871fee054c4a3815112363f2c44d81d3204224b47fd89510e020bf447650219fee021c9a48153128e054448d90210b362542810c1d505f21c027e5c087033a3fdc0a9894702a206e41a6835107ca0f7c2cd841112a2133c48d8fcb125a0be415f4fcb9f9604ac810541d884e101a37ec0a30df93d767ae907e987f147c61f4701869a0d441f283df0af61044380541b9216462c4a24ff7810e3fdaa0cd24910fa037c7cb54178a12154c9d954158c0a113aa09c1d72305473e18291c293e7470c4f991cea823077c3a5940f85860d02925c1d7249550362138dbaa8170be49625409895a12a45715407a7ba21f483a44558c021152a02c4ad056e430aa01c30f2105195e29e865723c14a7e0ac929ea803073c2689066a7ff14f432591e0a7fb12bc91853fb8b6241322b4c5690ad61ca29fcc5fd0c654fde2c98512a7eb1c341a04a138e16182a34ac7410d2927be50989ef060a2b4a509c2f714254fce38e870f0d294fc63158512a7df0c5481053ed884a1df29f5c3b10af14fa60eb934b02754f9e1838ac8a7cb1bc431953e38a0e0ee2111c50d04454f863a185eaa7bf1c3438e85ea98130b54604821c885702642d8842b0f214f76086864b095e126a8b5c08d094a30b48b59362a40b074c90253db8b2a4f663a190868f331e6480e4223844621aa9ebc3f7171d4f5633f8fc08593193416453d38596467a9e8c2f721a91fbe2c387ef1ff905d60a282ff02e94e663a49398a79f143431953cd82d6470e8e189f313fe27aa9e5c6c106392d2e14a827b16954f260108b52a78f0c5c19f514f89de453a9d1c3172205475604b81d9010647528bcc7c109ba1a840a28f9f05fe46d48d58879106a1904321879aa117076c9d1507b8be2032c83d41a581a603f408e908a816745e417686b70c6502b605681a50165185630a857f0d9d200e27c84831006207a25ec4fb152e12f29e2c5b1084e17aa1dac3b523d54f0e3a5833aa783106c6035385862e4e129dfc5090c6542b621290ad1fe94ef617e828ea4771694756c73b26c6109491d4d459d5a35129c3c0d1270d4eee2ab85129eaf1c5424f456d87be15b41f34edb8a3a146428f8f568f5b1eb476d53b98a0e156a9dbc5590e8e0b1c34a53b5a21606529d9d05b0bc94ec613d8a5ea75f00740b38074a75b2fcc0be8faea41f16ac9075323a64633a40b58cf4a757439c8e553a983ca01443a7475583c61d529d3c4ef09e24e5a840c3d90bd13c6e33f8ec8987f119c61f908125fd1ec639187110bca0f2c2f547ad9e4a119c78d428f8566097c35086190f621eb41474bcb8e9617923d8c7b10f822f2a859c4dd039e452a7ebd3631fae4b72409c4d52165125e32584969013204c40453a5a0b617aa9cbc53506d9056e0ad9396a7470c5488153a183ae04e2372c6e50c694e7e2a78666a73b0c741d79116a737057435e82eca7330b3c19d45f9a6e217f42fc81c109354e5e0ab80148813101c204871d037e127a854c40708121c5c854511782ba445a9cac4e309814e4e35a86b90a254e462d88790a71f14cc3278512998b0a2c662538d8e8e178a9c5c7470c961a329c4c00d205d052606c801480ab3e3402a821d02921d3a9c3c5f704c93fce2748ff2a70b1d1419d53838abe0eb2920c5a309b610649205361895e4d829c0c73b09f53f660ea8fd8a6ff18ac2da537d865619343944f598b1a144a6ddc03d26f936de7ac81fe98bf36dc6dd838718bd4df62a08370a6f7194c24e5379a1ba09ca9bbc37918d94dd69ba895112ce187c4815375a40e253c30c88eca40f185c90346018c0a180439453738c9e1ca4302849ea6e317ec2fc8728a2831a7c26986cea14f1cc426c86210d42450427a4be78122429a5f2cbe717ca072296cc73d03aa107c96c536f8c92191c289536d8b4a14b29b5c233153d43460e890d085930b244394fa3a42e3e8c1d550d1a1a202c29b4c64d0cd5)))) (q (q (q (ReplayFast.packedGroup 6 0x98410390ef082232944938937082a24cc2d18cd91262129c2bd84cf1e3a3092253c261040e02049a484cb012e23ec48b8cd9126224dc20a89330e5e329449385a30d420c848778411069a0d4c49684a909ea432c40e883310223d248318f42882b4754130433f869a0d4404184e907c9081e04b87b3252e081c9f742618ece1054130833f1526129a285c30b1eb9129e165850b223222fc65288b3083a22ac26584a7270a230a253c35303be0d048c683390e1a230417982b3243e1284253901311750cfe1308767082a142c265879d111a4fbc18a81db0a22004c510833f04ee39bc3a4908b1ce60b0c4884e739fea207c42982c3122a241448986a105fa4092737c7b511b924760e990ae911b0b04456479d8e8a3fec45681df281d09863b38415111a28842858ca504c202344a1891916561e7447393bd12810986510850b099609843cec1cb0a22004c59582770f3a1ed4489891511ba241439686a105fe1e0448547b583be0b0c08593f505511e76009835106a6050c0a38145123e241426482c302163eaa130ca2106a20d4c1308143028e051448f84c90e1643d2130ca2103963294739882910c22cac13080ff020a1e747378b2b05fe1ed414793c111cd1ed69e089408f3b0d3c1a9892511be248c48e82b30c7e44ec250849884c30c8c3ac81ab0ef61ed43e28261124a237c183879d12350986130890312ce0acc8b1426190e20c8c652824506861a8417f81751f3e308412f826111ce0114396863f1aae21e438485a70f3539ce1918a21039632943c180ff020a39cc737c34f06a6256473790f49ce70d3c1a9911921ea4a54386849f11de1df448e4e6f8e1a127a446d1250ecd1f0e31b882e8a17132c285888d0f8622843a58a21112a39bc7398eef210e3c544529385062e440c0d882091ee53c563a58e73144222543be88909ddf073c2bd859721ca2292739c4111f351f0e3e18b2b1145224e449918b113939be1a883530d321a8435588a5113e1d1418b926f09911f0e510889506421cec265850b111a073c6528899083213ec40f88531fce209440e85a3048a0d0c160889322f218fc452883309c61aac44f450b994a2264265835106a60b0444983230f86228c39b863f0a1622842d18419106a207441786991f62227c34f84e9114920d639b84ad09e9142e3a58ffb1ede41fc28588a48f87076c8c644158ece20d420a941111263bbc59588a30c7e105439b8ca511321444009834f06a23fec8c3888d113e134484682f322560c34448889504be1f0c73783ef1ce53bbe20a874b20fa229459588a31442142e1798893112a0a3c4484415994a3bbc451850b113622842a78899082a0d341a9842f1e6a3bc42308f3c9ddf329444d88a1113210542178eef1e0b136c266888d1d72227a777c4a9069a0d3c1a98f391dde3ccc78a837b08ce3cf479f86731e0920d63b38a93106940ae39b873b12c52a4e18a93d2906b1d9c8b59271144201ac6529395152620d48928924906b301c40f8fe7283e20d458f9136952732949ca82c1039605148158a9305f650842688b1f218a1dec7f387c1103e459c27d89110e6e16cc2cc91ad122550861a88353224a258487a870b09812a4e54984d11206461c4784a939526507e17993d2952705140e58a931fce207c27d872b21e940ae0a2834320560bfc6038f710efa43140f285a8a72b0d341a8841107ba166494ac41b084a24fa938ca21058222b4457927116562302938d12511864ef44555219915a462c45d518786a20d4c90c5137923e050c89b516ba2d60d341a88a21230e4d241ef8599082222fc49089650efa23da8d5cc070efa16a28c3c59b269145ae65285c1069a0d4421783dea057288416084dd115622bc45684cf277a22f44609137035a463265ac4dd09b222e23b3ccb50b661d9a810c21f04853f2e08684989e930d3c1a9863f0c7a241c8c5892e9e374df43258907125e128c082902b09ed3c1e10b8f70996b1d9c44b8ca5124e0d341a8835303a6106c7a4859907ca01ac04388b11e0e24dc65a84dd103e3f9c0ba91ad1e353c1e78e835106a63f2c2688f069f97106c273c1d309ce13da65acc07232a32d27aaceb912613d263b385991e913d4634c84c89e933d243b391ad09d224dc44b81d3194a249c20d84e512621a7c4968511126a18b430b92c505e638ec1e88243043e239417e89169e931d9c8d6851100260d341a980fd0c623f044964f43926a3c9e9ee892e9e43132c27b8f1d895224b278dc917222e24c447292952341139e4118f7909cd1e0607686210f013c1e90c89309dff24d46bdc4ad230d1d9e4998ca5124e225c1a6834f06a61d9c020842f22d62dbc49793dd0a151d9e499873b112e24cc6528927083a02340e980b11ef2208c3b393629aaf0bfc8d54ce3926233761a883530d624e5266cc4e51d7132962de8ca4999f245c34f9117126132d64988eb91161105e1b09111094a105a652c34f06a2028c2074bfd9f962ff42548ccf0a2233747908ca50c5a12c46b04ca5869a0d3c1a98d7b1ac2355c6718f1b194a32d4233837d1e3932961a6835319c63c6c652868b20860d341a78cd91dfe3b7478383810bba3bba78dc34d069e3c6a77fc34d19b21b2474a82891205355e2ac8d569ac30d341a98efe9aaf0d341a78f551aae04b409586929aaf0d341a98d611df2) (ReplayFast.packedGroup 6 0x1d2419d43f18c9a4eda1d3c34d069e386a1d2c5a50b46250465288d686cb1c54385869086c714bc95f433f869a0d4c6aa8f031af211a47a343138d1e08d638a86f482e315142f2410383a61cfc21084fd10463de40818041069a0d3c97d4103908e040c3a18fc50fae05c20d0c915231625620b8cfcf1199040e7e7894282030c8c19288c6818f4494055c103126e338c10388cb02e2249c04885ab020222c40e780c708223c740558325069e0d4c0a384d109ee20743f98b870eb20d8407f892f085a127c499864b1dfd05c606384290155040608189370156166c19f40c7869e02ac1a88f13124e104c10388cb012216ac78e8103126e0c941a6835319ba031c0758931116213440e784f7103a1fcc3ac83f507e603fc1b0892f093e18dc32589350e6e20bc25c804919960df477540eb99ba00441a684e9010615b2063c103126e337449880ab0286051c0a588b1122e13a418987f68157040c49b80eb230e24c4063806b040e02ac49988cb112e2cec2688087116103ae063806b015624cc44b82071196132c59d40c7815624cc44b8207119603ac2658b3b020624dc06384e31261031e44b8207015624cc1f881d31196169426590af018e3fd4081923d0a2a3e1440e8feb0a5a14ac7ff8561102224dc440834309d23ef445886a31fb903ae44b83f103a6081c46580ab126616949a4857b1e3a42d2063c89707e2074c05589330e76081c46585a50116132c7fa923d1782208c7bc91608157081c46588970116040c49b832511020d0c1a6834f06a20d4c2e087430b96165449681a1099613a427188b11262072c0a383f1018e0f8421389271e42208440e8823104a1fcc3ac8f7907ea0fcc07f836306ca0d841d383a5125e13bc8c5849f120e18dc38a871d1e36040449a873710661a8c25c80ab00da0024420878909fe153430d83570a4102ae1a6835301560df468740c7912e040c49b81a1125a16542e0806b07a2211c4938103126e0fc4271893109d222c40a381cb0996172c10388cb01160c944408343069a0d3c790881d103e208c3f987591fce3de41fa83f302e202ac1b283a7018e03ac02080092626334a0d0c92d020624dc2ca85cb040e232c44b808b064a0d341a7835106a6461c9a483dd126201ac208842703a6133449380871e3a22c427b81471fd2207417987f30eb2454c1fa80ff06c24b0a081c1a1046a040c472892c8dab109c4234235846a22c426584cf1ea906860d0857b069a0d4420883f1112e1b541f043f18822109420d8933108e249a081c1a10af61cc410388cb109a1cc410388cb07e2225c04581d309f6208c7bc810300d602ba081c73107e2225c0e984fb103a24b43b38102911b08b41214767912e074c10388cb034215ec3988767064a0d341a883530b960f8441784270c6e3d24493888d126a49ec79341038e620fc444b81d309f6208c4248f79103a3fac10388cb0116068411a88b10d822204288834d06a624cc2d2857f0afa2cec7ff85d1016214b4028852b002e00942728393239624c43198efd02061d721f8c1a10af61cc43b3820711960c941a6835106a61b5454b89330b4a0fc41f08429124e3c7427a90cb103a20cc3f98f49185a3d0a54bc6d5034215ec951484da69201ac36a889701161ece0e9917109f51b5611a808311610686496823511622a5c75c8931099e21342e587310ece081c46583250daa20cc41788250f92219c27d84f50d9e068422e84ba8dab08d44588a971d7224c4267884d0f6624cc39887670c6e223427a881f10a61b541798bfc952f1cc43b384cb125a2cfc49684cb109a172c3988767040e232c192886f10ce209441784f50c6e223625084a321d624ba426c7b3126610449408847869e0d446bb47b3952e132c3d9888d040e232c2d28731046a22c43b384e5126224b42e790af184a213442381a10f92214c8ab4b3f8d9e239631088e4952f08d44588eb91262133c3d9888d046a22c475c8931099e07643988767204e3c7448b88e509ea0bf484b488d869e0d4420884191e26249a3d9c2071196169444b879d83a61094857476786a20d4c3508cce846b172c11a89350e5a3d2410388cb064a0d441a981cf09ba3c7427c881d104a20cc8da8cce8b97081c465834f06a216742d285ab1266507449343f1840e232c1a783510116024444b892704c310a47894235839e1cc41a88353125a08d488b8917028a0bfc350878111c908d6496835312623c9c26e81cf0e62128c6138a9709f1081e130823511ca098410383f1046a22c41a983510b96445c4988147126e1a7c3988307039e1e0449645cb84c2081c1f88235122e24dc4588ca5124e0d341a8877d082210644998599259d129e45788c3277a22b211ac09721ea4f4c884870f046a433a1f8c261167e338c2538261012e0fc41ed910887e3081c45884a7194a249c130814709a2073c2bd834d069e0d4c2098f1d09ee207441487670b2a24cc2d1873b0b961e7477c8c051dba12e41f88361105e1e0c497863724d91e76268834f07260dec0248cc28ecf13440e78f1d09ee2074408857b069a0d3c1a88ee51e223cb47ee837b0e0a3cbc2e585dd1265129e10388b1039e09841a68351082a245c967808507ca10442658f21103e24b47f3926711c9105604b85110026087c1888255207e07d413a420784c2081c19f859b040f)) (q (ReplayFast.packedGroup 6 0x329413088d3113e16940e9842526c648ec40e90b50a8e152c41786a50d523ef2241c3a506421ea42d18483105e1a9435484c1117a073c26d8aed103e3f9c93388f0898310642d188870d82241c3d492b5104621240ea8343216a17442a384c0890710643d4881d15da4ad448388bc863310cc8fc40ffa0560cfc3d480ff0ada098418c85a30b4a24e44668877099a081c48482b508790c6681580ff0ada0cfc1a783530b9e106424183190d4718f431f941a86331aac19087a9105e42e440e88b9256a13a438083190155120e81580ff0ada173c20c86ab06421ea426684f5090620722e7c2610d560c8419f87a9127221dc26689090c7e20bc85c881d116613d420880ea8adb1aac190833f069e0d441a9889b10ee133444e88930c7e139c417881d106a104420c84091131139e2d185a51132329444740ff82961aac190833f0f52074c2129363103a03fc31e8b0309cd03fe3d49363103a0cfc1a7835301fe25148c5890b0c7e139e41785a30b4a225c49c40ff8f524d8c40e8811084a074c36084cd097a12ec21b80ff110a139c31f882f0b46169449d8ca511a1139e3d493631046212440e8425068615b441785cf247a18ec2af84c18a963ef207fc7a926c620a440e81d3069e0d4c260856d105e18dc24f80ff0f06022c04684e68adb168c2d284e79212329449844c18f524d8c40e81d30c7e20bc2d284c1040e0ad47eb44c18c7e074c2a788750c3e231220ac5a30b5623521d2c34f06a618f431f8926867f15b440e833f2056258c1d286ff082a120e41786370f520d3c1a98482882b139c2b68823109220743f9894f0982257c266833f12c60e9444483430d3e1a9c351877b194a081c4a0841511464b6c59c923d0a5214547de44158ef613044af86ab12461a7c20a89668ef713044af86ab12461a9c34f84e70ada208c424881d0fe63fac4a784cd067e258c1d288890f52235c3c080ab03aa412c44090b505e614543bd88a304c225048a487ef1ec91e0646b84c112be1aac491869f12ce15b419f896311120c343bd8ff911451dee1a187688dff0c7c192820711ad139e19f8963084a139a2b6c94f0982257c266833f2056258c3d4936309ea139e451841904c22502260c4c119b22302260c94f19ba259c1a98351222e248c3508321067e258c1d2902b0f520d3c576881d105e18dc241cec9074d0cfe4a788890f520d0c1a883530b820cfc88b8cdd1246259c35087310906139446081cf15da0bfc0a287810b51120e19f8cdd12ce253c26c85110c5a0d4c1a887a9069e13046b58d60867f1b544a0894f0f5200441a6835112be133419f848312ce1cc434f84e70ada0f742bd86ff10de209457692751182020c45146ff8e62338c4a744e78daa2504273820711ae16ac192895f0906259c34f8731067e253c26687a90a2218b46b0834f06a6104427a8ec90f862072273c94f12be13343d4905f103e3f9c2418967067e0d341a8859907ca01ac04388c1060a2c7a241c33f129e257c26686d512821ea41a683510b2a0f741f28411085a01ac27388a2867f257c288848309d218c44608147039e253c26686d512821ea4244833f008a03b4489877b1fce204440f8aed09ee1bfc4098fdd07d6332a489c5950e860d3c1a9817305e635ac37a4489802603f2241c94f12be133436a89410f521444316896709d61a7c48988a309062b9c4ab8821103a10cc40588110976069c1b0848892270d341a880830b324a82241c34f06a6462c489869f129e133436a89410f52228c0e9841b15ce208440e88051022120c25d8143199e343c8a58f3705e60f440eb81949a1f481c4a74ccf929e1ea407392070901120e36a894115ce2084402881d06461a7c398894f099a120c6674ce3a40e1b3a241c1870322074c4a787a90906119c8a5910301560c0c022448381ce253c3d492070905333e36a8941129e1ea41a6834f06a20d4c19f8ccf08d611a47748ee307de20bc669c6371d91333e4a787a9067e1b544a0834d069e0d441a98ccb1d9218dc41783ef1aa2119c6b44ccb869a0d3c6b284671a9d10ae1a884210826107c44e893b08562552431c8632569330e0ef93a2985b104c20f893e91970d3c1a888ca96bf1cdc5af4c2786420c944644c2586f6349a0d0c34f06a618f40d0495d92ba107c4b24bfd85862ff2602c303056e2ffa5fec51100261ed484e919e967f0d441a986a10d3e237c88b88f08f4f0d3c1a9863d0c7e1e9a54bc1d3212127ce1a88353105e46d434f88c9222e234a4aec4110826211c4a149538b5649ea130c34f06a2098249bc2ff20dd24261a783531212462c49d4893869e0d4c44949358e6e1ea41a783530cd225740d0c63f034124ce2a7891092630d3c1a988c723162342497c34f06a618f431f9218925b1ea41d3492792a6462c4874917a55e207a483cffb015523963a293c684cf17dc13348dd836e04ea465c099081d22c62398e088f5312943d448818e7a17423d4c7a91101225e65288ce910312a44a247a989421ea2426c5a5127d1fde34f87330da51ea61a783531f951e9e46e918b11dd1d9e32682a68e930a543a493868eb3081c46747498f4e1e341b1426781a20b5413387a91ff9172e980883c8a43054417443a7874e0844290454d9d820dec7674521869a0d3c7af44b9a39e27ca214cb2b01550fd626b91de87e7) (ReplayFast.packedGroup 6 0x1c3438e918b0cce49842078933055e0ad40d8833d015505c607f81a301d60cfc3d4835106a6250c48c872d222e13640d0893d1042207440f88250d3e202c42d881110a6450436982f302e2242431e84330916069c84d41718e5a1ea4191863f0cce20cc93085c3055e0ad449f93c3015503fe0d180eb067e0d441a980ff1236254488b872d128e1a7c13c83211272329436a88cf129a16940b8432184f225441a9835101d6246c88b89470d3e0cfc39680ff03461ea426781a1103a20a43ea882f0b56233c1038c0511d909e618f83250eb1068e075833f069a0d441a98411034603fc48d8951222e1cb44a3869f051e24e420d8279113613ac04283de851f32942448325119d09e61a88411069a106c20c889b129a020c2cc83e08347144431681a306420a3c1bb84690f520d341a7835304f21eb2147c1a3069e0c84288862d06a60a3a190c1a30a2218b43d4834d069e0d4c233847f06ee0e343d68d5f025a32fa147c3771e3d09e61c68d65025a33220d1c1a304f213949ba85110c5a0d341a98efd06a210441a785f5064210cc771828f0daa0e042108cbb00922262147cc2d08220d3c1a8835304c21024147889c864310441a7835106a624f413086d50812227c147c425260509e60d18411069a0d4404383de8347068c20885110c5a0cfc1a6834f06a20d4c13c828f06420fb430b88c324fa135477c8edd08660fac4ac840912850fb61a683531e123bf425a88bd09be49f2190c5110c5a03ac19f834d124a247c30b84d31e110a3e288862d01d60cfc1a6834f06a20d4c88b90a9124a246430b85f484f31044288862d01d60d341a7835106a609e42fa84eb222e246413086d5112a1094490427981d60cfc1a883530c2e249488b84ea83471444316835126ea38ba0d0c73709e9052e31f82b50cd103ae0d0828f01d60b4c19f85110026052c45c848d015609dc45587b5094d052e0a581a1067e068c21b890b277a23b20d1c33f03421cb4350851101d618b416987a900260044287834d06a20d4c30b84d9091a414c21b820704f208b473d8dc105aa3b4c369818d10de0f7c412921c8297132c19f81a10e5a1a8419087a9086e052c07f890b07de122410389390906233a0a5c4cb09ca068c19f81a1069e0d4c0a586371d69052e246820709ca132c1f6814b11a616ac2d2893d0daa256a1f6c6170e5a1a8419087a9069a0d44419882f104a219c27a86cf082215ec04383e08297123405582070c2e132c39686a10f520d3c1a883530b3a052c0f08409081e10440df84f5093e208440f870d10b6214c93086d3055e0bcc59341e1882a2134466414b8296123405581db09961a8436a81e105e6440a0f0c74b0c2e1cb43d492c50da6074c436886f10b620943e4926109ea438415783ed03c22262246c6a103aa502a1f7c2f9056a437a0d1c1a1067e10dc0d183ef121a4ef447741a3867e068439686a106421ea407f8947128a242c244814b1272068c3e988330b56233c10382f90d45068e412880f0f9213e427a90e103460fac24644898f52329413086d5119e226c4a693630b4a41aa21bc34f06a6462c3d484b1074d0fbe0d0833f10ee0fbc17e88f087df21dc31e86170e5a1a8496286d303a60754433889f040e46d413088d30b5624f20d0c28f01d60cfc1a7835312a2230c0d0918b12b221dc66c8960834303ac48a828f118615b419f81a112a20c8439b86a512c2052c26685cf103a204441790f109760fbc4a18ca509110fbe21b8563099a173c410885b11160d0c1a6834f0b56168c2d383ef11b2259410382b5126a166430d84671f7a3b82352c0eb051e336446146a3856a2ffa244c48911b1173e39b87a912ba13d22b6c35106a61a643558fb112c10a3e14780eb067e073c3d4873712a2136c27c881f1fce499c48144898b5616944a186d512c90a3e0b08cb505fe0cfc39686a101d60b4c3d485110026122407f937504ee23b4369828f10da242c42d8669056e1ed405544c1953603d2244c51101d618b41a683531f82058424440eb99ba03aa0b8c54f1f21040e1a683510b3630ba07fc33f069e0d4c35140eb867e1ea4075874301fe1cdc1d3859702e2227c0e98103082213f4410885b098215b2081c1710d82040c2b6ccc30155040e3d48103113d05c62cb817089830cfc39b87a9069e0d4c76484b10e3a462c2f29277121d05c61a68351010a4a8207fc0eb01fe05c43d4833f117213440638f2911d905c6274831b0e0103fe2ca8511069e0d4c07f84e9125a3b24318905081ff133419f88770e6e1b542ca86ab0e860c843d4834f06a603fc49788b31176462c4568171040e229c241c5ab105e207420984f482e31cdc82f8821103a216c41792590b3a05c207fc7a901fe35bc10340ff899a073c3d4833f16be207c7f3926710ee1b54462833f0e6e0c843d480ff121216ac3d390b881ff1ea439b83210c7e42e42d588e681d70cfc3d4834f06a20d4c81580ff129a256c43b84cd12aa462c48880eb0b3a120c27a882110b6130410380ab11aa1d142d5893f081e06c49e344c18c7e1ea415a90df0cd20bdc3068ff3117d120e1a7835106a610442048c2c81d70d3c1a9887712aa462c488863f0d56133419087a906a242e441788bf103a13d43cb841103a6102407588a081ff40ac3608321067e1ea41a180ff128e221c1d28483127a))) (q (q (ReplayFast.packedGroup 6 0xb4497441a3925a004c1a88353026a4f7415c88f7034e445c0d182f512410ae64968013026a00441a6834f0ab24c72147c747210d09e62d587f484c31cfc4314207991e0dec64b41e186fa0e4c75141a78022004c1a6834f06a604b44a693031a8a3a74748867f06f63aaa0d1c0110f520d3c1a890c321be104461684cb2151040e32283188023068c00987a906a64f74080834d069e0d4439f81a7040e463c08192fb0a8a104495a8823109200444658099252e16742e8894d260622fc88b8d6f124100463d4810103aa0d341a7820725f6104496981030346004c1a993dd06a20044981911719ba33644f740118f520d341a7820725f6040439f8411256a208c4248f7903aa4b4c179918f0a8a040c0f081a7194a0044287835106a617442e687070e0a16742d284e70af60a3c20784330112234c057911700d62232103c1a7194a068c00987a9074e0d341a9812d040e151433f80491f82253444d923b119d081e0d382610f52040439f834d069e0dfc20892b510463de402081a7194a068c10388a10fae2352103c7a902021cfc1a6834f06fe104495a88231ef201040d381d506a2081c2ce84e72162103a103c7a902021cfc1a6834f06fe104495a882310923de41d38121025a01040d38ca500260d4c2e882070fae233c7e0866f253a231c15888c4840f1ea41a6834f06fe04040ea841125a6069c1f4889b040e0f44782931e840f226c1a6820706f6349c143889083c3069c65281010e7e068c009835327ba1ea41a6834f12aa10ac46892b50b4a208c7bc88490ba215148c7804100921f5c44e41a782021cfc0d187a900260d4c9ee834d069e30b495a88231092069c4aa893b0b4617442a2837f231e012421741a780261ea41d3834d069e0d4c0d3893903c24bec1bf812d27a907860d181a7127e1ea40808c2d03aa10bc0ee808504f215ec85a81e100924c4213cc1a71272068c21780a7010a081c1b3888306860d341a8835304f233ec67f8cf71a0a10cc21a83570abe10e41d44279869a068c3d4842f010a0d441f284cb014e24e4080873f185a4ad4411884903aa4b4c13c8e051c220eac2af8fa31f1e007441c8f8b100509e649c81a3085e029c0428207127e0dec2e888f903c1081e3d483a7069a0d3c1a883531c2a380c70c8cf908c211a41ac8e1d1a523e8c1e7812d25cd069e3d4810103aa068c616873f069a0d3c1a8835306c2254c70a8e031c2e386421780a7010a33e4029801f00e21d743b28f8d1f1e1f840a08da10466388460184332705068e00987a9074e0d4c9ee834d069e068c42392fb06fe04b433f8fc1127225141b084131c2d068e208842d0b321b5400987470f5204040ea873f256a2084411880b1ef2068c10381a701160234466824f8ab2421a103c1010e7e0754009874706a64f743d483a7069a0d3c44e889912a60d844478e031c32421c233867f1c45069e009834d069e02c40208559231d068e080873f03aa004c3d4835327ba24e44a2911112a6242c9b488ce83430f440ca4171881e10ba081c34d069e0d4c6398e1906fa3822080c429002503fe3a385590d1d03ae1c98dbc818f3dec3eb40ab8c9a0aaa048c73109f1004e05580130b36031c1a78353125a3b2438680eb0996004c35987a90a2218c404886f481d7004c35985112535031e00980eb067e1ea448d88af09b6031c79488de8157004c274810281230bcc186904b0155004e048820700261ea419f81a301fe069c26c81a1103e214c9ba873701d6237c59f86d30d9e0bcc182857b04f222aa048c0130f520cfc0d180ff034e13640d0881d0e6e05c4048831f02022cfc46285ab105d024600987a9067e068c07f81a709b20684410885b01221e9c9304091802604040559119012104063d3833e81230404149801305720cfc39b87a9034603fc0d384d90342208442d93750cce05c41f481e102020a4c40e87f31fd62094288862d06a20d4c3db87b90f163e3c1859117064227cc419809122922e1c34f91df06c6093a190c353064a30dc469843312610c2e075833f068621fc61389211066152c2a3869d0d3620b2080c01301d6237c00987a9067e068c07f81a709b20684410885b104a1cdc0b88101064618fc93082b5040e02ac1858b3f10650c2e88c841482030d4c1a891170f520cfc0d180ff034e13640d0881f10a64dd439b890f0d3e4504369857b05e604041038305115a09e6043902082030cfc39b81a701fe1ea40d184d903421a7c496882502e20d3c1a98101118e16ac669883280271ea419f81a301fe069c26c81a110521f54410885b26ea03ac288801306a20d4c60280ab04f209d41858905222e243c8d0850b11590c2e31f82b324c109e63d4833f034603fc0d384d9034220a43ea8c0517fa02aa0d3d37501fe068c288862d01d60cfc3d4834f06a20d4c492911712c213340d0882110b624d448182b3056e2454055918b27a62564185843309d63d2a0b8c0ff067e05c430b8279128505c60b881a704f3329419f87a911b2098436a88a512ca153c91d41a7867e1cdc0b88ca501fe068c3d4835106a613640d088211046216c42481a704c21b5413c9117074a4e7c4ad427981d60cfc49088c9268622520d3c7a9067e068c07f84d90342207c429882110b61cdc0b8869f0da60bcc49680ff0daa0cfc3d4834f06a20d4c76484b10c6e) (ReplayFast.packedGroup 6 0x203e3d8820516ed1ec6361802305162f14011827d050e07a415787b1172602ec5dc871f03860aac3918719037a17fc31982730de20bbc11386ff042a495419e47b181762ee480186310bfe2f1a26ac1b5096f084409b42ad852a4e1a150c3cd2101052e278814a818306d406084f110d90a7e3d881c7036a13c414f83cd018221b214fc1c7036a13c405c814b885e21b2082c51900420d6a067d3c91f5902ee26a82a10d8607a438f81c310c6219c3419177055a21fc067886b01760abc250860d053e1c8c0e384ef09da13c41658f4d04b61ce40a5885f10c2203c3ea9279140a280450389cb03aa041442684b71875218e15086c303d21c7c0e182ab10fe2e5c067886309da0a7c265871910d60ac43c78f4c90ff033c14f84ed10ef279c2688ab090eb070c0da813e90cf219c05d84ad1769219e15087110e3e4992150c4d50c8a13b4067829f0e2206d410783411e9a0a841078559036a070c278813f0092219c436c9b117590a86150863109a90a8610780cf09aa218c0e381c3036a06f4315886b01760adc2568be48177033c14f84ed0175033e1ae80cf09aa40f41ae8c0108f611b45b08c33025a2cf415083931779135638887190996218c26a86f290c70a7c431886d24a1218e26684ed09b6136450844d5853e21d4431841310ee135427684f109b6280a43bc4ed09e213345014863910221dc91a887f08fa218a43fcb63186211ec43f488188c61184618887f8796303a43bcc39185611e41e58c0090eb0a7c436859b24a121b614f84ed09ba48b2435c29f09da2a2c26889d890cf13c42ac842e90c72d8c23c835d16b9191633f905c854348d482e867f06ba30e423c8c00853f0a7c32284ed09b21334431886705420c6c18a8af090cf13bc276831b1639218e18d8a988543191418d829f0946133426c864505e613b415090c308560abc40e8feb10c60ac455d486389e213b4582872303861c7c1558fef03d22f9c52b42a1838e104481182a0853f191426584ef036a13b414f8b09204e0c5418d8acb15162b7c58a81d523662ac427684ef161213c457d871f18461cfc0ea81f507be293a14fc64505e6132c0e381c30e2213bc0da81bd0e3e133c4318b0f010e409c18a819715a22a4457286ab03aa1cfc14f8ab710ce0abc15b82a91636497c348910909420a8496a486795ca13bc5878a910e7e1aac0ea829f156e070c38f8bff0f961f047cc825d0d0e0aa2431c31b0c891a1e107843e8c8b132c0da81bd010e066a150c4f1054213342678b01083626f2150c4ed09e20ccc20d82a0866726dc26c89be853f1914158825f053e0cca013c025004e1a1a428c6490c8e1c742d591ac8c37139c30d85e90aaa16aa426c64523f1211e9ac931c908b45dc1648f688c5317cc28d86c90ac218a44288f8d0186302241ac28b20f51106065846908811f1e7e691168ba31f44424872f0b4a10943e385d0905b2cac02248178d6246a2409c64b0d2120260e980ae8ff71cec2e847f581161e023e6c6810c611db60e9808b0e7616943fd87f30eda207442280b126c60e6c2e847c997ee3e0c8ef47c783a6022c3e988250ed64d8c1cd80b08f87070c0e3803e8f6b12d409c47a789ca054c3d3403b80762dca3d6c73b21ad1ea62fc81968f4f076484747a583ae411c0ca40a1814200523cbc4ed09c63e8482887288f07074c96244bd828e073c25e4781884a074c849477b8b8e37d229bc5370a6a1d6601f80148eab286c53a8a61241e29e23a5c71d0e1e1a3a380c53926a9012e3c58b750e9e0914025435986b2040a008c01127d11bfe00893f08dab00449fb46cf8022505a354c011227d088e00882228d4f00449dd46a580224e4a351c011271d1a7600893b282b700440ad463d80224ed230dc011274917e6008910a8beb00448a645df80224c922ebc01126dd173e008934a8b77004489145b580224dfa2d5c0111eb1169e00892ee8b030044955456d80224b222b1c011151d152e00885b48a5f004486045138022466a288c0111b2d143e00890a48a1700442dd44f98022205a017c011005d139e008905a89a7004443544bb80221e920cfc011033d12e60088fe2821f004408744b580223dd2253c0111eed00560088014891b0044289448b8d8e13fa244c62109b21b4a16fc2df07c1120e0e8833686c31ccc1b044398b4a220221bc32f097110d627785f8886707547eb442d813e497213cc4a504f110ae39f92b48853074496e441582ae4d7a204c73f15e90fbe008907687db073c83343eb855e4c62136c65104d90f7e2528952875317f476c43a7899e1f1a1d2c2f513fd0e0639c925885bf0f9c27283b885bb14742c042b98e760ae210cc2dd04320b7a14ec01f2395076e0ed91588433086414e4367821a4d821b1c4dd057d004e0e8873d00250d8617c934486b32024831435788423f52063c0c723250d4e2478a7e86a319bc33d8728869f175c2ef9370869b195c4394343884a263a19fc71d0e1e1a3219ec6490a850cc639987cd06610c8e297875486434c8c77b431985fe2a02186c7470bc9052600881bf013a02840a4813a86170c2c181830114190c2e548830513b104060808c9d070e3aea080c37d06f6329a009cb4325b90046080801300221ea496c42b983a6109489e41a7870e3a320d1c2cd2709004e009842903460044009834d069e)) (q (ReplayFast.packedGroup 6 0x1232484c4191359241e6bf8d5b07263162482c741102d240e68986611a2123e637580cc91ef2c6c26e8a0a91e3136450a48ef8e020dc2476c8ed1ab2315c1be8d6291db23b41c9837b18a923b662983871a9d195632a865109191ba60ad84c68ae715cc066467da29e4122338c6710cfa033236fc6df0dd2033233bc6770d120332473c4930199237e2fa86f891b3322c73e837d1cfd235e6238d0906fa342a465c05f0149198e46588d71dae198c76748d78cc2199476848d58e261c942f248d391a63aec1c18eb291a70de41c78ec491a3339487b8cb906f6331a075cc5f11a203ac63048d186f60df463148cf891e0dba466c5d70d1d22ee08e8129017d040608088bb1d65232e7458e870cbe3a0a464d00f1fbd231e3a591ac854707a45b284bb054615a424648c58e821bd2209c4131345230e0dc81b10331230638a870b0d1d22fe22484ea917b0d0c54648bb9d8a0e4c64f48b983ae3e22137c26f091922ce2eb81c8915f1b8c2f148ad8bc61232455c493084e0db2453c4f905dd22960988121017d228e2aa85db05c21232450c5f9017d227e06b8014913b1b1c3668e00913740648fb48998d4a21fa3bac4b50ee9225e15a8044912b056c262489388422672448c70d0e3a17a2447c16b0d9a2782446c5ff0d4e2062445c0ab055614cc2ad41158c960452444c4ad0089221e1a3834b1c312216032806109dd220e25d82749103104c20f8a8490ff15cc1dc47ef8ac21fba43ac4211d3d1d860298169003a01d43b080028b971a94263448b8a361b1c2e5848a876f056c1db806890db05640aa801490d7129453c48678b4a4b82431c41f08552186210826090bf06c4894485d8656042c05f424f8e8e093a418c09d012610ba407c22b02b2447a05dc4df01750ab613f82ac807300e401a80be8f9b17c422047c3854a045c22947b18c9612bc348474f8e9e1ec46ba84791aa51ec623084631ab91d3e6b88d7c8e53479c1638fb280c7018c05f47278d420bfc859472385a204f238fce551c220e4c1bd8c7b209a388201dd3350c59008e011803a8e03008c380434f80460d3a1a8c02306a11c6601193788ad3008c2b4445580461152388c023282500460118010834b008c0d2458580461612361c02324291a5e01193ac8d0f008c971467580464dca322c02316d9180601192a68b9f008c2e745ed804618022f1c02326e1162601193568a07008c6db44f380464df2278c02317e513be0118fae89db008c5e844d580461a5a25dc02321b9121e011918281bb008c06e402f804600ba170c02305c1117e011885c887f008c81d429f804619d20e4c0230975071e0118fa0837b008c7e841b580461622093c023024d052e01185ec81a7008c06940cd80461ca205fc023039102ee396924280e3075c5c4813a804f008c01d83708047009c05d8022804f1c9c0108071017e009c27784ed09e20ddc1c583892462305c5de8645183e11fc7d68b550fc22f343bc8fd324023052038c0bb019a01c427884ef017e48c439380270e221c7c5ad8bbd00420dec82e81350d1e40f460a846901962d4c36140cd838e01c205dc211017d01c65da829f00e22ef41c7872680e31c9c05f80bb177213c48308c13019a06d45a883bb079e304460e805300e2300a066c72706aa052c22d81bc80e31c9c28e801f09e21f843ed8765107601c40668fba87830c147ec429f86f21c9a0e3c12d017d070e2528b0c837b40f460a41b581760f445dc4147828e50020a5c45f0296303c5b1845b246a30e20a5c45f08e611742818b5c81ff196c5a78626818317cc14a88311f26331205fc14b017e071c0e181b50e3e04fc82e80ff037a03020a5c14b177a191405f8874829702fc2a2843f208902fe10780bf090e2ef205fcb9f041e0a7a037c5f10781009e26a8027041a2cc2013c02709aa1a1c0e181b5008204e2013c4d5004e01bc5de4027804e08f4279802704761c8c38885450bc6071c0da80bf029513ce279854509aa1c8c38885e5026a06f2279c0bb079e2ee20dec0bb1772071c0da84f1203610ba037c4ef0d1612c2013c4f30f62009c81e924517ad009e2798b9309aa083c26a820d0e3206f401382ef0f6202ec5dc806f07ae0f54121406f977a01bc5a28393181d01be26a871f0bfe01ba013cb9b04621f0c5a484d5041a009c59846c38a323302013c6c30046493c0138ba700a60d2400e81e31762032c3a7875d275d1f0e3d88bc509aa17fc3e6406f80de308c13947b18f620a345cd44d589aa2e5a279c1c3036a1f0c140880f0046084409f87c30502135414184f30c8a008a279cb6309e610fa407c20f00451f0e26a81c3036a1ec407382850f862f6c5fc820d24ae04e23e1c7b10f8613541428bf109aa08ec5a6801d01762ee481e8be30de213b4275816106ba08f45ee822f17da11a43f58b7e8f8708343d880e701762ee40e181b50f860a145e247c3a41a04e23d8cb5b09aa1a1c5cb44f3841e2fc226ac0bb177213543d884f3172617fc3e18b5b050e4f945cd47c3840a2112279c4d501762ee413e827b16b613cc5cd44d58f62203c0f484d5178a09fc14487c3172602ec9138bb88f870abc38f81c30556084438c81bd178e035c8af82ef044a00549d387c289ab0abc0e184d50f61203e3d880bb1772203c145827f0512217c1028b69244e2daa42fc20516ad) (q (ReplayFast.packedGroup 6 0x340c1c98c4485bb0b744134c119bb630446334c13a54a4b044b74c11871a3782607d12d24992ffe6ed8deb19e62ffc6cd41a79d2e069c6464c098be63972602c2851cb9300600f921097ff007c5fec56124212d6e141828d1a752ade8f88ab7209119f68f9867c85bb3ed416e4919923212343518b5a97f317b42274aa3954622225afc22709190de61bc8b5f19192fce213875a97e316cc3544bed875e13aa245ce891d023a142458e8a8eb300fc5f680690ada1d625f6c2290029122e231848a8cbf4b2c32f4b8f9b762e3a5f3c4ad08420ad41304be583624262407c535126516a62d4880e89db13b42464b8f822e0db45c7853d05552f8e325837297bb3cec5ee8cdf071632ca5eec399071a3c025edd14309192f5e1ae83e08cb30334380865897a319541534bcf8a32147475845718ae215d40e346138c2620aa5e3c6790cda07242f1863286f30e441bc8c8e95ab169485a4a0ba33a3f349cd49e985f60c1c56a49b589b61364505465f978e2b1c17f8af686170c2c4f48a768837106c32f8ae505fe2b0220dc65f060a0bdc56844198836106421289b4979b1b2461f4bc7a59627f25b4c1b716d1062e0c58181017d2f160ad84c8960f055448541898b8e34da0bfc18902fe02fa4e0c71d1281106e4e0841b160d2d4e00a891f81b62d4a48dc5af0a851d3e48d874f08fa247a5dec7210e261a3a5cdcb9b1d2521fe36d86b110fe0f925dccd2708c234ba5dacd351cae0a146e94a859ece17fc06f80db150a09ca5d8c56f07712eb66918ded050a370a4b3c7eb1b35257e4af89668ae749cc2f1456f8ade15ca5d3ca09084a25c20edc31503b52e861468e56970b21fc5c284f296db2db4010801f19d1226e2b0889a83b30764a01456b8ad6182a4afcba112be381a5d0c389173f0e3c71b4b9b97363a5c1bc8ea297370e0c1c78e8c972f1d0437b4b8188fe2e025c9cd2d08fa38ea5bfc0331f512dce5b991f096ef1c7438b860b0a952dd67008d2508fe37ba5b9d39b249911ce6f68d2308fe376a237d35b08de382c23c8e4688df11cc2378e0c8cbf27b450682f913e90fae1f592d71bd2197c6f64b6d99ee007469345bb8caa16ea5b5d1cb00ea014c6d14b69835e06525b1c559118d030614580c0906b11ac41a44bd89a212f25b0c4df244518a6141862889131cc42444149836205222e7c1d70b9d219e21188668edb10943b647eb803e1faa57ac60715e9203e0e78fc88137026c4074b43883a42f2216c1090859105635a8414887f07a421f40b382a202ca02ac1e500a9185639a861495f70bf48534ad9a5f24bc2137c15504dd2abe0eb904f0ee9031e21080c686ef0ddc6f04aa58bfe2bea551cb4306020c1c2568af6900347b4400938695431cdc3988af6821f043c154491f88ca247c77e49e995ca0c1c4fa49539542254c15889e9156a2abc8328aa292a72b644a98ac720ca2b8a550c2b705662a844a98aa520ca2a9a5afc3851d192d7674a8ea106fa32525adc5ed09352d5e117928496ab089417846cf8ab2165c367426f84de0bba5a9c0df017d148e00781590a452d463a3868e957704348ad872115752d366f4838b1bb52d26138844b04e509be113826f05d90c6618c8a68968b0e949f34b43895a4a3c4fe4b3f8a1a15d44f280cc967b129c24d4b318462402c319495589ce255248dd053123641b43a741c3895212b40e149178e62245c27d48d58c961a52367c74311aa468c36788c708be1bfa593cdbb0a6a045c1b64915922a033258fc7470d9d2c7685f8f98961f476c1384b0d851a384a584c7430df12c161e384c495f717f40724af585ca09ca578c8d90d923a9a1bbcddb06ee3772576c5e30c61253e38b86f88d3f1c544a7443f96ca10fa198c6190d3e0cc2575cd9f0726317256dd3211e992ab6177815511060baa13ccadb155a2bac13c8a4495972b2c7274ae7873631b2565cc77070e387255dc67526f6123255bc64f03792a6e3298542951f11347cb4a85865202fa52bc6ff0de928462579100941713345084a05992228141cc838d1d2d2816646838b192d20d600c8834868f12d400a80d302750c8e0298347064527fe6f7839118d11a363a3868d0e421d1c346938b13fd280e75e8ca907263b524ffc7150b1127ce1c98c7a93df37f463483931bdd27962998658937f2e745978393177526de6818cf706f633e24b3ce490716382a4b2cd35184a34a24b1cb9d06fa2e824b0c5190a2a38424afc3951c1d25760ef8b7092b7195488249598d463b22067c47f019d255e39b9057232125562bc848c89f313e4178495393fa275c15989e492a31c7438786908d771adc35d86a6923314d49bd41bd865203340de8918929f15e435149418e2a25024a6ce9919320df475249479d1e198477a4945892203923e6d09f0f99250e83c868f0c9a07fa4a0c5790ca924fe3a185e4869f0d3c319493d9f6629fa49dc3b30f2124e60d981c5017124d62f1862e9267008c1b94931801e0292497c1d9032d24b621f850291f31b8447c49219242312c1c98d14924f008c1b74925891e4402491c109007d24866868d11070e312248fc47b0e9d246e3a7847f20a515ae2b589198d6e123248ad14f0ca61232489c63f05664662488c7dd02091e0e0e987830e062f3a487c44b09610cce19984cd099e26f2486c6ff0e95242e87e82f10d76) (ReplayFast.packedGroup 6 0x8bc29985dd02220a940de84b1010e045c07d8bf1023a25742ec85e1082215142aa8ab707ca05f417282e122be132c88a899d03a6128427b882110b6075c27284e90c6a0e045ce843512c62cba21ac48f173210d413d828917a910d65df8b4717862f345d74381a22a26742ed8455093e18dc55c83a5008a15d44ab920715020e0453343a584f60a246eb437995ee2bec56342e5837a14cc08882a5096203ec5f885e10bb2155455b81bd0a66177408882a50962021c2aa817d023a03ec0eb85c109d218d4974848f11462e7459a8beb17c22f7c97e8bee854b300408841bd8222075c8ff8fe5200a203c0e18e1a822306f4088858f0549097e39f8146822306f4299895d074a097c7be82e5047612c47be85550bba176407e80d501ae242c18e85f502221a7c1f289552006182a172c5dd048612c408e85dd0bb2109c1df8c2d0d3e127a12fc53312ba0de41d281bd23fe4014172843509160bcc88a899d0aaa17742ec85e10822151408689190a1a3db427c831d0bea117c2bc863707460eec7e1860d238e255c7cb804525aa097a21ac4350917186c70d44358bba090c2ec865085cb17742ec85e10916129425680450b1a15542ee85d90bc2043421a425f95562b1c12f82e489171554170848b15da237a1bcc6590962379432c85330c360de232cc3a5037a14cc2aa895d0bba17642f086591efa03f406a80d712160c742fa865f0223199c246811107ee112a333c5dd0a1a18c41dd8fc28cbf15544aa869f183e182a21ac9190a1a3db427c831d0bea117c2bc83bb086a414232cc1bd0a6617742ec82430cb237947be8427077e30b434f8ec88cb3177412185d9094219463288f7d20250e961d284b10a6625742ee83a5045e15542ec85e123fe40145f28b3f05c23dcc246822d0bc6002c46f83731c362a8c4ff4603896237921d2c533045e08c40de85550bba17642f08f7d01fa003c06a83a50c0619f455b912d1131180e21383e5183a46da245c9ff095a197a1d2c5550bba178446f8631084e112a0dec13d15d206f2172c9fd15de2b1c2688b1d22f508a639b90550e6e199a0dec2290a6625742f085d90bba155411d83a5037a0c742fa813d23a603345768fc3045e12c41dd869e837b08bc8e990470b820b4c18881bd09f20b9449a86031f9a12344aa855d07761d3c2454575808a29dc15a8a6289172db45eb43a58a6608a411791d3208e04f44ae85dd0bb20e944398b2707ee25021d2c5550bb217841d2831d0bea22ac06643a5837a13e438a84930c061962114c13d15d2122c29985e10bb204f48e982290962043433a42298a6617744ae85e10bb204f48e98aed222a155446f904705c2122c38c83a510be3dcc24688e7048608a42bb8575167e12d43ac89450199239e035899d11be12842088ab92386197c21b81cb240a4adc411808b21451b46368828b04fe34f2368cbf31a9919461df869e874b236421b894d15e22b241d28a80891714cc2f085d90aaa411c17091d315da217c7b9848b054a045c439865104ee00348dd448b827a17742f085d9208e0b8446f91d312ba1c6424588e7091a2f6c2f085d90bda1c64250806b0c36453c35a86d091cf17742ec85e112a6090c2ba88e7167d254e2f085d90e32177446f84a100d6186c249848f019a1a94368c4eb0e9e106c21386d112a60a2c5f9c27d1ccd1b460228a8b0da22762245c13d0bc2176482382e123a6122a5edc243045a002c5f9448b92ba17742ec85e10c36237c2e08493091e03346a286a5083613ac6a1848a85c30b845af8bda985b21ec3ad4c279c1a31dc1be8e1c9803411c8e9885f117212c409e4bd7a5ce48447068cf71a4e367c0b4879895d3045c2584ab998d237bc1be8df091bf12e437a48918192033a30dc427272d163655c82b115d114ce30d855525f62b6461684950a6604a42c680fb114616640bd88909147008c05f8027013a0052448c0fb15b204a461692fb0486176c0be83e68bb7008c05f805f0029163629985550c3630b456c92fb0b3204a424a858d037213c22c6c0bf004e100c5eb453392ba14cc2aa861b18222b6497d8495222a26742e0904710be40e42c6823d045e108467e8d2d1c0e38e46d283e70ac2400c600847f1c7516367b98c2d15b24bec88a899d0aaa237c44885d50bb6165c2c685ab114612ec2108c26912344544ce93271122090c033857720924a4440a85ff084233f46968e3b1c6232f471c4c2d973a2eac1c68b2e91bf37d4634838d1bdd229e67a8df5015231a230dc087114e25746088533222a267411f93270476155497d8c2d0e863e7430d88df272e112c8e24c2d884230ac8af8c26985709bc07e4c279bea36246e5843704f60a5453048a7982214cc118823b0aaa411c453911517da217c09e895d133a08fc97d8891078e309c3a188de984f10846fa8d2d279a38d2448d1150b824e4444993971c7234b47038e25091e008491484691c6100fe25a803e8a6721cc32885330b56224232ac65510e5309689c84fe984710846094bed80f612d481c443d89b610f2031c05f00c52f6e1708bda840f0f9c5f683e083c301f425a41a7834e078410342dd88f21b1c16e4c1f972a2bb221ac4350c612f8e210898a921b19245f144d589aa16be2d685af121906860d08198983b1a9444c925a982f38046ff86c71bf502460e98090982b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11a46f74b45822e0b2425846bd8d7a2d125b3c6b123d52d7626d83ec968b41648ce4aa38bfe2a8a5a0cedb16823c3428d8f0a9683145428b8f0e967f31a41c98dfc966b34d41c98c4e920f241c1468e589653146c5944389871246ec5c64b31928a46ec63a407980f212d24ffc9ff1bf12af615882b71579225e44b8a64964f043409d4b21a7c60db258ec2bf10d61d52586c2af108d01ce60187e10eca485c03981671a5523465868d2681d72484476801d01d5226e46883790a362c72075c0eb1242226c4684b1d91a224848a880ea870b31e41c28e1e963706fc07280a096273afc73082851a952c3e0dc90aa83eb07d48964af190ca29da498ca67221e2a52441c93111052bbe23c84611c892bb602c80a4956f2adc32a4ae98b3202e2567c43f03fd2b2614a93b084df003c137822c8a871c342a14ac787d626ac0224ab78546256a55ace3f08ce394a547c251119516462c888b28aeb0f3c1de84c2878b0f142b642e185c213aa299c5330ae90da60ab8a8e83b316e41b4408181020762025c1e30095086638182188f2f1d043cb469f8e3a1a7a52bc23b1661211e423918e942b1d0452b49b5936a48ba484c26d03fa1b52362c6c5084a2422507cab5142a133c507433b86760ce438791a4956b13742688b20955709845714aa384ea09cc06f902895370b1499f42e58e1a0b92536c1d31315289e0e992249357289c4d54947928e3bc2525cc9b191a119c64946d18da2350a524c27504de09ca331c3190cc60112518cdd91bda0a0c6e14a27944e34e41438e00944f0a241458d24935737646f6828d1a4525d64d592bd13420bdc4ba4069829e01a24fecdab10ae38aa4f8cb931c6927a671f8d3308d6394a2b5c56b0da9172e91981530b95258e1ae80b884a707dc129495f89b2200a297c1f70a5d193e327901292bb37c41c28c6884cf375c7228db104ce38ba469cda91bf238a46e782671c791536469854d1d6d255e711837b1cad255620f8421132524c619482708443088412a40b9841a02e22eec95f0bb922c622e88b0924f2e745d9838f17751a5e29c91e08bbb38cc5cf8e06859f1a5c0ca42399c464d4c63e40b9841e17748c78c7501721a0c4df81dd059e048c09784af0b36228c0dc900f252e08e412083db1261228e5b389268c5b305467b40b998ea04bc09185dd247e0f4c0ee923f18ea463c49c900f0172008c5b3859b079e0ef4941836f11ee24bc284848f0c5a228c7e084c3245e431c268854f1621254e32891e6928b386c4a2839126ed251663583851c0525061bd8c828bbb08f42ee46059d7e3b1c1be8caa8bbb083c30243998bba0e641c5838d19cd24c618589ee922b4d4404f80a306dd242e26990fd04a9181691f83cf0c0a43a40978c748c0b48fc16882cb0c0923de9968e4e8c0b08cc2cd86050b260f3c47b874d18ea463c776893513de04bc18548f791fa10bc3288b6e86b3289c5188a4b06b22922351c6a322b51f1e3e3827291e3017c371c0370149180636c86e30c01239e670846719ad00fe01f801484ab0fbc12a425384a614ba17ec9e9142a0bf44f848ab839e13f2451c8f709b623c2334c7370cd1226643d84f1126203f243ecfed04b520ce7048e1308c638323d2d2c708ca4cba3acc07b00291c8603d81d70a1e1ed233aca7f1f4e479a333ca1d05ea28ca32fca7715820bec4fa45cba06a48cc28485ca8cb3430c53b465191fa36ec269933104a90c2e185831909161d3a31bc2c703fd18163028b988c3706c40ca445988b23822305c25709a6095438e871707de035c9664447a0261c8422346078a26441a1c4cbdd0712181c1c7839b195d181e1c48ef107223342302c32706520c621ccccbb07323c3218cc319238610dc5a24319886e0c648e145f58a9e4d922f0c5a51065028604e80a08bbb3d0477a839319a9150e38785428947128c53c8a6d05f22a521b4c369153510565ce8bb307220e3c5a044058e322d242028b0e872f061c09c4395882a09c21c4c39707120e5465b4187830e05f405f458da2be3db43039180894f123c5fc449f8d6250520afc4a702be005424f8037017d15d654884cf151515569a38ae505ea2b42299c4cd09b22a62223c10d09361c34223448ba456182417582e90c0a3c620b8c3bd02e111563598718888f1c5438e8914861b1824915887c85cb1c5438e87211229044608882e5061a4fcc2d88a11231d0c362cc830c886b2fb43d2430d85ca0c3408843a785160de21c0d3051df635cc2338d5886f345fc7958ee3070e3c32172c55902210b8635284c88223044410a42a5854a15d415b82b115690b7695d8af6854b15d455382b315c506f65e78f84822306f425081110a6625742ee85d90bc2151415280fb023a12c408b808705c2090c179817b03220c3c18d855505ba445431a8411084e0f941d18379173a0e041728bc308f22eda1c0cc19088e12321bcc3a3133a18d40eb8f891146018433a8899091a033460c863705ca0e041d3861f25aa0de21d3ce5312ae13642668b20870301144ab92d5240e2a02172c57505ca50141598aa685cb2c6c5718b13074e2b3a16ec111054a14cc2ee81bd0962021c1708243063618d42aa819102f6047407d81d70bb217842e082dd114619d47538bff16ba123423c84631832115474842dd973a2cd45be8beb17d22fbc2b082dc85c3) (ReplayFast.packedGroup 6 0x15aa20ac7250e2608fc20a85e50bd20f342b54415882a083c108892780e647fa20ac41506ba232e0968926882b2d940f48215025e0d7420a485da3ea08b2390d39b063213940ce4655808a299c15a8a808c9f0ca40d681b902a213c2300c48d0b1b07f432a44eda4be163c01c91768877007c21d40f7804203da243c4ed0c010b7e16f847b08ea391a16fcd3108da34ca115cdc71a4e0a14709403983ae00e416f822b0276110e0eb894c845700e4115811f08861c42115c2df007208aa167c2bf134908ae9d0810903ae1c84a01403985a200e2033cfbb00a6473201cc32902a2019c277803903ae0b7c07d802f00b20c3c7b0406780ce0b7c7b1830f0415019e0eb832902a20b7c07d8225005f00bc2d3403981f60b7c0a8832903ae064401c820b0b1a0bb47e68f6904ea193c3498951045621740508487101e0424033840e8457063c0c880fb02a20ca40eb83ef04560b3c2d3485d8322082c0eb885d090e089425a485d80922f9402f802c8b1b0ca438b901706ca1adc22e420b82a21634174403981f60b7c0a8832903ae01241648f6310ba00e41f780a11196082c80b91808a4324548be42df83ae0b7c290894e927338dc638892f872624861ae8e068a430b7c221c30f22d10b7e49081510652075c08e80fb11760284496818f0886018c113823306ba0b7a221c92d031e24840a8832911760c3c09781d7230214842c682c90072143c03086bb11820d7422183e0924305441948939124224ba4a7c487129b0784a01493982a20ca40eb8049125e04b409780fb11760fbc2178559042a10bc2ac874702a20ca401c8a8f128645548088632925f24b41e881d7280524b60eb9026924303ec383425d84ba41d2033d1f300ce2d4a483c86d205113862f884e091bf06c40df813a91b30d742b546b5879e090a32bc65b0c61114614580ce854f195c15341b58a6a03648df848f08a21ad49cb83fd0369235e0288f7f0ebe20ec80e807505fe2fda468c06511490e6e1cd8ce719760e3c670439b87360e441c98f5287373c341cd8f02833f03341a889df033d23264ef8631033e17f459e48c596b6396c6a446af8d5e449a457c099127d22b63a0855711bd228e14a8a5e846b1c3411a489d94d229b453d8b0314f114fe18d853e8ad7083c2b5489b8c92292243fc62b0d3920f62ef932890674cec456481b8df61be499d84b88d5b1bcc37a86af0d5a1a9a14ed0e705391e9e4198aef15691d6e6f58cf312ce376a383c0a111751bd646086f28db31a0c8bb45d5a396439c5fb458ba25a10ba276c7430db2162c2ea88af09d901be1a5806e8cfb379c6918cf31bb6370c40d8dec8ca70a9c2ff848c8c4712a457d4607a5a210e2226c44d11291816387894e8aeb3dec0564573808e40122b5c2050422044229fc4e9033900b601680a48a3706e458d4513a612384222ace1318fa0e4c72b444b8e1a284a200c9f31c210f663839084870b1d0404c845511890e0e1ec83d70df507ce1ec930a83bb14e4200414b870a0e0c57340e58d96227472c40959ca21b247294083966a349a040c52b03e501ce33f933c809301240398083127201cc0418080812705ec0a54081809201cc78b8093012a143c03980491e2e0204107885e8103012404040bd826a1772040c073010602f40728073010203ec2898f16810307749878073119201cc2258081095e01cc0ee812324d201cc0ee818111460f248c7408183ba020493540998e1e1c5c37a408180e6232416581dd00e6445404091090636403c04a80990e9a24bc3d383c9161a009c80088ee8897217c78b40e5810601ca03cc35d0bb901ce02480e500e6077409f80790895124634986950c65117631986db038d112e07280731cbd0d66380837285c30b4c9e540eb88ba32c2072c35d041e01240398c74817303645fa40b586b2291a053c35d231d025e35988c4810b1584594407380e648e404a8093009206fc0ee82d1026e227c83a835d0132025c0e281b9222a0214053867b0cfe15cc10a8633125a166c43f40a7809201cc91c8095012606fc0ee82d1026e227c83a8f7d038a06e425788a3231a026404b8085017a10441ae80b50ce61a142ab80a7047a15d42cd856b0632236430280b904fe14cc58e40b99cc231fc1be8e62814f02141ae80a711be090c5b982e107c9029e04280bd08220d7432d9115014e0bcc11784f9063a1b040e48b371fc216fc265855d01722c7411c92e704fe146c6788d992552371a05ccea711ae253428d8587107e20f43b187df108602e4525801722a2485c6da40b98a36188c6018c08816b085446089430e822d5c1768319020101ce91c8099012e025404981bf0092077488a8073026e12c444f8f7d1f6602d410a875b2772256205ac1ff1b7614fc764407380924a4c02484b101720f241078073091e463a039c049247206e40df82cb058a02d425880b901320f241e7860708962f6410783bb0996104409782af01ca2d243e384eb0622029c4f78b6d0c5a3f04578890700e6234205cc20f2472026488a84b1016a0b14165812f012607140df81b90092029c1ae86070172112c1f28bd916fa226c3a680eb092211245d840eb896203947648b490e2a1c7432982d30cfa03aa44dc35d014e1b0437d822f11da248400e889a96fb06fc0dc9283091e141c07283b9233a2d225b7cd251bee)) (q (ReplayFast.packedGroup 6 0xe3c02081c1172a2d9419583270366482c5c8827d052a06545308049018e261a0d9c1c1172a01d42a281b31785070610680750a8a26fa0ddc63f0cd106ce5de8564832b2d94195832d0381058e17d899e81530124217407582c602a45dd8b79065a0ca48f88ba517322e745b28195038a2d1c00f80530366058403a875d0eca030c7c788412412083c1198b91172a2efc14a827b0abe4e0c7c5938709662f0c8048bae8367083c5cc819516ca2e549048b4b17210656108820f23a5058e0548329036606ec193816303da2e645df823f032a166c18c41ed815248245b2832906562eec5cc8b91041e0b545648b9482c7085c054857b02c60714121416382c6083c5dd41c1852a09f450b4163838206cc25b8bba81ef011c00a40a98e4a2d645dd82f316ca07a419586250092058c07b8b91041e2e54108827d052a2cbc088871b0152261a07bcb9d06520c9c8ec920b175e07b45e180cb0a3e3eb43ee88430f2a03dc8dc92fe8f2b0a2c1078b9482c718945ac8b9d047a2efc0b1879523b2491c5d7479597222d64312816316ca0704195820f172a09f414a89d3042240e214ec51d053a3ee2392cbbb24122e4402482f3173a2d941958327041e08445ca856b165e0a541c6879514c21c944c34795977648245c8820f172a08442b5827f124e2f0a3c6c47f01811ca6024899c8e4b074438dc32b065a0c9c50b8a610c0e299238ac48f240516562ca88ae8e2708bc2bc46ff981e47c237bc631263619c2172c2e516791abe024805c8cf711a47a7464f9f2a03c22f4cb0f16ad006600e80188b6f0f9c1f284272499006600c8021189109362d2824c8b1f01244aa4567a0a22cb225cc48d097215a437c4529818a028224cc51d1f7505660ac8b54806b00d4547446d83aa0124513430b85e60c2a230c32915590ede00583b688b31ac43cb4419a5da239a0edc4e5010e076a20ac6ff26cd101e16886ce87b70b44349414b82964bd21b8c49b093214f41b8439583ae1ea21bbc42112e90dd64c8910f130d0ba6122867485b70eec37e42a39f9a1f1c88b8394854310844c64267837206c40cb42579f660a8c08b41f9807a15041b9849306e247a433d8569091a17ec2ff914f0b7a1ca2072cb77081d025660b80e5012907ce3a38942831f3714700827f1bb1017611d93d300b9060e6fd8dd105aa36aa0b7c18308b2382a02ec05d025e0834107807b86ba31d202ec08700f6017420c858f01fa21ec00780d902de07cc0c781f927ba19fc10a835d269907e699d863103fe4cd410a41f384da41d4318418f86ba05bc04380fd001e01ec06c81f310f62cc20c1c46108da38f20b7c08701fa035402e81c5025a0494108835d09de22647af83ff0bb9050628e87ee80f7021c11d823100f610541748e011bb2371413f8d9d083201ac07380fd01b237dc0a0846708c63fc41eb8dfa828329ac4c78a77151a276416d873d268a07440b7407b882a08c411d82e904760e9411f807b14d629dc17c82f7152227640c786fa80f708ec1d2805d046208fc0a08daf1cb237542f4807b05aa0a8453986cb1ca1050611d83a5046208fc0a08db11bae0b540c186fb078e0a841334183863229cc0c786cd1ca5050611d83a500ba193c03dc419046208fc11d81c50df64ac40c783d7078e0a841ed88b111a60f4409681291132101c8f38215115a4c5a02ec23111fa091411d807b0c16088c269825500ba17f428480d503060ee40fc8d9d1be636140a087950f1a47243288df083f301ec11884d30a12242c20c823f047607e42b3864e83f3095406a84d30a12182c2fe818304ae16742f7805d1216211454f88fd0c6a1b0430284cb031e0f5c4fd83d10ca2221c1bb899d247a109448e8bfb1b661c4a03dc231083208fc11d8205040607e447e807b01fa163c06c8b070a524f741ba8567063231a46fe83871be1159e0e284b9078628541e385b70d5d14a603d80fd01aa07e406c81830b1e2c1c54f858f0dee1b0407e80d9001e23f4328856713f614a46e98c65070e3722294c88703ce1c54392871b0a521c4a38dcde90e3636b2392cdeb1b5e1c6e13d82d5008a470452f47138a2a1c4a294c5290a8e377413d80448e2b17bc2f985f70c623912389cfbd206215742af83b91b45159e4438dc51bfe36746fe8df71be2079c2b085150acd1bde18c86351bb2371470082a504fe481c32a41838d4a2c14264407b838a05e40c1807b0a1e008c216464f810e0c62174c64f05d117a6721846708c638441eb8e50874b0e945184419847e08ec11884150832236404385e7079a0f4421393c326520bac5848319234644140e28629024a080c2f44629842a254c080441984761054118823f041e179c04383d1079a10622f4cf8711311066095820f025e4ca4175908d16120c646514415810e163a1edc9c122090f0e8a9860503910ae638687150e3a067a0f9d3dd119107b65e18467175d071611d81f3038a2e7420a81ed1786119c5d782a1831e3df20f6c1f300d607140f6823105422e445cc8b790c520f6c5df42a1882a2f0a0f9c06b038a07b45ce82a1082a08c411d80490e261c6c37b8329065a2f0c5c88bb716f22e6423c86cb05aa18a44d08ad3057228e20e2c049054210541e18bc306aa1c6c39281c50e2607cc1e683d718362eac3c88bb70d8e1062150c7250e26475c39287130542) (ReplayFast.packedGroup 6 0x13b407e42db85b610ba147c37d1a5107ce45c825080ff15d4902402d892e17f48f7402791b20f34013802d047e1d1c2f2833f118e04d48c7402d85a2446411f8b1f0e8e17942d683d12652105404383cd046200b410a81f30476295c0fd83190c5100b6013911500fe08fc58f83d126521d1c2f285ad082a468c910836722320a3c04383bf084e00b4023812d026222941d481f30dd216040f683b906320c746928e651d0a3b0c6c98ecd04fa1d2214fc5ff0c6507ce11f828f03e62c7c31b41f380fe08fc14781f30d6e2c7c0ff826d0c65045616f8d2708e2382a013c23f0e8e109c14f80270d1628442f24027877e0f3401383cd084e36ec08a86b70e8e23bc319429f884e36ec1e6811120c248c4257922127fe044208ac68120c20442013c4271b761d1c34685530bb241849cb8027022a0444465829f0d724d72477c5e30bfa16c496f48e7818a03da468c2a50c6a4282013c1b7035e06fc468802691cb3f0415248d387f600b2468c427272115ae2b580728dcf152c0164269801e09a4116436986221bbc1ae823b0bfe45dc37386dd11a213cc2a586f106d20f92468c31123a10da637886e70bfe09dca0c8368918705a46964369801e2e141b4487f9ef64d8a430c3fd06d92176821904111860daa3d2c6e70dba0332356cfe107c914fe043853e89db166c0eb835d063613a404390e9255a409c12183e501f614bc8f842a983ae065c5c481b906d6411a128c7410d5904e65c481d70272065c0dc836a830b0fdc8c74093830a024a0d8c39318c902ce085872480bf1e945dc92c6806b0ae427681bf06ba04bc154812d006a21ec07e800f0486017c10a811100e5017e0dc825103fe217481993be806b04b402484ed025e03ec05980a107de06fc0d8824300be33343f78035228a277c2c282148f6b0dc41b746b7847e1d1c43f44c7927a254a02dd005098d016602c805b1149199e247923107fe1ada2acc0a1110d05b60b6843a89330eac7c184988433018446840558b4a022c2be857f16761e047fa8017103a3fac3e08fff049a1e648e58025236a1d7402a82188aab1a8495c447d8aaa29dc53582f9152111660eb904f0f69061e0058109030e1dd21f8c1190e490dae023872482c70ffc0198724829325bc0b1898a802711f416883f1145211f4024897d002629443a3855910a248842578a4d082e4f14523401388fa2cac024897d147a0fc4514801308660ac450e4013809225f421185c1147a11f425084a5149a0d9c9ee864b143a0ac4009886506d605242d589cb21e6134452a8a4f0e82166c34a88170b6a11622d5c10d0e490fc623e8b2b147a0fc43338a5087e311f45958a3d0e7e01244be8421059207f483a864d0ab20fc45a884a1095e17fc8c88a4d0b5620748d687f30b3a16c4523808d216d199e23e90750c9a01244be8861139600e43339407108212945264861809225f450e847d060243cc9a08c291082295452384cb09a212843a08a4f0d224364a0c447d94a612b423e82cb009225f421081df233e239418493ef143a2954519877d139511f6024897d147a218415b8a1c88c727a423e8d2f08c634e2009ca3d14a2291c009897c88fb27a4232847d1c891bde69c86611a6901d603a86f6897301d425c42b980ea0ae2017c075005d0f0e03a83c2890f01d4243488580ea22120dac0750369234603a88d080c701d4031483380ea20ca0cfc075033d0e1603a838486b301d41ac409380ea024a1cbc075072d117603a845c8b2301d42c844a780ea129a202c0750809061e03a818682bf01d40af489980ea2262465c0751231176e03a85da901f01d440748c980ea2f1a2b8c0750ae122ee03a891e831701d40c5417f80ea05fa2b7c0750add1b7e03a86de869f01d41a748b980ea23e2459c075126522c603a8934915f01d445d48a580ea2292450c07511dd19c603a86708cef01d433b488780ea22e2422c0751165009e03a802688b301d422c402380ea008a380c0750e010d4603a83508e3301d438c456980ea15a20d2c0750349161603a85848d8701d4361468780ea1a1a322c0750c8917b603a85ec8bc701d42f1458980ea1622281c0750a0513c603a84f0908701d47c444ef80ea13ba1d4c075075112ee03a84ba81bb01d406e445f80ea117a14fc075053d072603a81c8838f01d40e3412780ea049a069c07501a5033603a80cc817f01d405f4841884a4b52209c42108250ee64da84d109b6137458a4369801e277c318836907711fbe03a806304591f1e1ae93148f2f0ebc37e47958506375c1468d3f18a20e4c6a0428385020a0c69c470780ea03ec0be870687b335ec2a7841f07b11d4610083288e4b01d40eb88a08443003c110434780ea0d1a297c52f0d5100460858010878313741e0471b8b2e24fa087c269021d1ade03a848f07511ad69468a1a8cd347c41df82428c4b0eec20745e185263f322ddc1d70c7912de2fe8bd8874b089400a432d891a08b435b826e8657011c09b4329843e242a18fc31f064a28f205ec0bd247d0c9e02489b085df089c11285ba84ab0c942f041f787a21ad20f6c04710d9026e10f809b05de055400a81f704a9063e1d2818e838b38dc6f08e3b0aca34b20e0c08b101106ce029855f219106561a480530ea101d61ae8075173a06541c98b2e832b06545ac80750a8a232a0cac075173a))) (q (q (ReplayFast.packedGroup 6 0x18d40e192311bca224c4ce82a50aea031c36381d30eaa09e431084d91e4a3d4c1bd880281cb10b42e740bf81ca012407d80a111b226c405f802881cb02fc07288d901f6049c0eb88af005e210c407804917a61402084c0a10a0102fe07281d7009203ec46c842f014202fc2ac88af021213bc1ae8b3081cb13b40dc81b706d6053c0eb80e50812083c2d340e5809206e40db836b02f205ec0a9835d02fa37ec19988a702a2053c07d80e507ca090c1fc866904a61aa2072c8d9009206e40db836b02f205ec0a9817d1bf60ccc453842f01f64f4c0a7853702a2075c396855b0daa0ef409f867f095e09b42e584a104e22ddc07282050dcd10260a9815102f605f446c835d01f601cc09784a10a8a01248cf847d08121bd44aa853309ea207440887210ece227425792071ca51d9e17c8a6f131242b42bd80948e432a64539925308621e9a37ac12f00e608145a28271031d1b9e2a2887d031e255429982bf0c9d1b1e39f8aa08d7b00843a9835a8d7337f41c58dee84c70bec13140b7816e234a0e0c42503810cae084832a8caf1b9c46245398a722182087c00f021d095e16282568ca70bcc390462f82ba1af2300c2c50c01189e3a086f4872f075c1cb445d88ba18c2307c04905410ce611e83388b2f478453f811088b7108c3e888490f963fac3e9876b0e7a169429691a70ba61f5a0b7c16f1c7e391c22d8e0c81d732cc0758cba8ad74d8c56a881d0f32451a2a8c5510ad515d62ba91af145a01122baca2514360acc521456b955229f41598af28aa32af444b4501885e26c4014434f96a2165c1a743b18762103a270c365092a405a26bc5090c92124224ac557119101968b68065017d0f56307882a867f301474d42a78692036a132c3d515d1098e0a2916483fb4fcc19e41c5812a2a4203ec07d0a1d06ce21783b3081d00a61ae802881ff17fc1b48632805300a407f82110bb903fe638802925ee38ca06dc0170a2a06ca055c681006f4cec2ad40298052036c07f835d01560a9c2479233097e46f401b88ae81570d7470380ab25d500a61ae8d2d0156071471b88d9040a083c6c48de103fa00a207fc0ff04c9059606c816481ff02ac46c835d1c0e38d410782050ad637846c48e3b08f203fc13181fd1b960a5453141658bfa0cfa07fc0ab038a38dc1078de104fe135a06dc1651c7638c405580db1a5a0d747038467038a38dc10780ff0d5e33f460187d90186125426bcdcb040a23640fe4495841e378415682051b1103fe71c81651c7602ac1ae8e311c0e119c0e28e37041e378411e8df5051231c42f892fb0a3e006c29a80ff0ab5036e0b2826506ba036a232c67f11b24cec8fd42a781564bca132c0ab127105960558c7102ca24bc71b416581560d742ba92fa815704d46f0812d1a5a02ac1018164815704b40558d2c83fb378410892fb04c6381c29a821103fa156c7e68c711c76196c3428e3101b6006c28f84670be234b406b915f1eda220c16983290a1a07742df8e2507d20994313828910ae37d41178da484cb2d3c703426395b24bec44581ef8a6a12520e2ce07072631c20b2c0291b11036e7038e31042231c471d851f01b64bec07cc5350ab5036e32d868b106a3782047c35d247d02062428a7e8053372c13e82af019207a414a8029042a31c446c85010f6e0aec32d835d266500a61088e371b9600a471d878d124100a62a282af03d208540148dcb052a09f41ae8e0706f6385c1538a628053036c1018d89041a3784108835d1c0e11a471885fd27ca195c6fa8e07004238dc28c8dcb17520a54064827d0a560aec3db87bd0f761e2c0618777106e02040f7826301de1544014808f0b4a051416a816501bf1e143cf824a81b7039c06d835d2671036e1068de1042238dc1018d891b96036c71a829504fa03e406f8d891bc2372c14a80c904fa30343178bd10bde17f453382651c620d743d588011c0e1ddc26b8b3281f336246f08dcb052a09f49c280df008a1994719933b054a277c15c865281bf1d9c53140db81ce38ec4f880c0815708441068de101ce080c06d8e35009202ac0e28e3b0d261d2c46089f116560a2c36384a101f22a344c78a77152221041798b96815737842ff80ab0c61036e108820d01ce036c8bb81c481b7036c2ff8211041a080c1648275001e037c2328633202e17fc1b4889b0d2911960248633114a1b6c34d835081b7196c10182111c6e08346f08e3b0a2e0a2c1d48e31019611ac27088550eee0d74703802101e902ae71a80e70bfe11941438df5047608f41178cfd0d7238e46d2801d0f320b4c13b827301b602aa232c5ff1c6a18cc27683691bea0ea40b58e3108ca2762363c6cb0d8e37d411e8e3891730cf4318417182e2103242cc96b132e262490387268f6b16644b1472d85a2156a373c289050e34e234dc50b0dcd183e31c869b0c1e1cb441788588f2f37640b58de68ec7204427292988d771e5c21746b9918633f235bc5070ab51a3632792d518261ad491d91888c9f262c53e923b143518de5c490388c530ffc3da455b91b2156a2f2c6bb0b0914063c580c30a0245ba2ecc7630eee05a432745ad895e40ba1b1c30506c516369d58fb88b0301244de45758a6a07f212bc5070b1907f646c91fa822f045c0fe82568aa7166424bc8d90bcd11c62ef8584882b06b446e43a988a6045c7e6433f8c66) (ReplayFast.packedGroup 6 0x18e098806301ed01563bc800308ea0084621846900e20834101805480e7083410183a880e301c4010877901de0314001846908ea11fc621835500e60e6c0e08393190e039466b41c19cf23d14072c29f0bfe480c3188f67058e2352039c7790006008462180ef00e201cc06284690f7e0d5407281c10e2a07fe0ff8941191107fe1be83931ce10706642819b872639da072c29f0bfe1b6431882b91ece492426a87410cb60a4c359819f057601242a5842f140901ce234847f01ce375c0398d810726336a039c35508a6123c1bc4071842200843bc8c43000611fc46c80e706aa01c4102820f00e6375c1d48fc080e3083c53840559b9e0ea471e403b81ca23642cd803b0cda19e433f8569111a015435385fb00e2066a0acc02f027101c6038901f046e155c18e8159160e03da038c241046e00bc0eb8071078a084a0d2c9550051066e46c859b007619e433685690d4e17ec33f80e500aa22340c682370336407c18e419ba00a0bc20c6c02f0e45015646c859b007619e433685690d4e17f433f82110466402c02a821127320c649ee85570e4621ec6fc837312b905f60178aae81cb2364340848701c905ee34f89c113c905e60178070827f168c39d880c82571434135822c824f08348cf835d0406011c595822f047608349c293ef0422396409580150082395c6838d911c2636c41c78e4d025a34e409393151f8222fc258412b845e43d43878049047608349c293ef025604fc0bc842f07ee0edc92d4179827e00a449d89b0825704ac09fc83122d904ae0d9840d064e00a2093c561003a300c3f592110fb21f840b48f8d0eca086c8fb82470f010476117856c82370db41b78509271104462d2884e8213035c01780fc8203195c36840fb805e10d2079cce91a0e11fc67b40eb895e04ea072c681007502fe56283f0812708fc01385e680bb1064075405588b200be07d802f023601740be91c500aa04ac09780bf03ae099412185db02950176017809300ba01540eb804912c6409c04382010486162c8f89130812701742138055005e04ac09780bf01f6075c0248093024e066c1f78aed079a008c7794093805e015402e8599037205e40a8820106ba3dcc03ec66907c9017602a802f03ae0174813808703360f8c10081530dfe090a02ec7b5005d0156017809302f604ac09780bf03ae0154030850f0046052a02ac191031a08f4898402fa7de04fc05f80e5027e00e405f81d7005e0f6c26b93f324be41d40ff8055042a46b4023811906ba01f42878725110a20c41f0405583ae02fc09f802f09ae00e41ed925f20ea07fc02480fb042a1664023811902121c92017c13f025a012405f802f01f6075c02a874b022246b408e805d06ba0404079833307320a245024101825a04041998ca0823b04240d24111847a02fc017812d00aa0d7410a8253020203ce1bc8289034d015609f803924be41d405f84ed277e04b40eb80f300aa08540fc80a681e705ec281821480ab04fc01c81d7023a012427693cf0fde0174121402f827e00e402a80f3005e12bc27680fb00922a44540899714e6288c54a873f03aa10841ef8b0315122a640508153115d00be0798055027e00e405f81d700920f6c80b93f324be13b4017907515222a044cb8a2303aa022c1bd8a9d185210947fa85a50f022084754804110163f941c384a3126103ce09f80bf01cb03ec07293f30a5d039608e84af0811015607d80e50a5e070407984a10e62058402481110b1e4b5453b898b14da238c50d8a7d09b2015456a411181ca04fc079812d0d8200e405f80fb03ae1d1c32290750222141c9df88cc82231d1c08893cf10a21a3a088c747119a1d1c1a8835d0bc6044435f81530a0503960e0813f01e612bc08e84a10d8200e405f80fb00921d2c9e7925f277e480c83a80e5069e16c415092d50ea90d3e2c7834e81cb4d3c072434f8e2e128402485bf25aa1c1c53b8ba31139070609f80f3095e047409684a10d8200e405f834f0e964efc1ae83f90382102648a80e487f3165c8c7434f827e00e407984a1017e03ec29781c10e8e46b4428834f0bd50706360847d09b21cc4073816100920fc42c784f510463de40e082f9131629b450d864f01162b543c086c90726257a0e0ca69131228640ea81c10fae005c2b540f38d8204fc01c80bf01f6058402483db202e4fcc306925f005e41d4079852f06f60fc41fc898914323fd404585a5167620743c0879d1fd6005c3cc824a87f31cc435082f9131629b447188e114c2286c2128ff50116169459d8917103a1e042be857f1fd646d400b824b0c86190446b850487e329f417c8a6e86f716648d640f3a7e61cc407986a114d226241bd8c290dae29bc2bd91ac81e74fcc39886d310de20941bd8a77131629b48ae84fb14fa1044079437b90e21f540ea8334805f03ec0eb84cb0a66054c88d802e83ff140c2b981fe86e307540e989a885bb195416e82b1056e2afa136c0170ba904fe09f80bf04da094c10a4333809210bc383827987ee0f92129ca7f021a094a136c13f017e029a129c0fb007a36ec0508724827f04b402480bf09da011c1f881190b9e03ec050813f171e06de1ae8f5e827f022408c804101ce04fc1b88431036e3794a0484a90d8e12b44dd8aff21a106de4ce82a50aea12a436380c72322208440282dd240e1364240413f8082)) (q (ReplayFast.packedGroup 6 0x58e2cc817081c7170c07141079a6e159472c410183c60a9a071c57d07a9036600187e0814b123c91984bf115d005646c80b31ebe02cc0239119024204c42cc849701b2132c250842711b2468c2088093222a0104101929d002a088426a931c802b166446c91a30406246c00a80a50446243c24640b5808a0ad452f40a5a22a024c0528155016903662cc8497084e23648d19329012644541f28219002a080c48d80d71f0e090c052815507bd035e2cc83e50b6e113482440b391b202cc5c780c7884e4432059c553084e031c7ed853d0a12141c91893fb008e446446c8093222a166449f93290166376418c886d1f7e0e9417680d701c5031e2138fdb0a7a14242839231021a236424393fb008e446404991150b321c6c99482dd211202cc06380e3025a049406c40e391b216649948dbb27f61c6c7ed853d2462043424380e30a5e3dcc0df81b911be2d2481640e3a11223642cc93290a7a04340239119012644544788fc7114a126c7e682ed0202198a063c59903ee0252059c31d045e21b40df82f10a4609d407180a5114a0b92049c8d90126121c46c9119067e024c9fd80b30926011c2fc81d7005e010438d82dd020e36ec7ed81a1010e1424179830f045e0a941ca84d30952136427280c6820f011c017816307fe0fdc0838121096a1d64557822f00d1124e2cc9115092502ce04988d902162e3c0b1910c81270cfc023911911b2075c01785990082021c24b853f0b760e54a0191a305e6132c27283c901661284090822f04064a747c380c706ce024a063d115133a15d416e82a503a6031c9038555229502ce0eb802f11be48848ad80b30d0e234219fc8d9221a021c02385f903ae00bc0d082f3084e0d742088d23223223640b08599072a13a42778487171e48c431a810d168204ec250848f1a8a1964a018b491bc60cfc06586bc89df0d7446c931c89ab26742ba846d0116424427b4093a21a109c04940b5a2320d7418c831d2241024e1018599234621cc88684112652446409881210942445402084b101262d441a885af199a090c17983df0552139405a92d51332269c4d1920f12f502d60e984f710463de47e780b1011602d2267c0d91ebd128e2cc88c6892700a49c68892890f4fec2cc938d27fe109c9fe922089075034886448183a612b489a8665073e44bc90244598dca277c4194457839a0bdc19a40bb8d4202ea06fc32501bd114e2d0879a886b44b4280442d91b2421a20cc08b0e12401c3d182970a59070e55d81c2882f00bc31b4409805e492a1fcc41127bd0fc63da8257156d0fbe46c821482ab055445240e188ae03844524253819a124c12943e38f6a08521efcb7106390f062ff862b16ad0ede02481a48753107c075439b83ae221c4074399845e17a2105c21f061e054447d820b0c350e3e26584a102b3021c0ac41bfa1f6087c0dc81bf0ca243e21bec1c30c050dbe8c7858512890db694386b4812f0c4404b434f8f6a2422016c64b00590cce77990170b1109de3528894825704ac5af8276864f091c4ee427f975a0a2c13f8d20862713ac1dd8bc4818334cc6c58e530182374216fce410cc2378a16dc31d0632153203ec6db0d661b7403e42a9805e0aa2163c5510f022672150d2071c990a0e58982831bae0a3469f41ab83561e8412641c98b6a0722149c3d1005109ae2ef81c6833316d43d2417f932a1402075c17f15c203ac8928b1881d705fc57082c701d628244a4894b27a60c248d58acc82ff03ac5048049137205fc16f81991616070458c83050e6609ac3e9934484d7070458c882501d628241638c06833301244dc873f03321f4c41284a5232106660758a09009226e4150934482ff03ac5048a8d060205fc58580491372108425290c282ff05fc0e08b1901d6282416383c082ff2c5c0bf87d3162e1ce441280eb14120b1c25688aa82ff1ce40758a0924f22a32075c04913720b1c2768b1915262b840e8873302fe132c27d88290faa03ac4258a8c81d706640868a9315c200bc0eb82af01d60b7a0cccb0b094a01244dc8a9315c207442768b190e660b1c0bf84cb09f620a43ea8821101606645598417221e2bf41af829300264d1424182f304d50a4e16d8520833301244dc8a9315c207442768b190e660b1c0bf84cb09f6208c7bc802f03ae2a6c149911282ff05fc5498ae082ff1cfc01781d7009226e427682c7062605fc5888afd02a6492c046819900d60bcc87f417f89da2c6439f802f03ae01244dc8313162243640a9924b159a066403581e102fe0be462080a300250c4e58c832f009226e40e99195099e207440f88290f82214c3ea9027151a11f4566884b223a1fda177c2cb01ee04da16fd337162d0b1e024842113710a861808a8c8527022c046801303ea2bf2135cae1055e03ec0be80410942031a08fc11f06d509960178f7c8237123c08d425380660d62123c02f03ae0cac31e42138e8222b418941c18e820b44257836727ba13b43d888d50bfa12542a5904d16f621ec09e4115862240ca06cc87b09e203f406c862881ff0b2c03840e5a3c24014459407380921402038c23d233d015616f81151c19000e0108779000611fc62180e706aa01c402a8dd700e63f0202ac05500e200843bc80ef018a000c2348c43041a080c0728dcd0bfa18c42fe85ac81cb0a7c07f82b91ece492408982ef120d) (q (ReplayFast.packedGroup 6 0x464000823d06420124023835d009a2db41ca8211026a11ec02c83bd174e00a202cc47b00b233cc6818cf5020a0a1c06c405988f60164082804f0fc2001c8f240599bfa37a471682870ec1013e28c843a809b011c1ae800102320e5470681191a4e33dc0b482111c1e2db400480690242013c02680c5019603240318e09061a371a027c22f047a367c70889610f320b842ea404d8232349c67b816900d204d46ed8b6d1bde0a1c077876f0ee61dc43c5875f0f7209646cf81191a4e01a409a8ddb1bde0a1c1088e0f0406361c2958cf70012012419389d712d608cc2a781d1275e384415d8005009e01342e1829701be07c2000c35d008e084403481350232080c035823b00b2217407b8231018a08fc04880011c1e349c6cf8d871c2238347f8896103ca1584295816b050e1b3444788a91f7a454c48385ef10e609cc4ea82d51b8d00060348059023204d400e823b10ba08fc07b80c504620d74108813104060d140708d251a6a347c69b8d1b1a661b344b081e50ac214ac7de8bf70bde20e441f8f8d0fbe000402f86330c621d040e0849f0df100062b08d350092209c1c580010052259410e834d085e0ffc16a8a851a41038611d80910042038407280f102d636746fe8dff17fa2584082877b0fb21f6c1df8f8f107637cc1fa8bf681e300846fd8e4f050e03d2072c0ed08f6017c6c587c3061a122c6e8818311450386060847b00be37ec186848b050e060c4ea40c1804203c47d287dd020a209c72a40919a46379c6f48ddb0f2e11ec010875302090076034801d02320d7498a8135047608fc37d823b1356071203cc96508a2255a015d1e307fe1424452815b01c1007608c835d262a080c0348211001201240238395003a03ac250843500261694075857b08da0ea485a401da62a04c409a804907ce0f9410c80f70a022d141fd83af117619f415280c10c4e0ee2004c06921ea1d14098918d0c6a4f4c11e8069026a08ec10190f50e1a21cc098918d22320cbc1088119009201e4093801d00560a2c117850104fe33a437b8d35020e347c68d80a11f9a145c0f2856100a214ac0628d2f00de0d2c2f887b70f361e2415e81eb00120d745b6402b80d204d41088de900d204d408c8d2322324f4c11e812706ba080c6ed8fad0fb2007487a870d10e608bc13f8d831bd6366c7e6852b00de378a00ed3d3047a01a409a820321ea1c344398119003a0c2413880c501ca080c034813527a608f400e90f50e1a21cc1848271018a04c48c6821102320d7402286610dee033c707401d80f20d7488c804912aa01a4098918d008a04d49e9823b0422046410180910cc200746b68d4119d634746bf8d59085e0ffc1fd81e7003e0fa40508d631ace0314015401d8cc200745c08e75085e14a4067401d928e240c6ca8e6d1e1610bc1ff83fb003a078c06483e91dbe3b9c015c02b03290246034813502320d746918dc31122376a03cc069026a4f4c10190f50e1a21cc3958131231a44641088119009222941718339024e01e406280dd04fe01144aa82df012203961ae8d23019e376a048c0490082198437b8d8d1ba62e0414a87490902261a03cd11900d204d4098812127a643d44528339024e080c386887305c60464177827f27a601a487a8049114a08bc09a813106721c2c38782190af2080c386887305c644641088079091a112c8f1835d03660dfa03cd0f50e8a01a4090836b04060124452911912aa04c48c68045026a4f4c0f6833904761c344398211094201042a1835f00f20e7c1d083450a9e27744798a6f0b522a7203cc4a106ba0f843f388230fc6201c1af842f07ca07642658375012224c2034c06902320124108820d11be01e49f9837b0a02047434a80e500661032072c0490232083446f8047042201e49f980e506f601a428081250406096c0d7840f09ae47820d7d017077e0ef41d983f7048603dc0fe826e824b141c1b983b0823b175c9ff83b081cb084410680790d2623549fc93dc80f30d7403c80e5238e277c22340e584223d7c99d91e080f301a4106811904222b1a034c079165604640248211041a105446f901704764fcc3498047045e08f48d6811d0a120f040eb836b0b561dd4034835d067e03941bf411d80f20834023835d042208f41178203009204744868490823b4fcc8d6901703fa0dfc24693eb085d01e61068078818303047274079842201e41ae812480f30d741a080490a02046420a811d0406237c03c825b045e06bc11d821105e6436c0db80f7154a18c20dbc04907d611dc571801301d626ec39e845b268901e638e8341035e08440db849d16fe01e20dbc2110d2e06da1a0c049023204ec20a84b50476140411790da823b08ec08c81df02760474024811911be084488c81df082a210c09d84b506821c3c03c833fa7ae06ca092c0b31ebd04661ae8211025a04940178119099e1772019c21106ba00cc09685dc806701241088029041a00cc8cf835d0d72308c04385ba85e3308c35c40e398061f6400f8519068a07945fe80850a8e038a176c55f0fb21f6c7c7883b075a30f4259852681eb03d47d2891085cb11ec90842a7854e0f442a942a791b21664153893e83ff07fc7368e69070e3202153c59904761812111c8d90905056626581588443425489941f79c221b2470941bf8b32468a0d0c4db0025016e3da83bd00b5) (ReplayFast.packedGroup 6 0x70c15282a105b900f604e85990b3603fc3a6803d03da01240b892630a76011c0a541718b32166c07f874d013a00f43da817100022f9201ec5931b7629fc01e8541088e05f42f686d482fb16f429d409d831a16643da81c926d6095c0ec80a9079e0ef41e983cb0b26166c07f834f0552256c04e929f02fa0b6a0ecc7b5031a07240fd825726d60d743da837f06e605f47d941178f6a072408b8a7e831b095c2ad417d83b219d209dc1eb0f6a07c40c6817d03ae00bc023823704821ea41e2813a83e307ac2ab87b5007625442c88b2b01e608441ae823d13fd07b62cc807283d7166499a86b701fe180439441d98b2620520e4c001042901262de80a30091058e0b18d34838b000442f41898b32236449f40078c561bc400381c908ba24347794163831200a2024c04902c506f60248874836f012421a4171809205c20d9c0490dc505fe024817e835f01241b841a5809226ca0cfc04923f9056e024864e82ab0124346414980922162098c0490d75049e0248892824b01240a4411d8092104a08cc04906ed045602482ce820f012453641058092226207ac04917c503ce0248c1281e301245d340e580921b12070c0491179037e024834281bb01244b640d9809226ba06bc04912f10316024898e818301244c440b78092265a059c04913150286024898680ff01244bf407d809225a203cc04912ed01a6024898480cb01244bd4063809226b202cc04912e10146024899a809f01244d2404d8092264a025c049130500ce024896a805701244e1401d809225ba00ac04912e500260248980800f16d404c40038e8e1a72000c01d002a001c034835d0012084409a811904060124280800108222d14258863503b20dfc5a691e311c900060248007000200a41dd8015003a1404001804700d20464258802b09d616ec1178069024200540008047000e0124280802907760074258802b09d60dac04480030232058409a863504062d141e7835d0996002401984730eb500ce0248041058d00ae090815b114a0ffc05084491eae132200ec015000e00040238069024204640248501009a00a400e829f0c6617ec2fe851b06d60c4a00ec049000e01a4000804d00520eec101843505920054001835d0996002409a8119003a091c27582a30ca6012a00ec21100d200041ae80070092013401483cf168204d43a588c1077614041018435095e04640018b6d0996002402382f3045e00742bc84730a2603cc7e0802b081e0cf4050848d018a17bc019404d800e01240348501002a000c1ae80090422048409a8411009a08f4103837f07c2100c1b5404d848e0bc2025cb75003900ce03c8d871c0638146dc8322803b0124020801301d61fd416740158006001c034800106ba132c0048211026a12841018049002a104421783e9225a0f3c1dd8b45003a13b43608049008213546798ddb1bd606f46ef401d8e8200744608213119a1d2c389401d8e8244b403e85b5033d0056034800106ba011c1088203002a0c4437886e10dd60dfc0988135069a094c1ac88a1091e10145bb4015800601a4000835d008e08440908131026a080c2cd84e307c201941218b4501ee15dc926912d065a08b42dc81d91f8e045435984b106a20e12001c00700d200041ae8211026a0464101804907a20054118823f04760f1c00181a5005226ac35c8b4d154609ec1438d20802b00041e8835d04220dfc11d800107a200ca003c06900020d742658009042204d425082030b3244348d180b310e600541e88006802b443420880930b32012402086cf27b21354423400780d2084409a910d0b324ca4049800106ba011c00a8b6327f20c4a002c54f0aa1000e4e0887280030024023821100d204d425081190406012402080010b32024c994910d234602cc2088873000a000c0358027054e0f341df8847263e1ba44ce807f141d00161ae8964800701a41088135000202cc2cc8003000a0d74706400580d208440008599026a02cc00182032346246c08c835d0b324ca42e08047024226dc5b68e0f1c2205a44b0858d1b3e035c031400386aa4c7c4db847b02d2012a000c21100d204d408c835d003a000402680051bce393c69980071ca208f400187e101b20412003c119000a08447278069026a379c0268131008e0d740008395003a00241c58029000e017c333931e800f14646808d33020a1f843ed883b000608bc6d5879305c22fda001cd33064237ec1438002800b0134034835d00020074108811904060164002847b000e0c84025c3e501820864473400788f608bc0258dad19de05a40608007009d012e23d834503ca012c6818ced1a0a1464082852b0ac21f643ed882b107617bc2c386c10c65012e23d816900a21fac0278e54800b0164026804900d204c4023835d000204645b68395003a0024108820319d234d469b8d1b0a3214ac002822f1a3e1fa42f7804b00be0ae431986310b5a03743d2800f0d35012e2b088270f261f6c169883b1705001608c835d00022db41018d1b009a084469a80591a6e0e2c014851919d20d140348131003a0c841f28d2504321b3407b85d5018a347c2bb80df104e10ec3ec80050096055419480b681bf012402f80dd0bfa199c34d88b920910166026835d0002046400e8211047a0c84119805919d234d468f851900a210ec06cc59b01234fe402f405980d2))))) (q (q (q (ReplayFast.packedGroup 6 0x4f2031c17d02a90166315854b000a02f43a0811509961be41798b2b0a16139c07580130b3a1c7407084ed0c1a1b0423680e50e7604e403183350222181c02c87d30f96145404591b10ed63fac058826d0495018e17992d50942134486a90bb195a1f4c3e585450a2a1fe47f5849102e2018c8a487c91ec905c615790d50f9e1ebc04591b102d20a4209cc62b09ce03ac08a84cb1656142c009854b09da013c56d8ad70eda2d0c59c83a306be0d9c5b34115965618ac28584e701d6004c2a5859d0272039415f81150eda1fd491e8ad7070e2ce209cc62b09ce03ac28580130a96038459584ed05e604e402c88b5116e27d450081d102aa1cf420e876909f504e61798b2b0c56142c27380eb0026152c07084ed060224a432f892b009e2b5c20e813881c302f4595862b09da1d044ec8a7701c20bcc17b8a6b02fa001437c84cb02e105f627980cd08c2089c2eb417191d623a4062854b0a16139c440801301d604e63b487ac81c32cac53b84ed13b2073406280bd0c561d043608005000603ac0708c2921aa132c26887d30f961f4437c8a8b0ff23fac4248139019a06642ce850b1506213c3fd8013168614543e48ffe8273192c1da85d6800718ac273826b000502f659580bd14ee13b44ec86b314d60bdc3588a8b018a1344614813901d502f63598b2b09da02f40aa865e82db2b7c57c89f4817b2cac276846d017a1f043e587c5104a1ac409c80eb21a6013c56d8ff4817b2cac35886b30d3213b405e814f8cbe2b0456f814f1f320974553415585ea0c044f6414f84c6459c50340bd8e2e0b4424a80bd0942053c208841f27c203aa0a7c42b10521f5440e8feb09da1cfc96a826102960abc06e82b113c64da432688730d9e271c0f4936d251105360198d6f0181052e4ec845714d503be3d280ee81b3237c06c40038b32000a05dc2ff017504ee017885c8273166441e4135805e110a093c5991611048e2cc8bca823f1664843411d8b3210b208bc599049d03fe2cc932881ef001410340db83c6036a01ac6af006903be36f81f281b30cac1a3400f801e0cb205ec71709c102762cc85b680470274011835d000200bc80680ee813b0d7401180191ebe01cc2ee8c7507fe047a011c4ed06ba083c011813502460064002802f247e02a4043826707ca0fdc39282011245008e04e835d0d1602f404e86890d1600641ae8039179204d409182af01521394011409d813a083c09a808e813b075c017801907a2500c27283c901521d345e4813502460abc1078023805e211c1ff83fd094e062c7e0847d13dd006600c84270aa5006646c80f7013a00640c982af005e446426582d109d2139417980d900520f245b68635000206042e0800503ae4b9422a808318ea463c36180232506233c32885091f82067c5788aab058a0a1430c82751b8e30946ea40f7845e0062077d0ed0736251200cc2d1013a0abc00c8117041e0f2442340d98c1e069408e80d9066206f200cc09d09d218d401791190b8200140eb816111b20b14111904f010e125c8b4918521062da412183c9084e3dcc07b8271072e08b408d80ff0aba020c00c93071cd60324065819a80332d0400c80ef0ee63e9441d87dd0b06280c708847d1f5a19ea08bc20f221903fe3ca8b3f0505027601790e9125a00bc88c85c1055e00140eb88d90636021c0cb8267171205340a78139058a0b441b58497040200fc31a835d082200bc0eb8197029a09c4250814f08120bcc00280ff07ee41cc590855d091e1d3c32c8b410c5a2db404188f7176a027420040ff800a0f9204ec5830bb220fa038c02f0279016e1928299053606aa00ac41f0029014e212887f10110126059842314f900f6627828f1a4d00ee1ae89448063109454b936280571094027401588420052002c7b500e200ec2cc87b50b26166c00280290b1e00ac093895b10321ed411e8109135500ae1ae87b500023042002c59900e6001411988fc800b16642c98073007600f43da80050e3a16e4776802b12b62054764402b8f6a166401d800524c607242c98eed079614ec018918e800b16641e583d3079e104401d859b0e9a164c01e84a10f6a22c41f8802b008a0aa40aa854500920014423402b8b320f3c208859b007600f4250857b00a600ac02d85510aea06bc56a405b8f6a379c6f6823d0d963762015c02b16460b742198af680a70f2c1e983bd079e166c01d87b500b6187c30e861905ba376c6798ddf1bce08f4029816d1bb1016e01d803d094216643da8ded0e5217d42a840498f6a072408b91e6807716643da823d00920edc04e803b00b50276024835d000248fa02dc9ab0212063a024c59900e608cc47e87b5047a0fcc01e84a10af610441e783cb0092016c04e81c906a6131c3d380eb0212004c874846d15a902762cc807300b60ff40248411046623f43da823d07e608fc2c9859b007a12842a286850d4e12ec0c7824702a9016e024859907960f3c039823311fa1ed411e80010b3600f4250805b0a8a08e461392e915721b2c1448a9d144648ec05b405b8002463a024c3cb0f6a000401e8465039207e48c7403d80020d7401e8c74808f4f7453f403d86ba2b643da803d00760d942a2813d005e16641ae859b0af60f3c02d846f01d60ee46f390ad027500f63da803d039203e435b86a3007603fc757809d0b3616643a687b506fa) (ReplayFast.packedGroup 6 0x1104713409d91b2020c88c8599003e10042a984110b2a11547e082e305ce2bc4555831f15d6038c115409b800223648c7405d80020fbc2a9940d00b9024e0ae83bb0139018692683bb0989007e46c80c7003e23640e48dbb00bb000446c80a6803f0d7446c80ff0b82007c2a98027077e109c1e88087054e166400086af046208ec6fe8e0f00aa048c38f8e2d18f234d447b855f00360b9202ac31905d62064185401f91b2383c2cc805507c2109c46c800100ba007c030812f0702046c476847f06f1018602a800100ba007c46c812f096e4caa00fc00111b216642e0801f1a32345c6a38c4c803f23642cc85c11caa007c9148c25104e2ff436087db1b7e2f2441d822f1e623edc6fe405d91b231d202ac0550b82236488683bb1a06383c727801f041a31d4030805d1b59018646c910d0776393c70785c101fe31d41178dfd024e1b3461284791792395a02ecd03053a04bc863405591b2166472a404f80c206ca024c1e70bee1e1a008c01113ae29dc02a8a8109be013c53e872f0166072c02485a3083a02342548bc100620e1c592405594ee00444eb8049009e29f40598007008a153c9204051861e4e6a024c04f009229d4028804f14fa02cc0038a810022275c02e80bd180e286c40e917d0dfa204409883a321c629ea028ca7500a2013c008805500ba45f202ac0b30022275c0e58051008a013c53e8d7b0e0a00444eb80a30b7a013c53e873500ba04c42078a7b074612f2028c045009e29f40598a1b0b4a00444eb81cb1af5013e0278a810b32170447088e30166041c00889d701ea00a460391ab103a208c5348feb0fe63de402a842714ea3f3c02088d901fe024c04d8a1b0b66014487d811d1ed60e6404f889e81372e1c1af80a68127090c04d82171eca286a027c0b309da275c0e5874301ea013c00388d9031200a4022811f0b3a16c42568a1b14ea14940458a770082136c5e0835f231e0f24565405580d602cc04389d700aa29f41538427150245cc53a4055810e275c1df806b0b820154054805d0df901560598a1b1676136c53b401180aa0044020809280ab008c01781d709422c9c435401180aa29f4011804f01ea00bc08380b309fa00c441088230112022c4058f79143602b403580cd02f210540c3801109ca221c5308a7b14ee040c53c40cd80aa02cc53e80310112024c090836a8127008c02780f5005e075c083813d026e128408681e109fa300420b881d0072132c3b14055804603d401780290126109c09e8a7509420152031c3110d66026a02ec06314fa0d7c02e406393ae29f45408063017b275c05984251502301c4118849103a3fac26e873b01161fd48d38867049a01042a2804503d20b4410a4063943629f4059842502fe19447838a6880bb1cec0598425020e238447186c1000e01142568d7b0a9e13f42cf85a126ca208441187e510920e742e6851f1f7a184453b4055809e149405940518b6643ec000875110bd013e05987370e6201140038a80806b000c3a091a8803b04a4082400785a2000c02884a3006a001c01682f309420074838804e80a300d400e8007094200b417988d9009e1284838404f908203aa01ac0350082000c3a086910d26236400283650de6254440984ed06ba04f45f2887b0712243431280a8806b000c002874106ca1bcc1ae84cb0d22191c32686931026205c210844f09da11b446c802d05e600d407593811852207456f8a77154e1f041889167158100d6001800100b90076276846d006a00140168421003a0c44027801515b5013e56084a109ee20743e0801515be1aac0a7401d800e13b423680350942001400184db09ee207c7f39267012e00b417980030e822b048ba8817158500560018904800f13b42368005005a000c3a08311000e00744f58421095e27d44fb8b03102e27e2003c4ed0942001401682f300064b54825841109962cdc0038014806b000c002803505a2094201ac035005a1d0437086770b0a0724279835d000208bc4a9836e806b00140018b370996101c2c781a3094200b417982d10e96151401a85bd00a100d615f815a805b0b4400180050425001e23893e080071d040278007006a119400280030df20f0c3588535005a127c1ae816e800700d4001866d033201ca01ac35d0002015401a872300aa0004003862b0e8219bc25c80630df210fc1f1406380aa001c01a804f0382127c02f4035800e13b43a080fd01aa0b4400286f9202e00d44574055800218ac276874106d21b7402a887b05a2072483a8acf0a1614441a88be480ab08ec37780030002001c027862b00aa1e940cc850b0e461a0c29886ac80ab19bc02a405980021c8a003c62b000e139c2a5807280a302a401440078db60d4433880b109da0d7443d80010db61d04066864b0c92071c1a886710dda001c199404f89da1d0459580bd01c2016402786f100a2018c0be865e80a3013c37880bd0e8201640668351038e19c427680b10c9621ec1ae83590a99013e05e874100b203345958351000a192c32481c70ce213cc070862b09da1be417981110162039c81a887b04ee013c56d82b110ed013e2368051009e05b408a8fe7103e108427b40518562014455889e71852097c1fc80ea822b129456e411189da044443d80bd0e82016433880cd0c960d440e3835906ba2e6a088c0bd00b219c41a880b18002)) (q (ReplayFast.packedGroup 6 0xb40338305013a00e404640db8cd604ec4e940d589ca054c0ce82650985034e00884a1012610aa067cb2b0021033627680b68197008412140c78c123f02061c4e5010e102205fc0ed16b9016e2d2808b064a016c20c402b8cb600b418c9399005502f635783e681670b3410a4071841e01c2057cc6b011e361c1dd81011c0902b60fa8026815315140f481c8811f023c054835d15b102a61ae801d08ca009404f40a7827e168c1d18f51105d003600681b681470034075409f801a0eda04ec00d017d026e0068550813300340984095801a4cd2049c00d0b1d0246006928a811b00344ee4085801a29ba041c00d148101d60068a1e809b00340264073801a2962004c00d001101be0068a3480cf003454e4061801a273202fc00d1455017600688f280af003447a403f801a296a01ec0d3007d009602b8025007a083c13f403d804a084402b820f1356017402f803d05164ba202fc00d045e08ec10280f90ca207bc4458af50b0a077402f800507c1017e00683fd015101760128211041e04f2012c00d00ae0004041923f05160a3498689ef0f6a007c5a0823b16da18b402e822f0402017c6358d9f1c1e361c01281e500c21d7441c886911ee01cc1f483bb003e2dac02780e903290186295878b00de484c2f08e0880bf18b4145930d0f6a0d147d687d90fc21d9402f8c791b1a36b401291cb01d24ea202fcfad0fb20d1400f839315d6316c0f280850ac214ac309405d80ae020c1428bb5036208aa02bc35d00ae000422a4057801a084463e835d1c2634e410782051bda09f46eb8391071a3934014823901f202a40f783fd0d0a19cc15585e50e31015600680a880570bf40224027801a01ca010c23b046200ac02e8027005a1b04010823f003e1abc31885fd0bfe017c1eb805700aa0f1c1e8802916de0b5403082811a4e05046954061801a29bc21280c080bf1abc015802100ba08ec01686310bfa0d7402f405d805608c411d805d00c2019c014808709d648ac08c93990c69019e1e8805c80c300ac02e83d7004208ec3578d251bde11d46fc84651bfa0e2c149405d80560084357835d0121015602a8d9e80af371c6e684691a4101566d384691a3d008611f801f0056008402a8087078e003407586af077e00a407285c7075e0ee40308e4e80ab0034010805d01d608fc00f802b046208ec27683c7077e00a42e28054804300ac357808700c20034010835d00ba08fc015823104761abc1e88073001a03ac00f83e911fa004c00085a500aa0a7c03386cd141a05ac041405580aa0034013802d01d611b46bd9036804300341ae80eb047e007c01582310d5e00a42e3808707ba01840b18dad1c5a383c02b802105da209a030c20f08ca084409e405d86ba003411f801f047608c46ce85610d5e34946f7851d0042209c04387d90fb63e3c41d85870d8201746fd83b90966477c6f983bf075e0394014405d89d60f1c25991df1be5009e0168026805708ec11f806100561bec04c800d0d5e0f441e3802901ca01740e2879080570184043823f046208ec357806b00ea02541e883c7005501d6006806101d61cec0438231047601ac50685810396109403a80af0f663de41dc87d124562b449e893d315c901d62c0808b011a004c47e8b0080c31abc3e386af047608c4043807500c20f5c5ba93d3063101d6006823f0476021c11886af0df644941c183d116ea11dc7e080290942122c4fd8425024a03740a6402b801a03ac00f80290b92132c27580e5245600ac19d805d801a03ac107805d01bd00ae00680e507d203c4075802b08362a1c6f988571b39019e0c189fc80c3122c7e083d708c5017600f84110b8e3d6c5d0816280ab4e6431a87451035009e8058630803b0074232800d0052083c084818f0b1d0076102800506ba1194117860b004e1a1433985570d5e0f9c1f080b9032200742b7810901ee2ddc422402781f20d7497d401d805e007200fc01f000231ea00fc027001a010400f835500360e441c6839325ce392c0148e5508ca06d472c8e430a3e119c1ad87d90186083c1028deb1b1e0ab40848dd4803f007c02a820f1ca901561ae80010801007e00f8e4b000231ec1c8802786ba384200fc35d001a34dc6f58001080239542328e5905164b9c0f78e11040a033c5c0888b019637547e68e428033000c2b3400d801a021c2a9800d079a0f4400086af0aa6003401382a711b203fc11d823113de446402a400d80020d7400688d901fe154c213918f18ea194448a848f1b763dcc0dc80610aa60d7400088d9084e463c6dd81c9001a4f6c08b8f732506422422a8915090a31d42478599003e1004316812f01062db47e080190726209c3e68c72809f38141c98c6e801b0d74000800d00ce23642a9918f009e166400f840118ea18b41dd88f712c201742e0812f0d86020c5b681690b1a2bac04991f080cf154c46c8184801b000446c8c750b3200341f2401998d63824702834b0be2032c06d82011b0d003602e85530136003400088d922320b1400c82d1025e13ac25882a3091e194c317831d13dd00362cc801f0002154c04d840111b218b4250896100ba0abc0df80ff0b821b0427687430312117c38085b1124a2dec29c83e509c64a0c005800d10f61214265808316da0b1409982d10d86057c04e900300ea27bc2f784ff02ce20e403387fd1c0a) (ReplayFast.packedGroup 6 0x4b400e83bb004e0014232820f021200bc094800d1efa13c40c78b7707fe08bc022809502f63b22022cb2b0ce603bc2f2831c807b00141ae8001040a00743578027006a0f941fd83b3025200f201bd3650c32003201ac27900a900ae47681a704fa07fa014c3a711d9006621291a0802b0adc2194011856606ea006c029018a003400c801103a600a4026873b0126004c00a8a9121e617444ec934508520bcc23e8057099614cc874810900a10056026800d0052004c2d281d300ba00640088029009a00b427682f313b200546144019809a00642d281d31656017200cc00d003244945114019905a074c0268a9327a60c2400c85a51af500660068029009a024c4e28a1909ba014a006c00d006a2a4c265802913b2134426e8a8b15221ac43c7400d806e00d4265800500c601143e9882501a6016c01580190412003202dc04d006e018c02287d3104a22249b14045806e13b4026801100521cec0a54037805200dc4ec80450942056401a4045806e00140268011003e00d4265843310820abc17986cd0276278201bc04d002243cc02d40158052013400290f309a22a4400a8a8a806b02b401b803514ce449401b804d1fea20a43ea803514ce13b44e98005002230a49e882f3011a297a01ac037009a3fd441487d5006a274c5498066806b01347fa803711b6207c4298fe7103a09140e9873b012643cc0088a2116564f4c52f804505e61a8401a81751aae3dc443c863b0c721e6a033c011010e082c1b08a5e806f01340498037002230a443282f3056a011401682f300520014065821f08f9016e0148a9080a73fd440f88531fce20743e081d30e7605d46ab89371ee2308403680c90982086a01ac7c10e7605d43508c211aae46d417f8034806f28840268ff5103e214c7f3881d048a074c549912516564f4c02282f30c7e1f04014804d0e76024c54888eb13b229ac0ba86a11842355c8da80359ee2185480a85f308a500ae0018250805300a40298011006a024c43282bf055e0bcc0154033874a032a015c00101f500a60148053002200d4026803318520bcc01b89c5012607549c088290faa10a402d80050055016e02282b5015a274a029c037005201345498033138a074c51089d51656449402289e124fe1a848ae82f3233e0abc161877e806b00a426584d9099a00d403b805a806b12a426684d9099600dc014804d000a00440298033138a27844ed884108661ac417982af006a454c02282b501b5014e026801109da02dc299808710820bcc06a83a3075e04fc5444037805200dc26584cd00a6019c03bc78f0d6213b44ed406780a600dc26c802900b727840ed853280a700dc26c8029009a024c008805b0952022c0ea85a5085600c47568ad500a6207400b85151fd617547ff405b819a00ca01bc04d0052024c01b801103aa219415f8057006600440ea804d0b4a016c02ecd7b0089016e1798011005a02dc17c80390181015e9c0881d1fd620942d290af1d521cec59d87f51ffe14b400b879905ae0b6412a805b0cba0aec7c09212806f01340498037008a12ac791881d1fd600a40028a9300663ffc10b809101960abc17983170f06278201bc029006e2a4c0194037809a16947fa87f5103a48f40208feb0a8a14b40f480b28053136c0148045006e2cac0e7804d01264e040b08011057e0d8c179802d01e6240447f8769086d00de0e7804d0126136c9c088290faa00dc02b805d0022019c60580b680cf00440148045009a136c0b0800518520bcc015c08d00550176014882c80af00a402281a30052011401682f3039e013404984db270220a43ea90cd002100de0148045039e013404984db270220a43ea8037034600b400882f3219900de511804d00f200a402290f3019d00a60e7804d0126136c9c088290faa01dc00890cd05e612ac6b7836300ce017415780570cb6208c424881d1fd6058400280290196085c04280370b4a10e40548248806f032c1578a171432089404c8037039207ec43685632065026611a86fb0226441427183c9113e031a042c04d016e024435a407780ce017415784ab039e013404984db2702207c429881d1fd605849c28085012201dc51140918b4a1fd491d85d30a59019e02e82af00ae073c026809309b64e0440f8853012200449c280668123015c026805d015a0284255865b000a21046b780b505e6023610f80ca810b12ac32d938500ea052203bc0bb143201d618493d280cf0b045108a670176297a02ec04d039e0f6202bc63f0956073c026809309b64e0440f8fe7103a2044410885b10161cec02b809f00ba01dc11482af0c2e4e148cf80b703be43d41798309247629cc51181451ed605cc073846b01b221349298a951532043404c813705de01541ff8157114901762a7804c80af12ac00882b508790136049804d0022017418b805700cd017602693d30021015e02e805706120c5404291ab0119013639f832f009a01d40338363011a024405182be8123075c01782f3013a04d40a894030e223fdc035808909961eca03ac0dd0e7e0cbc02681d301be0bcc070882310523de43ea8337055e026c12b80ad00ea30d43eb806b0082091c04880e3208e06e40d684f081c7465c819840b044a09a409540e1808a12b421540df808a12b496a40dd865e013406e82bf0146001c03340a389b2028a06ec32f05e6))) (q (q (ReplayFast.packedGroup 5 0x3401e82b700121cf4017835700f900f600f84ed0029007e00f84ed0091007e002801f007a00fc025804113a1012e0d0803f800a007c01e8009083e00fc034836300f900fe0048005003e00f4197836d185100f60018096803f002420f873d065e00dc022802d000e0bcc03e8145001a02fc0094009801a004c01e803f00120cbc0258061003e001c039404b807a13b401f403d8d8200543608009009200f40304049807201160218037008a291402482f5001901260218045148a01a401f88410952004a022c037008a00240068013083e188a022c045006e010c041801305f2074c350842109b244cc40f885309120032022c0370026136402282f91851011600984d91fea207c42980370d42010c00692b70911010e5958023a24a005600a8022806f01bc0218a3701ae074c01b8a2f001a0adc1ec4043808a28e4021800c808b068c00380d6808701bc06b8425165628bc18182bf008313640094023803a2972005c00b044a241a00dd125148613b44e780730046004c26d801b1851005601b8023003a291401f84ad002a003201bc01d224a2a4c4e8807514720b2c8cf82f3001a00c6834801280470074034912500960034004873500ca0adc011807d005f49e43e98825095a218a011c01d09da01a200fc4ab2565007600e804b001a007c0328619056e48dc03f80c3243601f200fc009152601f403a800d01ae107c3be401d803a2a4c00f8073003a290c006830318520e3c420401f806200740e9802f006e109401184ad003e4d8c41487d50082010c2ba8b8a808701042568a2512260032020c02f03ae042c1b5933e806f020c011802f03ae074c2568be700be042c99f804106d602248c98421212100c6549801c803f022446f885f09420104018401d803a273c03084ad0a9e00da00ec01d003e020c01ec42106c5007e00e90f31486109426e81d3007a003200ec00d003e4fb400e81d309ba109401ec30704421c146bd401f80e61864256872700ea01ba00ec075146d00660418019147d006e180800c802f04b400e801b06ba463c00b86af000a00d200dc017000a0d7405e40178002023c08486af0002001400f801d079218b48c7802707fe0eec1f480a5002e31e47078dd31c8238b400d81e701a23e8c0218194802f007400083c9231e009c1ff80a507d20eec357862d0212001400f8961009e005c1a4855f075612641c987570a9231cc0248c64802f009c1f4800512c204243578001003e38146358cf71b8e00f41d58f85002e1fc43f686c10eca1ffc8ee816109d612cc0228e09017205940fb8dee808b00042fb80d1015e0204222403d98d60e1c701401d807a) (ReplayFast.packedGroup 4 0x541b282c91856457c0c74015802e11944d5400380220814164855706ba00340008b2b045e00540388723200a00640018f6909f20c7200cc01506ca25440008071045e001400c884527d6009a00ccb2b00020d94802810916ad005600b801388ca0092008c35d001a00040e4800f07b63bcc391816505d1003e0008017095e29fc014802b00060a7a005c245001d001e8968006801300940064007808600240038a4300160bcc00a831b139200341888031006d001e004804300ca00440038a4480230024021800b0d82011418789c9001a0064004804301061cec032842500161b04022830f1392137417983ed0352050c0a38a3f180e207c4298821100a20740068013091212a43818b6108624e740538a3a8017002c00e93990016004400480650106109403586c1008a00740068039139205dc00cc0ed00250046005801d0d8200249cc82d1008a091c4e48013002200240418065084a0034183862101da0064692939b14160a8c7b483bb1d950046005801d05a21b0402280050c9a044c0878032801700240058043148a0034016801b006e13b44e482fb0061002e004801f148a00b4004801b002612ac006861f00ca020c9b1882110b60044512800b000a095c16280cb044e003c095895a803f4e640114009803e002400d80148013)) (q (ReplayFast.packedGroup 2 0x1e1ae800880070b44001800706ba005c6f2800118ce0e446ed400780b20034003835d0025001e2578003039229fc1ae931c8007000c0058205000e009a005c35d001a00040e4800f07b61c8c7798165008d000e0008021001a00140088557040a000c07d8243002a1c8c00c8571001603f200cc00101f6) (q (ReplayFast.packedGroup 1 0x5c01d4003800603e40008005002e01ea002c35d000a001c00080b1015631d2002c00700420004232808f06ba463c1ae80050006009c01a83fd08b1) (ReplayFast.packedGroup 0 0x8003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29814 : (runProg 6 (evenMask 217) (s29814,get4 s29814 0) p29814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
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
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h48 h76 h82 h84 h86 h88 h90 h100 h102 h106 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u86 (R u84 (R u82 Z902 82) 84) 86)
  have u114 := (R u86 (R u84 (R u82 Z903 82) 84) 86)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s29814 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3704,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z5165 u106 106),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z2015,Z6548,Z2015,Z2015⟩,⟨(R u113 Z2952 113),(R (R Z7521 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3930,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1294,(R Z5541 u90 90),Z1294,Z1294⟩,⟨Z2159,Z6808,Z2159,Z2159⟩,⟨Z3112,Z7637,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z524 15),(R Z4419 u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1512,(R Z5822 u106 106),Z1512,Z1512⟩,⟨(R u49 Z2515 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3234 63),Z7760,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z707,Z4810,Z707,Z707⟩,⟨(R u36 Z1825 36),Z6306,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2774 u38 38),Z7171,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1052 86),(R Z5429 u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u48 (R u36 Z2048 36) 48),Z6608,(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,⟨Z2984,(R (R Z7537 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z344 79),Z4040,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,Z5587,Z1369,Z1369⟩,⟨Z2242,Z6832,Z2242,Z2242⟩,⟨(R u63 Z3128 63),Z7656,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z600 76),Z4504,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5868,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2567 u18 18),(R (R Z7082 u24 24) u88 88),(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨(R u127 Z3259 127),Z7787,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4848,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1843 36),(R (R Z6366 u24 24) u88 88),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u63 Z2811 63),(R (R Z7402 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3542⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,⟨(R u86 Z1122 86),Z5461,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2107,Z6700,Z2107,Z2107⟩,⟨(R u63 Z3031 63),(R (R Z7554 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4184,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u84 Z1425 84),(R Z5656 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2342,Z6851,Z2342,Z2342⟩,⟨Z3177,Z7700,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z617 76),Z4644,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R Z1657 u88 88),Z6018,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2636 113),Z7104,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3291 127),Z7831,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4902,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1956 102),(R (R Z6396 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2859,Z7485,Z2859,Z2859⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3864,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1248,(R Z5510 u90 90),Z1248,Z1248⟩,⟨Z2141,Z6784,Z2141,Z2141⟩,⟨Z3086,Z7578,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z450 65),(R Z4377 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1473,(R Z5735 u106 106),Z1473,Z1473⟩,⟨(R Z2373 u38 38),Z6877,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3213,Z7739,Z3213,Z3213⟩⟩,⟨⟨Z671,Z4708,Z671,Z671⟩,⟨(R u36 Z1770 36),Z6148,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2707 49),Z7141,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3376⟩,⟨⟨(R u79 Z792 79),(R Z5114 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1973 102),Z6470,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2902,(R (R Z7505 u24 24) u88 88),Z2902,Z2902⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1005 84),(R Z5175 u106 106),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2025,Z6562,Z2025,Z2025⟩,⟨(R u113 Z2958 113),(R (R Z7525 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z300,Z3966,Z300,Z300⟩,⟨Z1301,(R Z5565 u90 90),Z1301,Z1301⟩,⟨(R Z2211 u47 47),Z6815,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3116,Z7641,Z3116,Z3116⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4440,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u86 Z1528 86),(R Z5838 u106 106),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2531 113),Z6972,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7765,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z711,(R Z4814 u90 90),Z711,Z711⟩,⟨(R u36 Z1829 36),Z6320,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7313 u24 24) u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3764,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u86 Z1059 86),(R Z5436 u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u102 Z2060 102),Z6628,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2990,(R (R Z7541 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z366,(R Z4135 u90 90),Z366,Z366⟩,⟨Z1390,Z5605,Z1390,Z1390⟩,⟨(R u48 (R u36 Z2253 36) 48),Z6837,(R u48 (R u36 Z2253 36) 48),(R u48 (R u36 Z2253 36) 48)⟩,⟨(R u63 Z3139 63),Z7670,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4525 u106 106),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5954,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),(R (R Z7086 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3263 127),Z7794,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4857,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1892 u38 38),(R (R Z6373 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2824 63),(R (R Z7406 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3557⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3829,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z1151 u24 24),Z5482,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2122,Z6721,Z2122,Z2122⟩,⟨(R u127 Z3049 127),(R (R Z7558 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4324,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1430 76),Z5662,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2347,Z6855,Z2347,Z2347⟩,⟨Z3195,Z7715,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z630 15),(R Z4661 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6048 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2653 36),Z7117,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨(R u127 Z3297 127),Z7837,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z757 79),Z5091,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1961 102),Z6410,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2873,(R (R Z7492 u24 24) u88 88),Z2873,Z2873⟩,Z3613⟩⟩,⟨⟨⟨Z244,Z3874,Z244,Z244⟩,⟨Z1273,(R Z5521 u90 90),Z1273,Z1273⟩,⟨Z2145,(R (R Z6795 u24 24) u88 88),Z2145,Z2145⟩,⟨Z3094,Z7588,Z3094,Z3094⟩⟩,⟨⟨Z465,(R (R Z4393 u90 90) u106 106),Z465,Z465⟩,⟨Z1494,Z5741,Z1494,Z1494⟩,⟨(R u102 Z2394 102),(R (R Z6887 u24 24) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3218,Z7747,Z3218,Z3218⟩⟩,⟨⟨Z689,Z4753,Z689,Z689⟩,⟨Z1808,Z6244,Z1808,Z1808⟩,⟨(R u113 Z2727 113),Z7151,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3395⟩,⟨⟨Z917,Z5125,Z917,Z917⟩,⟨Z1977,Z6478,Z1977,Z1977⟩,⟨(R Z2909 u88 88),(R (R Z7509 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z5186,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z2030,Z6572,Z2030,Z2030⟩,⟨Z2968,(R (R Z7529 u24 24) u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z320 15),(R Z3996 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1314 u18 18),(R (R Z5571 u90 90) u106 106),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2218,Z6822,Z2218,Z2218⟩,⟨Z3120,Z7646,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z551 79),Z4460,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1535 86),(R Z5844 u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2537 113),Z6998,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3251 127),Z7772,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z716,(R Z4820 u90 90),Z716,Z716⟩,⟨(R u36 Z1833 36),(R (R Z6350 u24 24) u88 88),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u86 Z2788 86),(R (R Z7319 u24 24) u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5446,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2083,Z6652,Z2083,Z2083⟩,⟨(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R Z7546 u24 24) u88 88),(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R (R Z3015 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R Z378 u24 24),Z4148,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1395,(R Z5633 u106 106),Z1395,Z1395⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6842,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3153 127),Z7685,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4536,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1628 u24 24),(R (R Z5976 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2621 113),(R (R Z7090 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7816,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4880,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1900 102),(R (R Z6380 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2840 127),(R (R Z7410 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3842,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,(R Z5491 u106 106),Z1167,Z1167⟩,⟨(R Z2131 u106 106),Z6735,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3057 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4348,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5692 u106 106),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u48 Z2352 48),Z6866,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3199,Z7726,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z647 79),(R Z4672 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6068,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2669 u20 20),Z7129,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3321,Z7845,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z766 15),Z5101,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1965 102),Z6428,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2884 u24 24),(R (R Z7497 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z3879,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5530 u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2149,(R (R Z6799 u24 24) u88 88),Z2149,Z2149⟩,⟨Z3101,Z7602,Z3101,Z3101⟩⟩,⟨⟨(R Z481 u12 12),(R Z4404 u90 90),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1499,Z5746,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6946 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3222,Z7751,Z3222,Z3222⟩⟩,⟨⟨Z693,(R Z4761 u106 106),Z693,Z693⟩,⟨(R Z1814 u100 100),Z6264,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2739 113),Z7159,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3413⟩,⟨⟨(R Z940 u20 20),Z5136,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1990,Z6492,Z1990,Z1990⟩,⟨(R u49 Z2920 49),(R (R Z7513 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3746,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1038,(R Z5419 u90 90),Z1038,Z1038⟩,⟨(R u48 Z2038 48),Z6588,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2978,(R (R Z7533 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z335 79),Z4020,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1350,(R Z5580 u90 90),Z1350,Z1350⟩,⟨Z2237,Z6827,Z2237,Z2237⟩,⟨Z3124,Z7650,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z593 76),Z4484,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1542,(R Z5851 u106 106),Z1542,Z1542⟩,⟨(R u49 Z2544 49),Z7034,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3255 127),Z7780,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z720,Z4827,Z720,Z720⟩,⟨(R u36 Z1837 36),(R (R Z6358 u24 24) u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R (R Z7398 u24 24) u88 88),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1112 86),Z5453,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2090,Z6672,Z2090,Z2090⟩,⟨(R u63 Z3019 63),(R (R Z7550 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4164 u106 106),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1415 u12 12) u20 20),Z5641,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2312,Z6846,Z2312,Z2312⟩,⟨(R u127 Z3164 127),Z7693,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4624 u106 106),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1653 u88 88),Z6000,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2632 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3271 63),Z7823,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4886 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,(R (R Z6388 u24 24) u88 88),Z1923,Z1923⟩,⟨(R u127 Z2849 127),Z7445,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3858,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1179 u88 88),Z5506,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2137,Z6746,Z2137,Z2137⟩,⟨Z3068,(R (R Z7566 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z441 65),Z4368,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1456,Z5730,Z1456,Z1456⟩,⟨(R u48 Z2360 48),Z6870,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3208,Z7734,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z658 79),Z4692,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1727 36),(R (R Z6114 u24 24) u88 88),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u84 Z2691 84),Z7134,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3327⟩,⟨⟨(R u79 Z786 79),(R (R Z5108 u90 90) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1969 102),Z6450,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2891,(R (R Z7501 u24 24) u88 88),Z2891,Z2891⟩,Z3632⟩⟩,⟨⟨⟨(R u102 Z277 102),Z3883,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1287 u81 81),(R Z5536 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2153,(R (R Z6803 u24 24) u88 88),Z2153,Z2153⟩,⟨Z3108,Z7624,Z3108,Z3108⟩⟩,⟨⟨(R Z485 u12 12),(R Z4413 u90 90),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1504,(R Z5817 u106 106),Z1504,Z1504⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z6950 u24 24) u88 88),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3227,Z7755,Z3227,Z3227⟩⟩,⟨⟨Z702,Z4801,Z702,Z702⟩,⟨(R u36 Z1820 36),(R (R Z6294 u24 24) u88 88),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2750,Z7166,Z2750,Z2750⟩,Z3420⟩,⟨⟨(R u84 Z950 84),Z5143,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2006,Z6532,Z2006,Z2006⟩,⟨(R u113 Z2940 113),(R (R Z7517 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 (R u82 Z999 82) 84),Z5167,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2016,Z6552,Z2016,Z2016⟩,⟨(R u113 Z2953 113),(R (R Z7522 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3942,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1295,(R (R Z5559 u90 90) u106 106),Z1295,Z1295⟩,⟨Z2162,Z6809,Z2162,Z2162⟩,⟨Z3113,Z7638,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z525 15),(R Z4420 u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1513,Z5830,Z1513,Z1513⟩,⟨(R u49 Z2518 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3237 63),Z7762,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z708,Z4811,Z708,Z708⟩,⟨(R u36 Z1826 36),Z6310,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7308 u24 24) u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3460⟩⟩,⟨⟨⟨Z88,Z3761,Z88,Z88⟩,⟨(R u86 Z1053 86),(R Z5430 u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u36 Z2049 36),Z6612,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2986,(R (R Z7538 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z346 79),Z4044,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1382,Z5596,Z1382,Z1382⟩,⟨(R u48 Z2243 48),Z6834,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3136 63),Z7657,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u76 Z601 76),Z4508,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5872,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,(R (R Z7083 u24 24) u88 88),Z2594,Z2594⟩,⟨(R u127 Z3260 127),Z7788,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4851,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,(R (R Z6368 u24 24) u88 88),Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R (R Z7403 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3543⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3823,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5462,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2108,Z6710,Z2108,Z2108⟩,⟨(R u63 Z3036 63),(R (R Z7555 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z405 u88 88),Z4188,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u76 Z1426 76),Z5658,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2343,Z6852,Z2343,Z2343⟩,⟨Z3183,Z7701,Z3183,Z3183⟩⟩,⟨⟨Z618,Z4648,Z618,Z618⟩,⟨Z1659,Z6024,Z1659,Z1659⟩,⟨Z2645,Z7107,Z2645,Z2645⟩,⟨(R u127 Z3292 127),Z7833,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4903,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1957 102),(R (R Z6398 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2860,(R (R Z7489 u24 24) u88 88),Z2860,Z2860⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3866,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1256,(R (R Z5514 u90 90) u106 106),Z1256,Z1256⟩,⟨Z2142,Z6790,Z2142,Z2142⟩,⟨Z3087,Z7579,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z452 65),(R Z4379 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1479,(R Z5736 u106 106),Z1479,Z1479⟩,⟨(R u102 Z2382 102),Z6880,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3214,Z7740,Z3214,Z3214⟩⟩,⟨⟨Z682,Z4724,Z682,Z682⟩,⟨(R u36 Z1771 36),Z6168,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2712 49),Z7142,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5115,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1974 102),Z6472,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2906,(R (R Z7506 u24 24) u88 88),Z2906,Z2906⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1006 84),(R Z5176 u106 106),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2027,Z6564,Z2027,Z2027⟩,⟨Z2961,(R (R Z7526 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z308 15),Z3970,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1304,(R (R Z5567 u90 90) u106 106),Z1304,Z1304⟩,⟨(R Z2212 u47 47),Z6818,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3117,Z7642,Z3117,Z3117⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4444 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1529,(R Z5840 u106 106),Z1529,Z1529⟩,⟨(R u113 Z2532 113),Z6973,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3248 127),Z7766,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z713,(R Z4815 u90 90),Z713,Z713⟩,⟨(R u36 Z1830 36),Z6326,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2781,(R (R Z7316 u24 24) u88 88),Z2781,Z2781⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1063,Z5440,Z1063,Z1063⟩,⟨Z2066,Z6632,Z2066,Z2066⟩,⟨Z2992,(R (R Z7542 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z375,(R Z4136 u90 90),Z375,Z375⟩,⟨Z1392,Z5606,Z1392,Z1392⟩,⟨(R u48 Z2254 48),Z6838,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3140 63),Z7675,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4527 u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5960,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),(R (R Z7087 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3264,Z7795,Z3264,Z3264⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4858,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1894 u38 38),(R (R Z6374 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2826 63),(R (R Z7407 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3560⟩⟩,⟨⟨⟨Z194,Z3830,Z194,Z194⟩,⟨(R Z1153 u24 24),Z5483,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2125,Z6722,Z2125,Z2125⟩,⟨(R u127 Z3050 127),(R (R Z7559 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4328,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5688 u106 106),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2348,Z6863,Z2348,Z2348⟩,⟨Z3196,Z7717,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z634 15),(R Z4663 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6054,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2658,Z7118,Z2658,Z2658⟩,⟨(R u127 Z3299 127),Z7839,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z5095 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1962 102),Z6412,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2880,(R (R Z7494 u24 24) u88 88),Z2880,Z2880⟩,Z3614⟩⟩,⟨⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1274,(R (R Z5525 u90 90) u106 106),Z1274,Z1274⟩,⟨Z2146,(R (R Z6796 u24 24) u88 88),Z2146,Z2146⟩,⟨Z3096,Z7591,Z3096,Z3096⟩⟩,⟨⟨Z477,(R (R Z4395 u90 90) u106 106),Z477,Z477⟩,⟨Z1495,Z5742,Z1495,Z1495⟩,⟨(R (R Z2397 u106 106) u112 112),Z6898,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3219,Z7748,Z3219,Z3219⟩⟩,⟨⟨Z690,(R Z4754 u90 90),Z690,Z690⟩,⟨Z1809,Z6252,Z1809,Z1809⟩,⟨(R u113 Z2731 113),Z7154,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3397⟩,⟨⟨Z934,Z5127,Z934,Z934⟩,⟨Z1978,Z6486,Z1978,Z1978⟩,⟨(R Z2910 u88 88),(R (R Z7510 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1016 84),Z5191,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u48 (R u36 Z2035 36) 48),Z6576,(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨Z2972,(R (R Z7530 u24 24) u88 88),Z2972,Z2972⟩⟩,⟨⟨(R u79 Z328 79),Z4000,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,(R Z5574 u90 90),Z1341,Z1341⟩,⟨Z2223,Z6823,Z2223,Z2223⟩,⟨Z3121,Z7647,Z3121,Z3121⟩⟩,⟨⟨(R u79 Z555 79),Z4464,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1536,(R Z5845 u106 106),Z1536,Z1536⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z7000,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨(R u127 Z3252 127),Z7777,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z717,(R Z4823 u90 90),Z717,Z717⟩,⟨(R u36 Z1834 36),(R (R Z6352 u24 24) u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z7349,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z5447 u106 106),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2084,Z6656,Z2084,Z2084⟩,⟨(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R Z7547 u24 24) u88 88),(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R (R Z3016 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R Z379 u24 24),Z4160,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1398,(R Z5635 u106 106),Z1398,Z1398⟩,⟨Z2295,Z6843,Z2295,Z2295⟩,⟨(R u127 Z3154 127),Z7688,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z610 76),Z4544,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1629,Z5986,Z1629,Z1629⟩,⟨(R u113 Z2622 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3268 63),Z7819,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4881,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1901 102),(R (R Z6382 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2841 127),Z7416,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3847,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1168,(R Z5492 u106 106),Z1168,Z1168⟩,⟨(R Z2133 u106 106),Z6738,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3061 127),(R (R Z7563 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4352,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,Z5706,Z1447,Z1447⟩,⟨Z2354,Z6867,Z2354,Z2354⟩,⟨Z3200,Z7729,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),Z4676,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6090,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2678,Z7131,Z2678,Z2678⟩,⟨Z3324,Z7847,Z3324,Z3324⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5102 u90 90),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u102 Z1966 102),Z6436,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2885 u24 24),(R (R Z7498 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3618⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z3880,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5531 u90 90),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2150,(R (R Z6800 u24 24) u88 88),Z2150,Z2150⟩,⟨Z3105,Z7608,Z3105,Z3105⟩⟩,⟨⟨(R Z482 u12 12),(R Z4409 u90 90),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1500,Z5750,Z1500,Z1500⟩,⟨(R u48 Z2465 48),(R (R Z6947 u24 24) u88 88),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3224,Z7752,Z3224,Z3224⟩⟩,⟨⟨Z694,Z4765,Z694,Z694⟩,⟨(R Z1815 u100 100),Z6276,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2743 113),Z7160,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3415⟩,⟨⟨(R Z941 u20 20),Z5137,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2001 u47 47),Z6496,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u49 Z2921 49),(R (R Z7514 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1046 u22 22),(R Z5420 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u48 Z2039 48),Z6590,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2979,(R (R Z7534 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z340 79),(R Z4024 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1351,(R Z5584 u90 90),Z1351,Z1351⟩,⟨Z2238,Z6828,Z2238,Z2238⟩,⟨(R u63 Z3125 63),Z7651,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4488 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u86 Z1546 86),(R Z5852 u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2546 49),(R (R Z7054 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3256 127),Z7782,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z721,(R Z4831 u106 106),Z721,Z721⟩,⟨(R u36 Z1838 36),(R (R Z6360 u24 24) u88 88),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R (R Z7399 u24 24) u88 88),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5456,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2096,Z6676,Z2096,Z2096⟩,⟨(R u63 Z3023 63),(R (R Z7551 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z401,Z4168,Z401,Z401⟩,⟨(R (R Z1418 u12 12) u20 20),Z5646,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R Z2318 u47 47),Z6847,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3165 127),Z7694,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z614 76),Z4628,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R Z1654 u88 88),Z6004,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2633 113),Z7095,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7824,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4887 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1952 102),(R (R Z6390 u24 24) u88 88),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u127 Z2850 127),Z7450,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3860,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1180 u88 88),Z5507,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2138,(R (R Z6765 u24 24) u88 88),Z2138,Z2138⟩,⟨Z3071,Z7567,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z446 65),(R Z4371 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1464,Z5731,Z1464,Z1464⟩,⟨(R u48 Z2361 48),Z6873,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3209,Z7736,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z659 79),Z4700,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1737 u38 38),(R (R Z6116 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2694 u100 100) u114 114),Z7135,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,Z3328⟩,⟨⟨(R u79 Z787 79),(R Z5110 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1970 102),Z6452,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2896,(R (R Z7502 u24 24) u88 88),Z2896,Z2896⟩,Z3635⟩⟩,⟨⟨⟨(R u86 Z281 86),Z3885,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1289,(R Z5537 u90 90),Z1289,Z1289⟩,⟨Z2154,(R (R Z6804 u24 24) u88 88),Z2154,Z2154⟩,⟨Z3109,Z7629,Z3109,Z3109⟩⟩,⟨⟨(R u76 Z486 76),(R Z4415 u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1506,(R Z5818 u106 106),Z1506,Z1506⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z6951 u24 24) u88 88),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3228,Z7756,Z3228,Z3228⟩⟩,⟨⟨Z703,Z4802,Z703,Z703⟩,⟨(R u36 Z1821 36),(R (R Z6296 u24 24) u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2753,Z7167,Z2753,Z2753⟩,Z3451⟩,⟨⟨(R u84 Z951 84),Z5145,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2007,Z6536,Z2007,Z2007⟩,⟨(R u113 Z2943 113),(R (R Z7518 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3710,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z5172 u106 106),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2022,Z6553,Z2022,Z2022⟩,⟨(R u113 Z2955 113),(R (R Z7523 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3950,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1298,(R Z5563 u90 90),Z1298,Z1298⟩,⟨Z2189,Z6812,Z2189,Z2189⟩,⟨Z3114,Z7639,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z531 15),Z4424,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1516,Z5831,Z1516,Z1516⟩,⟨(R u49 Z2524 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3238 63),Z7763,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z709,Z4812,Z709,Z709⟩,⟨(R u36 Z1827 36),Z6312,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7309 u24 24) u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1057 86),Z5432,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u48 Z2050 48),Z6616,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2987,(R (R Z7539 u24 24) u88 88),Z2987,Z2987⟩⟩,⟨⟨Z349,Z4048,Z349,Z349⟩,⟨Z1388,Z5600,Z1388,Z1388⟩,⟨(R u48 (R u36 Z2247 36) 48),Z6835,(R u48 (R u36 Z2247 36) 48),(R u48 (R u36 Z2247 36) 48)⟩,⟨(R u63 Z3137 63),Z7658,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u76 Z602 76),Z4512,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5902,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2595 49),(R (R Z7084 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3261 127),Z7790,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4852 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1885,(R (R Z6370 u24 24) u88 88),Z1885,Z1885⟩,⟨(R u63 Z2815 63),(R (R Z7404 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3553⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3826,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1129,Z5463,Z1129,Z1129⟩,⟨Z2109,(R (R Z6717 u24 24) u88 88),Z2109,Z2109⟩,⟨(R u63 Z3037 63),(R (R Z7556 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,(R Z4316 u90 90),Z406,Z406⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5660,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2344,Z6853,Z2344,Z2344⟩,⟨Z3189,Z7702,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z621 15),(R Z4652 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6028,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,Z7108,Z2647,Z2647⟩,⟨(R u127 Z3294 127),Z7834,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5088 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1958 102),(R (R Z6400 u24 24) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2862,(R (R Z7490 u24 24) u88 88),Z2862,Z2862⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3868,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1259,(R Z5518 u90 90),Z1259,Z1259⟩,⟨Z2143,(R (R Z6793 u24 24) u88 88),Z2143,Z2143⟩,⟨Z3091,Z7584,Z3091,Z3091⟩⟩,⟨⟨Z455,(R Z4380 u90 90),Z455,Z455⟩,⟨Z1480,(R Z5737 u106 106),Z1480,Z1480⟩,⟨(R u102 Z2383 102),Z6881,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3215,Z7744,Z3215,Z3215⟩⟩,⟨⟨Z683,Z4728,Z683,Z683⟩,⟨(R u36 Z1772 36),(R (R Z6238 u24 24) u88 88),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2717 49),Z7144,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3380⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5116,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1975 102),Z6474,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2907 u88 88),(R (R Z7507 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R Z5177 u106 106),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z2028,Z6566,Z2028,Z2028⟩,⟨Z2965,(R (R Z7527 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z309 15),Z3980,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1307,(R (R Z5569 u90 90) u106 106),Z1307,Z1307⟩,⟨(R Z2214 u47 47),Z6819,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3118,Z7643,Z3118,Z3118⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4448,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1530,(R Z5841 u106 106),Z1530,Z1530⟩,⟨(R u113 Z2534 113),Z6992,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3249 127),Z7767,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z714,(R Z4818 u90 90),Z714,Z714⟩,⟨(R u36 Z1831 36),Z6332,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u86 Z2783 86),(R (R Z7317 u24 24) u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1075 u81 81),Z5441,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u102 Z2072 102),Z6636,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R Z3012 u106 106) u114 114),(R (R Z7543 u24 24) u88 88),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩⟩,⟨⟨(R Z376 u24 24),Z4140,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1393,Z5607,Z1393,Z1393⟩,⟨(R u48 (R u36 Z2259 36) 48),Z6839,(R u48 (R u36 Z2259 36) 48),(R u48 (R u36 Z2259 36) 48)⟩,⟨(R u127 Z3151 127),Z7677,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4528 u106 106),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5972,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2609 49),(R (R Z7088 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3265 63),Z7799,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4876 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1896 u38 38),(R (R Z6376 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2834 127),(R (R Z7408 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3831,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1154 u24 24),(R Z5488 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2128,Z6728,Z2128,Z2128⟩,⟨(R u127 Z3051 127),(R (R Z7560 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4340,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u84 Z1438 84),(R Z5690 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u48 Z2349 48),Z6864,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3197,Z7719,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z645 79),(R Z4664 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6056,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2661 36),Z7127,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨(R Z3316 u112 112),Z7841,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z761 15),Z5099,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1963 102),Z6416,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2882 u24 24),(R (R Z7495 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3615⟩⟩,⟨⟨⟨Z258,Z3876,Z258,Z258⟩,⟨Z1277,(R Z5526 u90 90),Z1277,Z1277⟩,⟨Z2147,(R (R Z6797 u24 24) u88 88),Z2147,Z2147⟩,⟨Z3099,Z7594,Z3099,Z3099⟩⟩,⟨⟨Z478,(R (R Z4396 u90 90) u106 106),Z478,Z478⟩,⟨Z1496,Z5744,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6918 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3220,Z7749,Z3220,Z3220⟩⟩,⟨⟨Z691,Z4756,Z691,Z691⟩,⟨(R Z1812 u100 100),Z6256,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2732 113),Z7155,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3399⟩,⟨⟨Z935,(R Z5131 u106 106),Z935,Z935⟩,⟨Z1980,Z6488,Z1980,Z1980⟩,⟨(R Z2911 u88 88),(R (R Z7511 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3739,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R u84 Z1021 84) u88 88),Z5192,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u36 Z2036 36),Z6580,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2976,(R (R Z7531 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z331 79),Z4004,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1343,(R Z5576 u90 90),Z1343,Z1343⟩,⟨Z2224,Z6825,Z2224,Z2224⟩,⟨Z3122,Z7648,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z556 79),Z4468,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1540 86),(R Z5846 u106 106),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2542 49),Z7006,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3253 127),Z7778,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z718,(R Z4824 u90 90),Z718,Z718⟩,⟨(R u36 Z1835 36),(R (R Z6354 u24 24) u88 88),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u102 Z2793 102),Z7359,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3778,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1110 86),Z5451,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2086,Z6660,Z2086,Z2086⟩,⟨(R (R (R Z3017 u90 90) u106 106) u114 114),(R (R Z7548 u24 24) u88 88),(R (R (R Z3017 u90 90) u106 106) u114 114),(R (R (R Z3017 u90 90) u106 106) u114 114)⟩⟩,⟨⟨Z383,(R Z4161 u106 106),Z383,Z383⟩,⟨Z1401,(R Z5636 u106 106),Z1401,Z1401⟩,⟨Z2300,Z6844,Z2300,Z2300⟩,⟨(R u127 Z3162 127),Z7690,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z611 76),Z4548,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1630 u24 24),Z5990,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2623 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3269 63),Z7820,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4882,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1905 102),(R (R Z6384 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2846 127),Z7426,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3848,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1176 u88 88),(R Z5493 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2134 u106 106),Z6739,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3062 127),(R (R Z7564 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4360,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1452,Z5707,Z1452,Z1452⟩,⟨Z2355,Z6868,Z2355,Z2355⟩,⟨Z3201,Z7730,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),Z4684,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,Z6098,Z1712,Z1712⟩,⟨(R u84 Z2680 84),Z7132,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3325,Z7850,Z3325,Z3325⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5103 u90 90),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u102 Z1967 102),Z6446,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2886,(R (R Z7499 u24 24) u88 88),Z2886,Z2886⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z3881,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5534 u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2151,(R (R Z6801 u24 24) u88 88),Z2151,Z2151⟩,⟨Z3106,Z7615,Z3106,Z3106⟩⟩,⟨⟨(R Z483 u12 12),(R Z4411 u90 90),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1501,Z5751,Z1501,Z1501⟩,⟨(R u48 (R Z2475 u47 47) 48),(R (R Z6948 u24 24) u88 88),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3225,Z7753,Z3225,Z3225⟩⟩,⟨⟨Z695,Z4767,Z695,Z695⟩,⟨Z1817,Z6280,Z1817,Z1817⟩,⟨(R u113 Z2744 113),Z7162,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3417⟩,⟨⟨(R u84 Z948 84),(R Z5141 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2002 u47 47),Z6516,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u49 Z2927 49),(R (R Z7515 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3758,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1048 u22 22),(R (R Z5424 u90 90) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2040,Z6596,Z2040,Z2040⟩,⟨Z2980,(R (R Z7535 u24 24) u88 88),Z2980,Z2980⟩⟩,⟨⟨(R u79 Z341 79),Z4028,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1356,(R Z5585 u90 90),Z1356,Z1356⟩,⟨Z2240,Z6829,Z2240,Z2240⟩,⟨(R u63 Z3126 63),Z7654,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z595 76),Z4492,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1549 u90 90),Z5856,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2547 49),Z7065,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3257 127),Z7783,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z722,Z4836,Z722,Z722⟩,⟨(R u36 Z1839 36),(R (R Z6362 u24 24) u88 88),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2806,(R (R Z7400 u24 24) u88 88),Z2806,Z2806⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3814,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z5457 u106 106),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2102,Z6684,Z2102,Z2102⟩,⟨(R u63 Z3024 63),(R (R Z7552 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z402 u88 88),Z4172,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1419 u12 12) u20 20),Z5650,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R Z2319 u47 47),Z6849,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3166 127),Z7695,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z615 76),Z4632,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1655,Z6008,Z1655,Z1655⟩,⟨(R u113 Z2634 113),Z7096,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3273 63),Z7827,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4888 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1953 102),(R (R Z6392 u24 24) u88 88),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u127 Z2852 127),Z7458,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,Z5508,Z1235,Z1235⟩,⟨Z2139,(R (R Z6779 u24 24) u88 88),Z2139,Z2139⟩,⟨Z3080,Z7568,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z447 65),(R Z4372 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1470,(R Z5732 u106 106),Z1470,Z1470⟩,⟨(R u48 Z2364 48),Z6874,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3210,Z7737,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z660 79),Z4701,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114),Z6132,(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114),(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114)⟩,⟨Z2700,Z7136,Z2700,Z2700⟩,Z3372⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5112 u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1971 102),Z6456,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2897,(R (R Z7503 u24 24) u88 88),Z2897,Z2897⟩,Z3637⟩⟩,⟨⟨⟨(R u102 Z282 102),Z3886,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1291,(R Z5539 u90 90),Z1291,Z1291⟩,⟨Z2155,(R (R Z6805 u24 24) u88 88),Z2155,Z2155⟩,⟨Z3110,Z7633,Z3110,Z3110⟩⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),(R Z4416 u90 90),(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨Z1507,(R Z5820 u106 106),Z1507,Z1507⟩,⟨(R u48 (R Z2479 u47 47) 48),(R (R Z6952 u24 24) u88 88),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3229,Z7758,Z3229,Z3229⟩⟩,⟨⟨Z704,(R Z4806 u106 106),Z704,Z704⟩,⟨(R u36 Z1822 36),Z6302,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2755,Z7169,Z2755,Z2755⟩,Z3452⟩,⟨⟨(R u84 Z952 84),Z5146,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2009,Z6540,Z2009,Z2009⟩,⟨(R u113 Z2946 113),(R (R Z7519 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1004 84),(R Z5173 u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2024,Z6556,Z2024,Z2024⟩,⟨(R u113 Z2956 113),(R (R Z7524 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3954,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1300,(R Z5564 u90 90),Z1300,Z1300⟩,⟨Z2191,Z6813,Z2191,Z2191⟩,⟨Z3115,Z7640,Z3115,Z3115⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4428,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1519,Z5836,Z1519,Z1519⟩,⟨(R u113 Z2530 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3241 63),Z7764,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z710,(R Z4813 u90 90),Z710,Z710⟩,⟨(R u36 Z1828 36),Z6316,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7310 u24 24) u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1058 86),Z5435,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u102 Z2059 102),Z6624,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2989,(R (R Z7540 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z353,Z4132,Z353,Z353⟩,⟨Z1389,(R Z5601 u106 106),Z1389,Z1389⟩,⟨(R u48 Z2248 48),Z6836,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3138 63),Z7659,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u76 Z603 76),Z4524,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5934,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2596 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3262 127),Z7793,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4853,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1886,(R (R Z6372 u24 24) u88 88),Z1886,Z1886⟩,⟨(R u63 Z2823 63),(R (R Z7405 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3555⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3827,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1141,(R Z5481 u106 106),Z1141,Z1141⟩,⟨Z2121,Z6719,Z2121,Z2121⟩,⟨(R u127 Z3045 127),(R (R Z7557 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4320,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1429 84),Z5661,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2345,Z6854,Z2345,Z2345⟩,⟨Z3194,Z7704,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R Z4656 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6046 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2652,Z7112,Z2652,Z2652⟩,⟨(R u127 Z3295 127),Z7836,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z755 79),Z5090,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1959 102),Z6408,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2871,(R (R Z7491 u24 24) u88 88),Z2871,Z2871⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3873,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1260,(R Z5520 u90 90),Z1260,Z1260⟩,⟨Z2144,(R (R Z6794 u24 24) u88 88),Z2144,Z2144⟩,⟨Z3092,Z7587,Z3092,Z3092⟩⟩,⟨⟨Z459,(R Z4392 u90 90),Z459,Z459⟩,⟨Z1481,Z5740,Z1481,Z1481⟩,⟨Z2384,Z6882,Z2384,Z2384⟩,⟨Z3216,Z7745,Z3216,Z3216⟩⟩,⟨⟨Z688,Z4732,Z688,Z688⟩,⟨(R u36 Z1773 36),(R (R Z6240 u24 24) u88 88),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2719 49),Z7149,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3392⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5120 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1976 102),Z6476,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R Z2908 u88 88),(R (R Z7508 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z5185,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z2029,Z6568,Z2029,Z2029⟩,⟨Z2966,(R (R Z7528 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z317 15),Z3992,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1310 u18 18),(R (R Z5570 u90 90) u106 106),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2217,Z6820,Z2217,Z2217⟩,⟨Z3119,Z7645,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z550 79),Z4452,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1534 86),(R Z5842 u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2535 113),Z6995,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3250 127),Z7768,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z715,(R (R Z4819 u90 90) u106 106),Z715,Z715⟩,⟨(R u36 Z1832 36),Z6336,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u102 Z2787 102),(R (R Z7318 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3769,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5443,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6637,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R (R Z3013 u90 90) u114 114),(R (R Z7545 u24 24) u88 88),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R Z377 u24 24),Z4144,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1394,Z5630,Z1394,Z1394⟩,⟨(R u76 Z2278 76),Z6841,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3152 127),Z7679,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z607 76),Z4532,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1606,(R (R Z5974 u24 24) u88 88),Z1606,Z1606⟩,⟨(R u49 Z2610 49),(R (R Z7089 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3266 63),Z7812,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4878,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1899 102),(R (R Z6378 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2837 127),(R (R Z7409 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3832,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1155,(R Z5489 u106 106),Z1155,Z1155⟩,⟨(R Z2130 u106 106),(R (R Z6734 u24 24) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3056 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4344 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u76 Z1439 76),(R Z5691 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u48 Z2351 48),Z6865,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3198,Z7724,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z646 79),(R Z4668 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6062,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2664 36),Z7128,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3317,Z7842,Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5100,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u102 Z1964 102),Z6420,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R Z2883 u24 24),(R (R Z7496 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3616⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3878,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1280,(R Z5529 u90 90),Z1280,Z1280⟩,⟨Z2148,(R (R Z6798 u24 24) u88 88),Z2148,Z2148⟩,⟨Z3100,Z7601,Z3100,Z3100⟩⟩,⟨⟨(R Z480 u12 12),(R Z4400 u90 90),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1497,Z5745,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6932 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3221,Z7750,Z3221,Z3221⟩⟩,⟨⟨Z692,Z4757,Z692,Z692⟩,⟨(R Z1813 u100 100),Z6260,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2738 113),Z7158,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3412⟩,⟨⟨(R Z939 u20 20),Z5135,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1989,Z6490,Z1989,Z1989⟩,⟨Z2912,(R (R Z7512 u24 24) u88 88),Z2912,Z2912⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3741,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R Z5418 u90 90),Z1023,Z1023⟩,⟨(R u36 Z2037 36),Z6584,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2977,(R (R Z7532 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z334 79),Z4008,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1349,(R Z5579 u90 90),Z1349,Z1349⟩,⟨Z2236,Z6826,Z2236,Z2236⟩,⟨Z3123,Z7649,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z557 79),Z4472,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u86 Z1541 86),(R Z5850 u106 106),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2543 49),Z7013,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3254 127),Z7779,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z719,(R Z4825 u90 90),Z719,Z719⟩,⟨(R u36 Z1836 36),(R (R Z6356 u24 24) u88 88),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u86 Z2794 86),Z7363,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3797,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1111 86),Z5452,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2089,Z6669,Z2089,Z2089⟩,⟨Z3018,(R (R Z7549 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z386,(R Z4163 u106 106),Z386,Z386⟩,⟨Z1407,(R Z5637 u106 106),Z1407,Z1407⟩,⟨Z2302,Z6845,Z2302,Z2302⟩,⟨(R u127 Z3163 127),Z7692,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4552,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1631 u24 24),Z5996,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2624 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7822,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4884 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1906 102),(R (R Z6386 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2847 127),Z7444,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3854,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1177 u88 88),Z5502,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,Z6745,Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R (R Z7565 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4364,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1455,(R Z5725 u106 106),Z1455,Z1455⟩,⟨Z2358,Z6869,Z2358,Z2358⟩,⟨Z3203,Z7731,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z657 79),Z4688,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1726 36),Z6108,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u84 Z2682 84),Z7133,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3326,Z7852,Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5104 u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1968 102),Z6448,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2888,(R (R Z7500 u24 24) u88 88),Z2888,Z2888⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),Z3882,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5535 u90 90) u106 106),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2152,(R (R Z6802 u24 24) u88 88),Z2152,Z2152⟩,⟨Z3107,Z7620,Z3107,Z3107⟩⟩,⟨⟨Z484,(R Z4412 u90 90),Z484,Z484⟩,⟨Z1503,Z5752,Z1503,Z1503⟩,⟨(R u48 (R Z2476 u47 47) 48),(R (R Z6949 u24 24) u88 88),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3226,Z7754,Z3226,Z3226⟩⟩,⟨⟨Z697,(R Z4799 u90 90),Z697,Z697⟩,⟨(R u36 Z1819 36),Z6292,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2745 113),Z7163,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3418⟩,⟨⟨(R u84 Z949 84),Z5142,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2004,Z6522,Z2004,Z2004⟩,⟨(R u49 Z2932 49),(R (R Z7516 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1051 86),(R Z5428 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u48 (R u36 Z2047 36) 48),Z6600,(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨Z2981,(R (R Z7536 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z343 79),Z4032,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1364,(R Z5586 u90 90),Z1364,Z1364⟩,⟨Z2241,Z6830,Z2241,Z2241⟩,⟨(R u63 Z3127 63),Z7655,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4496,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5867,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),(R (R Z7068 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3258 127),Z7786,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z723,Z4838,Z723,Z723⟩,⟨(R u36 Z1840 36),(R (R Z6364 u24 24) u88 88),(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u63 Z2808 63),(R (R Z7401 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3540⟩⟩,⟨⟨⟨Z139,Z3816,Z139,Z139⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5459,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2104,Z6688,Z2104,Z2104⟩,⟨(R u63 Z3025 63),(R (R Z7553 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z403 u88 88),Z4180,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5652,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2328,Z6850,Z2328,Z2328⟩,⟨Z3175,Z7696,Z3175,Z3175⟩⟩,⟨⟨(R u76 Z616 76),Z4640,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R Z1656 u88 88),Z6016,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2635 113),Z7097,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7829,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4897,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1954 102),(R (R Z6394 u24 24) u88 88),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2855,Z7465,Z2855,Z2855⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3863,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,(R Z5509 u90 90),Z1236,Z1236⟩,⟨Z2140,Z6783,Z2140,Z2140⟩,⟨Z3085,Z7577,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z449 65),(R Z4376 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,(R Z5733 u106 106),Z1471,Z1471⟩,⟨Z2367,Z6875,Z2367,Z2367⟩,⟨Z3212,Z7738,Z3212,Z3212⟩⟩,⟨⟨Z669,Z4704,Z669,Z669⟩,⟨Z1765,Z6136,Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z7139,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3375⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5113 u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u102 Z1972 102),Z6462,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2899,(R (R Z7504 u24 24) u88 88),Z2899,Z2899⟩,Z3639⟩⟩,⟨⟨⟨(R u102 (R u86 Z283 86) 102),Z3926,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1292,(R Z5540 u90 90),Z1292,Z1292⟩,⟨Z2156,Z6807,Z2156,Z2156⟩,⟨Z3111,Z7634,Z3111,Z3111⟩⟩,⟨⟨Z512,(R Z4417 u90 90),Z512,Z512⟩,⟨Z1510,(R Z5821 u106 106),Z1510,Z1510⟩,⟨(R u49 Z2510 49),(R (R Z6953 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3232 63),Z7759,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z705,Z4808,Z705,Z705⟩,⟨(R u36 Z1824 36),Z6304,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2764,Z7170,Z2764,Z2764⟩,Z3456⟩,⟨⟨(R Z969 u81 81),Z5147,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2010,Z6544,Z2010,Z2010⟩,⟨(R u113 Z2947 113),(R (R Z7520 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3703⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29814 ok29814)
