import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s30104 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 8707773033276978577468) (lf 90117)) (node (lf 1035923583015338118) (lf 9297969740255699828752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551710733) (lf 927847081992372288) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315699) (lf 846758102933405716) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944059559947) (lf 927848736091652124) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816485367955) (lf 7084387479601361141788) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804250415315) (lf 9298239996915272777818) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812360920) (lf 6789203536828359393292) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 83418980840616371454885892) (lf 864791194952532022) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651826838) (lf 1116998268757737512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942187) (lf 945860935041040404) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 127556637589524) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663780156267462668) (lf 1135020368882270286) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115557138589) (lf 8855355988668131672116) (lf 106115557138589) (lf 106115557138589)) (node (lf 9224444023324234301610) (lf 118760075100216) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326251) (lf 7453331373773036159014) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1204363) (lf 3506553) (lf 1099008064738984044) (lf 1204363)) (node (lf 15772016811) (lf 9150503874056812068880) (lf 15772016811) (lf 15772016811)) (node (lf 1062970472097464460) (lf 9298276011418640646208) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104664576181) (lf 828760197098307634) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13758472325) (lf 102265520603176) (lf 13758472325) (lf 13758472325)) (node (lf 64325524299827) (lf 8855355975473992138780) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357961242) (lf 105012756807692) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 9002920912068589207564) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237127) (lf 864793393975787578) (lf 1237127) (lf 1237127)) (node (lf 12953526455) (lf 1117010363385823272) (lf 12953526455) (lf 12953526455)) (node (lf 8929278100447367282850) (lf 13288333348) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105593) (lf 828753594659684388) (lf 2105593) (lf 2105593))) (node (node (lf 990895282651824268) (lf 1117010368419266646) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1564859) (lf 9150666023434607001652) (lf 1564859) (lf 1564859)) (node (lf 16980517101) (lf 15570878655) (lf 16980517101) (lf 16980517101)) (node (lf 3440955) (lf 9003074048749571244070) (lf 3440955) (lf 3440955)))) (node (node (node (lf 81373256810629) (lf 734172510832263184) (lf 134155989614708) (lf 81373256810629)) (node (lf 25841409253391) (lf 9298122862643030704144) (lf 25841409253391) (lf 25841409253391)) (node (lf 647185) (lf 9298239989218691383372) (lf 647185) (lf 647185)) (node (lf 7986667575) (lf 115462009585746) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842263877932630150) (lf 878300895061114926) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716973740181) (lf 9150566931048665137180) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725718605909) (lf 129755190984812) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245789) (lf 1098959680723779604) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 101165137297544) (lf 105558753935395) (lf 101165137297544) (lf 101165137297544)) (node (lf 138001394393267) (lf 9298023799943902789678) (lf 138001394393267) (lf 138001394393267)) (node (lf 16577798375) (lf 945860936248999974) (lf 16577798375) (lf 16577798375)) (node (lf 3293453) (lf 1062950674377408548) (lf 3293453) (lf 3293453))) (node (node (lf 1564815) (lf 6641530507245635469328) (lf 1564815) (lf 1564815)) (node (lf 1459221260487196676) (lf 927841584434233398) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16175194343) (lf 127557442461778) (lf 16175194343) (lf 16175194343)) (node (lf 3293509) (lf 1098987172675878962) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1138699) (lf 1116982327450206224) (lf 1138699) (lf 1138699)) (node (lf 1974465) (lf 7084333436405832597532) (lf 1974465) (lf 1974465)) (node (lf 1089990970752647314) (lf 981902372551442516) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1693423836756623416) (lf 6124985642184786214924) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10134659219) (lf 1080971124630487086) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 918834384642424872) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980353181) (lf 990896930777956364) (lf 16980353181) (lf 16980353181)) (node (lf 9445872510601273245884) (lf 1044932980017348628) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14698111115) (lf 981896879892283468) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311925) (lf 7084387492795500675124) (lf 68723839311925) (lf 68723839311925)) (node (lf 136355549880548) (lf 127554758107178) (lf 136355549880548) (lf 136355549880548)) (node (lf 3490079) (lf 8117333095634495160358) (lf 3490079) (lf 3490079))) (node (node (lf 88255274414891845003001860) (lf 927820693310341136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120410416455883) (lf 9150503897146556252218) (lf 120410416455883) (lf 120410416455883)) (node (lf 17248952557) (lf 1098999263142862940) (lf 17248952557) (lf 17248952557)) (node (lf 3359067) (lf 8117513249515194957880) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155655) (lf 3539313) (lf 1044956072446230588) (lf 155655)) (node (lf 1333096278779019300) (lf 7527109330774125920272) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 7315628109) (lf 9298086860234290741312) (lf 7315628109) (lf 7315628109)) (node (lf 68727597867109) (lf 1098959682066612244) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9887797105876965343236) (lf 981874339434151964) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 6863008549520194945170) (lf 8043618171436002656284) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804250415255) (lf 105012756471820) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302006923448) (lf 7748461250260765179916) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 99516339626131) (lf 927841589735833654) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813353) (lf 1080976068271767592) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990885) (lf 990896931314827284) (lf 1990885) (lf 1990885)) (node (lf 1153058960071049406) (lf 9002920916466635718676) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 121506572230805) (lf 119859854393428) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472861) (lf 8855364995867386429492) (lf 139101174472861) (lf 139101174472861)) (node (lf 13429788193594314408036) (lf 1098983324787834936) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522863) (lf 9002857875967457067046) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597587) (lf 3391869) (lf 1044956073385754698) (lf 1597587)) (node (lf 1548459) (lf 8043708236831480463376) (lf 1548459) (lf 1548459)) (node (lf 12322920488879339945998) (lf 9150512914241415659596) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104664461493) (lf 846777894142705720) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5301739535) (lf 113260637044776) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286629) (lf 7896134290838605381660) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003542139091) (lf 105014501638182) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732019261) (lf 1044956069225005068) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12282159239) (lf 927848738104918074) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184565) (lf 1135039055815114792) (lf 136902151184565) (lf 136902151184565)) (node (lf 7315693605) (lf 14497079332) (lf 7315693605) (lf 7315693605)) (node (lf 2105537) (lf 127554489204772) (lf 2105537) (lf 2105537))) (node (node (lf 221207) (lf 1080983770423492698) (lf 221207) (lf 221207)) (node (lf 11806208975238779568160) (lf 7527109351664846848054) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16980484301) (lf 134153707094111) (lf 16980484301) (lf 16980484301)) (node (lf 3277117) (lf 9002839863767970807850) (lf 3277117) (lf 3277117)))) (node (node (node (lf 10134560903) (lf 878300893047848976) (lf 10134560903) (lf 10134560903)) (node (lf 11745452199) (lf 9298239956233342550032) (lf 11745452199) (lf 11745452199)) (node (lf 7583932433) (lf 1080977167783460942) (lf 7583932433) (lf 7583932433)) (node (lf 16712130743) (lf 134153707257972) (lf 16712130743) (lf 16712130743))) (node (node (lf 79724190736521) (lf 878307492130979886) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573461) (lf 1080959575597105192) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725718605853) (lf 860268902083624972) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719069) (lf 6936723450620822208532) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 118759605043336) (lf 981890282822516800) (lf 118759605043336) (lf 118759605043336)) (node (lf 9224227824150620029098) (lf 963865983540953134) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040911015) (lf 127554489671718) (lf 16040911015) (lf 16040911015)) (node (lf 3490065) (lf 15570878500) (lf 3490065) (lf 3490065))) (node (node (lf 4362346513) (lf 7526974222785304559632) (lf 4362346513) (lf 4362346513)) (node (lf 963883583311200390) (lf 1116992771199762486) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943791) (lf 1098993765584724050) (lf 16040943791) (lf 16040943791)) (node (lf 3293515) (lf 7748479288848530505784) (lf 3293515) (lf 3293515)))) (node (node (node (lf 5033517067) (lf 89620666974236) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 6862999529118679597084) (lf 1466419) (lf 1466419)) (node (lf 5704933397) (lf 1080983764853276756) (lf 5704933397) (lf 5704933397)) (node (lf 136905775554745) (lf 747674506507878412) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013723795) (lf 819754099167117364) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 1116992771199516712) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778327) (lf 1062926485121916940) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 7453313349478921994260) (lf 1007735) (lf 1007735))) (node (node (lf 33537051025429) (lf 1117004868713644108) (lf 33537051025429) (lf 33537051025429)) (node (lf 11658900736126696767540) (lf 9297996781644673400884) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7449960491) (lf 860290894866645042) (lf 7449960491) (lf 7449960491)) (node (lf 3260709) (lf 6789203551122010554406) (lf 3260709) (lf 3260709))) (node (node (lf 56628003282983) (lf 1116971880478474256) (lf 56628003282983) (lf 56628003282983)) (node (lf 8043708269824413548682) (lf 1135009369000935482) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852679251) (lf 134155988795487) (lf 7852679251) (lf 7852679251)) (node (lf 3490139) (lf 127557845844024) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3309941) (lf 118761350283346) (lf 1138821)) (node (lf 1400875) (lf 7527136352371890192400) (lf 1400875) (lf 1400875)) (node (lf 7315496973) (lf 1116998268757901376) (lf 7315496973) (lf 7315496973)) (node (lf 66528305913909) (lf 120955406614564) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10537246859) (lf 1116999920441557020) (lf 10537246859) (lf 10537246859)) (node (lf 8929061901273685835922) (lf 7527136358968959959068) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108004270018969750) (lf 105015709261880) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8389615675) (lf 8707691942095406694412) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516339626117) (lf 963877534855512118) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279136297) (lf 1135020364117164072) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990887) (lf 1098983322371915796) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 9002956945263654748180) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386137229) (lf 136347495596067) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091037) (lf 981883680853753908) (lf 16980091037) (lf 16980091037)) (node (lf 13429788193594314358860) (lf 990895278490615868) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3309875) (lf 8707773021182350671910) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 127557846057042) (lf 2483134469)) (node (lf 15906349227) (lf 963849490866536464) (lf 15906349227) (lf 15906349227)) (node (lf 113813011087502) (lf 1080976068271833164) (lf 113813011087502) (lf 113813011087502)) (node (lf 1117027414004498612) (lf 127555697967160) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9731956871) (lf 117658683621416) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864357) (lf 981870486714220572) (lf 64325255864357) (lf 64325255864357)) (node (lf 120410684874907) (lf 105015978033212) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329235005) (lf 9003074034455920082956) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14563860629) (lf 1080966176089964602) (lf 14563860629) (lf 14563860629)) (node (lf 1531963) (lf 7084360467899201519662) (lf 1531963) (lf 1531963)) (node (lf 15906709733) (lf 129755190755364) (lf 15906709733) (lf 15906709733)) (node (lf 3252619) (lf 828760191729549348) (lf 3252619) (lf 3252619))) (node (node (lf 778263) (lf 1117024659922944112) (lf 778263) (lf 778263)) (node (lf 11806492703664705568800) (lf 7527136373262611120182) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584211023) (lf 1062960575552520266) (lf 7584211023) (lf 7584211023)) (node (lf 3440961) (lf 6936804531906789441586) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 864780748316999696) (lf 13355835527) (lf 13355835527)) (node (lf 16040452263) (lf 864776894657396764) (lf 16040452263) (lf 16040452263)) (node (lf 12470512453668972429395) (lf 8855401038958056620110) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16577781943) (lf 127557442797650) (lf 16577781943) (lf 16577781943))) (node (node (lf 79724123619464) (lf 95663149137955) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702859460757) (lf 918833285130780712) (lf 134702859460757) (lf 134702859460757)) (node (lf 68725718491165) (lf 860285394758287372) (lf 68725718491165) (lf 68725718491165)) (node (lf 139104664527037) (lf 1044926382947483668) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6107389979) (lf 1116998271643877440) (lf 6107389979) (lf 6107389979)) (node (lf 1548349) (lf 1135002771931168814) (lf 1548349) (lf 1548349)) (node (lf 9076870068535266164902) (lf 860285396771553322) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326229) (lf 134154915053604) (lf 3326229) (lf 3326229))) (node (node (lf 352291) (lf 8043483056850111528976) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 9298122883533751631926) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 129756869156972) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277139) (lf 8707709980683172020280) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11476770955) (lf 819744752848519196) (lf 11476770955) (lf 11476770955)) (node (lf 32439284424723) (lf 9150395794262824747036) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852433429) (lf 1135043453861691476) (lf 7852433429) (lf 7852433429)) (node (lf 141303956283609) (lf 6567788564747913576460) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14161436819) (lf 107214463991860) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 102260219002920) (lf 135802102669491) (lf 135802102669491)) (node (lf 1802456) (lf 81370236092436) (lf 1802456) (lf 1802456)) (node (lf 909407) (lf 1044936278552281108) (lf 909407) (lf 909407))) (node (node (lf 33537050976269) (lf 113262784577614) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559227) (lf 7896071253637961613364) (lf 12953559227) (lf 12953559227)) (node (lf 16846266603) (lf 990896933328093234) (lf 16846266603) (lf 16846266603)) (node (lf 3375401) (lf 1044932981225308198) (lf 3375401) (lf 3375401))) (node (node (lf 56628003266567) (lf 7084360451406527102992) (lf 56628003266567) (lf 56628003266567)) (node (lf 1679437) (lf 9298276008120105762874) (lf 1679437) (lf 1679437)) (node (lf 7718199347) (lf 76974941044748) (lf 7718199347) (lf 7718199347)) (node (lf 3514795) (lf 8707854095871248138296) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 15571026118) (lf 1138823)) (node (lf 10994736881380318601250) (lf 7600977371862391160848) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 130305886871693) (lf 9298122889031309770816) (lf 130305886871693) (lf 130305886871693)) (node (lf 112434528969722038816768052) (lf 127554490007590) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10537279629) (lf 98966985670696) (lf 10537279629) (lf 10537279629)) (node (lf 31339638579221) (lf 9298023790048298139676) (lf 31339638579221) (lf 31339638579221)) (node (lf 16711885015) (lf 120959097626716) (lf 16711885015) (lf 16711885015)) (node (lf 16980599003) (lf 972888579582279692) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691175943) (lf 1080971125167358006) (lf 3691175943) (lf 3691175943)) (node (lf 66524816023593) (lf 136347495596072) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925315) (lf 105015306240036) (lf 1925315) (lf 1925315)) (node (lf 17249050865) (lf 9003001981259928535060) (lf 17249050865) (lf 17249050865))) (node (node (lf 846763051944411276) (lf 138551552344148) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516155) (lf 8855401024664405458996) (lf 516155) (lf 516155)) (node (lf 15906726093) (lf 111063962738762) (lf 15906726093) (lf 15906726093)) (node (lf 3424567) (lf 8707854085975643488294) (lf 3424567) (lf 3424567)))) (node (node (node (lf 303109) (lf 3441023) (lf 9003002015344788996178) (lf 303109)) (node (lf 1941645) (lf 1134986279256752144) (lf 1941645) (lf 1941645)) (node (lf 647245) (lf 8855401037858544992332) (lf 647245) (lf 647245)) (node (lf 8121147507) (lf 909830487949262908) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892706443) (lf 131954482479144) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299797) (lf 8043744272225569259548) (lf 64325524299797) (lf 64325524299797)) (node (lf 1126020867820175514) (lf 115457848500306) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 114852675792889672658288700) (lf 846758097832935444) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12416360585) (lf 918839888039215168) (lf 12416360585) (lf 12416360585)) (node (lf 94905178124558541550665754) (lf 837765193840148526) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892455) (lf 860285396503117862) (lf 1892455) (lf 1892455)) (node (lf 3457291) (lf 1098976173398310948) (lf 3457291) (lf 3457291))) (node (node (lf 1269903) (lf 1135043456478969976) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 9298023804341949300790) (lf 1663171) (lf 1663171)) (node (lf 7449927759) (lf 118761350226002) (lf 7449927759) (lf 7449927759)) (node (lf 3547567) (lf 8707691962986127622194) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 927848735286345744) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433745) (lf 981870486713860124) (lf 1433745) (lf 1433745)) (node (lf 12470512453668972421138) (lf 9298140911126400680014) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 1693423836756623476) (lf 1098999264485212252) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 5570207763) (lf 963877534318641198) (lf 5570207763) (lf 5570207763)) (node (lf 1098981675319574676) (lf 1116991671687872552) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14832853149) (lf 108861047169036) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345131196) (lf 6789203541226405904404) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698127515) (lf 927853686511222860) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504349) (lf 819754093865517108) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117024664621465828) (lf 945860936517435434) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490077) (lf 6789167522324991524902) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 810727101253877776) (lf 1466531) (lf 1466531)) (node (lf 12175256455500821782538) (lf 9298023806540972556346) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16175194349) (lf 127558113550428) (lf 16175194349) (lf 16175194349)) (node (lf 3490133) (lf 1098987173078532152) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11476885643) (lf 878307490923020316) (lf 11476885643) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 7527091322972686172188) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1540295950055694418) (lf 9150666042126304673878) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 136905641107641) (lf 8117315066942334484492) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 46732801122309) (lf 1080962877555081268) (lf 46732801122309) (lf 46732801122309)) (node (lf 135801968418983) (lf 918839882200645672) (lf 135801968418983) (lf 135801968418983)) (node (lf 876645) (lf 860288693830090772) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 972880883537641492) (lf 2105583) (lf 2105583))) (node (node (lf 85835946946058649289785356) (lf 1080977173353726030) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139100906021045) (lf 9298023803242437673012) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040943787) (lf 1098983324385181746) (lf 16040943787) (lf 16040943787)) (node (lf 3162411) (lf 8117396146029278461990) (lf 3162411) (lf 3162411))) (node (node (lf 127005875364007) (lf 7896017190651223769104) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241755211) (lf 8043699256020504772672) (lf 6241755211) (lf 6241755211)) (node (lf 16443662515) (lf 127552745177100) (lf 16443662515) (lf 16443662515)) (node (lf 3178861) (lf 127556637917244) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 1044950574888009788) (lf 155653)) (node (lf 1035927981061849222) (lf 819734302656217104) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 761933) (lf 7896134310629814681664) (lf 761933) (lf 761933)) (node (lf 16309182643) (lf 945837294735736852) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944059559941) (lf 89620667334684) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213615283) (lf 7527109337371195686940) (lf 133603213615283) (lf 133603213615283)) (node (lf 119311441748119) (lf 9298276025712291807322) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812360888) (lf 8707664920497642422284) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182981059645553156100) (lf 878307492667850806) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9076653868811560468630) (lf 1135012667535654952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13060808272824844976162) (lf 945837291984273428) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 2023663) (lf 1062958373643583508) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736230924) (lf 117653516222499) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139101174472885) (lf 9150503893848021368884) (lf 139101174472885) (lf 139101174472885)) (node (lf 1941613) (lf 127556168122424) (lf 1941613) (lf 1941613)) (node (lf 3359023) (lf 8117414160427787976742) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335435) (lf 3539321) (lf 9002956974950468698186) (lf 1335435)) (node (lf 12550758539) (lf 9298077826646756917264) (lf 12550758539) (lf 12550758539)) (node (lf 129757137707148) (lf 927853679062138956) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104933028069) (lf 846774595607822386) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13758603405) (lf 105564055535656) (lf 13758603405) (lf 13758603405)) (node (lf 29140480991253) (lf 9150503880653881835548) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357895706) (lf 105013293678612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 9002956940865608237068) (lf 16846119099) (lf 16846119099))) (node (node (lf 1499287) (lf 878307492936286266) (lf 1499287) (lf 1499287)) (node (lf 136902151184567) (lf 1080983764853276712) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876069) (lf 111063492804644) (lf 1876069) (lf 1876069)) (node (lf 17249018049) (lf 846767993437601828) (lf 17249018049) (lf 17249018049))) (node (node (lf 270363) (lf 1135024764781297750) (lf 270363) (lf 270363)) (node (lf 1564855) (lf 9298239976024551850036) (lf 1564855) (lf 1564855)) (node (lf 16175177933) (lf 15570878559) (lf 16175177933) (lf 16175177933)) (node (lf 3473723) (lf 6789203553321033809962) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 89619861667856) (lf 1062977070173093980) (lf 1105927)) (node (lf 61026049810471) (lf 9150566924451595370512) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583948817) (lf 9298276018015710412876) (lf 7583948817) (lf 7583948817)) (node (lf 16712130803) (lf 14497136776) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187857) (lf 819750800632234030) (lf 1187857) (lf 1187857)) (node (lf 134702591025331) (lf 9298239962830412316700) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398294557) (lf 129751499767903) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245757) (lf 6272640663966070390804) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 118757323341960) (lf 105564055699520) (lf 118757323341960) (lf 118757323341960)) (node (lf 102816351084699) (lf 918829987132964910) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257863) (lf 118760074952742) (lf 15638257863) (lf 15638257863)) (node (lf 3326221) (lf 1098979471933243428) (lf 3326221) (lf 3326221))) (node (node (lf 104463940632718) (lf 6715317483540607893520) (lf 104463940632718) (lf 104463940632718)) (node (lf 127008023109831) (lf 7896134305132256542774) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194319) (lf 1062964973599031378) (lf 16175194319) (lf 16175194319)) (node (lf 3342661) (lf 9002956961756329164850) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2885787659) (lf 1116999919636250640) (lf 2885787659) (lf 2885787659)) (node (lf 1974417) (lf 7527055294175667142684) (lf 1974417) (lf 1974417)) (node (lf 8929206034056095482002) (lf 1080981565829988436) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1693423836756607032) (lf 6789068428839538032652) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 10403094675) (lf 1116988376039227438) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 100061195714600) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053652125) (lf 127556167761932) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056891) (lf 9002812830075578630164) (lf 1056891) (lf 1056891))) (node (node (lf 14698373275) (lf 981896882039767116) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311901) (lf 7527109350565335220276) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925227) (lf 1062954526829281322) (lf 1925227) (lf 1925227)) (node (lf 3522847) (lf 1044928583178731558) (lf 3522847) (lf 3522847))) (node (node (lf 10773348927598900822020) (lf 79170474672144) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314800843) (lf 9298077849736501100602) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952553) (lf 129757942898796) (lf 17248952553) (lf 17248952553)) (node (lf 3391835) (lf 1044950574619574328) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3178869) (lf 1062977068025610300) (lf 155659)) (node (lf 162730472685604) (lf 837748701165731856) (lf 162730472685604) (lf 162730472685604)) (node (lf 7315496973) (lf 963875879145603136) (lf 7315496973) (lf 7315496973)) (node (lf 68727597867093) (lf 97865662087204) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887797112474035109892) (lf 1080953531236483100) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8929061901273753084066) (lf 8855274910680699322396) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108004270019068102) (lf 105013293342740) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445854496202495295672) (lf 972878683977482252) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10537312389) (lf 927848737836482614) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136309) (lf 1117004865827602472) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876163) (lf 127556167827476) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 972892978165727252) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386186381) (lf 131948912214051) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058205) (lf 9150512901047276126260) (lf 12685058205) (lf 12685058205)) (node (lf 13429734148749317144652) (lf 945860937725395004) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3162419) (lf 127556637736998) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 8707854105766852788298) (lf 7158066364012550996100)) (node (lf 1400973) (lf 8855364976076177129488) (lf 1400973) (lf 1400973)) (node (lf 131405532717255) (lf 9298086866831360507980) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135043461982863588) (lf 108864000294968) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154239499) (lf 113262784528424) (lf 3154239499) (lf 3154239499)) (node (lf 33538930286613) (lf 9150512887853136592924) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733439131) (lf 105014770073642) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926889558077) (lf 8707854071681992327180) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14429905047) (lf 102265520816186) (lf 14429905047) (lf 14429905047)) (node (lf 16711622837) (lf 1135043453861691432) (lf 16711622837) (lf 16711622837)) (node (lf 958565) (lf 14496292900) (lf 958565) (lf 958565)) (node (lf 3162371) (lf 1062940778772611108) (lf 3162371) (lf 3162371))) (node (node (lf 221199) (lf 1117012567442522202) (lf 221199) (lf 221199)) (node (lf 11806492703664705601592) (lf 837769591886659638) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9298240007368016167116) (lf 118760813355082) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3350935) (lf 7453331375972059414570) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 819744752043212816) (lf 11208302727) (lf 11208302727)) (node (lf 11745452175) (lf 810733698323644444) (lf 11745452175) (lf 11745452175)) (node (lf 925713) (lf 1117005965339295822) (lf 925713) (lf 925713)) (node (lf 16577880279) (lf 127556905926730) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956877) (lf 918829992434565166) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447573) (lf 819754091852234792) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725718556749) (lf 105012755988492) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304224719037) (lf 7748380189865518874644) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269787) (lf 981891934036115520) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 981880382318870574) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577781959) (lf 1062954526560845862) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 118761349333028) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 7600761199080276983824) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 1135007169977679926) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911055) (lf 120960776134748) (lf 16040911055) (lf 16040911055)) (node (lf 3490127) (lf 972880885953560632) (lf 3490127) (lf 3490127)))) (node (node (node (lf 80396297311661228071944203) (lf 783715955829489692) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 32439284441139) (lf 7084360458003596869660) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158293) (lf 1117012562409111636) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775456473) (lf 828739301008506892) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161207443) (lf 878301994975412276) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1135007169977434152) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 1098983321835044876) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 7748461254658811691028) (lf 1007711) (lf 1007711))) (node (node (lf 18143888187405) (lf 1117004870861127756) (lf 18143888187405) (lf 18143888187405)) (node (lf 11658900734477227950108) (lf 7527136372163099492404) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 8255266859) (lf 909832140035276850) (lf 8255266859) (lf 8255266859)) (node (lf 3309861) (lf 6936777503711955402790) (lf 3309861) (lf 3309861))) (node (node (lf 56628540153895) (lf 1134986279256391696) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634004080183119200394) (lf 8043744288718243676218) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679219) (lf 1099008064269221996) (lf 7852679219) (lf 7852679219)) (node (lf 3539291) (lf 1062968271664152632) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3342709) (lf 127557443305554) (lf 1204357)) (node (lf 32438747488267) (lf 864770298930003984) (lf 32438747488267) (lf 32438747488267)) (node (lf 59929625468941) (lf 1135012667535818816) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727329300533) (lf 15570370596) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13758472331) (lf 1134996726765027356) (lf 13758472331) (lf 13758472331)) (node (lf 1482805) (lf 864776895999770652) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 105015977697340) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8255135803) (lf 9002839847275296391180) (lf 8255135803) (lf 8255135803))) (node (node (lf 810733704834072708) (lf 981884785264377910) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953542185) (lf 117653516222504) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892547) (lf 1098959680724262932) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 127557845549076) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506572181645) (lf 136350381572180) (lf 121506572181645) (lf 121506572181645)) (node (lf 9298023808194401697948) (lf 1080962874132299828) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139104396091627) (lf 127556168155196) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326259) (lf 1044950573411614758) (lf 3326259) (lf 3326259)))) (node (node (node (lf 106501) (lf 3359103) (lf 1098997070428012626) (lf 106501)) (node (lf 15906201741) (lf 981863889644453904) (lf 15906201741) (lf 15906201741)) (node (lf 130855776895118) (lf 1117004865827668044) (lf 130855776895118) (lf 130855776895118)) (node (lf 1135041812513980596) (lf 1062950676256882744) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745239183) (lf 119857706909736) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864341) (lf 1080949679992766492) (lf 64325255864341) (lf 64325255864341)) (node (lf 1126020867820241098) (lf 13289119880) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 68726792364093) (lf 747678904554389524) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12416376969) (lf 1080971125435793466) (lf 12416376969) (lf 12416376969)) (node (lf 33539064487979) (lf 810743596075876398) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443580645) (lf 129749620613156) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 846774590507466788) (lf 3285391) (lf 3285391))) (node (node (lf 778255) (lf 1117024662070427760) (lf 778255) (lf 778255)) (node (lf 12953559225) (lf 864791189650931766) (lf 12953559225) (lf 12953559225)) (node (lf 7584210991) (lf 1062960569982378058) (lf 7584210991) (lf 7584210991)) (node (lf 3473729) (lf 891813893234950194) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208417415) (lf 878307490117713936) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 918820090991149084) (lf 96218744414351) (lf 96218744414351)) (node (lf 12470404365078758055954) (lf 9150548944137946316878) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16577650871) (lf 1098993766927073362) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 95668451049518) (lf 1204243) (lf 1204243)) (node (lf 846777897163571348) (lf 98961684070440) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12839492372788973043788) (lf 860288693293219852) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 139104664395965) (lf 8707610881700160389140) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537361555) (lf 1116999922857476160) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026805) (lf 6863008549512073887796) (lf 35738222026805) (lf 35738222026805)) (node (lf 136905372803303) (lf 860288695306485802) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375389) (lf 129757942218788) (lf 3375389) (lf 3375389))) (node (node (lf 417827) (lf 8855139796094808195088) (lf 417827) (lf 417827)) (node (lf 50033081294923) (lf 9298276005921082507318) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974385) (lf 129756868477023) (lf 1974385) (lf 1974385)) (node (lf 3293523) (lf 9002857885863061717048) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13624254603) (lf 878301993364799516) (lf 13624254603) (lf 13624254603)) (node (lf 63225878470707) (lf 9297969746852769595420) (lf 63225878470707) (lf 63225878470707)) (node (lf 12544308438262509879316) (lf 8855419057754612645974) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303956283577) (lf 6789149493632830849036) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7748434236364146507923) (lf 963869287243235380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1080966172666970152) (lf 135802102669479) (lf 135802102669479)) (node (lf 17181671640) (lf 860278798225293332) (lf 17181671640) (lf 17181671640)) (node (lf 115457138689183988937637950) (lf 8707691946493453205524) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237020685) (lf 963883583041880142) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557187741) (lf 8043645206227906461748) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906726091) (lf 127556168073266) (lf 15906726091) (lf 15906726091)) (node (lf 3424553) (lf 8707664934791293583398) (lf 3424553) (lf 3424553))) (node (node (lf 56628540137479) (lf 7527082309176361648144) (lf 56628540137479) (lf 56628540137479)) (node (lf 630859) (lf 7600977398250670227520) (lf 630859) (lf 630859)) (node (lf 16577896691) (lf 828739306377379852) (lf 16577896691) (lf 16577896691)) (node (lf 3162467) (lf 9003002001051137835064) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 134154915725428) (lf 1204359)) (node (lf 10994736874783047434250) (lf 918813494458548240) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129757137707210) (lf 8855419045659984740416) (lf 129757137707210) (lf 129757137707210)) (node (lf 112434676543674628493180980) (lf 1062940780652232742) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 112710479126669) (lf 107214463729704) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325255864371) (lf 7600977378459460927516) (lf 64325255864371) (lf 64325255864371)) (node (lf 2040025) (lf 15570821215) (lf 2040025) (lf 2040025)) (node (lf 16980598971) (lf 8117477196528920117260) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838659591) (lf 1116992774085738550) (lf 5838659591) (lf 5838659591)) (node (lf 106115288719541) (lf 138546787287080) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925283) (lf 105015708942372) (lf 1925283) (lf 1925283)) (node (lf 2105597) (lf 1099005862360285204) (lf 2105597) (lf 2105597))) (node (node (lf 990878240020267148) (lf 981902379597906006) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516151) (lf 9150548929844295155764) (lf 516151) (lf 516151)) (node (lf 139104396091621) (lf 115462009249874) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473719) (lf 9003001991155533185062) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9463472261) (lf 3506559) (lf 1099005866521034834) (lf 9463472261)) (node (lf 15906349197) (lf 8043744265628499492880) (lf 15906349197) (lf 15906349197)) (node (lf 7583948877) (lf 9150548943038434689100) (lf 7583948877) (lf 7583948877)) (node (lf 8121147495) (lf 990895281242079292) (lf 8121147495) (lf 8121147495))) (node (node (lf 11745222791) (lf 136350381572136) (lf 11745222791) (lf 11745222791)) (node (lf 64324987297813) (lf 8855401011470265925660) (lf 64324987297813) (lf 64324987297813)) (node (lf 1126020317460381850) (lf 14496628831) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 114852675792889672121417788) (lf 945837291111481364) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14563844233) (lf 918841539252813888) (lf 14563844233) (lf 14563844233)) (node (lf 94905178124558541550600218) (lf 9297996778346138517550) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449927719) (lf 860288695038050342) (lf 7449927719) (lf 7449927719)) (node (lf 3178765) (lf 846777889042399268) (lf 3178765) (lf 3178765))) (node (node (lf 1564827) (lf 1135043458626453624) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 918834385179476022) (lf 1728707) (lf 1728707)) (node (lf 7449927727) (lf 118761349439570) (lf 7449927727) (lf 7449927727)) (node (lf 3178821) (lf 9002839868166017318962) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9731907719) (lf 107212048072720) (lf 9731907719) (lf 9731907719)) (node (lf 1974447) (lf 1080949679992406044) (lf 1974447) (lf 1974447)) (node (lf 1089990970954113218) (lf 9150666037728258162766) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710259515448) (lf 129757942448236) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3422740499) (lf 981880387217866798) (lf 3422740499) (lf 3422740499)) (node (lf 1098981675520925844) (lf 1135006070465789992) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 139103053766861) (lf 909832137485139980) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445872513900345000124) (lf 6936777493816350752788) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550627475) (lf 112161125466188) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 8855256909476329340980) (lf 68723570860085) (lf 68723570860085)) (node (lf 131957033582820) (lf 118760074985514) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522845) (lf 6936741474914936373286) (lf 3522845) (lf 3522845))) (node (node (lf 10773132748219717271556) (lf 819734300642836496) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12175328513094859710474) (lf 918836584202731578) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16175194345) (lf 1062970471157170268) (lf 16175194345) (lf 16175194345)) (node (lf 3408215) (lf 972888582535069752) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13624369291) (lf 918823944650850332) (lf 13624369291) (lf 13624369291)) (node (lf 92487031319405306755432466) (lf 819740899725983772) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248672278) (lf 9298239994716249522262) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956185305) (lf 1044926382410612748) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10182836931262867980292) (lf 1135006073083625524) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 927847081589604392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942181) (lf 860290892853379092) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 1044938477575569428) (lf 2105535) (lf 2105535))) (node (node (lf 85837127537679366701088780) (lf 1117005968225271886) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685107357) (lf 7600977391653600460852) (lf 12685107357) (lf 12685107357)) (node (lf 16846250187) (lf 108864470450232) (lf 16846250187) (lf 16846250187)) (node (lf 3244331) (lf 1044936279760240678) (lf 3244331) (lf 3244331))) (node (node (lf 127005338427527) (lf 8043591143241168617488) (lf 127005338427527) (lf 127005338427527)) (node (lf 7315497035) (lf 8855355995265201438784) (lf 7315497035) (lf 7315497035)) (node (lf 16577880275) (lf 81372987555860) (lf 16577880275) (lf 16577880275)) (node (lf 3244397) (lf 1098987173346967612) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 9002956967253887303740) (lf 286725)) (node (lf 8486322024707295297670) (lf 9297978747454954586128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 893005) (lf 8855365002464456196160) (lf 893005) (lf 893005)) (node (lf 2007157) (lf 990873291009523732) (lf 2007157) (lf 2007157))) (node (node (lf 42333143965709) (lf 107212853379100) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816619585683) (lf 837755298235498524) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415303) (lf 9298276037806919712880) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 9002812825677532119052) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10537312403) (lf 918834390481076278) (lf 10537312403) (lf 10537312403)) (node (lf 1515577) (lf 927853678659469352) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 118760074805268) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 1098987170662613012) (lf 2023615) (lf 2023615))) (node (node (lf 86322065875085) (lf 117660831105108) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559197) (lf 9298077846437966217268) (lf 12953559197) (lf 12953559197)) (node (lf 68727060930667) (lf 127555697631288) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440943) (lf 1044938478783528998) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597579) (lf 3187075) (lf 127557845991498) (lf 1597579)) (node (lf 15772115115) (lf 927820693713305616) (lf 15772115115) (lf 15772115115)) (node (lf 1695823) (lf 7896134317226884448332) (lf 1695823) (lf 1695823)) (node (lf 139104933028021) (lf 127555295313970) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7526974222789667537028) (lf 112161125400616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987412517) (lf 9298077833243826683932) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825607806998102042) (lf 12818907172) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9298289549712696230074) (lf 127557845483532) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1761431) (lf 918836589504331834) (lf 1761431) (lf 1761431)) (node (lf 16711622839) (lf 1117012562409111592) (lf 16711622839) (lf 16711622839)) (node (lf 7852630117) (lf 115461539381284) (lf 7852630117) (lf 7852630117)) (node (lf 2105585) (lf 909818389160312868) (lf 2105585) (lf 2105585))) (node (node (lf 270359) (lf 1135024766928781398) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 9298276004821570879540) (lf 1564847) (lf 1564847)) (node (lf 16980484325) (lf 129755661197420) (lf 16980484325) (lf 16980484325)) (node (lf 3506491) (lf 7453313361573549899818) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617434119) (lf 783715955024183312) (lf 1099005867192123484) (lf 2617434119)) (node (lf 11142328850567594852366) (lf 9298140877041540218896) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 925773) (lf 963883575726997582) (lf 925773) (lf 925773)) (node (lf 16712130791) (lf 120959567724636) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973581) (lf 837765199141748782) (lf 1140973581) (lf 1140973581)) (node (lf 103915996995733) (lf 9298275991627431346204) (lf 103915996995733) (lf 103915996995733)) (node (lf 68725718605901) (lf 134153237495924) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067180253) (lf 6567788569145960087572) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 118759605059732) (lf 107215269298240) (lf 118759605059732) (lf 118759605059732)) (node (lf 138001260109979) (lf 927837186387722286) (lf 138001260109979) (lf 138001260109979)) (node (lf 15638257831) (lf 990896932522786854) (lf 15638257831) (lf 15638257831)) (node (lf 3408145) (lf 127555965780004) (lf 3408145) (lf 3408145))) (node (node (lf 2214830097) (lf 6862891436130552741904) (lf 2214830097) (lf 2214830097)) (node (lf 127007486173319) (lf 9298086854736732602422) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175194287) (lf 1062964968028889170) (lf 16175194287) (lf 16175194287)) (node (lf 3162443) (lf 1098997068280528946) (lf 3162443) (lf 3162443)))) (node (node (node (lf 5033271307) (lf 1134996725959720976) (lf 5033271307) (lf 5033271307)) (node (lf 16174817425) (lf 783712102706954268) (lf 16174817425) (lf 16174817425)) (node (lf 6241820755) (lf 1117010363385823316) (lf 6241820755) (lf 6241820755)) (node (lf 136905775554793) (lf 7748299120674179547148) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013707411) (lf 1135002774548742190) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 963870381587218472) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135028616763637916) (lf 127552744841228) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1056887) (lf 6936804515414115024916) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 1080976071694614604) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 837768492375031860) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315742795) (lf 1098983323848310826) (lf 7315742795) (lf 7315742795)) (node (lf 3178789) (lf 8707628905994274553894) (lf 3178789) (lf 3178789))) (node (node (lf 1368103) (lf 963849490866176016) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 9298086856935755857978) (lf 120410416439435) (lf 120410416439435)) (node (lf 1153054011731837160) (lf 129757942218847) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3440987) (lf 9002956965054864048184) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 9518673074317735018500) (lf 3228021) (lf 1099005865044639804) (lf 9518673074317735018500)) (node (lf 162731479343142) (lf 8043618164838932889616) (lf 162731479343142) (lf 162731479343142)) (node (lf 7315628109) (lf 981890277923520576) (lf 7315628109) (lf 7315628109)) (node (lf 68727597867061) (lf 101164197019684) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86321394720907) (lf 1080971123422527516) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929043885775664726162) (lf 9150422815860589019164) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 972895731106496662) (lf 105014769737770) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2056315) (lf 8117396131735627300876) (lf 2056315) (lf 2056315))) (node (node (lf 12147990677) (lf 100066497560630) (lf 12147990677) (lf 12147990677)) (node (lf 35737953558569) (lf 1135019264605519912) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876131) (lf 127553281712148) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 8117513229723985657876) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230797) (lf 131952334995540) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091061) (lf 9298086853637220974644) (lf 16980091061) (lf 16980091061)) (node (lf 13429788193594314408012) (lf 118760075132988) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3227955) (lf 7748542329347709157414) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1089541) (lf 3441021) (lf 9003002010946742485066) (lf 1089541)) (node (lf 1941675) (lf 9150512881256066826256) (lf 1941675) (lf 1941675)) (node (lf 113813078204559) (lf 963882476215369804) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298276040563618513076) (lf 945857085945036856) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5301985295) (lf 5637472291) (lf 5301985295) (lf 5301985295)) (node (lf 64325524332597) (lf 9298086840443081441308) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139083) (lf 105015306944562) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 9003001976861882023948) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10134659209) (lf 107214866645050) (lf 10134659209) (lf 10134659209)) (node (lf 16711688377) (lf 6715425586424339398702) (lf 16711688377) (lf 16711688377)) (node (lf 7852564517) (lf 120959097602084) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 1098969576328445988) (lf 3187075) (lf 3187075))) (node (node (lf 778267) (lf 1135026963804553306) (lf 778267) (lf 778267)) (node (lf 96718788228421268288241696) (lf 9150422830154240180278) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1957999) (lf 118760812568650) (lf 1957999) (lf 1957999)) (node (lf 3375425) (lf 1098987172139008042) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 837759150552727568) (lf 13355786375) (lf 13355786375)) (node (lf 16040452267) (lf 819740897712603164) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1135020364117213262) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 1062960571861532746) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956873) (lf 918841538044854318) (lf 9731956873) (lf 9731956873)) (node (lf 134702859493557) (lf 837768490630152232) (lf 134702859493557) (lf 134702859493557)) (node (lf 51132995575837) (lf 860278797688422412) (lf 51132995575837) (lf 51132995575837)) (node (lf 141304224653533) (lf 972868788909555732) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3959660571) (lf 1080969474624847936) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 1080959575597416494) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577781927) (lf 1098983323579875366) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 1098993765584617508) (lf 3277077) (lf 3277077))) (node (node (lf 303139) (lf 702640712344371216) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 8043744286519220420662) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911023) (lf 120960775348316) (lf 16040911023) (lf 16040911023)) (node (lf 3162451) (lf 8117414170323392626744) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9597722763) (lf 878297595318222876) (lf 9597722763) (lf 9597722763)) (node (lf 32439150206995) (lf 7527082315773431414812) (lf 32439150206995) (lf 32439150206995)) (node (lf 7852499029) (lf 1117024657037197396) (lf 7852499029) (lf 7852499029)) (node (lf 136905775456441) (lf 1062926485121433612) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013756563) (lf 837768497676632116) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 864793387331960872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17248788697) (lf 1098955282677751820) (lf 17248788697) (lf 17248788697)) (node (lf 974959) (lf 972878684514353172) (lf 974959) (lf 974959))) (node (node (lf 33537319477269) (lf 1135019267223158860) (lf 33537319477269) (lf 33537319477269)) (node (lf 11658900736126696718364) (lf 7600923348458071916596) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7181262891) (lf 945860937054306354) (lf 7181262891) (lf 7181262891)) (node (lf 3326245) (lf 7453286337776762372134) (lf 3326245) (lf 3326245))) (node (node (lf 30239724199943) (lf 783705505637187600) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634058123378647646346) (lf 9298122885732774887482) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986896947) (lf 1099008059235991647) (lf 7986896947) (lf 7986896947)) (node (lf 3277149) (lf 1098997068683182136) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1062964974068793426) (lf 1335429)) (node (lf 58827831894059) (lf 8855301925681393827856) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306960629963) (lf 8043744292016778559552) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727329169461) (lf 129751499767844) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86321394720901) (lf 1135014318951071772) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538930286643) (lf 7896071240443822080028) (lf 33538930286643) (lf 33538930286643)) (node (lf 16711885015) (lf 115461539487826) (lf 16711885015) (lf 16711885015)) (node (lf 16980599027) (lf 1044938477038698508) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 981891933365026870) (lf 1237015) (lf 1237015)) (node (lf 66524816023605) (lf 119852807913512) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892515) (lf 105014500835364) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 1098997066267262996) (lf 8657969217) (lf 8657969217))) (node (node (lf 121508719730837) (lf 136352529055828) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564735) (lf 1116991671688134708) (lf 1564735) (lf 1564735)) (node (lf 16175177963) (lf 1062954528037240892) (lf 16175177963) (lf 16175177963)) (node (lf 3424565) (lf 9002956955159259398182) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 1044956073922625618) (lf 2483200005)) (node (lf 1548429) (lf 1080943082922999824) (lf 1548429) (lf 1548429)) (node (lf 130855776862350) (lf 1135019264605585484) (lf 130855776862350) (lf 130855776862350)) (node (lf 1135043461982748852) (lf 1098979473275912248) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 13892722831) (lf 119859854393384) (lf 13892722831) (lf 13892722831)) (node (lf 33538661720085) (lf 1116978477548601372) (lf 33538661720085) (lf 33538661720085)) (node (lf 990912328639266970) (lf 13288669279) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 114852675792889672658419804) (lf 801722100888141844) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14563860617) (lf 1135009371618508858) (lf 14563860617) (lf 14563860617)) (node (lf 32439015923739) (lf 9150395804158429397038) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443613413) (lf 134153237332004) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 118759201587236) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 1135039058432458864) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231151800) (lf 8855301946572114755638) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449960527) (lf 1098989372571549770) (lf 7449960527) (lf 7449960527)) (node (lf 3506497) (lf 972878686527619122) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355901063) (lf 918823943845543952) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 85767544438812) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512451469814947858) (lf 9298122896727891165262) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 9150697582724241866934) (lf 15571026056) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1543675923) (lf 107214061338670) (lf 1543675923) (lf 1543675923)) (node (lf 1098981675520925874) (lf 981883680853491752) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832853197) (lf 860290892316508172) (lf 14832853197) (lf 14832853197)) (node (lf 139104127525053) (lf 9002758786880050085908) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10537361547) (lf 1135012670153392192) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026781) (lf 7084369478396991160372) (lf 35738222026781) (lf 35738222026781)) (node (lf 136905372803301) (lf 860290894329774122) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391773) (lf 134155988795428) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 9297861653864642740240) (lf 1368227) (lf 1368227)) (node (lf 58829040082955) (lf 7527136375461634375738) (lf 58829040082955) (lf 58829040082955)) (node (lf 1657395039200723052) (lf 134154915668084) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342675) (lf 118760544862264) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11476787339) (lf 837759151358033948) (lf 11476787339) (lf 11476787339)) (node (lf 92484965266054652776169490) (lf 6863008536317934354460) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1761367) (lf 9150566962934502342742) (lf 1761367) (lf 1761367)) (node (lf 136905641238745) (lf 6936723446222775697420) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1220629) (lf 963877534721294388) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 1116994970222805032) (lf 135802102669463) (lf 135802102669463)) (node (lf 2097372) (lf 860280997248581652) (lf 2097372) (lf 2097372)) (node (lf 2105595) (lf 9002839851673342902292) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569877) (lf 981897981551394894) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685107381) (lf 8855301945472603127860) (lf 12685107381) (lf 12685107381)) (node (lf 15906726059) (lf 127555294978098) (lf 15906726059) (lf 15906726059)) (node (lf 3457321) (lf 9002812839971183280166) (lf 3457321) (lf 3457321))) (node (node (lf 88859811120685952419553314) (lf 7600869285471334072336) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7315497035) (lf 918839882737614912) (lf 7315497035) (lf 7315497035)) (node (lf 16846332147) (lf 846753704886894604) (lf 16846332147) (lf 16846332147)) (node (lf 3309923) (lf 1062977067757174840) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1098999268645961820) (lf 1335431)) (node (lf 10994736881380117200906) (lf 7896125277042280857616) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120960038027404) (lf 9150666030031676768320) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104933028083) (lf 828755799051796522) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13758505101) (lf 100066497314856) (lf 13758505101) (lf 13758505101)) (node (lf 33538661834789) (lf 918820091528314908) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794139) (lf 129755190755423) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 1044946173620207628) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 1135007172595253302) (lf 5838921751) (lf 5838921751)) (node (lf 12416639157) (lf 981902372551442472) (lf 12416639157) (lf 12416639157)) (node (lf 1990851) (lf 105015977410596) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 765703198936973348) (lf 17249050817) (lf 17249050817))) (node (node (lf 990895282651873428) (lf 1080981571400237142) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516143) (lf 8855419039062914973748) (lf 516143) (lf 516143)) (node (lf 16175177957) (lf 14497136735) (lf 16175177957) (lf 16175177957)) (node (lf 3359035) (lf 1062977066549215270) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3539327) (lf 9003074072938827055186) (lf 10000343173)) (node (lf 129754989936780) (lf 8855401004873196158992) (lf 129754989936780) (lf 129754989936780)) (node (lf 5302231057) (lf 9298122895628379537484) (lf 5302231057) (lf 5302231057)) (node (lf 8121147479) (lf 127555966402620) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706439) (lf 138549404860456) (lf 13892706439) (lf 13892706439)) (node (lf 93091568025198314593337364) (lf 9150548916650155622428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810525) (lf 15570821256) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 118757188206612) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14564139157) (lf 927847087293972544) (lf 14564139157) (lf 14564139157)) (node (lf 103916399648939) (lf 7527136368864564609070) (lf 103916399648939) (lf 103916399648939)) (node (lf 7986798631) (lf 860290894061338662) (lf 7986798631) (lf 7986798631)) (node (lf 3244301) (lf 118759604289572) (lf 3244301) (lf 3244301))) (node (node (lf 1237135) (lf 702640709391581200) (lf 1237135) (lf 1237135)) (node (lf 696397) (lf 7896125297933001785398) (lf 696397) (lf 696397)) (node (lf 7449731119) (lf 990907379560972370) (lf 7449731119) (lf 7449731119)) (node (lf 3227973) (lf 1044938479588835378) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9731907717) (lf 981891930814890000) (lf 9731907717) (lf 9731907717)) (node (lf 16174669969) (lf 1116978477548240924) (lf 16174669969) (lf 16174669969)) (node (lf 981902380672499858) (lf 9298239990318203011150) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710259515448) (lf 134155988959348) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3422773267) (lf 981891932828155950) (lf 3422773267) (lf 3422773267)) (node (lf 1499191) (lf 837769590141796392) (lf 1499191) (lf 1499191)) (node (lf 16980353229) (lf 945860934504169484) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513899808129212) (lf 7748434233061047418900) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698111123) (lf 112163272949836) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 9150404814656219037748) (lf 68723570860061) (lf 68723570860061)) (node (lf 136355080093924) (lf 990896932791222314) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359007) (lf 7453250308979743342630) (lf 3359007) (lf 3359007))) (node (node (lf 10773348927599102173218) (lf 837748699420753936) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12175328519691929477130) (lf 7896125300132025040954) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 141303419347177) (lf 1062970465587028060) (lf 141303419347177) (lf 141303419347177)) (node (lf 3424599) (lf 8707773031077955321912) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13624500363) (lf 918841536836894748) (lf 13624500363) (lf 13624500363)) (node (lf 102816619602099) (lf 7896026204447548293148) (lf 102816619602099) (lf 102816619602099)) (node (lf 1540295950055694358) (lf 9298276023513268551766) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 141303956185273) (lf 8707610877302113878028) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182981046450943836164) (lf 1135014320561684532) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 105558753935400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876647) (lf 108861584039956) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 9002857866071852417044) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280084) (lf 1117005970372755534) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 918833285667848244) (lf 16980091067) (lf 16980091067)) (node (lf 16846250155) (lf 909832140437930040) (lf 16846250155) (lf 16846250155)) (node (lf 3260715) (lf 8707691956389057855526) (lf 3260715) (lf 3260715))) (node (node (lf 819750800901554310) (lf 8855247882485865283600) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5167996941) (lf 9150503900445091135552) (lf 5167996941) (lf 5167996941)) (node (lf 16577880243) (lf 801722106659618836) (lf 16577880243) (lf 16577880243)) (node (lf 3309933) (lf 8117477222917199183932) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 127557845876796) (lf 90119)) (node (lf 31338833174565) (lf 7084387473004291375120) (lf 31338833174565) (lf 31338833174565)) (node (lf 630797) (lf 9150512907644345892928) (lf 630797) (lf 630797)) (node (lf 68727597867123) (lf 127553282048020) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9887580933094851559428) (lf 963877533110681628) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213631667) (lf 7896044218846057807900) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441649815) (lf 12818907231) (lf 119311441649815) (lf 119311441649815)) (node (lf 9187586568371679461560) (lf 7453313345080875483148) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12147925139) (lf 918841538581725238) (lf 12147925139) (lf 12147925139)) (node (lf 35737953558581) (lf 112155823800360) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925349) (lf 118757188689940) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 7748542319452104507412) (lf 1958079) (lf 1958079))) (node (node (lf 103914386186389) (lf 119857706909780) (lf 103914386186389) (lf 103914386186389)) (node (lf 16980123837) (lf 927840484922605620) (lf 16980123837) (lf 16980123837)) (node (lf 68727060930637) (lf 1062954527768805432) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457327) (lf 8707709970787567370278) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3375485) (lf 1062968272872112202) (lf 1335443)) (node (lf 8633913991695749628042) (lf 7896134284241535614992) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731147) (lf 8855365009061525962828) (lf 7449731147) (lf 7449731147)) (node (lf 136905641205941) (lf 1098976174741028914) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3154255887) (lf 112163272884264) (lf 3154255887) (lf 3154255887)) (node (lf 64324987412501) (lf 927827290783072284) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439179) (lf 9127583780) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 1062968268711362572) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 918841538850160698) (lf 12282159251) (lf 12282159251)) (node (lf 12953526453) (lf 1117024657037197352) (lf 12953526453) (lf 12953526453)) (node (lf 893029) (lf 115455096930340) (lf 893029) (lf 893029)) (node (lf 17248952513) (lf 990883183660941348) (lf 17248952513) (lf 17248952513))) (node (node (lf 778273) (lf 1080983768276009050) (lf 778273) (lf 778273)) (node (lf 1581121) (lf 7084387493895012302902) (lf 1581121) (lf 1581121)) (node (lf 15906676941) (lf 129755660517471) (lf 15906676941) (lf 15906676941)) (node (lf 3522875) (lf 972878685990748202) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9597689991) (lf 810737552788455440) (lf 9003074078436385194076) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 9150666003643397701648) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 630801) (lf 981897974504915022) (lf 630801) (lf 630801)) (node (lf 16712130775) (lf 15570878600) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224996691971784716) (lf 864786796906020910) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 134702859460787) (lf 95663149137960) (lf 134702859460787) (lf 134702859460787)) (node (lf 51133398229021) (lf 134149546344543) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719085) (lf 6789149498030877360148) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118759605059720) (lf 963877535526600768) (lf 118759605059720) (lf 118759605059720)) (node (lf 7010609527555859234970) (lf 9298086850338686091310) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040911047) (lf 127556167974950) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 1098981670956531748) (lf 3457297) (lf 3457297))) (node (node (lf 4362346525) (lf 7084252365015470014480) (lf 4362346525) (lf 4362346525)) (node (lf 1035945575865442498) (lf 1080963973643927606) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943823) (lf 1098993770618060882) (lf 16040943823) (lf 16040943823)) (node (lf 3244363) (lf 1099005864373551154) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2885902347) (lf 1135014318145765392) (lf 2885902347) (lf 2885902347)) (node (lf 131954281660560) (lf 6715425576528734748700) (lf 131954281660560) (lf 131954281660560)) (node (lf 7852433491) (lf 1135024762163740756) (lf 7852433491) (lf 7852433491)) (node (lf 136905775554777) (lf 9002677717688710758412) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161191059) (lf 1135014320159031342) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 1080963973643681832) (lf 65424633159703) (lf 65424633159703)) (node (lf 778331) (lf 1062954524816015372) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 891813891221684244) (lf 1056863) (lf 1056863))) (node (node (lf 1286173) (lf 1080976073842098252) (lf 1286173) (lf 1286173)) (node (lf 11658630518499585720348) (lf 9150422829054728552500) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7315742763) (lf 860288695843356722) (lf 7315742763) (lf 7315742763)) (node (lf 3227941) (lf 9002776811174164250662) (lf 3227941) (lf 3227941))) (node (node (lf 30239724216359) (lf 1080943082922639376) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478226456770) (lf 1116994970223018042) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990771) (lf 134155989409908) (lf 1990771) (lf 1990771)) (node (lf 3473755) (lf 990910677626093624) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 945866985710436426) (lf 1106053)) (node (lf 162731479343140) (lf 9297996761853464100880) (lf 162731479343140) (lf 162731479343140)) (node (lf 6241755149) (lf 1080969471202066496) (lf 6241755149) (lf 6241755149)) (node (lf 66528306044981) (lf 13288669220) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 9731940491) (lf 1116982328255512604) (lf 9731940491) (lf 9731940491)) (node (lf 8929061900174174208146) (lf 9297996768450533867548) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108004270019068054) (lf 105015306608690) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8389615707) (lf 1044936278015410188) (lf 8389615707) (lf 8389615707))) (node (node (lf 12147925125) (lf 107214598209590) (lf 12147925125) (lf 12147925125)) (node (lf 66524816023607) (lf 113255335444520) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925351) (lf 1062954525352886292) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 1044950572203655188) (lf 8658067521) (lf 8658067521))) (node (node (lf 121508719730843) (lf 131954482479188) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905971869) (lf 963869282075836468) (lf 139100905971869) (lf 139100905971869)) (node (lf 13429788191944845590604) (lf 990896933999181884) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3277107) (lf 8117477210822571278374) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 9003074068540780544074) (lf 1409392645)) (node (lf 12684976269) (lf 9298086833846011674640) (lf 12684976269) (lf 12684976269)) (node (lf 130855776895174) (lf 981896874993287244) (lf 130855776895174) (lf 130855776895174)) (node (lf 1135043461982863540) (lf 118759604944952) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 9731956875) (lf 10939433000) (lf 9731956875) (lf 9731956875)) (node (lf 31339638464533) (lf 963856087936303132) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733373595) (lf 105015709597752) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 1062977064804384780) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416376981) (lf 981886984287633466) (lf 12416376981) (lf 12416376981)) (node (lf 1116998273120780468) (lf 6862999539014284247086) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 827429) (lf 15570821156) (lf 827429) (lf 827429)) (node (lf 3227907) (lf 828755793682972708) (lf 3227907) (lf 3227907))) (node (node (lf 188431) (lf 1135026965952036954) (lf 188431) (lf 188431)) (node (lf 11806492703664705601568) (lf 9297996782744185028662) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211047) (lf 127556905590858) (lf 7584211047) (lf 7584211047)) (node (lf 3408193) (lf 127557845729322) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 878304191582781456) (lf 11208351879) (lf 11208351879)) (node (lf 11745419407) (lf 837755296490520604) (lf 11745419407) (lf 11745419407)) (node (lf 50033618231379) (lf 8043744299713359953998) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781975) (lf 990907375869984850) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940489) (lf 927848737299611694) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025301) (lf 864790088797028392) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718556701) (lf 860280996711710732) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664527069) (lf 8117315071340380995604) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107144219) (lf 1080971125838446656) (lf 6107144219) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 1116988373153251374) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15503777959) (lf 1098969576328912934) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 15571025956) (lf 3293461) (lf 3293461))) (node (node (lf 319523) (lf 7895909104260166680592) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 8855401025763917086774) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040714415) (lf 15571026015) (lf 16040714415) (lf 16040714415)) (node (lf 3227987) (lf 1044938479991488568) (lf 3227987) (lf 3227987)))) (node (node (node (lf 10403029131) (lf 810737553593761820) (lf 10403029131) (lf 10403029131)) (node (lf 63225878454323) (lf 810733700471226396) (lf 63225878454323) (lf 63225878454323)) (node (lf 6241820693) (lf 1135039055815114836) (lf 6241820693) (lf 6241820693)) (node (lf 141303956283625) (lf 6272640659568023879692) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161240211) (lf 864790095440904244) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 918836583665713192) (lf 101717107957927) (lf 101717107957927)) (node (lf 17181671640) (lf 105013292859412) (lf 17181671640) (lf 17181671640)) (node (lf 974943) (lf 8117396136133673811988) (lf 974943) (lf 974943))) (node (node (lf 33537319477261) (lf 1135019269370642508) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557187765) (lf 864790090139303988) (lf 106115557187765) (lf 106115557187765)) (node (lf 16040960235) (lf 118760075051058) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 8117369124431514189862) (lf 3162407) (lf 3162407))) (node (node (lf 56628540203047) (lf 9297942718657935556624) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 9298239979323086733370) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332403) (lf 666609719791747084) (lf 8255332403) (lf 8255332403)) (node (lf 3318163) (lf 1044956072177795128) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1098993771087822930) (lf 1597573)) (node (lf 10994520702000933650442) (lf 9298023783451228373008) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793849485) (lf 8855401031261475225664) (lf 121509793849485) (lf 121509793849485)) (node (lf 112434676557187077582389300) (lf 134149546344484) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9731940485) (lf 95668450738216) (lf 9731940485) (lf 9731940485)) (node (lf 31339638579237) (lf 9150449837458353291292) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777879) (lf 14497079391) (lf 1777879) (lf 1777879)) (node (lf 16980599019) (lf 7748542315054057996300) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838659603) (lf 1080963977066709046) (lf 5838659603) (lf 5838659603)) (node (lf 66524279119913) (lf 131948912214056) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990891) (lf 105014769303588) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 1044956069761875988) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719730829) (lf 138549404860500) (lf 121508719730829) (lf 121508719730829)) (node (lf 532543) (lf 1135006070466052148) (lf 532543) (lf 532543)) (node (lf 16980484331) (lf 1098983325056270396) (lf 16980484331) (lf 16980484331)) (node (lf 3359031) (lf 127557845696550) (lf 3359031) (lf 3359031)))) (node (node (node (lf 172037) (lf 3408255) (lf 8707854110164899299410) (lf 172037)) (node (lf 1941693) (lf 1116971880478834704) (lf 1941693) (lf 1941693)) (node (lf 1071970524325265550) (lf 8043744298613848326220) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023543) (lf 108864268730428) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 131952334995496) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299813) (lf 1134992876326518812) (lf 64325524299813) (lf 64325524299813)) (node (lf 1126020867820241050) (lf 115461539823698) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 114852675792889672658419772) (lf 828743699055018004) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14564139159) (lf 1135014320964337722) (lf 14564139159) (lf 14564139159)) (node (lf 67623924949035) (lf 819750795330633774) (lf 67623924949035) (lf 67623924949035)) (node (lf 134156258181349) (lf 860280998456541222) (lf 134156258181349) (lf 134156258181349)) (node (lf 3318163) (lf 127555294609444) (lf 3318163) (lf 3318163))) (node (node (lf 1269911) (lf 1135039060579942512) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 9150449851752004452406) (lf 1630403) (lf 1630403)) (node (lf 7449960495) (lf 1098989367538212938) (lf 7449960495) (lf 7449960495)) (node (lf 3522881) (lf 1044936280565547058) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 918841536031588368) (lf 13356032135) (lf 13356032135)) (node (lf 1581231) (lf 963856087935942684) (lf 1581231) (lf 1581231)) (node (lf 12470512453668838203410) (lf 9150566958536455831630) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 2039929) (lf 127558113886300) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 963865988708352046) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476296319124) (lf 1080962874132037672) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16980353243) (lf 108864470089740) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131228) (lf 6789167512429386874900) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550643867) (lf 1135014321366990912) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311931) (lf 7527091336166825705524) (lf 68723839311931) (lf 68723839311931)) (node (lf 1117024664621465828) (lf 909832139498405930) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473693) (lf 6567806593440074252326) (lf 3473693) (lf 3473693))) (node (node (lf 1400995) (lf 783705503087001616) (lf 1400995) (lf 1400995)) (node (lf 12175328519692063703115) (lf 864793388674187322) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 132507192107241) (lf 134154915053663) (lf 132507192107241) (lf 132507192107241)) (node (lf 3391829) (lf 127556637884472) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13624270987) (lf 864780749122306076) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319406406334308386) (lf 7084369465202851627036) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 65426781003799) (lf 9298140915524447191126) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641238713) (lf 7453232280287582666764) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 46732801187861) (lf 981891933230809140) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 1135009369000722472) (lf 100617327796375) (lf 100617327796375)) (node (lf 2097368) (lf 860285395295158292) (lf 2097368) (lf 2097368)) (node (lf 2105591) (lf 891816090244972564) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569869) (lf 1080977171206242382) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399665309) (lf 9150449850652492824628) (lf 103916399665309) (lf 103916399665309)) (node (lf 16040943819) (lf 1062954527366152242) (lf 16040943819) (lf 16040943819)) (node (lf 3522857) (lf 6936804525309719674918) (lf 3522857) (lf 3522857))) (node (node (lf 88859811120682653817520134) (lf 810727103401459728) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5167996941) (lf 7896125303430559924288) (lf 5167996941) (lf 5167996941)) (node (lf 16443662547) (lf 990868892963012620) (lf 16443662547) (lf 16443662547)) (node (lf 3342691) (lf 1099005864776204344) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 134155989467252) (lf 1597575)) (node (lf 12550791339) (lf 8855355968876922372112) (lf 12550791339) (lf 12550791339)) (node (lf 129756131049612) (lf 9298239982621621616704) (lf 129756131049612) (lf 129756131049612)) (node (lf 136905641320629) (lf 127554758443050) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10537246853) (lf 107214597963816) (lf 10537246853) (lf 10537246853)) (node (lf 33538661834773) (lf 7896125283639350624284) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398278219) (lf 134153237332063) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 8707773006888699510796) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237139) (lf 1135014320695902262) (lf 1237139) (lf 1237139)) (node (lf 136901614297269) (lf 1080981565829988392) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990819) (lf 13289119780) (lf 1990819) (lf 1990819)) (node (lf 17249018097) (lf 801731996492808228) (lf 17249018097) (lf 17249018097))) (node (node (lf 990895282651873420) (lf 1117010366271782998) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581247) (lf 9150566944242804670516) (lf 1581247) (lf 1581247)) (node (lf 139104396091597) (lf 120959567388764) (lf 139104396091597) (lf 139104396091597)) (node (lf 3391803) (lf 1099005863568244774) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 13086916643) (lf 129757943103596) (lf 10000375941)) (node (lf 1433647) (lf 9150548910053085855760) (lf 1433647) (lf 1433647)) (node (lf 925775) (lf 9150666036628746534988) (lf 925775) (lf 925775)) (node (lf 8121147447) (lf 1098981672299167804) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892968591) (lf 810743601377476654) (lf 13892968591) (lf 13892968591)) (node (lf 103916265447603) (lf 9298122869240100470812) (lf 103916265447603) (lf 103916265447603)) (node (lf 51133398294605) (lf 15570370655) (lf 51133398294605) (lf 51133398294605)) (node (lf 139105067245805) (lf 127553281228820) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14564139145) (lf 927848738507571264) (lf 14564139145) (lf 14564139145)) (node (lf 103916399648923) (lf 864786791604420654) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040927463) (lf 909832139229970470) (lf 16040927463) (lf 16040927463)) (node (lf 3260685) (lf 127555697311780) (lf 3260685) (lf 3260685))) (node (node (lf 1564823) (lf 6420169578360718196752) (lf 1564823) (lf 1564823)) (node (lf 696325) (lf 9150503894947532996662) (lf 696325) (lf 696325)) (node (lf 16175194347) (lf 127557443248210) (lf 16175194347) (lf 16175194347)) (node (lf 3260741) (lf 9002857882564526833714) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79174032212100) (lf 1080971122617221136) (lf 79174032212100) (lf 79174032212100)) (node (lf 1581201) (lf 1134992876326158364) (lf 1581201) (lf 1581201)) (node (lf 1089988771729391762) (lf 9298276019115222040654) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1693419988264583224) (lf 666609713080860684) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 5570453523) (lf 1080959579020197934) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 864791188308672552) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832738461) (lf 118760074739724) (lf 14832738461) (lf 14832738461)) (node (lf 9335178535360133824700) (lf 972875385979420692) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12550627467) (lf 963882483530252364) (lf 12550627467) (lf 12550627467)) (node (lf 35738221977629) (lf 9297978767246163886132) (lf 35738221977629) (lf 35738221977629)) (node (lf 136355549880550) (lf 127556168007722) (lf 136355549880550) (lf 136355549880550)) (node (lf 3473695) (lf 7748398214159633039398) (lf 3473695) (lf 3473695))) (node (node (lf 10773348921001831055364) (lf 864770297587630096) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175328519692063694858) (lf 8855355991966666555450) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16175177961) (lf 1098999268176199772) (lf 16175177961) (lf 16175177961)) (node (lf 3490135) (lf 972892980581646392) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1155085) (lf 927831143905607708) (lf 1155085) (lf 1155085)) (node (lf 133602945179827) (lf 9150404801462079504412) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441748167) (lf 9150666044325327929434) (lf 119311441748167) (lf 119311441748167)) (node (lf 136904835801273) (lf 9002758782482003574796) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10182981059645083369476) (lf 837769597188259894) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651925142) (lf 1080969471201902632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 909832138022010900) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 945864783331737620) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280076) (lf 1135020366734786638) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559221) (lf 7896125296833490157620) (lf 12953559221) (lf 12953559221)) (node (lf 15772246187) (lf 945860937456959544) (lf 15772246187) (lf 15772246187)) (node (lf 3309867) (lf 9002839861568947552294) (lf 3309867) (lf 3309867))) (node (node (lf 1035927981531652258) (lf 9150395787665754980368) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59929625469003) (lf 9298077853035035983936) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846315731) (lf 828743704423890964) (lf 16846315731) (lf 16846315731)) (node (lf 3342701) (lf 1044946176841433148) (lf 3342701) (lf 3342701)))))))
set_option maxRecDepth 524288 in
private def p30104 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e523b8c7830ee11d3e3f7874f020544e686c88108b37013c89a8fe68b27164c2cd8520a26f076434d8695052144d605d80b7005544ce289801f1fcd44c61d1864902460bfa785c46708e23c2a22fc3bb08bd3b362388ecc9d97119c2388ecaa25f071c1aa912d829a05f2895c161015e070a894c14d09d2449c22787e10fc620d441587530fb605f40d2847a8eb71ee43ad512782a21a4c22784a0a24b1a6c1a451238a8a1572890c5c10b7e1482702c3a302460bea40dc81d103537de04c81a09beb303c60b844f183537be6fa8df702ea05dc6f74df79c0a05c46fb511f8a8a15626face011bea05cc71d50399e3211a481c511d8dee1bf436b445f8c06117a88dc1550122066288cc7190b421b6288bcfdb221e445632784909f2b3b542348f94a00b3bf4234900488bf03c422f434b87420d2a889c1b702811e063d58780a223039c230510f8096080a886c54d0a921c2213cc1d304f12f9e55a8be706aa3042885c3bb01ce117a884c69b06952f865fe8aa306aa2f82883c71d076944161dd845ea207048c180510183aa15140ff50ff873e0e0c1da50fd814e091a1a6c3a1069943ee1d0869b069943e60ab819ea1ef1c2c30686b8a1eb074403182168b9317342e48520a1e70744031821ca1e31c9427b50efa1de43c41fd8eaaa1e30fe4877ce9f081a3a6a876d0730e7543ae37e86f50d1143a638686b8a1cf049424747c98ada1f2487150e580664382871c1d100d20872870c52707811de620885270ace07440318033043a1de41e047c18fde1f0286fc1b7028d437606c8035057611ac84390dba10203fa86cc7ef0e9d435e2f185db0e113966369862e8ea31eac3a84e4f9c9e119c72c50d58a1e14443524fdb8a9e3f6a869c0f702f907ee38086ff03f60952868c0b50865433e1cf87290769433639484f4a19716cc1ce80a70489200e414882b1005432638783aca18f1494357858ea18b41cc3b250c39fda1c5c38450c18e5213da33ec66d0cfa1c2285fc06904351e2e412878aa17b02d406842eb87360baa85dc3b700a202fc1e7420183aa015c1288200a1730bbc7ed50a380e60fa284bc15902aa0fa2848c7ad0f0720d43c15077838203423aac82b0ea9418609281469fdb1a5c34a85209fcf07541004fdf80e60faa7edc1d520c11a762bd83eb07ce008c34e85209f970e7c11b83b49f6b14cc33b85588ff7053c25147c58b66079c1234737817e41da399c07307d91cc6349815106711cb61d086a30e110cf630180f10519078e2918f3d039a00e419e8fb503c50cf67f485311fd610147f485331fda1dac39b87c10e623f2c3b2872d0f8a14c47f5833d1d163cf401c85230a1614241e090a308ce42447ef8fdb08c2159424e83dd00d208bc7d347318ed61cdc3e087690e66203c3b387310ff63fa479e80390a663fb42988feb0a461abc7f383c10b1e42442b28fda9fcf3fa42998fed0a623fac79e85230a16141c1f883fb212e10347ed8fe721220fb484d84a70bd23f7a7dacfe90a6614c47f5833d1d163cf47f6829305760adc1528eed1f963ed407290b7807e064408950b587ea163a345c69b0e111a1e34586f70d0d42ce84e8766a12311c423684671dda3f9c7ef80e7212142c635684130b1d4246285850908ce4242857c58b215b140c3fc88250fe507760e681dca157073401881e2a15315942c550a7839a429615b81e2a14742241e08eed08ce039c7ef50a18ace162a84fc7bd213b20543fd509b856e423e357861a8ef3423c3bc50998ff2162a84bc3fb08223f6c0398e8a867b3cf42c180311fda0734291850d0a12104429b9099212e421c0f18fb51dda0a4c15b80e5051e3f2c198833d1f4e018c2b3821d0ef21cb43dd87f9078218542c750998822148c28585090eca1dac39687370f8a1f041e0908908da119c7768fe71fbe039c230849d094e3f6c032856507b9425e0e985230a663cf47f682a503c54256329812b05fd424e0e681e2a1233f7c2538460a11f20943dd508d8032004402f508b825a070a844c52b006e11c41e045dd8bba175c38450878a5a0aec0f150858ca604ac2475083820242063b4874d90021d3283fc7c5104a1cea83ec6650cde1c2283dc66120f31e5c41a88168cf719ac33d87088b230ee483c458d8b2213e42c643ff8aca0ffc2c750798afe01f41f540e181c603840e150778b9e10ca370c5cf086d1b7e36f86f50dc141760ec82c920b941d6091831d028141be41287c4800b001400182a120dd41ce4128778a0db159c8365071824a070a3e8c7330fa141be19985eb04f51e3e399878ea0db1fe42c747c987b61f243bf506b8f8a20943fc506981ca044a3e4c7370f911dbe412876e8ef71e3440a877aa0cf039c0894747900e1d1a093c129024e00aa832c121023e00aa831c159096d418602b82028c6b1e7441a8826875f0e5c1d7424b80ea092c113462f8c6a1424317505fa0be0c54183831315d1417e82f8bb706122c0282fc30b062e2b7a82ec0e50bf20a3282dc123028d41660aa815907d941460dc819ea09f11b42328fe483bf07340ef504da09e41348288f47052e3efa827d04f055a0a541548f38a0af258c82ac44f12bd414e37d86f502ae0d2a828c29b05623cca826d04d209f413c15082b71e61413e7a1829d1f75413679d8fb1054a3f4a825c04f00a6070a824c03f0225) (ReplayFast.packedGroup 6 0x46a619090cea34f0ebc0bf91a58eb21ed28a0c71b2281468e02e802b02a604140cc518f829a463a8d0c15302aa00aa8c7c35d231d2e7e0a5814f173d467e2fb910aa33b163c8cdc7430ffd466638d869b0db9465e32587088bfb17f438451958066022a8c9c69909ae1b728c8c14d06aa05fa88fc363223d463e348833aa31b1c9427a518b8e1e46261d786bb230f203c3d7516b821645aa5cfc4b9173d461624b9060a2ab1c6c8aa51838eda1f0a8c0c1bd028145fe34983d3094545f60938300a2f71a8c25d51798b3a14828bbc097011e00aa23ec641023a11f28bac12305fd45ce01f80a4a2e31d6c418516f82a21a4c19d516d82a2128a8b5c105005545a61e883e10f722e7a8b3c1bd028545962a2916380963f9a8b0c5451fcd447e38783ae8417082c392911f22aa45845c1511f84161c948b08b83229a45845c1911f174a2ddc387820b0e4a0d4453881c7075e1ed43d787ab0eb2203c27a8b95897a13545cf8b95029e1a3c250817d08d61ae288fc20b04ca447a8b0c20b088e449a8afc54f0799082e8a4820b09be44a28aec1b901a1082e5d0820b0e521c6c5d291490df20d448add15b089627fa8adca7116ee451c3da87ab087e2e2c86883d107c22e7c8acc14f0992455e34784a28417082c8a4915589ba13d28a9c52922a342ac8a7d0b30b1d082e8a4820b229b137c27a420b94e2082c5d09149174a0d4422589ff09ea12f426a8b9f029e1a3c12f8b77038e451c3da87af0f561d6440784a102fa1fbc874514b8e0612428a4cad91741451e0e391458e2a0eba8a1c4d909e9450627084f4a25308dc11a84229c2314cc2ae420b841638444ff84f5217f13748814e1189ea082c26e8b8304c611145d048098f6e2022105c20b041f12f427a420b841644941078b76973704c40e1420f86a20dec11a8b67174a1c3c89489ff03920ebc3da87ab041e13cc708849702762e6c5ca819b102a42fa894c263174213d426f8ad9888a2e0a107c4df22050126024805e84172e945389117041e29c45d28ad906a244945bb83930e1e071c1d787b10f6a1dcc3d5820aa24f098c4ff420b841627fc27b84f5092e2e6c5ca8b5d173e1354881c44717052d760a7868f089e1282105c235074209648818b35019a13dc09a820b038607940f3833f05f62d72892c25f223f27fc130844b1741083e53883b3041e2dda88bc4cf1729083e1a881c7060a2e9438783ad0f621dcc1078ad8a207098c5d0843f217a2e2a87ec5bd048d43962a2910ea1bb1f443df50c98d1e128285fc159173d01260238049038542c6006875ea14f14c42ac509b836a1fd2843c5c3086920f6298911e9077170c2f247b98d1e1ee241cc0f10c060a3a41bc00f0036044a41ac6b90a4a1aea419c4c3225120ae1d191028b3707542cd482983aa445a412c52d2135207629290b0902b139c8934807882243923e4c0690f911fee1ce90fc8fe30e5c86447ef839a43723f4c56d217d1ee627387fa8d3b00d484343b18a5a429a13ac3b90d39074e0e9827483b707340ed439b872e0ec2122c39d048908660e88218843b074410e421b83a2086a176c39b05d907de0e781f683eb073c0fa4247873a091a174c39b05d107860e681e0842f074410b427b83a609ea13bc1d304ed0eb61cb83ac87570e5c1d543a9872e0ea2251c4e709451ce63dc87388f6f1ee43db47a78f721e9a3c4c7b90f111dde3dc8776836b1fc40da47d98fe21f623acc7f10eb11f2e3f887ca8f571fc43f447498fe21d223b6c7ab0ed91d0e3d587428f271eac3c9400d8fde00323a0c7ef0e811f4e3f787d280d7201c0354805900e20123c3c8070f0d1dd640387748f2b20743ca47dd903a1f72407c82b10511f8e41587e28faf20ac3eb479f90561e7a3b1c8350ec51cd641a87348fc320d43f0479d906a1e723cbc8350f2d2006400880e8fdb20043f647a990021ea23e3c8150f8d1cf640a873c8a072094281472b904a1caa3e6c8250f991bce41e86f28fef20dc37947f590761bca3f9c8390de51d8e41986f28a071fcc28147618fee140a3afc7f50a0506d63b081b48ebb1d7c0da47398ec606d239ac75d036901ae39c806a801b1cd4006472f8e5e0032395c72b001942960e6852521490ce61cc833886770e6419d44a589ce1292250c4e7094111e6274847888f713a423d447d89d211f2214c4eb085144461d09124a20f0e7c883510f83aa443a884c3a1221143fe1dd9110a1c70c9c87f50b98a9e42e20fdc56d21c502ee05d81faa12f0ee484b50a38772428a399c3b90e6542ae29490aa8e630e643984fdf87723f7a12ac3a504a90fbe1dc83ee87d30ee41f443e787720f9a17ec3a305f90c061d1830086070e8c181445b8776116a1a7c3a1069d0d261d08348868f0e841a3420383aa080a0ffc1d503fd08160ea82048497075c125428983b20a22146c1d90519118e1dd846288bb0eec22e41fd83aa07f21e6c3b707990bee1d182fa85ff0e8c17f429183b20a42145c1d905150a3e0ec828e844f075c11343cf876e0f3a1e5c3b707950f1e1db83c687930edc1e443eb87720faa1f6c3b907d911861dd8460876b0e7c1da505987724162898c32522610cf60ec833ca12b0e8c84a513f8a6618b289ec04f1fcd08062a782008ee720743b947df8fe21f7a3ccc81d0f3144ee3518b9e9f2b055c0cc4ecb9d96)) (q (ReplayFast.packedGroup 6 0x48b666791e319b548ae2f28266a4530e94913c39f20ee099a912c5f72209488e06c80fe9a8b0e8c6c4905d1acd0cf619e8d431a89488628b8226a43f03641d083a323f20a442fc8dc6a43b035c06c8d1923f2349290dc52f1a5d486628785aa9a8b351419e5217871a16aa90ac2db24220b52909c5350c56145c2d5521187420e8c0728290a41f1ac430d4bc9861a2f22900c5350d9e18aa6d0c4a708b535166a28da0a3f7044c1c8863280e301c411351e980c602228f1c3a1074a46962bf807d044d353686c81009a8f1cac3b281e09a8b0e8c1d2854f00ae08126a1c3a3074a44026a0c5730e6534f600c80a499530f048f187c2867b0cf46544d398eca1dac3b3906f0e8242741ed80890886162a68ad11f234a05f2368c76b0e82022a19ed1fb067a11c46a6436d894e1cca19ed1fb067a11bc6a2433da3f6480468a803506da0cf414991e90eca1dac3c590d901f6350c6a38d41059a0b0c33c8d3d1a720d541b1827b09f6179c368862a9a8f14cc6a3520b88fe482602683cc9a8347ec07a833d08d235048fc82d30da648246a3520380d215b41ee51fd80ca022a8fdd2011a2a00d419e829321b647a25f4c35506c62fa28f4cd15006a0cf4149852f2125352e2ef855e86db0db46a34d378ed2200430b436da3d234546548035067a0a4c849876b0ed21ea48fd8d4d240647f490586d106da0e3469e46d19a2a0cf4149803521261d9c84e86d11a7a05d46a286cf1a9634dc906c4050b1d1b4636886d31a96351469b84cd0b1d47f686c91fca4071a9c901920ba3f6353465492098a6611a46a18d410cea481e2fb862aa40b14442ae52039a2a0cf41498ca9006a424c3b590d9240203fa8fed1fd2403036406b8d4123f234e28ffc03501fd47ee68a833d052632a401a90930ed643648fd8d3901ae11c48fecd15006a0cf414980fea3f7345465491f90fde35028fcc3a1074647de0788603052134fe2b985aa99e708d416d4ca9995233ca69bc5671a7e34da654cca90276350a89cc1db0e7a02223bdc001000608743bd827a8f2317ac06b8791061e03fc89c8618a3eb04ec34251f386aa2da28f8c063011534fe1d083a50ac61594113807d1a7d47be3538632a3db0ccc8f5c56721e51cf639e8766a3c3064c8244a738bee1b3c3194a6994d629a41ab8a72a10300d469dc0ff21020782666c47f2215138e2a183cc867b0e841d18d1509c634e4145833d174217e46a08cf30fde3532596c8010ed1138e68a91e1074634ec1d28b2d07422d4c68a91e909c634f411a8237045233346a58d37006242ac10a82130ed61d9c3a0909d08160e841cf858f01161a9c0b3839289c70e8c1cf8b5507422d4c38086fb06a20ccc1ab83551a6e2d7c533822d04561b742718d4b199a10445ab479184f21e4486c80fea3d314bc68a4d3b9a76350a8f3c0ff0e9a1da484948139026478e3b690929a77478c69d867f1a8d478e69d86fb0e0a478c24d8684a3c71bec8f184f6a3cb17dc87f51e39a7619d46a34d3ba3ca0e8c1cf809b065e34ec1878311159d47868f08d3907460e7c8f151e5a3c234e41d1839f1a2a478e14b82a3054a0a7469d8cf31a9a34f419786790df6478c36984f2a3c70e8437d839f0726065427951e187420e8c1458ba10bf233cc6a682bb1a29477e02581fca3bb0e643488762a3b7460c0ef45fd8c0217f28ecc6910d75475e04281c502fd475609284f30dee12428e9c63d0cb147463a580fea39f04940a151cd80ee01b420f51cb82c61a8c25b51c98e421a12057c0af016200aa8e3c15502a6471602e805b0055470e0a68691067147063288302a37f190408e82eca37b1e643d051bb8c7e0bb28d8c12b092540ae31e865ca04f43bc1fe8411205503ae07780eb03853a9e81383fd1d4d46be0ab8377033145a61d081570385456e0ab834ca2934524220844b18b54526523843f145944ee2e780bf08692e0e08e8b82a24f0a4c5d0904ca24b1e7c3d745618d2645b22afc55f0a0a158288bc21f0699440e34786ba94e329c40be50f981460dec87c50bf84d61cc25d2c26b06712e860728288973f04ac2484b8b824a124225ac3bb077212d25c1c64105d52dde1f08b3496cf05740e14b358dea1be425c81b908652b668b8817e94e31d643d249ff829e1282210c7430f85082e082819c8137026c538918c81372e8422589ff087e2e2c2108a7109e2082c2228b83013642f409d81a094e329c456c912694e329c48a44ad9a20629c626f8421884213d43928ba115b229c48928b77084213d438d8ba506c61c945d086f922b510862108ad909ba108456c8a71224a2ddc0e38ba506c646c2210cba104c627fc2108b3516ce440a5cac5a10bc92d9e4ff820b08962e8438c859f235d2cd621090bf13fd10864ff8ba5220627fc5ca8421231a2e82210cb9514e244945bb81c7223e1ed43ac87ab08862e2c210807f222e0d8c0e3916902fe46440a78b9f22762d9a210ca71222e110c5c583f1172a29c48928b77038e447c3d687830f6a1eac3878363041645a439b8ffd08422cd42c190cb23121a443e44b9594e244945bb81c7223e1ebc40787b50eb21eac3878363172a440a8dcc123028946de0ac84d9033d46d60b1834aa367141c28b8630a363447c38787b50f5e1eac3ac880f172946be36e86df0dfe1a542f291ad8a6618c28d5c4df2319) (ReplayFast.packedGroup 6 0x349469a8d2d0bee115c3698d1d05a62d4c31883330a0e01c468b4457860a18bc11a82d28207346419e82df1996040c2938d312472345c22b83330476347222bc3a107462eaa081c10319de329409d8d288207346419e82df1996035c01b82990e9603fc3a687bf07820e8c2238a0281fb47e407e81031996349430c829308ae34d416482c719de487c234861a8e97033c652461b847233bc68e822b1a2e34c42b38405006e0e841cf83c10f861ef43a8909d0202163c1b1847586ba2f5a22bc0fd1996204c07e91f91a4a040c66586190526115c9088cef07420e8c14880d3003611d46ef8d3a88eb119c2f4880b10221f3422a84750c362094409461b8a1e0f3468f44579026145c0388d1723f23494233856708ae000c90e8cef058a34743578b690f8210141e044578a2e01c468b856723f2349423385e90526350467782c51a3a1abc30d8b69101a1f4c84e8457218e12741f8874a9a83145c8fc8d2508ce17a414988251022350430d48258bd220926a0c6af1a7708d468e4619a3f234941d083a3074a0e7c1448ba10516034c0108cef0bce145c2fc82271a6a345c30c8d410726065c11d8d3b1a5a1ab46984d419a6a349467786a71a7708ec698856716d220963e0882507e242225b4c7fd2419209623487d30f82115c844849d0e970fec3998d228c3334d46928cef1a3a1d2c30c8813847234c23a5c7010df608e436c461988e200dc1d0839f05721abc6ef8b6916f220441aa8d4c820714ac07e91f907420e8c69a85f905220a2c16480d31a4a33bc234803709f60e841d185f905220a2c00d82931a5e03fc3a587cd08aa11d42718d1e81fb14bc8fc833d102600e482e80fd19ba332406c84690c3233ac8fa810319a51866409905d01fa332401c82bb23f2337419e81cf1bc503f601c91f9067a073c6a080fd1b7e48f48fc8dbf08d2036401c833d1bce47d46c18103a3ce081c69d40fd807247e419e81030cae36f430c921f1afe371c4128207211e03f48494dc787e20e841d18293056a479c14491f5247e365c11d8197247637aa412d1f91afe487c8404619a3f20aec238833d039e1a743b48801047218642f488249b7b0cf40e78dbd21121f0c3b6869c9b7b00e48fc83a5073e35fc1e087c30f7a1db484e8dbd23ea08e4133822b1bd6174c8508d649b7b00e484f91e703c135fe2348db90cea371a081c03923f20cf4081846908de11c46e38dbd0a6617e48fa862b1afe479c35386cf040e07846e18767213a20942c785630ace01c46ac4825880a370a081c039104a427c92282bb03c21dac86c87c12112491c0b38102a48f0fc430283a1074648fc6798288a48b427c01c83a10746487c8f381e10ed643643e081010782059c1f8923f240a0a4291fc013004202928f3c3a107460a4c157828b0bf2362207ec03b00be010c07e509f80720cf41d2839f040e08e41338d870456174c6a984050ace2cb61e0909f0b15209601c83a3073e209490f832f0526479a07ec33d039e0e841d187650ed61cac86c87c100c203fc07e83c10526059c1f8828900260292412d1f907420e8c41285e70bd20a44009801b00be32da412c03923f20e8c1cf832f057e1fbc6c582391b86209459690a4a4470d8c5764d4187420e8c6858d4119f2488c1488013003648fc09f8ca2a47f06fc02f8142a447350467c92050cfe3412902c509240935068fc8d0100720cf4103823519f60aa40f087691002488c68884670bd220946a05223867a081c67d82a90bf200e40f082391a1e08ac67a8567080a14cc3b3909d0b1e1a9c9228d04a0bb204c91f833d20ba081c01c91f9055e07843b590d9248e488c9248469019e32da924d21f067a00e410382af1a75487e069921ea44747e423880cf244632da923c33d0072081c15781e10ed643648fc8cdd01b211a407f505d90264172922c6750c55490e37d9241827e13da82ed05d247f33240678ca2a0bb0cf401c91f9039e417466e8cd323ea33ac91ec2bb1bc7378c34e51f587420e8c8fa505da47a0aec82e523d819e423a8fac5f905860a2a847c3a3073e32bc6628cbd0cee0b0c197505d807247e484980cf196e378e23580d921b5377e23585e9211d35160f782150a052f9e131855a90270e8c1d08ba1052600e440983a307422e8414992110a12179c288905d23f22f9c6718cdd19d6119c30c86570ab92f9e1d183a117420b1490885090a2241748fc923d247e2f9c32b8d451bbe04ec6c64ddf8bce195c41285090a2208e42ae8de29a8b15746f3407187420e940384be7a3f20e8c82e923f00720e845d082c505820a4c90885170bce0cf438081bb1a8a081c0f0876b0f820f0430c83f11b2e2f9c25b8ddf0e660fe46da4be783260e8437d8705073e47d45f3523fa47e04ec6ea523f88ce04ec6dc523d87460e845d082c1052648442f3905d23f2490491f923d0c32331291dc40d1bbd35161d183a117420b0414992110bce09a46a2923b0c31490619e8207195d48fe32b83a307422e8416292110a12179c288905d23f2157414983a11b7e379c6c984670c3648fc1ab8af0a47f0e7c57e523d996e119c662523b87460e845d082c123f209a46a284671afd350611c8d0e883310646a0523987420e942ba8070a46f0e941cf8266903b159c40e523583ba42ce859858aa4670274133523186661dea917c0331941))) (q (q (ReplayFast.packedGroup 6 0x48e46aa806b00e211a423784711b16363c5398d96820314d43194071867a073c1d083a3074a2d645b28b3304e63512035ccb105a604fc6c64067820603f40dd806b19a233240cc80390a5e0a7406b90930eca1dac3b487670eda1e2c86c87a9213a01c416982d9020209ec2f3806719ce05a433c8cde82d314d4900862b19c21a9c0ba836a80cf1e2c06b827b0bce41cc6448067245a02ac3538cdf0cf218ac2998ce28203035c1d183a5073e0ccc667922d02da0404234846f19ba338466f85f70cf2480467380ab06ae29840b48a7682db0ccc9168ccf01ae0e8c1d2839f02ea0d741aa8ce10156339c3678bb9168205a6139806081570fec2b2858e80c30cf40e783a1074a0182038c0d70fa601c40b483330156333a0b4c33d074229d2055c33d039e0e841d2839f04e60d54598806183de07b43b0872b0ac60184113407181ae03ea035c10301fa01aa033c7a901ae0cf4199856700ce074c10c81e707a9019e06b833d072a0ccc2b38219043a09ec1b4836b03a61624121824100ce17b42f7871502da0b8c84d406b807214bc3a7829305a60b64849876b0ece1f0484e806b19ee01c4055846908de35b46b88d6f0bee19e40b48ba90c5505a62998d7281570f0420282391aed01c601c852f0526424c3b587c11aa201c48f19239078235ac1fd8d7680d700e4297829321261d9c84e87690f521d943c590730eda01ac0558169045633d20b4c33302d2086410b8501001609ea0b4c3330472343c2b38169043a002c0e94169867a07bc17282e30482090c1998c8b039e0e542b3821d0ec2019c2f781690b120da41b58715038e426a0b4c33d03ce0ccc0b483670e1e0cf40f782e505c60904121833303f633fc64581cf07420e542b386b30d5208743b08d090fea019c2f887ab036a340425281c9094e2a2404c8a0c82d30e841cf9222815700e4297829321261d9c84e87690f521dac86c87650f1641cc19e83a101ae11a423780710666074c0fd827b0a02179c10c821d03ce090403380ab02d22bdc1eac29307420e7c91180fa82d31a9c90640ab82d202ac33c82391ba102ae055862a82d3141c29a8ddb1b620db46e140ab860a0a4c353836b02da202c64c86cf193901c601c852f0526424c3b3909d045611bc234852f1ab235746ad85f70cf201c431586a70d9e358c90685630aca0db46ab40718a66357a035c2930a5e00e44068acd2126035c149833d039e0e541d183a5073e1d943b590d90f8204041e0816d02d229e41aa8bb3167e0b8c13981ef03da140c395856307aa02ac038806b191a1d7253cc33d07420e8c1d28a78959b0cf41d083a3074a2b32406c293067a0e841d183a5101a33d4566c33314f32eac59c81e715e12036297803923c648e467f8d0f21260fec3b587c107811d3e1d0880d0e9e33dc14e8b65066629e23a7c52f00720e841cf82b516ca2dbc1aa90930e9e1daa406c3a3073e203467b84711af235bc5668d670cf20cba566ccf708e235e42348d6f08de35c415a852f00720cf410381e10ece42745668b6917531a9c3678d77174f159c9064b698c5e19d46b94acd9af235b42fb8d51174e478c0388d771ad6158c28383fb0c661a9c2c7480d8a5e00e419e83a107460e7c14e880d14f2035c234847108de2b3416f820716a62d540f08355165f1dac86c80fa959b2e9c297803916d22cbc8498767213a2b325d3d2391aca35646ae8a738a6a29ca597cdeb1b0e370c6e88d630bee19e45978070959b15941fd8acc96d32da48f180711b6a36ac6be85070a2e19e43184b699aca35646a98d5d1ab6355c2fb836d0cf22cbe2838630959b163c353822b1aca354c6ad86790c5d29e6297803919ea478c91c807119fe343c2b185070a2e0fec8498767213a431c2c791ef1a21203614e833d07420e8c1d2880c94cf1edc411480d86662cbc5338b52820703f4081880c94eb0e945978a6783ce2b321b6c41706d9209638988138cba208c3db839a901b34a468d813f1949202e19e839505c6079c0da87b507420e7c5768af50f1b1c4c1cd474b880a438214ac49f1721040e66582950205115e1688392852b08d422b8d19067a0b7c18283a10746347414a82d30456345c1998baf101a064c69682390d6634c222bc4571a320cf416f830507420e8c1cf82351a3a0a5416982d50e9618946928bad176e11941aa8d2d032629fa14ac295067a0b7c1d083a316a60ccc1158d168e97347468c83a107460b4c16a8625175a1d2c19992391a2d115e68c833d05be0e841cf86570472115c149829505360a6468e8d3519de06441c9874b0da634942328d2c88af195c22b803f0472346419e82df060a1e3469a846708da349469680e70326044c11a82d48f1b34c43a58d250be2037c23282791a5a1e340c9909d101618bc1688d1d101a0ccc68b80711023141c28b862a901b0e841d1839f174e2ebc1b18a749017149c353880b1a2e159c1de858e9017149c8f180711a46158c85a47d387420e8c1cf8b5316aa0d54533474b807e34c438086fb0376039c2fb84610e9634b425c91e31a2e1f4c36e82d10322419a3e9c3a1074618bc1688d1d0d660ccc5d7474b8bee039c230803f1a62064c25381131a460b441fd8d1d0c36136c31585331a5d186e1d083a3073e186653c8bb106aa2ea222bcd19067a0b7c18283a1074633bc234847108de) (ReplayFast.packedGroup 6 0x3b488451ef838e479e1b187f0a3b703ac2304a79806247a439e81de834719fc2af418394f238241518e26830306040d1818289fb1bfc37c84fca3ab0aec2388ca8976b0c445da51c395fe0c3c573405380a6080a8d8c32d0abd469e41c83029cdb10142038e6ca323058c1a7518980ae3f9a8bfc5331c2d457e53c8e16a2570eb488fca670cc1333e3068cce890f015424383cca2130cfc14750e39aa23c6a86dc70b0c1a1972863c2a71e3d42d624b83c6a13f0b1c17f5091892e2e2a847c0e50519421e31f8660a1070134539506782ae0d2a82ec4171fbd3b8602683ca9bfb14a491a40618be201822f7c0310bdd01ae14f806a94eb0fd453a479185661e426aac1c91aa9001e07e800699af018c66b480b8062202a69dc0ed1a7532a62978ca89bf700c40ef41e1806a0782345c3a10d1500261678008977300cc5dc4de38a4e02aa6efc15122fd2d762618b5c8f8b0e743e24ddb892e47526e3c35d23851fa60e3911e83a307443f44dc3816a421a38ec71d21c536f66de8dc3126a0d544494dc386ae0d8c43a4dbd924225541ae88769b6b14bc2378ca89b2f018c2b3821a9b2b129c1f64d8f81c2044a5cfc653173d362e29986752245361e29f85410e1135fe2fc82c30c6135f631f82ea9af3087c5b44d7789b246326b8c5130a16155a6b6c055079135ae0db819a9ad315dc1f74d678a8e0f2a6b1c051038535561d490910ff5354623684711e2d35366a68fc705763b826a6c2a505463c6a6a3cd45067a360c6af8d7306660b7c0384d45867a081c6c14d41a21a412c1014d3b837634e62fe828e9a5b02d40e142bd84d60af2692c5c70a41348e26a8b7709e934662fc862a9a2301ec25783ec995300e46544d098e2e1a02680d12b16ce471267fc1c7232133ee2f5827883c30abc0f04cf787660cba673c2ef065d338e0258ce0965f2cbc8494ce18076033c02f449f88ca0fe424f4cdd85de0a2a66bc1770115333e3088c6e999b0ecc1334cc98f1609da64cc0e5051d32362fc80e505920a3a210d1f108424382645c81b0fe51cbe39787c707b52f5e06c82b301fd1aa635487c28aff01f42bf83ee979700e48ed83c09773103c1e04bb78b4617925d7c71507552eb68c386b8975715cc1f34ba9809a0f225b4c6a302c60d325b2c70f0d1e4622596c52716592d0602b915e96630de48844acd8e3e1a22345c7190d152a26075910494f71c8427a4a7994f20a941538dfa94f337f415d8e0a94eb01942b28d3894e7150c1e54a618e9a1cfa2c5c0890896162a506c7030bc9203634c84b2893f127c617480b856a05c484190928d3b15cc1f541cd839a1a723bdc57f07d91006032840101111d7609b81c28e9f056425d474b8e26426a1edc0650aca0f6a39ac16709c90f6e20083da8d531d4407f45efa1b642aa2bac125091914e637e86f709fb18a436c44fb8ca646c214ac01907d5074e111815f068d018606f829d04f60184849407180e213ec0ee876520e61e2c0e9407184ee1dec3c7876903b501ae01a833301ae08743be90730f1e1d9413d84fb212500261d1839f065e04e433b8cbc800f1bec6688007053a0a5c66a8cd3001204f42794007800e33540048ce105a201ac916807119ba17dc66f8ccd19ad01c623280df00e101ae670870103760f4425c91e519ba119414a400985a20e841cf819500d5001e2f780390a5e424c3b290730f161aa466791e303ae48b4837876f067a1c0437d81bb0e0a334c16f8207001209e428084ff0bce17c40fb8cdd000e0eec87f8cd7093a12e466683dd07e20fec67385350aea1b3c90085210b56154c344400983ae0cf4005800901be07dc66e84fd0a720eec2fb90ff19c6127429983dd0a420fec2ba8ce68d530cf419981d305be334c2f7c13d19bd158e2fb83d5894e43fa0e9c27703a61404005821c866b14bc118c039212505a63898103875a299c32e406784f201863c587648087019c08180fd067a06fc01c852f046a334466482a301ae05a4667806119a60b7c10381e10eca1dbc3c5827909fe179c2f881f719ba010c66b814507420e9423f83cd220a143c010822680c30184237847119c2337c0fa8cea84330b34317406181fa33440b48ccf01ae0a8c2978039067a0e841d183a5043233ac1668b5916ca2ccc13981e703c21d943b68060843303f46688169199e48b42978039067a073c34e876b0f8208c41e081ed87f6339a0b4c0d705463224297803903da01c410c8cd3059a05a46754219867a073c1d0839507460e941cf82df040e2eac59b8bb303c20cd4120821307160e343b5800d14f62f2c02281c7042f447c39a87ac80e30cf41d083a3074a2d645b28071166507b606b82a30a5e00e4234846f08e233746708cdf19d617dc0f68cd303eb0b3433c8e5883db0cf416f820703c21d943b7878b20de09e40e9850109fe07d40fb82130086335c23f83c908b6109424e84a707be336a0b6c1c7234d05a601c833d039e1a7406b90da80e3084c2978039039e079c0f68d4680d71b4c1c94067820603f40338d6919f6335401c852f0546424c3b587c100d636543a5807104563552038ccfb08e2365c2348d8b0bee36340358d95007214bc6b482a321261d9c84e8567241a1a9c0b482d30cf201c4315416988e2365c2348d8b0bee18cc038c5331b2501ae01c852f1ad233ec15190930eca)) (q (ReplayFast.packedGroup 6 0x4c12990c10d238e06625dfc6f9177e13da952c22326413d4e2978f52a5431a5495245d78bae4a828dac6a323694d062948dfa84ff193413f43778d3e0dda908c653242146262a79188a3f70b448fd51a380b6468a5dfc0b1264a1be49a0453f8dfe1be429f9311262a1b62570cae1177e4d0c5fe4bbf861a0c645df534386222ec298ac62926294d0627a813b267d4c462eb9310a67f1b5436782da9f2f3d3c1038f96a67b151c2904e9f880a3a7a748c405080e3a42982c0b1071a4c14067933b83ae08f299cc20d0ee61ec299ad33514a54cde5fd8bdf06aa2a8299acaef06aa2be24cec99d1352113c4c753338aee0f9a74fc40707e63a7a992d32526631be427b532f809a359a996c40719514c9609f80b09e9b3d34992532b80964c62994c07b09620592993cb39167e0d545325325a07611a478d532182be4b5a7a6c46708e23c3a75dcebb1e9a3b0275dc46708e23aea941c0cf0163098c0584ae3861e2b8a2a4c54903fd0e3e99092fc81630e3c058825924ea42f494140b1871a0e3c058823d04b21be41c686ff0db20b0c1c792f122ba2cc497340b1871e4c44058530d863a0a427d2d30d15fd386e2b285671f4902c606890bd1c8e02c46b34ae196162be41878ae09c2b385471982071c354c8e23f80f2a643202497d4e5388da1194729531f8706441a7aad065028114ae2958f549dd73bd42338eeaa63b0b6c17782d8a637384c71882071c3139361f984051c993d4e2938f52a63315247f353178a9209447f34fe588e211a47f24e03a62e380c2338e08a62f11c42348e529e9b11a47a653158c4a1572989c1c70c7a0c6489553118a7e4c3e298855aa61b2bcc1aa8a5a871f098c1c744fd8dfe1be436c84fd0c424482981c35526054b168e18b26a537171c39992ac871f096411c838f0a7e4b142ad438f8e0e032c37c84f70472391c2a3848703864a6c93a84f509ae0e3c37f838d04564b1436c86212612349485a530b887e2c12984c02703b244440b24147a0ca051a968c60325a144e60319138a60f0b4c36982d6a33b159c031919d01114c1637f86f90db213f43108d24a507174406892f125054c0e0a6816ca6031a4c2514a678e26299c1cd52ff81d611721c7c6ff0df20e3a786c4671e194bf638a839a85d318fc17452fb8e2a175297cc6f90e064bde3128682a5eb189434252f38e2a17544049144a5e306f406844798c7a11e27fec40307e63ff2977c09d083d2fc6347814f09921282546cbf106ae0d8c5464bf1958a0d545f85247a48e0b6a976c6f925d7125c27b52e9940227dc305901e942f281c50b52e78e0e15e411392ab00ea070a972cd7d21df06a419c5027a1de103c81352e386b62f52970c4dd0845299e533865ea5bb285c1b289f0940f4b744e3835d140d2a661ac835b15311e6e3c3879aa5bf00ec05252dd86ae0d8c4e252db892e051296cc56f0b554b5e1ba834ca5ab169429052d38dfe4a942d092c522414b460788460a59f135c36b52cd821a0502923c375248d4b2e1c5810d05b54b2631f92c7861e44aa962c38d09f94b0e1c582d4a58318343088a38a57f4afc1b0836313814afe4ea835f14014ad638584e925694af600a802301494aee359836a9a7b003c69e4dfd8ace37f295cc38b0212066295bc1c722550fe61fc840f1d39488e0749222a56b18f430691dd102e474a955c0792555174628a851b0ba14ace38983aca4eb0edc93a52b186ae2a0a957c587208d0f3e2a383cea4eb0ee493a92ad816a10c2895c71322550166058805898430d9461052ab8af2089a931c53324c54aa62a383c6a54f0a7c7dd4fb19fa63b941538fb0a54b0e343109118a54724fc21c893a951f0d4c1af8361151d4a862989262a53f0d7c1b08ac4a4eb144c93a529d8aee0faa94dc707253301bc03681c28023003c00880c0a52f01441e55281a0ca4a04015529592ae24fc4a3894510f2248c385860b09d64a4e31e926ca523147c230528f980210e45fa528d8fbe1ed2833c43f088a2dea1bbc3770506419a945c1d906054a2624d90f0a50f14fc2ad5285803a0f2a843c1e71c3141e683c9086a5070504083810f015d4a06083814084ff0c7413f527f838e0d8c3f88a6724c149f6385860b24d90e3e270838f0db949ee2758ddf0d26499a8dac283236949e68ee87aca4ef0bfc17e81291fcd45c62679170a4eb14642e8527382ae0ddc938c27d069549be0ea81d905f949b68ee869106ba49ae41386b8a4d313a45ae868f24cf1f8c3fb4a719b8e0d740a68a70a4cb1ed43ac912ea4c714fc2ab4d258b963492930c70b0c16197292fd0911dc2461292ec3bb076e122a79ac30f210d09fe13f91748cc70a9c79a465f8cc61b9432f525b8c7a198292cc3570d22495e30586b8a4ab03040e152538c2a03dc23952518c22183458d524fa20a12ea926cc430c222e128b8c6b922e205f291ad235169e492e30a809a970f2df421c8b86a49318343058ad2a46b18343058b328d7b132c30a86bc8043008400d80c0a2bf04ac1814f37823a11ea6a6cd4d246a3cdc7aa41838306457a923c29105ad3cde15382bb1e6d491670982a51c4948f60db8302a47743fc8735239901e206291acd4d1d7d48b601c83c0a44703b40e1521d82c6056c230521182560c02906c60b0cc52e264fe8441171141ee83d91bea3eb3b141528ed4a213) (ReplayFast.packedGroup 6 0x330c62c8ced0a46111427a84e90e4a318a676ccc318b2114c2748ced19e229ec61d4cf189d24c1427a8725088a31e2676c60b09ea1c9438d8ce5987a111463d4cd989d613a46128cc789d213ac222918d18a1330e27584e9092e330c1f0930518a6114c8aa8c550c163112661cc59092e329a65cc0b5086932d68c68c72994f13a4273845314f631d463084e709d2182c8aa8c7698b3114c27384e9092e316426a84dd18c231dc3058c87a60a31d262cc49709d6139c2748c59190e30dc6278445088e31cc6e18a3a990f125c22984eb09d2135c6438ca7077a3112653c49718b20f046d18453095a13b426b8c87194e170c9434ca789d210d40e080b50e1219ac64d8447193f29043058a3e9937111c5184c8789d230b461e860b260a30ea62cc49709ce13a462c8c87186d316662c8c87895e12b424b84ed193e10b42158c9b090e482464381c29937150c2a58c9b0e11327e1e393730a86326a62cc49709ce13a4222844718e6098c51d4c579856182c6144bd798ae182c62c4b678e3617923f6c36323151f462ec870887bf13ac27380690ada0f7a3dfc71b09ed1eee2e190d08ea3191c34043ff8ff20ffa2eec567229d0f061e084528a4713a461643d989d6139c1ec44d38bd60a9413b445199ca08cc6b043c18a0a0f0465f8dcf1b46482423f8dc109d217a4273846708a21f543a8813b027e34346c2803717ad121624b920887ab4c142af43c18a62143428585090a4612145b383d51976367464b8d2b2106013401c84d31b7617741e0908908da341c87f8dcd007a039c255802b0172422a2eec04d192e143428587bb0f8641bc3b683d71b5a10b40e68d07007a039c015807b21150f56284850507aa329c65a803909a632e423f83cd00364412269c4e709d2134a1eac4e709d21f44690803907aa366c269c4670bd2177487043d580721424283852309a633643df8335195229d423684711b32367c1ea8cfc8f7f0aec64f44d389ce330c87087bb0f7e41bc3f683d71b320db46cf86ad09a5330e2388c9f827633f23e8c505241211fc3e88d27198611c464f4cc380721414904847f21c21f0c3b681cd193f04ec68147d18a46139c27484670bd211443e887bf0782422401c813b19e12d9e29885230a0a139c2748da71a66330c6e99209007211fc6e284670bd20f042eed0dd08a11216286850b0a0e14141f88407080610141f98ce91bba32746d38cc31ba636cc82e842d00760134243873300e62d9c015445388a612142028de90a6237b2242c45307e2327c2038403080a0fcc6638de91bae36a46768de11bda36dc2a19083085648242b98419090a12b438485dd0d9a16aa1ebc4eb09ce15941eb43d980ca0f62229d39d1a2600dc6638de91bae36a42a1920908fe372423484530fa21efc1e0852309321572229c4e709d2036422953a581ce00aa9d1c497189d4e8639284eea73f1c9441d539d998e04ec6eb4b8b8956118422e864b171533262328ca880e3081c16f81db00e21d942808cc8a7374694219517987461924384477b8b2a45e203ec07d0ef5155602b939a8aa715542a98520a737153c1e553998a1e141c2ae53978bfa0a2a9cac44d094123f69ca89991376184447e5395a496265430688f0a497182c92553938bfe17ec38453918c961c242ff84929d5b30d45be860d1865127e7508ead093e3a8a9c7c545040518d63858691231e18d435c41118bea17cc38441098212044489a50fd815a43f26c0cd810385468e04c911b0332468c8ae538d8e36425424b908509e6135c968538b8eaa1ebc1d453898c8a190c29052d58b2e4b529c3c72306524dfa2c9c71f0b26190c30e8682a70b048c3249131064a051464691c8a123194c24b9091234e462418e9210a7070cac2af5381864a20aa83fc40120fe0f6a9bfc38107694df6294919ca6f7008c1f65379880e334a684c61d1a114dde02a83cca6eb0d8c0b64421882210829b9c3c725524dbe2a58708a6cf361c2ab5251a4a24d9a81dc46508da40ea9b3c09b163218545954b89a6ce09645c4536983aa095287cc015003a017a5c4d367074a028c26f91ab26e2126c24b84f522821bdc2af90f926d218bc9b78105026204f409d8b89017e44ec0e18b41030e0c04144931b209a27664ec844b15ad2e2605184df084610748948599236e067c0aa83ee93eb2e24225843f13e94dc626f84f0a6cf137c9b384f0a6db01441e453678146137c9b3936d26df44a40d0536d82764574894819ea6d707241d75369871604340d05367a356099c05184df070a433c9b2c13d03414d8e0918140a6c317dc22d535f8a86155a9aec5b30ec54a1628a9284a6b7017c023804d08694d661e39357879a4d560288432a6a7013402f53518632299a88fd11f07354d3e2d486dea69b06e404c819925720444057534b8af60f9a9a4c381268f0c9c1da50ef8f621eb43cc879d21de0baa9a2c6ff0dea17928d3c12b173e42148c491a6a6870e1c883533d8c4a4c961c686dea63f15542a98feca62f048c181530589364be639084f6a10314bc23480d921014a0e2a1855aa4eb0d5c5274bbf876e4cf2561ca5116060d7457645d186ae2b0a058c6f909ee098c99287030162016c94193171056033412c81350df21bfc1c68bbf0dba14fc97c931f0e0e49d49828d670ba2340426e93331d3e2b847eb5305977e)))) (q (q (q (ReplayFast.packedGroup 6 0x6b606f86f50df206cc2fb845907c206b483185090e421c9438d872909e218bc69f86f1092e1bbc2748c2d187a30ec54f8bf7147609fc5de41ad81be13b40d64459885e291421941ad88b2037c0d986c9097a142428b86f9035a1b9c27487250e52348c26c85ab0a4610d405a87930faa305c61c8abb188e28f23eac1b30c0a1bac0d386e709d21f5454f8bf706c60ebc8c390e88fab161c6e94793948231ec2248c3c8a47037c0d984590bee144437d86f90dea291421984af26ee070a22cc0df036617dc37b84ed21cd084629a85aa81bf4bac06f84e709d231846918c2d19fa4bac06f84e90422098c518421189d2037c97584e718c2348c61680c31935037e27a82110b86037c97584e709d2135c26e8c73088a30da108c0df147e4bac0d984e709d2084418284f509ae1b4c86783d9982a0c6458e421198ae037c51f8657036608441cf81110e3a18c2108c0df25d6139c27482110f763052108c6ef147e1b9c0d986050cba208c3db81a70735037e51f865725d606cc27384e90c5e315c31585f50be6037c63b9143157e0844384872d073e0e8c5f68c1917a20d5418783d8842313a406f92eb09ce31dc69185c319c9037e0d98a3f0cae315c31585f30bea4bac27482112286037c5f284cb08b2170c2228aba88b3450c37786e709d21c24396839f07462a1c54a8a7d07af4964187882d1036498206fc1b3147e195c62b862b0be617dc2fa85e71a3218bc14984e709d20f5c384833d192a323c06f84590faa1e4c13c827b05be0d741eccc91059a324a1ebc5c318ae133c0d98a3f0cae18ac31792eb0c0a1bbc37581ad034e1b9c27483d704fe148c51d83d9064e433c1a886b9105e1d64203817e94770c3c93f4523888a2f3a1ecc445182d0f5e1088d230b864bac2748c390e0e06cc51f865718ae18ac2fa936707b20f5a108c1b3147e195c62b862b1a324bac30286ef0dd6139c37384e904220fc48a68be5099e148c08885c318e630242258c1504be28ea291c6ef09ce13a41cf83a3067a323c60a8bcd05be49fa108c4e725d613a461b81b3147e195c62b862b0be617d428b8c790b861c240e08523042210642038c8898f3139c2748c37036631cc9098587080e0fcc67487331b65315e9758c5698bf0c6c8674c57836614cc2828cbf2412368a604c36308a243a2603c81b0cb12f9627384e91572348c54f4aab955618aa1a5c1630d460d2a5e2c32d07692e364188aad8f6e0eba51fd2eb09d22ab469193051876111c2228a3f04c631e25a3c54324112ab697584e709d2321a555c5350a661792553c40719d11f3e3fc90a08f8f3f2c133479b8a1a147c31546f1880610146ee4523880a3272108c433080a09142e192d90421114691c865887bf14cc31543d98366170c21592631b450f5e0d985f70bf2179c22284e709d236bc6ba8dc101be11643e787c707ae0f7c1ec84511bc9122e2fb90e688a7105465a43c1836614cc6e74245836614d4202821187e636ca0d9c52309ee148c278852309160f0438d872521821bc427581a709aa13640d98c01189a31245538c230b0e31fa0d9c48b09b2135425e83c10e361c9439086f50a46430422986f109d606b40d881b30dce315c6038aab0b0e102c6048c5f155a05b4308835106aa2e345f28163069609f45b48d7904d22f141088b47061e35f43cd8244955713ac22987210e360f043928c070a4643045558c0918be2c4437881a706320e3a555c4eb08a61c8438d83c10916135462b8725180e136429190c11555301e62e860b18b52aae37884eb034e182c2c38c07155631fe1b192f287830f04291848b193e1bdc92e8c810e4a1c8463f4c818a2214541e18c80993f122c29183c109d613a464f8ca70df21c84392871b18a631f463c8d23187611242c38a3f21a234fc6e94ca78a4613da64fc52309ee114c681860b198e122c29184eb09d21c9438d8c551a4630f464f8ca721a1340e27584e9188a122c691852309d230b427b872519fb11146314cc78a464cc264fc6570c16327c2248c7a82bb05740154ca788ce11b46dd84a71b993206692842f086a0f8c0de91150a4129160dc842d0975290e2ae85e48917139c274848b190e13a42738ca7091631dc64084528917331c2918a4309ee1c9497c848b194e0f042298a45078631fe2ab8c7e998f148c661c6f709ed32d69bd8520994f148c3df4c818c16318263fc5231b9d311e1b18bd7810a05b2521ca430a460f0427b90f10df61c8407584610a22155c6e74a438a46114c27392f909ee1c9438d8a45016a290c2258c6918fe182c6404a4589d6139c5eb8c46948728cc521860b1489124e21784310e0606f42494a7594ea42aa627c16322f5148e98285228f771c6c67e4523892e148c22984eb09d2329c27687bb09aa135c6278cb5188a326c66190d0996b331c229860b1969331e27584e918a6330c22390d1147d32d622984eb09d231542238cc321a2327a627cc3b187a182c61647bb89ce13a463a87bb186e1374630860b18ed1eee27484e709d6313c222844718e61eec51d4ca7892e139c2748cc7194e30dc2228cb4998f148c6638b3509e9331e24b845309d613a46638c25188a13ac2748c530c16455462a4bd789d6139c5eb4cfd89ae13d2678ca1b19db112c6184cc387821bfc38385c325b24d9c2028de498b3170c2194523892e) (ReplayFast.packedGroup 6 0x34a46dc84111a0a0a2c234829319510026694808b20e61d9429380390012424a045cd29039e01fc0458d5b0a4e00e4021800921261da43d481e902ce06440c98d8d1b960ccc95d41e98116356c29380390012424c3b3909d039e01fc02180451baa2e9c35381e91b1a0ccc359806103f6372c6dc85631b5507a61d0839f08ad00260e7807f008601146ea81bf038206ec14b80091b01073e0458d5b0ace149c19e8cdf082200cc0318d2903d2059c8f8873b0e8241cc3b591eb1b2e073c84941e98116356c66f8d2903d2363403180330822159c293833d03de41cc8f58d97039e42ac3b587670e8242742c541cf839e09bc136850303e21caa0f7c3a1073e1d943fc909313fe0a4c353839283d347b414e90730eca42aa045c08b007234a2045c2291b1a0e941d091a51b560fec0228dd50a4e07a41158cdf1a5201942b2829d215645443b2876b20de1d041ee808b093a0d748f280611b7107a61148d8d074a0e848d28dab1a0a035c14f81e900fe010a0f4c3fb19be01940b8808b0e7e1d3407d404587420e9461b84671b7247e46b78c391a522cec6c680451ab646941178dab14ea337a022cb3b1b1a34a401c8c3708e234142368dcb08ce36e407391f91ade30e42f58527067a073c64b83950ace424c3b2876b0ece41cc3c585030e82427429d81ef19f6134c00580dd066e086c0f4823519be10448f880450b1d07be19e81bf038206ec0f782df1b2e360466f82cb23c12cee6948039186e119c6dc91f91ade30e42f586050a4e160c19e81cf0e020e8437d83a506a21abc85286d90eca1d9c3c5909d1bc636ac8f18d5b0ace0ccc5f2850303de2cea61cc2a51a5107ce3c581cf0bd6035c281872b03e633ea61bc405186d1aa601b86a8986f34a41d083a319520a4c15d82a51a0a2e846b74c3188ce11b46dc84a71b95308e2fe8290983314242d5424f849e3f9a60ac3751af122ae49f88ab063225f2604c03d2749300e387814f099205b25f6c5050a2218ca5f5c35b0f252f962f5833304ed2f46254845a94eb14a453a4bcf9fca3baa5e6c5cb24112f0e9248ada977b101c2028eb0966b3ab4925924c963b24ec49c802a95b3113c7f14abf8e1e1c4c6214abb87e2146474f4ab987e639da1fbc3f71ffd2aa6381932b06012a9e2b983ec800f001c6654a95880e0fcc7434a458f360b523b7c60b20891bc62028a4489ff1bc427b86f700ba13fc37d812524ba123c248804d0ede2a1e07792912341021e01890930e7a021a53ac03114e929e628a850d0ab11dbe06681c289ff033c27f46ab8a3614342d545198a32142c2d544ffa1e213c426f914109fe13dc37d80cd046e1dbc2d585190a361aaa3b7c50b0a1a1aae9908a3d234513fe27884df09ee1be487886f125f213fc03e90d1175217b62af901889ff13dc37d90f10de24be48a08167019a157c2f692ff09fd17b6317853d871608f227fd0411d4a40fc7d790310066119c2104279986210fc61141f783ae4da20edcb9f2312484206dd1a10331011601881db0eca41cc6cb82410ace14a43b3909d0f161dbc3b681cf14f242840e2870d01b607dc02285ed0ec1036e27f853d04f21fd406d81b486cf0dac04383670d56072484d45ed8bda426a53ec52921664d02530c35d17a9291620384031d5528fe33a8e10947b00f46c781892115289e09183a30e1220ac181831d068a34ea4ffc5670b1d204e53080fe8fc7406c23390108fb71f6c77184671db91f6e23884691f851f561d98f328f270c2c135863f0d221e4c40b90da8f271e5c3ce92e48dd7056426c819c8dcb130440a45cd898627fa22cc6e50dc6113c23d84a107831f8c3ed41b3874a173438441618132067a06fc4eb02c2037c27383c109d24e8a0b0c3c1092e058426a80df03664c1422c46e78b3e179222cd0cd09d213ac6018c450dde314c8aa8b8909ea18bc62a8aa90dee0d8c93f8a3b099e0c145e18d910246427a122c543078d069e38d84f482c305841e0849701be33620b0c3c101be06cc0b084950cea368c5d48cbe82c30f0426c84d7092e06cc27486e7034e13ac37580df15523094222844702c23144513862b08b209946014161836614d428380df048a41740b046f189b213c222ccc55188a18142678363260a18bc629827f0a460c3c5e14161880a2a9a0aec16102b90f6619586328783037c65d8dcf210636720d6c1590335040e56c86b881bf0f0406f81b30e4a1c6c69181ad09da2cd41f182110de20f0406f81ad09da1c6c39081030dea06cc24b862b0a6618bc69184e9185a0f645f2815920c6467c1c5819c87b313a461e84cf1bb106b606f871b0e4206b21e0c0df0e521e4c1e0810309ce13a41ec830508b11e4e1e084e901be139c3c987290faa30523c9c4970f251f560d986050dde069c37388128f27037c38d83c10cae06b608181ad0365116637b8497024a48ec0a243c181be0f0408181b3092e4c1438d81ac8783139c274872118e906b61e0862a8207037c0d986050bf206b4390871b0e52116424b86f70dde139c0d386e709d231dc60a8c750f26040c27484e70faa305222cc0df0e521c6c39081ad036617e437b86050dd6139c0d386e709d2116463b8c1518ea13c425e87930a461f56182830f22ea2f323c9c4e709d20d441b183571572414c5f545238d72461c959445981be06cc2fb86f721cd)) (q (ReplayFast.packedGroup 6 0x1e460178790963b110c854495782ae0d1a3e7d0730f9d251e1db9019128e007c2858513002e255a4acc80d18a6137482b495797ce017a4a9c52f1795202e13080ac9007202c401494b92963a9a4a7c5a90835252e1fd84111d31251e1db8e42928b16cc2d8893f919a2cec4ac493b8e2e4bd2491c3bb12073c2c78a84692065232637e86d890f3247c27d89a48f3f0edc1dc92ac815b02b44ab879f22aa0edc1dc92ad25451e7e5e28267015a255c00f80170052009443c8b1d09ba02b44ab801f002e00a40128879163a167c3cf487987e231e461c893e90a7137c051841c8f3f0ee420d40ad815a21e45c4879f18f24a8a3cfc0ad10f22e2449d83b7077231d44a740ad974e2f14464839d077231dc982895318621c2c639892306ba321c3b18827015a0714429809d25de10742c184bd0d7502b6491930512a61c2c5d38c7718e62f14464839d1862321c3fb879f1b8e09a4379814d015a0ee41dd8739022a32044a3811d120625144a584d509661bf48998302928b2f14464839d260a254c618870b174e31dc6398c870de6248c0a680ad0e722514640833102ce1a9c2649294928b32044a3892306ba4c144a98c771a46252c2648a811289321e27384eb1296348c49f49239246251c629c12518a5248e98289530e1631cc5e288c9073a30c41dd83b91246313c4a592691289320608a8c52974f0ee41dd8691174d31ce5e288c9076e0ee42d685bd085e24fa056cbc511920edc1dc80a7015a31cc4294c778d4e31dc28c8c812512254a640c6a718ee146463c893f190225141dd83b9189e248c5e288c90b7a13ac49d84d1186249f2640c93b02ce1a9c21d894f09ca463263bc93b02ce009400b83b918ee253c63fce9f18f7098c0524c79876e0ee45454c77876e0ee463ac44910a610ec639d2ad127d2f1612c8bc4901b135c4064c57839e05ba62ac3b7077613a42758973092e15d2629c3b70776125c2464c5189f6241a623c3b91d3d310e1dc8aba8d67396c72b86b31c7930f61c49106978b095c5e24c3b90e613ec443480d87720eec4064c3990a610f449d4c37810a022a618c3b7077618fc31e890309f6251a5e2c25b17892fbe1dc85a308352f9607b861522e12f6626c84b4978b2cec49f894f0886214a5dcc35d23b12cee2e78b3a974f248c3478c4f12952cee1db83b9017e10da547d03508d23c5a25ac159096912fe26584bf135d2a2e2e1842e8dc302fc3704985921e13ec4c24a818d1e2d74385860b0fc249aa534c5ff08b5202e1b180449007011454791f2853f0a7c15b816e853f0a7c76082a11d690a7e14f82b91e71200636686c50e110fde79f83f719511ea677884691fc51da61bd8f948e9b048c19083010e97152c32992088e7f0c847024735892e4302391c35723b11a2620883fd1b6115c62a58647241115be2b785710e11188e78a8ebd054a3b7a2d3c5a70b32148230ec7170d1117462e88a8b06c62fba2e8c3550ba103c613780f12109185e7a584691d7917e62fb84608b1701d403b85808ad71c0c37c86888ac718743118520816f0e9405b807b038514ee1b28bd889a7101c2028eae8973191c24744ad86663dc222bcd1905a510662028fea87ef101c74743dd880e39aa1e7c3f71d290e564ef830f13b50db620a8d3e86d7170c1e74369824a191c24c848e86cf087c12a42e586222d52171c6b504f7200c2ea40538246014a137c65322bd09b625392d084770d6c13590bf237a2e0a119c57b095a0fb2117d39308c107c628885090aad07be256934a83d317dc2538460839f0a9415b82bb1db505be0b782a3056a3efa0b7cefd053a3b8a073c29324a10376324938081a70d548a3408b829a0d740bf40718e462f12022ca69151e2a6454040098012374411b808b1a5201146b780390a5e00246e88d8d00e203740f7829d21261d943c5907300c60ccc10e806103f614046dc8dab04f617dc25380d308c101c60738d29008a35bc6c6829d001237440458535007214bc19e81bf038206ec66f80430466356c199806100e236e46c085f7059e18ca073cd29008a35bc6c6829d011600e429780091ba20cf40df81c103761a9c36780dd19be010c11990931ab61da419987a900c201c41b58db91b02059c07382cf209103766e58d29008a35bc14e808b007214bc38081bb081e424c6648db50ed636e4682874123ca335c25c91e31ab5022e69480451ade00e429780091ba2325c19e83951baa0a942f5808b03d236341d887650ed241cc3c588010f52073c353861703de17ac1998be521e643d413d836b06d20b8c17285690ad6090406e816f0e95073e0228d6f054a4cb40048dd1039e07be1168d5a839f14bc01c83b10ed61f040e78dcb0ed21ea43a087650f1641cc0228d6f0bd60a940048dd1192e0cf41ca806306662f9487990f503f609ec17182e50ad215ac1208dab01ba0d9c20a8c310e6907a600482371ba1073e2368bb8811734a40048dd119be022c11d8d8c811700246e882331ab601146b785eb054a00e429783b106661d943b4806120e620046dc81fb1b5615cc20c836d1862483c6e5404587420e8c0228dd501160a4c15d8ba11a09022e8fc8db9008a3754233932d01f901168fc8db901fa14bc1d083a30c0a32342fc8d050516487c23482c710163632004c3a1074601146ea80091ade47e407e8c8d0bf2) (ReplayFast.packedGroup 6 0xe6459d879f18f2235442d898f038a029c2d9863503621bcc936875b0f121e9c304817f192a432c1238dc700c600bc06a821503e6474231ac3b707720eec6918493085e325c2d6909a8303147428580c10c561a44081870b06ba182c35c88270f3a371c416881b02ce0cc41dd8181200a18d41c983a7178a20341dd8bcf04d244cc7028ecb0b9a0b7c18b889e901b0c1432f46358e160d74348860b0d7220c43db8635060a0c9c8f780ac8c6b0d74305870b0d221ae4413879d1b8e09a416b41818a3a142c060862b029a1b5434881030e160d7430586350d7220bc3ac81670052005c07a811322e206048978293038a2f140568327101a04ec4a3480d80660fc440691391c2d20368998cbb26351b8e1de89988dab030436a86910dc625ba36ac0c110ae1b52405cc7908722602371c0c110ae040c36a880d0dc6310c40588672605215e42b84d1099a266242bc96f099e257236ac0c102060edc1dd887d12de2574385835d0c161ae441388310f061edc3f48bc5015a233412f826110ae259c453893f128a1f1462886d490fb040c40680c11886202c389930310fa219e042826310cd21f60b380c106ba2aec05681c7080a462a406c14d02ce009400b807f014a097c056871306aa05b236ac0c1020625bc4ae895f0e16182c27492928183203406045cd918223ac0f3889a8837499c40a40c18e3613d48a0894f0836040c25e85cd12b203044b3887d1016071c1aa86d505eb314c4af40c18b9a106c1db83b90776030459d82f5091325e462983d3133a403a17ac25b0183173425e8025066200a48a0816508360ee417a88e110da31e44678ddf0fd61d6c06080ad19fe01fc2d08e9e8183253c8a083b901810bd62e684bd004a0cc4014914102ca253c20d839902060ee417a888d187631e444085bd24f61c4c05680c1a1e226ac0608e9e85eb25642e684bd004a0cc4014914102ca106c08182f5015a071c1aa848918f2314c36a843912e51b563898815155a1faa244c0ad06aa1c4c0a883b707721224956843912f112260568bd710bd0bd64a79141077243044d58e9f0daa433c060825f10be22e489980851572079c190891881831b54867839f0a3a007c012851318f209942ec80c11002070c17a84890ca925662e684bd129e106c34984e70732040c4c7895d130a31e44b88ddf0f56096c46a85bd0fea10f43898c9d10b5173625e894f0836040c1db83b90e2217344c289590b5a16c42178970930b040c1db83bb130925664ae8399076e0ee493d890b92e24ab4224885a8b9b040c38884bd129e450420d869309ce0e641db83b90776173443e8c3b10921fd493d87ab11022054249888690930edc1dc85ad0b6210bc44045cd8ba6253c8a0841b02060ee448580ad1356173474f86d504be35c44ac8359089221224acc3b9079d17364a7869309ce0e642e689589357009400b8c8c92b31c441db83bb128a1fd431e863f18a2257a485c1030e2212f44a7914108361a4c28e8025002e0ee40e38355121602944ac8e9f0daa48044d587b5228926ae1aa8693077626aa4acc85712b24daa485c35508361a4c485914712b31ed42e6c7ab12b21732485c3b707724ab41aa81c7097a106c08189b300fe33fc3a987550fc21ebc6ef881525660c3c48549b386aa12f420d86930a3a0ee41dd8e9f0daa48048a387b513571d643d5912f0b9a03d42359004934316c493d441b883626a44a78963076e0ee44d092ad087625d24d0c963089221724a7c3b909ba253a20dc3b90b42268426e841a9343450401285a1002e0ee463f896290931c744244995889e3cda4c2c63d0c7e26124bec5b10b7a23824b5c3b7077618f431f8c928fdb160c03f841e8207040c3f6896b17de137426a89ab18a626844ca851d0a1618ac1db83bb089e25f44d98471202d26ce1db83bb1dfd25f60818725076e0eec27b889182763902431c4711d2e064c78347ed8206098c0818c7912fa10f44314103820625ac4d983b707721fb4956843b12f91fb6081896b199626ca081c7ed015a097c08147ed99920fc444881c709ba26ec1b1810309aa26ac34784bd07724bbc2c1918a820733241f8889109aa26ac0a784dd13761a3c64d84bd0772218c0e28103083e160c4a384ed19021fb40564c81932a3f2c66c8be5190133661b28c80820733241f8889110c6071426a89ab029e13744dd8c9b097a01fc4a384ed26ea02b4081835106ca32041da4103999201fc1f8889109aa26ac0a784dd13761a3c64d84bd132a05fc08187530fc2119c2e64cc98772332420d8cd784721072664c1a71991332e224886299931474285862b12d626cc4ca83bb137614642658587206e119c8234879876e0eec31e8878998f0dcc4ab4cbf876638f265dc50b0a261572653cbad0fd1327e37b882a993b09940564c9b8e1a1c2c4d94c9789d2139c4cd4abb87e2009400b83b904c2097c0528aba992b0d74896490b876e0eec48584fb12e521e631f887898770edc1dd863d0c7e30ea649c99b09f62452648c3b7019e391a647c3631805323612f80a4991316b4217493f8152029c49f48919122137c4b54c87864e433a640c327013531de2d9897898eb0c841d38bc522663812639c1c7029e05f261cc68f0e1e1ae210ec0650ada0872618c26524a929c60e28a70979744946e341dd8a5e07725d3c64905f9))) (q (q (ReplayFast.packedGroup 6 0x253c00b855d2025005e00b895d20aa005c00f83b90776249c6278962805311ec0d490c8804b00944cc801712ba0edc1dc81f3110a00a44b88c79255a263c225885a8053037c1dd83b9003e24b462789890d1e040c3858985087e11044c7885b04ba23541ce85bd0ec61eb43f48c9c804b1474285862b015a009423483b7077600a43f14025876e02b428e850b0c560092056c51d0a1618ac1db83bb08ce11c43f188911dfd00a6782813b1c9100961dd9016802f007c1dc83bb015a31e400b8c4f087224a200bc029015a147428580170c5646341f883b9077613941f9840702a2408c0128ea082a30ee41dd846710c5009623481931e11005e0a8818109c202b41f88025002e31ea0c0c0ad0b42311a0a8d18d0159030634d837d223102b60a883bb0772007c0568933189e00a41f881030a3a142c060899d228218ac4db85190c16101481e40c1815a10e4060897882a302b41dd83b9003e24cc62789a9076e122405683bb0772007c4998c4f0f3e22341f88025002e0ee41dd80a510be0214060899d07e63a5a060c3b707720eec24940ad83020544060801f076e0ee474f8583045a08dc270843b08920814956825f04b2220405684591156071c1c74205876e0ee410290fb037210c442c42058892213a0c0c0c102a206046b88c9083030fc4012801709c202920a8c02907e2040c28e850b077218ac28c81510c16161c1f9902e82a303041f8801f076e0ee41dd8937189e139462181970876260421786ff0456456a060c02907e2040c28e850b034e18ac28c815101821b8a0a8c3f110ae132c132889481ab08d436f40c18c164aba014c0c118f225c413180288183263c1db83b90876242a014c43d10b5007e081839901aa060438582f5003e22144c28bd9131213140608587131e31e44b8927b0b7a00a2060c2f50302007c06a898502061c2c4428bd913121314273869107320fcc8b687e10f56209c3fa8723178a02b446a85b304c2263a014c25b11a9007e08180c101aa060417a831b07ae2f6428e84cb0c16142c31583b702a2127c2598bc5015a407400f82611885007e00f8513040a00a41dd819723c24014765835b0b990546265860b0e161a440a844b397b20cc4014851d0522132c305870b0d220ee424f80ad0e524dfc1c0830524c2206440786b50b063a7c16c819307f640b224fc4cb0c161c2c92c882d10364984187891518a612cc48843d789961c2c61d887315760f5c056431b893e0c6c1db83bb09f60bd40c084cb02061c2c34880d507322f6444384e909d61d8c2d683b7077210bc4248881111a16f412d886c893f0c6c08180d517b230ea18dc2f50302132c081860b0e161a4418d815192d605441f991570fc2209c20286b486370eec17a81810996040c30583f10a3a142c060862b07720c6c81683fd07f6127c11c904686370edc1dd84fb0302040c30582f507e21c2c28e850b018218ac27284b51886065c0c98923200a13b41ab835b015a0ed418d88f5096623da25acc9709961c2c348839918f212fc4ba899b09d61d8c2de88dd178a09741ab885d039212d418c88b489d7182c3858691102e209c81592590d720c140568351219d12fe265860b0e160e6425989731bbe49ec2de87e111b2209c92c8bc48967132c34883b90776113c37290230fc20fec41386b485eb040c0c0870b076e0eec2598bd9097e25744b1860b05ea13ec4af863d0dca106e60387e485eb12fc4ae81810966040c5ec8963120e18fc20d82f4897f07cc25944b58c161c2c1d685230f62130440d896b24c112ce0c0810301aa2214305851d0a16030431583b71976407a22cc97d18ee233a20dc99507821b920c0c0d5018222540c0896f03e70ee4429418181820edc1dd818109f6269427480d5112a07cc081887913320e641dc826508b226bc40a87ab101626dc388841b0fea32244c04459818203545ec889484cb12f425a84be8303030406a889517b226bc0818399133207cc48f81811302099421c896e88370e6438889a084cb030406a8b89112906062738879076e0ee41dd8b3b18f2239c4db81810e221fd43ef8995092626920f9c3b907761a34349874f135d06062de85b3130231e44db40d58206030436a80d5133206040a68167066200a4012841b04ca1c4438989b7178a02b463c8bef09aa05944d781f3073e007c0128459022a30c220dc3b907761a3434989af09aa12ca132c1030732030436a80d51332060443c83b707720eec1328981167631e469188e7136e124c64b89af0b66106c4d242658206030436a80d51332060443c843f136e2fbc26a89af04ca096c473426589d60e642de87f50f5620540f9cc53134906061dc83bb097a130c0c089ae81ab0ee41dd80d5097a13242678989030312cc37a84f481ab0d74081870b0d220304198851d005206044c280d511fa0a3c47886b90f2620b4487881b0cba0c5463a80ac81ab060414980d512e207cc0e381c5015a216c132843f131d07ce06a8c55030225c44c2835d02061c2c36a81f311aa2f1431a85b10b6a16e45568181107e0d74081870b0d221b541f888310d7220d45dc8607215d18d61ae870b0d2205341cc86f324da1d6c3db87a70c1205fc64a91ef0f22371a0f9c35d0d2205341cc83b90b7a1bcc3fb875b101e05fc3f68bb881ab06044c2835d02061c2c34886d5029a) (ReplayFast.packedGroup 6 0x5840eb85a1047a098c0f5d155257905be0f588e502de455446541eb82c21a9c0f58375118a1a44435814d039e231c387800102de0d440e385d30fd21ed43d687af0eb21e74407833b092633fc8c588350f9e365a0b7c00104c605bc0e788c702c221ac42280850436239438781eb06ea4c0c46241eb91ca21ac0e788bf072607ac0f988da84370d440e788c702c221ac0e38329071a231445f8cff065a4e2a0b7c16108f621aa051c0a30b464cea0b0c00104c621148d58447119500060008161228221aa0b0c001065223140b081cf118e237c38a81d9038e086c1aa838d05b20b5407a8305075a1ed43ac816f225d086e45f821b01ee234a10dc1cf118e22fc1af81c711be1c5419683ad0f5a1e740008329118a053413883390d1a086a194c1d903ae0df48884271917e07640ea826b1186086c37e93168437073c46388bf06be071c46f8715065a0eb43da8759225e05bc25e800102c21c6c11b86d682df12f400081610dbe16a446584c711b61c6c07fc6990db500060b081cf118e2394194886b038e0d8c00088bf07061ed43d687590f3a07ac46d81f3118a0e4c6e380ff01ea0a9c0b741eb839e231c0e383830f5e203c3da87ab0eb21ec43cc832d06c607540a784c90d1e0e2487b817d0942238c153844d01ba0da44618b8311ad000647281cf118e0ca44358363038e05840ec848923ce1ed43ac800105b203d407f88c503e6236c2648c7281ff073c25988c6800323940e788c7065221ac0e3848923ce1ecc40287ad0f3a1ed43ac87b110360a4c1b1816111be1c540e581d506ea23140a68dc7231e12d418e832b112e29e446188e304e209cc31f865b0c16182425f80010b5e07ac6a491dc80031d7c3b090d90f02086c000806301fe05e225fc5690b0a175225ac1cf118e071c8f387b50eb2076416b80f50967124c8974489865221ac472816103b20c1416a82d706ea23140a680f5039e231c1b181c711a6133c68a432982c207641948305065a4b0c45f432d839e231c0ea8315060e238c06e88c2865312243d7880f11be239419488bf039e231c19688c506ae1c545c488cb0b0e1af4469448991ca073c463832d118a0d5c5d788de865305840ec838b021a0b620b0c1cf118e0584472832906c60d5c435832d11890ca646f8161087a239430281cf118e1c54244886b065a0e2c46283290d221adc41887b7175e0764182810d05a512260b088e50c0a073c46384b311b612241c444b3839e231c46f816111ca181438a81f3118a1a442498ca6891320c43db87e8887b147c28686328713132461c4383839e231c1b081d903aa1fc418283071c0a230a196c1d903ae0dec4ab416182c221ac196838d0da61b2c45f81cf118e071c27988970c0a073c463831314ce126c471432d82c2237c0e788c703b2075c888832d091208f41c0c6cf0d8e13d20b0c161065b073c13341618722237c196851b03ae026411e85a90d9e232c0b090591ff90cb630281cf118e1c540ec81d706a24444462835306aa22fc435862511c604341698305063a230c31f865b10461edc97e81c9108a138421e432983ae160c2c3823d0146232a0e7c1d903aa073c39f88c2839f0ca403884bf06520cb403881cf096623149a18261070a097c47288df10d62114348870d029a07145f288d286530e0444b88e3039e0c4413088df14f20ca425f8fce87030c9c45f832904c2237a194c4b3118a238c5f588e504d6073c0ec85d314f20e1c7de41cf839e12cc462851f03b214341a88329070222fc1308071064229e4461826b0c623f1a1c0c32706530d4425988c503b20ca445f82d50e3a23941ae886b270e1e6a194c4b3118a0d641ad886b187a23920e7c1d90c0a073c1a88329209a0b5445f432986520c9c45f4329839e0d4403888d30c22238a0e7c381117e073c472860d11c60cb41c088bf065221ac30281d9070a41320e7c32910d630f41c48381117e07641c182a5039e04e47114383896623140ec8f3304d60c844614381865221ac30281d907020c9c16a4329896a23949a184b511ca1c7445f8329096623140ec8321118609ac1c1838704c2073c53c84c5827238f21c1c1d90fa90ca625a88e50c0a076419488bf07060aec15382b3065a3cc21c1c605096a239419488bf02ce12cc46281d9004e075400a8113065a0374461826b1d6a0ac476c432983b20ca41c182d4896b12d403888d30c2a12fe1bf88be896b238c30588d2896707640eb84b306de0d2437a9346896707640eb8cc710d6147c28688bf06e244441a488e50dea0d941da84b3096a18cc0b7c1d902de3d1a25ac8e5096621ac45f83650a3e143409c80710c5a38fa259c8bf0c1a0cb447141f382c607ca24fc1d903ae0de48884493899e234a244c71500fe027412c88cb10d623141aa814d02da11ee26688d287b3143428f83d90f35116619683270c5d10f61c88df68877005c98f90d687af064c1ddc07322e50ee65a0874b10550ede392914115550e3e2e28aa886371c3c5d683aa85eb08d40ce42658bbe3a7a12ec0a522e600ec8e74217802e1a7c3508552840b0d745bc41f383b2075c351834e8353071c0e28850830306041b0835f156d06065cb836314dd054629885aa802f005c24d8946820719044ca40ad9c92119c72040258e2e4bda00fc397029e085a00bcc53004a142c28983b70776)) (q (ReplayFast.packedGroup 6 0x7541af80051e3a39bc0fb87410ed60cd2002c06108f625540ec81d7068e055c449835f11f60cc445e8519123a08e41e8800103ce0c340ea81fb0ada01a43bf8741000a05ec0fb8e711ce639fc03582cf1cc107de286851b006219042d5896d04c60214432417b83aa39a47908f2d02e20b3c7594005866207ec83987650efa1e3c3bf874100c211ec4aa81d903ae0d1c0ab889306be22f428c891d04720f4400081e703e607540bd8f1f1cd200140bb864109ca18d20bdc1d903aa0ec400280311ce101860ec81d7068e055c1a486f50a3211ec00083d3098a16140f3817b10ee0c3403081f7047207640eb83490dfe0d1c0ab847b10ee1c3c1e8836110de07cc0dc851d05c60004229839b0f5a1e0c87e843310fd114e0e4855310810b8e0ec81d503ae3dbc7b08f271ef216e42b380690d5e01ac7cd82cf1d9d07de1b0800103e6079c11c82e303ee13d2171c1f30662147c0ec802703aa075c7c88f251eba3db429485670b9a11847c6406188f607640eb834702ae0f4c26285190b0a05ec43b830d000207cc0f3814b06921bd43468331047a018422984f480c321dc1b0886f03b207540eb80611cd239c47378e770cba39cc2b680690efa41cc035878f0eca39841678e7f000a0ec2030c87706c2000444481d903aa075c17185b5006217c47ae8f6d00c643cc27c85b700c2021c25287fb0f121faa2f8c03100ca0cd41fe86d08a3b147444445b583aa075c78e81fb1e490b8e83987650efe1d0419a81d503ae3c7479283fd043b00cc8f8417b800211ec0ec81d7068e055c1e984c50a3216140f383490d1a07cc19881d506c60d944a484c902f617c411e821d08a60b8c78e8f251cd207ec349877f0e8200cc32042e386ca0b8c2da865c85c70d8c00080310d26168c320894d0e8216cc386876b07620b8a349c50d0a3624e42d5808504c6214232ec1d503ae39bc0fd8e768c83000411f81d503ae0fc42d18267018647a404480651eb9114e00b851f0a1a146c28a8452843b005c0eb836303e625242648365000207641a38157098a14642c281e70662147c286851b03aa14547b08f271cf2018c01886350eca1dac8398741043a43cc3dc8f8f0b6e1f9c65a878707e21fec044463583aa0cd479345f1847216e60f9833103aa075c7958f651f3207dc2dc8f9082f707cc23d8363129213241b281d70b0608f41fd817b0352098c04e894d0b0e24e21fdc1f30662147c0ec802703aa075c78e8f570a5200e403084611ebd05ee23d81d70b0608f40f9833103aa05ec793852703ee3c941fd81fb12721f2483992ef0ff22c7442841f7802e147c286851b0a2a07da0bdc0170ace075c2c1823d00fe07cc198851f03b2143428d81d50a2a14a40bd8f6f066a1d9483981fb1eda07de20b8cb482f707cc23d894911de07640eb834702960d2434683310b9a12843f5875b02f603d40fb82d28b9b17c491880608b0b24041b18870898b228c1b1886887a711ec00084c507a6079c2e644c583b2075c1a3815706921a3428c81f31202244c2c2887087a7075479181d91ed6146423d85cd07a60a4c18482a505463ddc7c48ec9065e19dc26245cd83b2075c1a3815706921a340f988a3116621a42c2c1c70992300c285918a87a711ec19881f303b2075c1a4868d068e055c0ea8f5b029600041e9887711121c3c18683ab0f6a1eb43d787ab0f06203c87e851d0d76455c1fd87c88a3b130444143d3802e075479181d71eb607641a381b906921bfc34681f3066211ec28f850d0a36145428e8f870b0a3e0c2d789490b9a24e465a8f8107a610cc49e45cd882a3e042dcc1fb0b6b431419a45af838e462a2c2c1f30b0914760f9851d0b0b133c26489868a3b11ec0f981d903ae0d1c2c1823d00fe052c28e89490ad31c3c9ba451d83aa3e0c23d81f303b2075c1a381570b0608f428e807f029605fc0d48553813a139228ec07f1806075c0ec834703720d2437f80010ea61e0c3f090fd0f7224f41e8843288f7097c23d432383b20754191451983b207540eb8349068e1bf491e44b58a1a145425a427b84f6440a289c14d17c9142e2c1807f04790c8e1918ba6899707640ea873e88f711ec13088bd219e00040ec81d521f2144c2448e191c2638940f3829d123a317c47d447b8996098423d90cf0a1a145487c850b0911144e28685150a171564275c67f2181132e13088b70896210a263c449114911ee2638071099611ec44c44cb83b2075c1ad83651142331c43444c784c2433c18280010a3e076428681d7235201c423d8a790c5a13ac053850b06b60d9414f8139098e331c265450b800223e447481e70f8a1dc410644eb83b2075c423835b06ca2134663884089c3143428d81d70b564af411e44cb800207548438870898f00040ea908711fd12fe038847a896b01c42ac44b39f2e3fa2249ce05113912260ea8cbf263511ee0ec83270e3a29121e0c31d070707640ea8e0486771c64373416fa5f620245d74001800209640b7432d898620520b7c00104b6143428a855b02dd086e26a83ee82df05bc94290f91c8d07de1ec82d8839f0d5c9b5416f817e173c0fb416187822052000c16110d6073c463821b11ca0d8c0b78001003a0054131832d2676177c02f8e3c865b086c47281cf118e0584435800104c60d8c392807f257a300c46d827189aa13d210dc00102de) (ReplayFast.packedGroup 6 0xec40678e3c8147098c12f800522aa07640eb9111047a0ec40bc84bd09ae1b3c051893912ca24944b0895b01a60d543da900d0eb211c46394179834e0012051c01703ae0ec411e825f000a455438d81d92222147c286851b0a2a32d41e7808b09ea001438d81d90d9e0b5416c813d09ed01a60bc90cf00d2030c28a8261014605ec87c848909d6429a0bdc005018605e405185a904c2131c45b40a3800a075c0514179818602aa0b7c71b232501a60618069015505b611f826681570014000823f03ae099c2d080a383d608f2045c08b12420d7c476408b86aa0d6447740698002029c8678305097e0984045835911f22264265806903ce1f143c28799237e1cd4479408b800a07640eb9111097e022c26588fe811700140ec81d7222222844768001004e075400a81e71256044c07b8eb3053a3b12035c383120101a6438835911d1018617381b4800b022c0358061000a11ec05181671b7a05b413183350b0601a40b7849d099202aa0b7c3d11292027426a841c80d30cd42c1816f126201a4267898c82df071c1b6800082db11ec00280a302ce36f4045806b000225540e38263066a26d42c1836c8147022c002847b01460f4c6de40a381160f4c05140ab800225344a485b304f5028e23d816f10ed022e035800508f6000411f81d704ce028c2d18dbd047a01fc04588771126210438780a703920ebc3da8749018d022e0028001047e11ec133806b014602ac0eb85a3047a01fc6de81a9011624d4432814d014e031c23d895503b21d143a387550f6605e41d480f5060a0c4c16988fa811711ec002806b02da000442880a7124206a411f81d704ce168c11e807f018e1d143aa82e3011505b623d81a9000a000411f826700d6028c0eb85a3047a01fc6de87e90f6a1d240b6817b109902ae23d8dbd114622f4450816d10d101ae1078061000a07ec0358865088e25b2035c47b0a3e146c352806b015607dc1ab844710a107de223884c815707dc49c406b800208fc13383f3124a24e442a870f26d61ebc407872521f201ac27b918d015638f425e819312b601fc2ed804324b219ec4b4420f800a11ec000823f03f6099c6bb8dbd00d507ee23d850d0a36075c13185ab047a02646de820e80c3001423d8001047e01840fd887707a6099c87c80a312720fec11c8d77002e24e428f850d0a36145465a8e4c83f7090400b847b1b7a0f4c000823f0a3e143428d851504ce43e405181f707f607ec11c81f721f239321fdc1d7047a177c2038df88483090400b847b000208fc28f850d0a36145444983d304ce43e40518e3d12da177c6bb8cb5080a40021e9c50d0a36075c04c826307a50906120816f8a1a146c0eb826302de02641e9c23d171216aa0b7c3b104c611ec00081d510d2083c44583350b66160c7a28f85040e05ba1d8c2630487143428a855a84831c3c23d8001047e099c87c82411082029c0e4936b0f6a02ac3a4807f018d090600b90f90a3e143428d8515014635dc65a8e3883f735dc65a41f792da0d5c492406180c211ec00281671b7a00040fb81fb041e0cd42c182430482248449881c706db16cc97942438a1a14548048a7b0ab1090626789430992133c348858300021c3c3f487b50f5a1ebc3d9879d101e20146e3918f0d6e0ec4121824106da348c4d343b187e2075479182a5195109063e58001048609041b6842912ed0db638785d483f707dc23d81671b7a07ec34884bd02ce11ec000850d03aa075c10784d5066a160c1b685af1f023eac4a68949048609ee386827a866b000411f81d7246608f2107c50d0a2a075c27086ab047a033c2ad8e3c83f712f423d81671b7a00044908931038e16cc8a387b50f561ee449784d5124a161c97941f788f6059c6de81f712421fa43da87ab03f646343dc892f09aa098c035c1d721f24af403541fb899e24aa0fbc47b02da07ec10781f705c7133c4a1420f88f6075c03f823d0b461a4a0fdc47b04c606a20fbc08b0eae1d1c000826310a205ee05380c682db1c9410780688157075c035c23d0bbe38f2034c7e90f5e203c387814d03ae1c8c285816c80c311ec00281671b7a24d4030806902ce01ac131814d08f62554286851b03ae26d438a914702da1ed403f87ab047a16ac6919301135901ae000847b047e099c87c8e3d03ae38e471d85df047a105c95e406992fe01a4220886480d325fc131843f1369018625e8061123a11ec4aa81c708f625540ec81d504de268c000823f0a2a13d437b872124ee26e4182863d2255018623d8955038e22f400081d503ce0c347c083a90f5a1e0c87e897f00c226b41f0896d099a265a030c4c3132d001623d800103b2075c0f98349068e146434686f50296055c0308955117a24744d68893061a071c0f3800500d2083c25140698fca1fac3cc87b7237e0e6c97e89a30e2626d48788495137100160008061117a146448e81e708f6255418681d903ae0d1c0ab889302960d2437a833107a2001411e807f00d20d7c10785b900d616d483987f91bc501ae2dc833107f614a40fd90730ff202aa034c1c703aa075c1d48f5b1e463e1c3da81fb0a521d6483983ff02fd00161988061117a146448e81d903ae0d1c0ab889307a200040f3847b03aa08e40028f5b1e4639d40fd90ed03ed001603088bd0a3224740ec81d7068e055c449823907a200040f3847b12aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe34165800d1e5a3dd473f8fa11a9e3d9c76a80352156035c29485670eca1dac3b3907321b242748f580fb04e60cdc0b980c312a20c6c4dc40c38002072c31f80c312aa140c38585bb24d9030e002835100020e7438983ab06361eb49ae8588801b019c16e806b000a0ecc982832f06ea0e2c1c68293060a08d400e83510002072c0ea80c30412250c4c989971256220c38983ab0c7e182430386910f621eb487787990f061e7406b82ed231e06bc08c8213042a091c2dd875f21b200348ff802f1cd10826002806b0766019c16e9305065e0b2c1c5838d060a00741a882090c7e182c44992b712a908260ea895106121ec43cc91bf133e125c76640c3800a01ac1d9806705ba4c1419782cb07160a4c1828235046e00740ea81d71da63acc7308ec30ace42ac3b2876720e642748f5881d018608244a8888f24ca0c22104c2930c16102c8a940c3800a0d444a1899311061c4c93283aa80cf0014035801d004e00540338325065623a41c182090186044c0ca8a7a8707019c035832b064a23a400e81d507060ec47598005121a0f6407b839110e10ec6033806b0cee0cac19288e9003a07640ea83b105463dc21d8c38300ce01ac33b801d03aa3b421c1c0050a3e009c286801523f508260ec81d504123cb41518f74841307640ea82bb218d030e0ec81d523ea3aca033c06712360824061801d03aa076400282351ce239a428f850d0782026c15286311cfd0826033801d000a07540ec891b046e147c2868f2b1ee60f0404d82a50c623e82061c0671236082400e81d503b20f0409183030dee0ffc0618263070629e41d883fa87ff07540ec812306061bdc000801d00d60c1400283b312a20c243d6878321fa25ec11b823f04ce0ffc41d420980d60c1403380050766254418487b10ee600741044309800a0d445d783a913620724131886080cf001403583b3046a08dc00e81d506120cbc149838d05960b3448e848900ce10a4796860b12190c26184841c80cf07640ea8e691ce239840338e7e891307640ea8f2b1ee63b4c7d0806781ae07342f58066883b001403583b3000208fc13381d503b208dc09183030dee1c0c2f283ff8a1a14542ae430983aa07640028235046e0074061826314f20c241e0812306061bdc1c183fb1bf2396c1d8c5290062147c0ec850d03aa102c8ce91e90d4e1d04316876b21563dc41528f9e87074904035430984c629e400e81d51e5101ae982801d03aa0ec47908309000a0ffc20e831900d60dfc1c188e8883b026c1e0891a87ff4c1400e81d507623c8418483170706246a1d8d305000a007428f81d9004e14340ea8015076212241848f6907fe001411b801d03aa4c141d8848906123df429482351ce642ac3b3909d083a29e47bd441d83aa075c7ac85d308164282184c00506120c44186809b06fe25421d8d305000a08d411b801d03b207540eb80c304c629e41d88e7b1ee23d8c7ce803108160a5c29490930e7a47a21d8c0c303aa39cc7be841d076112261c19305003a001428f81d90a1a075448d848904c20dfc1c38a7911d218b47b882a5062e3fda244c00110964c1448d8005046a08dc00e835103b20754480831903920ea43898f691ce63df46aa87b108521bb440d82a50cb510a62948031000a23a4855838d07160dfc1ba876b0ece2474438890111fe1d0484e87e90f5a1e748c784290186098c8f48587122d10a6000823f1096099c04285d3214110760ea81d91ed23c84002851f004e143400a87410ed642ac1ffc2a3054a3b1c8fd8f7e81a71cec3a090730ed6034a1d8c1d51e4200c40eb8f59081647a2069d1eb04d642aa00ec01d046e001200ec3b107fe00040f380050a1a145400e855b0782245c1c5837f06ea21c448088ff09a6034c482843f0f6a107c21189090f560f441f084bd0ac2244a00ec3b105260ffc28685150ba60074214841c803b007400a826300bd10767a98e5b07f637e420590a10ffe1db48558e1287630014000823f046e10741d984890762099c39281d90a1a075428a812301ba128c18143b183aa0764244826f083a007428a83b1079a1294256c13f1c8d129624481d503b2048c661830289471c0c5214489800a10741d9847ba60a0cba20ec41d03aa114c87c931a88a7143428a8429a60a157220ec00103ce0e0c474850d0a2a098c12f891712020c4c5f388e90a3e076428684451f6e3cfc48282a5260a45543168ff687ff08d400243fb83ae387a1e9c1bb0e11073e38781ce87130d8c1c443cf874e200a14fc351053d0db6388925a866b17fc5e842e78a5e14aa171c32126c509ee24d93848483190c684420f802e08fc000913483f700c489c41f7a53632e20f5c70f24b106a6385920c82f317dc544416d86a62a62055c59f25c1028e0a992b881171c4c79a40698dfa0c0a002c06922820012034c00500d2455443d83bd110501a60ec81d7000a444400081d500d2022c42680ab014605b487c884309120d644238c5f1096079c2568f6282db0004045816d0157022c13080aa81470004045823f096a099a045c08b04c6097c0ec81d7000a444445088a3116e034c3da87ab0e3613d427b84bd09ae22bc4598815092e22c2045c25f000a1c6c0ec81d72222008c0ea80a300fe05e404583b10472032c067816f09ee4c6c98481a9059e010c3ae41a983b205ee09e82d882f3) (ReplayFast.packedGroup 6 0x15ee2bd87088d6b145c32a46698cd219cc38446aba58227da354c1b9037a083c99190ba8d2710cc2aa8e468d1b164474f465d8c8e1bf401246478c4a1c5c36c46438502009a320ca211436182c51146359fa60aec772463381ca1732105c03b0416083a316c33700d5189e36381108c3f04cc94c4613826a070a307c2b31e8d17c61ec81c28bd7032c0e145dd805605122eac7050df61a122b6c63f0ad90cfe19f8343047917362fe828c8b9320ac06e85410ab916e606e85610aba150451345b58cee0b3467b45a7a6720e6a2cfc5650a4a17a485690a88b3715749cc8d870742089a2c9ca7b0abd085e1d082170e11163e01788130801162631182bb05463f122c3c15f02b6009a2c2c07b07d90ffe0ac83fe8adb079c188907a8ac702bc06845618746048c0e1455396d24b42295c107021e083a059c0b3038512d662b84b51d71148665c935a8a3f0c7496644e9899e13a228ed1c306322ed228dc12525b50dbe1b78c868a3314bc916450d841e0952285c1b9212e41642e3843489f3363c0c281c289df13bc232846d1e2113be7868f18825701e40e140f18ca604ac8d380f1004e02bc0af81c289d7417c565809b061e2b3a274c70b24ad022602a83ca8007002c0018088892b1c8424a875089c318c4598862a89b714442fd9163060513362a1920a89971444284855a88a714443184425807a044a205c3330b990ea6354908886530774297918324590c2e18c8bc885d7096c0ff42bd86020c0c18e828e84d7351469741158bc21f42030c6270c3e0072011c00d10860014011889906ea22841c58869071a22f41bf88a30fd21ed43ac850b114a132c22588b70b861c942298bb68047018408a802283e70f347234115860a003413084cd060e10f2011c00d00c20014011851b022a08dc11a91ab114a463426c83ed1d3d045600680610ba60af42658425000a0d4413084cd046e08d4421886903920ea43da87ad0f5e1eac3ce880f022a22840f98329116622f4647838922b213245b280850c260f6c83590a8822b1d640e48001014e00344348293000a0d441ce81d903aa0cc40a683930e3209ac44e826f116213a40da81150606447425e90d3115d09ae0a681c9000a0d440ec826b09b602148eb84091d050186000823f000a0034270840b0616227413384eb116e0dc41c288bd0b662284434870d0d2209ac0a681c500c106c615d8ed880c30004053800506a20e7419c87a10f4a1e8c3d387990f0e1fec03081b10dde0baa030c0610de5136e0a6800506a209ac85f83390d1a1b5c25e90d312b6136c4c343238f564562185c30b001a000411f88bb0646099a205c30b001a07640ea830508162e9c45d440b8816000411f826709c200340028351070e0e1445b88bd09f21c340e284a3115d102e006800508160c1c45183711141124e32386848817003444e430b801a102c182830b087b07640ea84928817000411f8005199a13bc307860d0c220af421e800d000a076411b823508163d04735850d0ffa1f04403450d8ace10442c7440b854a3ee4740840b0bba4d02277c2bd000208fc0ec8fbb04ce003400281d903aa38141b8889d04d6228221ec1d903ae3e8c79782a51f510af628c8261001a0a4c28f850d0c62132c28c88431146170c00285150e3e0af438788bd0da613bc51f8b94857b1c7c14988a3000a170c302835126d61ec43ca843d117a1b0c1c8832922f221a445088af113a03dc18382bc887b1a9c21e45198a3213ae000823f09d6001228cc2930879132e27084410995144e00688ae8a1707142688c368a07003445244fda40641bc83644f9801a21a2275c38704cd13860068842899b003445144cb801a22a2263c5330c65015602a8d62816b02d485e90d1179a10c2262c1630d460dd49384069a4e609f40188068897f3f342328fc8896b3d1c1538f32895302f401344a5863a46e21a7c3790826089429c801c84a70d3c0e182532279128e3488512812b023404a802a8913096c8d24473808e4182231c6990db110a62a3936e82c3197c23987d71031040e0b08102802f005c2b1441d802e169a209c01725a90ffe00b8a8687f7005c604415d802e057206dc01701b50f6600b91a08783005c9a643b1802e4c7a1c1c0170b250cde00b93888213005c0844309802e45f2176c0170ef5051e00b814684e7005c9904247802e3d5210ac01709f9084e00b92d28413005c94041cb802e34920d7c0171a01049e00b91c48233005c8e340af802e02ba07dc01722d503e600b85c881af005c8bb40d3802e166a061c017224101ae00b90c280cf005c7f64031802e049a015c01720c9009e00b802a803b005c29040158bfe12a4231400d800a007411b823500d60c141d9806705ba0034166832f0cd219cc06183d9067a00141a880010a3e0764013850d03aa075c00a86a706521b0c36991fb0e123b3c7698eb31d8a398476185ad0826159c069803122a647a41358d551241030e00282cd0186035c1ec832911da03dc49540d787b20014194839110e9030e0ea86730cd200141668305067a0d4400081d903ae030c06b83d90d4e0e44361886f11061c2413580f90b5a39c47b98f1f08163d5c6aa937c81af001443b839107b1030e198800502ce0e4c3698a7a801b019c16e800500d60ecc1828235046e00741a881d903aa075c982832f0526)) (q (ReplayFast.packedGroup 6 0x4a64052480d84b63f9a3f1ca9d17ea0d545ed47998a5242cc84947278ef6435a337d39308b50eee08883de852f0a5c158829b1c150a5e71382971c2d089611292d68613015c184431187e20eec748819306210eee1f983bb1d2109169ab824482270b940898123003603948b082fa8afb006c2be45798fc62032245c5550cdd0ed609286230f321c0c2458bbe83231c9c1da4095918210d2035c191000a0252030c1d70af201840354395872a27a2460c5430e8922fe2a18e42917310d405e9160916b361c00e48b38d7a0c02337d211078e35b42a583008b9f173c05f82548afb00640b2904a85fb1af417e45798af215f483e46478c8e1bf449d466582ca0152319c34302c90aee7068e35054a0aec71086331bfd131e825916080d719bc332806b0222131a31ac6351e7522c6911828e915f072c21748aba5c62ffa429c35306c22f8a339c18110a62dba25ac673022212d2453cca91e9d21be5f18bff06aa2a9223ac8a710de11d4609489f913e0f323a8c75104520d2a3abc757083d22a65ef8bfb06ae3102453cbe910dd22962f2883b2539207e2d082130bc91dd60ae88128cc308343ba881f0cc119a65fa8c3506c22df21b5c36b0bc912d63528668853f0a7c25a47a7880e1e9a450c6f904a9227e86a8428913701f439b47cb8f96107a44cc1b70331225e244823c912b063c0e145c7886232e42e38d1091271b0c6c346638316070a2c0c7030b0113be277866291231c8438d862e911f3bc479f82a31f6d22362bd83e689f712c427d478f81da03a43c7828a911715ec1f646838e2e1a0a2bdc5770af522269858b089033419c5c04241975248242e590d081f3090407c881881e303c40ec826e910f141490c4799a2961e620a8c87b02a122168718d5108de4112391c3a30e4502c6058880091074a74119c2330e1122061a1887fa4420a4243ec65122c521ee28785070ab521e6253936090ef3c4c2389040806f00cc01b487582ae210a439d1a5083d086e10d842290e32bf458d836314a9206638b881890df2a1455b8357152521b6282850f242d21ae28b8c1881870bbc2fe80c2842f1c7c10b44a3899e494a15ec12305790d6e1ad84a2803f071c00f40db800a036a139c00504e5219e29489fe8d3f1c448e943c187160f02210c03308410a0e34f82828a3f048c28f43d7882e0f5a3e4c6010f911f8e0f287e28b5f0d8c2d7401f89ce007a432c4c31501218e0778b8a90c312648604215800a0852061c59d04c6008c17680c30aa1217e59e8af903ce2ec2426cbfd17fe182c5fa468d856a0adc77a440387e21a321f9c40507e63f72188c4031099086e10d841e86170c2c5d983111821217618e882a87df0fbc20f475f8ebe075417d475388061d4a42dc85b10ba0c544018b0a90bb2be418b8bfc90b72b444018b6a90b3308454b485787ce0fa4287885580323f9a429cc1306ca2a4a301c603243a20e2291c70b0a45214617d830103b21af2184d26f0611213e58c8ae315f921362028ff085070a0c1a444018802466c85440af800a02ba183c899113a0c1c451484b952e0c4453b4847820e051229dc8470a7521265768add061e2bd2423cac306c60d5457b453b94be49d45284205840a2d820b6c16d0a7521161d88770908701e4113484187160cba41fc0eb045d1d4e20387528c47188c384481d876219f2059c053209602cc7f34819866e1a0435f8708902701ec1f4480da0963f9a2fbc5f705b1202e71486af1fb12026946839a900f04448d648058ac21af4513480386260c6404d47fb8d361dc236ecba91fad19769a286dc804b009432e44dba5a2136c23047f79e8a3f3c1038f848fe31c4c1d5415b821e041c01340f1874603c2093c15b024d1fb619e8caf040e32922c3c3a10b0d0e0e0a0809525e100961c18645004907fe0f281ff0fc70cf488647d7880e010a3e8cd6d0fa10c6e347831a8fab10a43a247d1a31247041e347cb8bca20ec6b445878b0e184a0cfc005033e068401e83d88f930d140768290800f001c02147c58d46493a3e0c3a30062009c0e180ed06051ee629a879e8f6705742c242d385220b4a3d3c3f31d391e8e16c91af05211bb613e86ec8f431c4c981479f822218aa3ccd391222a007201bc0371cbd1e5632785508f27100c2038e8c8f230c3c57d478f8742070a172d05f05c91e2601f8d8e8f0f2974526830f14a11e1637d87070bc91e0e37b8a0c8f031414288862a87df0fbc25784228eff01ec0ae83ee89d700ac01380e102890b96275809b06320b923becaeb16060c3c595477b8a8219523b8c7190db11d8608885fd05b11d7e35e82fe8eb71af48ba4757884613542bf43a988e20ea20dfc1bf02811ade6c38fb48cc31c443304209821e08222c0c6fd0b010236064803b0232023435b4681866e1a023a9c3f31d3516062c086bc8ea31a8c8c8474fa72644123a2c05507991cfe82581fc8e7b18fc51d473b8a5641d2391c6bd0e11094e13e8252854f3d0c79882a71d6d1bce24b83c88ddf01541e4431f8c920c7c01246ed863a45d2373c9eb0c1627a2277c46f09dd198e27784712071188e8cb864f0039162631185890cc63d42372ca3913ee28dc5018beb14151ad628786b48dc711a42388ea28daf4e4c54446d59cce119c73246d188de11c47f9446d88da3bba35ec6510c9a007235bc02b0385) (ReplayFast.packedGroup 6 0x4f40d188848a534114233903489e7095413344e1986a2fd41ab8bda86d30da4842832e89b7049424786f709b50d267ed8e46868f2da49688349068e17fc90e43fd9d520ff481444db8dfa1c0c31143b581de4ca20c0c181027e0ed425dc6cf0d8e13ca1dac181027e0ed419585350f0218ac9038fb50be6439c244d20920310ed644884f684e7293452b8a590206293a0c0c13f026604e411b8005045a08e40c0831d06564e0c16c8331120612241da80cd09ee13c43df86fb035e09cc27243b5a7060cac643831d027e04e41da4489846e321c002822d171216a4244805d00b613dc27886f70dea10548738643048211d47fc4489990e0ed613383b52031060611b84890302096409f813909764c142af887713ee112c5c944bb827204fc11b848903020a7c25d822d260a157c1978ce7210a173c5d49018830304fc0998139000a160c13380cd09fe4c1427b84f10f7e0cbc37d84bd035e139420a84e10302240c07584da83032dbc5378b971722071c0c08b6489c30cbc2af829f25a24214120901889774b446bc8838891304fc86043f38dfa1c0c3828622877f15cc2c243bb8f1e0a321dac3a5000a3f6c9a985cf00262ea4770864f0a0a143c873831106620b643c086c70d320ed21cad13b1fb6173a147cb69051d0cc62a991f686234b442fb8460861709f437686fd06910b16282850f0a2232643ad4091a512024215dc7190cb9039e0738bc301350ace37186d485330a643c3429b8616213a104c1b903821f52050cb69236a16440b1834b05021f12048c09104c6008c104829b1c6209842ca859d01424c6c570844707290a6e2d182088533212c18c830d14fd0a4644f801900361992104c0910411088e29d8e3c841346143928784837f06fc159829b1db506fe77e82991f7d01d603a8b9a8227224c51f40ad80ce1b62055c0550386022405c802681431af441540958a8628fa048c0a10bc613dc8c285df0bb6098c1309205015646b40488095015a39b418888cb177a0b941588e050136326492480c115b502b62ed85df0bc6461427b80a104c202ac0488095240a46b42e9885b1c1a38cc47786a70182163464c87ff1c0a1db46f982bb2681025690291ad26c60504172811f1d22236c4678b06812302ac05085e309ea098c0488193247e4782048c2350456178c90280ab235a4e6413080a1230a177c2ed82630046174c0df809126c6025491f85cd05ca3f7c82683f3077d02ae90282610142178c27a84bd09ee46142ef82630ba60a4c0558131021a044c056838d047a01fc1eb9173041201bc03692990a660b2427085610fda1e841de8ae1077d02b608991850bc613dc27a80ab021a04c4149920504c202842ef82630ba60f7c104823d058a3814056831111960ef442740ada40a2b840564209846a45cc90a92988227461490285e309ea02ac8858107021a0a4c9cc82610142177c2e9822b0452044c26b807d1d3e02b4570882b0a721722089c2290bc6176c1ef84e5242a0b540898c230ef61cb2089c25b1056131437e8489108612ea056ce0d1c6600e447040ab8bc6176c0df93630282047c14883bb0d82044411140a1a30a178c27a84d5240a116c8aa83df04c246ac1f885df0bb6174c10480a101560cc41d081130afe20dc2718529118e02b22bfc0a1041209849b182e50afd044e8aa920507be0fc48c282290eae025441b84e3022638dc05682a91c1d02b60568ca91c1d044e90283df1c1a38cc7ec8e2910160adc47b8ada812b444c8c08094814308242f19155240a0f7c12d826123560fc427a85df04c6008c2e9822b046a105c04980a1005605048f0811301ca41341df42098bc613dc8aa920507be4e6412d84f509aa0fc48c285df04c6008c2e9829311ba082411e83750d4a088c1628e050ef61f3c86b4223837e4d8c3934209883e08a43ab91a50446478c16d82d5067e082405e8b9a91bb0a4c8c285e309ea1354902845b22aa0f7c13091ab07e2177c2ed82630046174c1158235082e024c67982d50412237c21783bf1c6e237413e80ad08e9237647a83950f0e1df41b1844115f50efe7068e3311e223841df88dc91bf150c9aa83c6918f383c1588e488f9f48bc47245299c1a38cc70e8df30a521f3c8f5457f8bbe107c2f184f509aa45548c285db0ba6444c8c081bf118210d41dd92ff0afe2f3c46342918bc6176c16d82d70bfa237c14842bb9d2246b43f682bb11ef38546f9803311c2383247ac0ad0615231e7198e1d0ace231a479cacf15b6292c6478ad48123027c0488246825701d409548f19c3a38346fe8e328f43295458c8af10f422bf2477ce91166a38d205dc0bb079123b61e68745003205923c2d34510761e149b98e4691d70f1c1e4850f052923a62038e9291cf273451984c9147123966608ca511b232aa055d1ab0156107c471c393112d238629487992126159c3b38e1d213a08a42c68e290d4e1abc1ef8e3491bf1dec1a090d691bb385470d88c691b744145e748af886622bc05e83cc91b3159c3cc48d7a57e4b744e346d193be26f41b189ea88db1b442368ef491ab159c59648d380ee0fb2467c7ed1c1a38ac6548543119d231e20288c6919f28fc14982ba918f231c596481f84c6008c38c881e919b01dc0e142a185420ae476c48cb880a3852463c0391c19190e95286430691231612d91889187))) (q (q (ReplayFast.packedGroup 6 0xa947d9445f88be0b5a377cbcf1d96081c75d46e39fae081c7a446d59da211a47c946c780f635a43bf85070f3d1ade0d791da87a71b2436083d28d6b071c9a846a9962e10fc58740b18162026a0eac1d500ae009a02cc0590d191a8624d855e8d3b01ec1f546958cea157a229c50508a51a3694587c08d030ad470346339caa138c7214503a412090428785150f650fde2af83f6860f003428183071d210ea67fb8fe31de203641d4419d911e067221ec00d087912be25788128bdf2d0412a85cf255114368ae90770a19103e2078eaf081a3aa2207c411081e410a145cfef1de205cc7474079874615849118078833b3bc479f8e8f0bde3fd20a9d169051606740dd8153261a22c2145c2bf03161584145407980f218ca33ec67d0abd06ce9228e5c82db05b40d98e168ce319c4806415fa03e404c78087ef1e91049e0af812682ab055482c86b5111519e60de80f30301173642988aa8b07160c2e646719df63d143f790028a5340ec2944667837a14ac0a2445788ae0b6a2b7cc4b146e110c6364211a426084433886670add19ce89382b889f301e444042258d42089224fc02304c622da129c3a304a5102e01f84f8869f127c1a7429d853a102a012c0050049014e02981408cbb0ae4847904c8c6b226c2e740ff8e36135c07f43bf877e2334553460f970a2dac1ab8b6285730ae432e86350c1e3ae231ac2ad05563b0215cc6350d1a3d0c15c8eb68ccb458c415465d855e0aa41588efc8c9f394c72746439c6a119c71641bf837e3ec2313c045200d188e50b8a07141e0d544ea42018402026a2ffc1c10e0e10ca218c4330862172c1e645f783721ecc21843458e6e46241a245f5946a17ce21f8a24879f0f3c1974437a5ce10da2ccc4450872111c5154585830210d22c1c3a1051115fe1c580a28a8f151c90440678e361184033450d9a5a1bba255c57d1fcd12a64ed89dd17d627aa143c805065d00c6143803088271c84340423389da08ca1f9c45f0afe0b621e7c6bd03450d16218842f017a4c620e9c673008a0d1c277403183a600c2173c1b903310b06873870509b50ade03b869c840b0e8c1e387d126e635b41e4851100a20c0a100d29f10b106ce15c8ebe82db0adc72e4045836601141e7816c83670f3c10280448147028c3d14181817212a205dcb6b15220d645ea40878396021a059c43501722a9a031c18100c602cc33c86771ca902ce0318181040202cc3c090a71ca902ce0c0820100c61afc36380b3073e1adc72a40b380c614d46bf8181017617cc3108511047248a431380b3036502ee03186c7046e1afc0c080050472104c2af80bb1c8d080603182e70c5e0c9c0318237045a0b9c9098599030208e429a8d7f0c5e481c3c082cf214e18ac1a285f5000a391c10082c121690d160028041068a1be41338e470d52095418e8fda868b4bc48ae80f30ac50b9e1c080628367099c12881a28167097c8ae80b303474c5c19740bb8a9610a40d99226810f0f0c3ca40638302018c72180bb1ca9019e1f9848e80c7021c031806704ae126c1974067827a068c043806300ce060411b84ed092e126c71e8e131c8e0b9c04d8345073e082470180b195a62e3c5998b9301622d62104c33504121f541e0c4ab25fd0d1624d808700c60cba173c2b7056a3c6a0e8c23f028502ee2989282810f02ec0c081d10a62021a0e8c0bb0302395205dc3a300ce060411681a303a213b424b8e471682173c1e380bb26e508fe0c481c283a308dc8d484970346060411b8005047204f402082670ac642f400d83c91c8d018e193806281f3150440040b18e2215b2043c8bf0ab5018e9c1806303020d140e840638162019c11b8005047e099c031855f01f20542031c06701620d140c0822d046e08e41e082930a1a059c27b86f522b6401c7528e131c3e13841738063088e021a286c4e516d211d480343c180ce02c42c1423f8162060411c87bf110e034485e92971c8502c61a28181034602c40e8c29307e232a470941098a1a1392058c1a30526019c0c08237000a08b411c85850162221c1e08267047e0e9426c8e471c26387c243803905ce424c0848765223641cc55381d11c9516160d1834500ce06041168237016213945b484751c7902c60c08067046e08b42d285970d8a1b3405880050346099c1d284971c8e08042e793728163019c36686c50b2e16940d18181046e001411c80b120ee45741f987d51c8d154e5098a3906c62732286cb6908e90d16195834481f30e942d285970d8a1c5c07c83370366156a1e0c3c101a10d262968d37212502c683b80b0868b0d241a28181046e00141168239063a154c08781070ac6099c998850c8b071b3427b455385b20cc44814349863a060441e83488213062408481c2868b06041168237027a0b6418e83311c0508067ed82010e4504261e0810904cd0c0e0e18345116100c601883028aa31a6453442819566112c4e6417b82e23aa2033c4f1046e08e49b284f1034643340bd8553030208dc14080670ce638f2033c237000a08b411c85a50e361b6c37e86ff0e021a54033869b1a7233742a8801b0de60b0685e85cf04cd0a060bd8553030208b411b8239058201040d384f50dea1be471e847505020d34723915d21721434133417b8aa6060411b823902f604f414f8def14dd05ee11b817a8aff4e4c885455389e2) (ReplayFast.packedGroup 6 0x3440188e4681a30034035851f021a0cac04c800d01a203c4173406b801a391c070803102160414035819c806305040a480310a2a121a070ce47001a04240858105025e03840ced0bd250a158a084c00d0132391c06892f122ce125c28640af832a02bc11f40f187662102035c06b01c3102c85b80ae80630e0c006c0310012003204ec11f108d0036006803104c64be42af400d80624be40848031019a406404e80e104be0674096908b01e20014006843d06a221a445188bb0c7e071c96340f180620424078809d00ba016c275807b08664bb4120419d813a00c40a281b7024a1d14288819d0f7e1e020cec145023e1294923412785f621f48ba40e1813a042402e805b0062097c0708687203203342b88d8f0c3a05145f681250799038604e810900ba016c01880cd1b1e051409280e108a60f3480c40e182120274018805d1b1e051409182e5024a047c0db82632032033c3a285110776236c2c483f6813b0424067826300c60424099803104b2406406681c3013a001409380e101e33b8428280f0813b04240998031019a070c80c809d063a0c9c195829304c6018c09c805d00b60dd4166838d0a6e03c40ce800d0a2621a445188bb117a1cf444e419d8062057427b84f10df2139421983f1076a240c45340f197523b84942850f0a221adc26d40e1847a06e40ce409d84be0274002825904c6018c084813300ba016c0189019019a46240e1812701e20cbc070823d033b4aac9cd40f18e9603c43468ba900f610c204ec25f04b20424099805d00b600c480c80cd2312070c04e92f9065d03865d48ee1250a1444070409d81e202741e6410980623952070c1250d6e12e2065c69b016b1c6c36c40ad88520f3204ec5112212470203cc1f1235900c6018809d00f2098c24d80978abe360c1d1839f033a023e1de8ae080f3126c12c8079019e00c4131855f00f202b404b808f001a032c12380e12636075472340ad80f2033c03c803104be027404b808f04c6157c065822b046a0014123878901c22e6c0568279061605943dd8222815b098c2af8e3080f3125c018825f013a02b4084813b026a017402d82630abe033400681c3035e4bfc05a8813053a07dc139807909ca3d3427a87810dee199203cc031026a2aa4131809d0276125c02d805d016a204c14e825f0abe069c0fa86cf07a61e9c328885b22c618a417d80790b010a762af86dc816b140c05a85210aee17da139c55f0f4e2b82084c2630abe0422056c09d0062097c24b80ad026a017402d82630abe03340e1850304e63f5c13ccae1088a4b12139c031013a09cc24b80ad00b6017409a80cd0386140c13182dd155210f40d784e519721dd43a9888884e7125c056805b00ba04d406681c30a06098c2af81a70b8e12bc3d3888883eb098c2af8f4c815b098c2af92f10159076606b81799d220adc54a409d893609640bc809d0062098c2af826a833b157c1d1839f0536360a04ec49b013a09640bc90770276017402d80df03821bec1cf82630abe125c8aa84f503ea1354685846908e236fc9b08de682f3126c01882630abe076409a813b019a125c8aa8179001a06bc97f819d1e9a1e0490491630daa157c371419d80ba016c066800d0b0e04ec09a82630abe097c04e83f1006211d40fb8ef11fc63f3c13980d9046e0e4c163819c83ef0a6c1dc8aa90a4207da139c3a91f9e0a4c1c941f783ee0c64625843f18d907de600843f181d05e68aa849703b20334309813b026a017402d82630abe097c01880df03ea07dc0bc879b0f02161c0d7920922c61ea436a8031092e455412f853b0c5e1e6c30282630abe02747fc823722520b1c20f84bd09da38143638273258a21243be8cb90e1a1a442d686b924da20b4170881b15d2474c57241f7892e0334309813b04c6157c7a683c1110907d62898b1915fa2b1c52a8b13162e21c458d85870e22071c2d9863d228a49e457841d984c6157c04e8109a5e204220e9ce3101af0b942458e4680b30fe41fe40318936098c018805900c604f409f825f01ae01fc065822b046a010c24b817903a60b0c131855f1ea6387c71e8e131cb638942b3829d1ca1074e30282630abe38f470986810136074c72d840514da1ad45b541d395ae11145684109892e02b62868e4680b3098c031813f013a42f4056803103ea44a2018c031026e04f402c80d7827e098c24b81370a1a157c72340ad8eae08f202cc07f008617aa018c03104c6018a018c2590de606e40dd81f72446098c2af813d027e00c418e8327057e13e43e483311c0619c402c84ed0db2042202cc1a71cb61acc72b8409186900c60fb8603037206ec91181d904c6157c09b813d027e097c673832f05e209e485e808f012e035c115823500b214dc1e281d309da289c05681cb006213ee0228e3c83a7098c2af81a703a619c213cc1f704be0cbc1788ce70de606e41318137027a04fc24b915d011e025c115823500b223ac10284ed0e3609e40e98ffc83ef098c03186ff04c6157c29b87270de606ec0dc8137027a04fc12c825f045608d400282d9065e07dc27d84ed0b8e2d0410491c11e9a19c4056810889f7069c0e98e3c83ef09bc8c4834509f607da393c2590dfe125c09e813f04c6157c12f823505b20cbc3e88e468dff06e409f80d084f3157c44282788de706e409f809d01a10a5e70782971fb2)) (q (ReplayFast.packedGroup 6 0x9542e7932e82eb11fc912417382f605d40b98e9482f705ec804432383ee0da431e87b518c20c8c633438388e240121b5c03126a6218c0244369838e1e321aad30501350d4e3bc842114e247a21a6c07703020faa006c12525320032105c1b904150c0e3808302863f1c6c18f424f809e093a076c0ed09f1030e17880c284bb072c45741138d96044a105c20b20a10036006825c8607180418142c58a2a0b12122c543048901862998060866f1734307433182c61a8c96b432789ba4d3a18fc699259d0c1e2d0838d02dd0b862d0837d02dd0b76645865a835f06bc5818adb06be297a163c48f091a152c1e542c38aca0fd41ed907f20de112c84c42b7846e0b6a150cc0f053b112c50941cfa60a02e62e5842f078a0a7405c8ce1083d02e614e8cd70b9610bc21981bd0a2a0f1414e81cf22aa02e40dc854309be0a8437a872909da0adc0ad8144856f08dc116834d0c4d0a862e5829d21a2073c2d187370f8d0a762e58433037a10bc2a5854f21a217fc39b85150a22143c282829d04720b0c15082c7110e43c415b8013027622cc3159246858f1c6c40084f48587098486688010b550a862e5843308a60a7428290d1085e06f41e1854f0e6e1454288850f046e0adc459865d05420b9454a42b7827e092a150c09b16ae27cc5bf8b6b08fa0724389830f10110a7628285cb21a210bc1e283c30a86153c2ff87370a22096414e826721821ca409d80130e9a160c3a786311a9a3d34058429d8b9610bc2a183c507860964868873704ce09e6193827386fe433a12cc72506d5092e87890c104cd091e7048f1b1e0a2d1c24b8f1481f314c42eb855701f2221a121c1b920b210c2120ce03170d08ee67c8d1b26f247546c442239682173c9b685ee8427084c8278ff28427413c2338fe083eb05740cfc3a5073e04220aec009067a079409d813d012104260188266817700c400940b5893a4b4204fcc35185e2f6c5dd823b185900ae018802306f61da488d809f005502760ae84608133159c85690a080cf14e435e40258062118422d90ff0026473a002c109004a0d5404c80b500ce0c740fa886f06a20014111871904264a8440f825b013a217c19e90f109ea4e640cf4067821200941aa8031142202ec12d8067013b0424012835503ea21bc12083510ee21f8c38c846317f21c0436f84bd029202d440f87bf092e2fdc081861910ba1514255406784820424012835501322f840fa886f0fc6019c1aa8351271a05bc5fb8bf9089e130c40a87e50fba11e2033c109004a0d5404c861903ea21bc05a87e30c4218a41208351000a2b840b78bf90986040c5fb8497024a02747f4939900cd088e084802506aa088a120c1f510de042401283550b42088e01893370117112c50840258062282405d810917aa071c05a81f510de0d442d0802517c2022c30c831d271a2f7431e933503ef1c4c18c911e804b0cac0fb802481172f541878109038e1c4c1cd87b11036022a084c10900622722084ca91039202d40fa886f06a2001405d85a10426096c40f8a63266a029c0fb8be10e260c641cd87b10f6a206c3a482230d2e1a642208a9b018e01fc084422386a24464302865b0c6e18fc30d90d683ef001431288448177112c99b40b5817602d4541835314d902d61aa835f16c502660fa886f15222f541ac8b6b0c4a0d440028223016a07dc1d8809883ef2a445ea835916d607d4437933d097a0d4431287e301fe2fe418f849503ed088e0fa886f15222f541ac8b6b0c4a0d4400285a10b4a165c19b822300c61a0a111c1f510de168404cc1f510de2a445ea835916d618941a8853f09360cac32385d5013107de5fb81030c3107d60fa92b1152107d61b18a6083e340647708e54816702cc5d541e1806204c446141d79f8e389c0f081d683db00c49a941e182763f120ebc1d71c4e1f6c7e284cd1f81075e7138fc11dc6075c7ba8f3900624d4c01d852f1d0a101c28c87c30eda07847dd813f1f89078610381e083af389c0eb8fc704b64394898855e83af46247e041d58bb6161202fc03100bd073e2d18062837701ec30941af835e0d941b18ace835f292c1b08a50833f14cc33a811907bd067615092a71de9054611584f282931bdc464412f8376066208cc6c90d82044445a4109847a01f4125843281e3155404840e1a336087206ec1811735036e36787b8805320843ef87ab005103463db81ce806f00e401b40cd97961fa2064c68903da336a057c70f0d7502662af85a50ab6150438b87090d7e1a1204bc46f081a0ca2046c70905e24e5a03ac10b020a075c01383d900e9004e009801b00bd01ae0dc867880bb120c544403180ba0024018405d801a2e2402e8031027e098c982809680bb003404c9077006300c413183d480b7157c43d82430a624c440a88337100100c601880cf0062017402d800d00d604b408280af033e061c066908a80d700c402e805b001a036c1c58031019a016c006805d01b601ac12c825f072208dc046862f17da3f9c06e80c9028a049424440c980d600c400681350c26225408c8423060d0236018800d09fe00c402e805b001a04d4309889502320ffc277851280d700c4006813300d603240468663000901ae018813900ba016c00680db071600c402d800d0272017406d8133027e03341d981c302320ffc28a8369091100c6006806b021a) (ReplayFast.packedGroup 6 0x17a406c84010ff241bc3e683db08aa02a400f847702361d8c39585bd11a101fe220844b189100260189155260a0324878849701c200246098c711472319c0e4863d03ee2c6a004c0c904b603f407080c9231a1354878849700624c140048a3318c2303463581c50c7a07dc58a40098192168c070812f01fa463425e90f1092e1c942e9930522aa2e2401880df07e200242f2883b0b5a01fc0e28083010203162208c4a8107110460040818e161a3c1b187e923161ed43d687af0f561d8c407915917e218f431d83891306167a004c0fd01c203248788497260a45545c48031001201fe51b8a3113c6284c2a9931280130384347812f01fa03248c684bd21e2125c982807f169e26446088c650882029c3f48c8f003e16bc3da8083001101fe07e81c501c203248c684d521e2125c8aa807f0c7a302c589844106323114063832280ff110407e80e10192463425e90f1092e174c8aa8b8901be031403f815d1282302c0408c0122b2031e1e8817e81031c2c0e2868f029e1f943f387eb0f56206c3a387390fea19640638117023616dc2dd86070c12020c04090b082ff170c1228a8a82bb071434783630fd2323c0fb801f23161ed40418b13115a002608b811b0f5600248ac40fd81c20324878849700624c145c48ab5139a2a4c55781c90c7a07dc52a40e184c203260708257019103865c48031050203848aa80fd089631ba07ec0fd02ba1fa4607415d8896038207ec0e101920fc407e844b01c231a46918441189103f63d7880f0f6a1eac3d693050062037c0a7868f0992455c5f883d10e6e15bc385844b1316303c624839706c60e2421391030ec618ec2cf40e1800600c407e8a3322aa28e49828a370e162e244e680c90bea44ec39b83d122b21f943f5881b0f6e03843948735052228c41b786ab23a503860188a3901c2273207ec0311a4617d2070c03101f902be264868f029e071c3da87af0eb21eac4078c7302fe455c25080af21ee03642c740c98062032451a843f01c104be1cb839d167d03269829155171200c406f844b08820a045a68c4918de31b40e2839d014e348c3858c69029e1a3c26480c90e6a318c09787eb0fc21ce4413811d178e46a41a8837f21ee2e4a097c003260a31b439a8c630c7a1ca46378c6909921a3c0a7870b01be455c25083d1025e20bc3fa85ad085e0a441b78b9306ca43da097c003089a318c3948c6f18d213240a781c50eb206d408e8bc723520d441bf837102fa18bc148855f01ea057a064c4c90d1e053c0e28441054203241b18c8f16ca1ed43d780830f56203c8ab8835058503868aa8b89006227345128a391a46239c519814f0d1e038451884970e6a049427b80c90dee1ed424787ab272903860188a3513da16cc1ce915514724c1451b870b1712273406f863d0fe61d8c40d87ad01c103f63f48a1281c300c451a8a39260a28dc1b6869f060a1aac13980c98fd20a82062c03121e2125c12d89ed260a2e245328b49169e18f456381c503ee025e1308b3e80ff06ac05380c500fe31bc12d8b5080ff025c03f84bd0992463427a8c6916ee312204bcab304b6299203fc569181e096c59f404386fa032a01bc0030d9e0842004c0650e5d001e29380e12141000e018800700061c1c37d9237046e1792003c003197a000c004822d000e490c6c1400780060c14135921b1b2632f4697803903be1d943c580370006364c69782a9060a09ac8fc8dbf000e420468540378552357c182833d1ae6351c16f83330a0209da004c003197a000c6c981f5074a0e8403f823d234a001c064841f025d001e09d800880074c1400180071a3600dc1b483a107460e941cf803104ce177c736823d10e62b82003c003006e3474001803706d20e841d2839f000e00c413385df1cda08f48d2841f025e0434002400787460e7c197867f0011000e01b8369067a0e841d1839f0006001c6758cd501fa3344152804319a60b5416f87d316aa2d4c1ab914116bd010e001836924863282001c03706d21c041d086fb07460e941cf80030a66010c33b832f059e00c413385df047a1f5c8d2841f025e166c8468cb08087000c19e81e5012e02442998cb30086002204bc03706d20e8438381c107460e941cf819f0bbe08f48d28e9f083e10cc8418d7b260a2b82001c03706d20e8438381c107460e9404b8673000600c40cf85df047a469474f841f08664234009887f05aa2dec22089f2800700dc04b833d03ca024420383a3074219cc3f681dd0ed61d043b2878b195e331419e8ca908ce32dc8fc82d5195a0b7c67d8b5b0896000a04bd243198a002409e8ca3080e475201bc19f02ba00da021c67526bd00de1b4833d03ca0e8c1148237008600dc11d85b500621f5c91b85d301220e441d4821d19ea354c10382af0652025c53a84691aba355c00981e91ab10ea600480951b490876297833d0ace428453e8799165a1ff4103874119f203dc10e4391801228fc2a18d1e84770da401b8237045200c491b87d70ba608ec6778d171a6234d42b38471165908ee11b87d706d200dc0218229067a0e8c1c883a90ace29f43cc82070526002411d867f19ed0ea667a91d51ac90e466f591d51a1d0da603f81f583ea010a12acd43098d023602087050dfa1c0c37b9205227e098c011832f011a1584329866f0cf2060c120412f873e0d44097800482f7)))) (q (q (q (ReplayFast.packedGroup 6 0x25c063804721e20f52023c04707160e1404c8097026613c41e5803101c2423426c9141171243c413380bf07d24c1474f8e59166a4102023c099006213c4070823d008e088412540478062026427880e1047a025c09c8769026613648a0812b04b6093402383ff09961a92023c031013213c40708047047a025c09981390ed204ac124824d04ae096c26c8b8900fa0b9c016800f00260c1425e914102ce3d4c0418293062203b4302812f0c2e08c43b5874112963a948fe9024825f252c6178c3517ea138418d40ed8132025c09c804709e200c400984d9171245040708769001e0b9c11e807d026604ac12d8257049a0924041831106560c74011857f0a6e1444160920902a1020e09c80310046020c29b8413050e0f3c37b92d121ce10c45d48150808f026404b8047018f04bc031404789e20264018804926a6063c02f804706d6025c09c80e10ed204cc26c9141171208f403e80c702be0cac0768781038207c2076c32b063a08f416c80ed04b605420afd3050132025c09c803109e24d4c1b591410c5e43c40a8c55f02bd031e37080c681c300ec0c68048812f026404b81bd008e0514085805e812f0264278809701c22ea487893050bd9038604c84f102a203840a28123012e2e2401890f109b24304218826700fa0e520a8c0310046003c00c8121047e1772070c0310046042c09680e0828733840258150813313c426c80990286062472183d91ca9050e0a181210c65053e02a83c88133026409280310046050c0e8810502160624028818101560b1c28890fe81bb330c8734099824a1234248864b0049025e26c803100460494830851b021a0414085832908e6060416390ff0a22192c92f40678c8a4c3a017c38d04fe0c2c1a786ec800300c44f6800108822d1200fc1c903ed00060eb8b4d0e4a170c0008261003e019c5a891410b420304153802f0bc9019e59f803113da0d8c53291ab0549007e59f8b39264e0d5c8a08b508003075c5a6809700020c140eb8b4d169e00c44f681c90e264acc3d8881b060a43c424b925b169100060eb8b4d169e09841518001003e0e345a8401f86a22cfc389803113da007c5a1838b06ea299459c808509a24c0a000c2a303ae2d341308b3f0b861c94000806716a202641b1835714ca2ce48c691ab09ee055c1bb8225076e0374679814e813300c44f682a5003f2cfc5a683f12356348c5328b4b191e132400f4067969a00c44f6806706760a92033cb4d22820a9c59f803113da07245a792c9166e1c4c5a688d100020c1c2d08b4b158e4e649b5831903ee019c3d68fd114ce18e431d868b0f3a111c292809922de2ce2153d3270d16030440f854126290a8e0eb8b4d04c22cfc2e1872516660a8c1b0835f16a2450453242a5888e2d0a151c03113da07245a78b33062a4acc3d6879d0f62206c89592c90cbe18dc374863d166e48d410e8b49212a2d4434d869904d2450419c8b3883af00c422589ec813f027c5be402f80f21c6401741b1854e06c412382a303ad06c615281b080ff01fc2fa43398e620ce40a68ab088132ea4904850f039e3444216839c88031b8c7c5400d880e101473e4003800600321b5c00306d503e600180f883c3000c0f041bb800606ea08cc003023102b600180ac80eb000c03a405b8006016a02ec00300b9074600181d082ab000c0aa43ff800619f2108c00304210efe00183be87fb000c461420980060822119c00304650fce00183f2847f000c11f43f9800619ba148c0030521044e001811287ef000c47640ab800602aa1fac0030af10f7e001889e87b7000c3a743d9800623021e9c0030af90186001806087a3000c44543cb800622521e2c0030af50f0e00188828783000c44643bb800620fa1dac0031039030e00180c28753000c3b043a580061f521d1c00309d50e860018744873f000c5cd439d8006184a1c8c0030e7d0e26001862c86fb000c82540898006022202ac00300a90dbe0018428822b000c08a436d800610ea117c003045d0da6001867a867b000c3ae43338006308a194c00314790c8e00192fe85bf000c69c42cf80064d9a088c00302210b0e00193728093000c02442a18006363a140c00320e109de0018d4084e3000c6c3426b8006435a128c0030bf903ae00180ea8477000c83e421d80061c220e1c003038507d6128932a83d3000c36b41df8e4a09c20eec25b22c9074e0268ce0838348141ef41ab8562091a095c0030256089a0cfc03d20d1036e42e8ae0814704bc2ef8239046e16542d18261231a067c0a793050146043409e81d28147000c11b82390b46098c2ca918d033e053c8db85e10bb24c1406d83e70b3a04bc2ef802304c22264173814101461a4c14340a3800641d43b080a2829f098c01180dd029e066206ec003020a042c0c480dc833f04bc0aec5df1ca904be2f0812f09ed053e173905918b104be0018263002617842ec85df047208dc2d0859d0b2a168c130813b027e04d40cc82e70ed2416462c849b092e115c69c875f05ca1b7208dc0030c3e4b7a08bc1c5038e03f60188a1081c3000c2f840d9889610fc50c40c7a34a10da054c49b0c55020e00184b50c5d02062e1913b117101967008efb1dee2d1c24b8ef8805f000c403401f8fd21ebc40787b50f561d643d6870f038e0e5c2738b650d1e31cc8ac8bf1071220d401780652152) (ReplayFast.packedGroup 6 0x112c61f40b58c7a007a04ac21d06820b7a02dc41f1d3e043201ccdff00723bc42e9855f1dce3bb424c8b46807300e476b805b0456398a01cceb70072016c73182391de6101446c80950169016e6ff805b1de63bc42038eb7012a050c6548bcf1dce13347764143857202d40a140959de23b9c04a8eec80b73bc40a785df00b6164a0a7c5a307a9050e1148ed6816b3adc123852d0362050c5e7846d016a09b47744143848e3adc01c81b104d20ae428c87c30f7a1d0c84e88670d5a0d4c0a140b58c2a2f3c05a84fc828708d47314133846e0ae2097c033007237c2095c2630046177c42241138bb20852086c10d0256294c0898a9f0c7a098c4e4812f003e2a42097c261021904ae9828aa282430ec41b44113892e43c4086caa10062112c4e4410b8452173a082c0310046049483090e7028a013484683fa81f7006418440f98c9207fa070c33305b1037e15781aa81af10444a940c79b1604fc13186750a6604ec51f9205002607042e0854108a61724089868b05a503160b28048817319241b640b19c0e384c15a8e3c813f037c16e409981be06d2046c0df0ec5020e3108629039501be1be8202803b14cc088801c80db01b4037839c80eb000441b406989da0e9202ec2710ab9014601e805e808f01dc0dd402b879a10b4140400180ea01a4023805d027e000424d91410062020c04f802b011a18ba015c04700ba04fc041807519e6011c24d80010abe011c02e9141093600ac09f80510062407c7eb8f490562026c22392e880a32e24023805d0106450424d813f000200c4015809f00a202361c580e104ce13d410586f9028501462af80508107011c5c4802b0936450404680830132014204fc385219d02665c4804700ba04d404684d3077e1e9a041c08d008e017424b803100261174041804700ba04fc5c48001005601d48a0838b0332142c74f82112595020e03a91af0106011c02e813f17120004015849b228200c4133838b2276222404f8f4d2426026204fc4e11ff1026611e82490fee0364454408d808e0004350405d8002011c24d855f00b901a626c86eb046a06b202ec02b1c8d01463178b35203d000601580011c8e028c39280010bca09845c48d77008e126c015918d00a21e0c1e08497006204fc09a838f01c23a7c57086dc80032e24023849b005646346bb8725014601441308075228200c40e0939907ce000402e813f026a03848b483cb1d3e0b6c59a885b066e3f4a02ec04709364e6403a825b00ba01a40c7818d047901a619e825501210176114822b10ea0662000c25b037235dc5c48047093600ac39280a300a2125c2ed83f92282070403a80310046004412a804923020c1402e837b0ed2446c115895704d202340348e0300020264587844113c5026604f809914721104626409f977610e45e0409983ce02640628a3681330ba43859078811b011c24d91410382028c5c48d7700561c9402884970bb60fe4130802b00ea45045c48e37011a380c334408d805638dc03a91411712380c1208439251e0d84626405d9aee2e24023849b0056463439280a300a24e6424b85db07f248148a081c104c201d4352821d04e2195428f82f1011a065c14f824080a3170c545883b086a4e64469402b808e125c04c83d900aa00ac05182588057011c015813f1712125c04c83a100a213b48a084d900aa0f7c24d878107b22d0402e8635041201d404f837326923d3417180b102da38f204fcb892282011c24b805109b213b402e8b410c6a0422015c047092e014401581bd171201d420481408057011c24b809900a213b48a084d900aa0f7c03a802b22d102660238051092e2d0426c8b89228213b402e863500ea126c01881b70372055c1ef804d013234440aa83bf0856141c17185b92455026603a81b7008e01442768497228213640ab83df009a05041828b891682017431a818d0372082462c80631d3e04241718459269246c47a6809e80bb053c1e382c302ae4352028c051008e125c24d8b8900ba04d402692091752143c12181c3085a02e2028d18d00ea011c24b849b22822e2409b80510342066c0d6809903720c8c04b821909dd0146023813709ea1be437b918d092e2d0403a849b22822e2401880c700360154028815702b2062c19180d70866416428b881102a60af427782d90dca111c04b40d7808e031c028849700aa062c09b84f50dee43345a08075093645041e385110f02054c16c81a2818f011c24b8b8907920f34287824300ea0bd204bc03119e1017627a86f500ea011c24b8b89028246048898121090e35ac6b6850f0a2210c402e84b70e6501d6023849b22822e240868131027604f43178075031206140ab818702b2433c04c8b35066e38fa03acb89008e042c082813d0276043424b849b228200c4011839f0302025c26c8195032613b4867814f018e035c07d807500ee456c07c8e9f01da391a07cc62f166a0cdc7fd40d7829e18bc00c837d07d2024406b8e9f166a39747fd8fd9059e45fc154881881af024409580f903b1031e023813d012e064c082810b0062008c1cf81811712450424d810d0276065486784d92696031c095817901da035a095c62f166a3974076c5df01f1031e3178e9f166a216c7ec40998de20efc3a940978062011c082810b073e083c866918d04cd00d601a8b2e81071ca49a440478132)) (q (ReplayFast.packedGroup 6 0x13dc24b82050bb2030a04ec0550aaa01fa02ac26108f6170c2ce85950b42168c11b80a304c200c4011832502461c8c35e80550346030c12882ed010e13d4181833509ca10b462784fa80ab16842e185a3046e028c1308345118a0bbc059834b09f500ae02a802a80e3047c079404f83fa013c0c3403582fe4e7a005c52f215600d43b5800b0e8210448ca406b80021092017c02f0002296a017c02f15e6027458f9305033218f458b816700e22bfc7d2806b060a0c549628ad7014e2c8c419886501ea2ca483a838d0abe0ee47fc40a7a60a01c40cc8aff005e2bcc01889e7162e1eec59484cf03d60344418406ba60a06640388aff0e26059c0178fa515e6027458f863d162e00c44f381c5075a49fc3da8b290f561eec1968b22805f027458f9305033218f458b803113ce07140178ad70c2201c457f835f062a05a2017c02f1652027458f9305033218f458b807115fe49fc1b18305258a219409186ed022a2c8c37e854d02c6094a017c71b0e3a2bfc1bc869b013a2c7c98281990c7a00c44f381c5005e4b1441286050086046c035409da60a01c457f8497024a127c0cc80a7060a0c54962851b15ae074413f865303b6421407d810f0a560272053c03113ce07140388aff02a62ca458b84cf0c160d8c29186e902d102661ba821f061501c604c8071014e09e456b40a781320a4c0cc90cf162e184407b80a70c5e091c08ec13d2181029e58b9155077a2c2204cc03113ce07141c3837f06e22ca456b8af301320664385835b162d02661c38b2906e22bcc348814d07320dfc56b803113ce0714430827b04ae2c7c5738ac9023a062405380990f49041651b8a130632278a057c031037e041451b85f3000200c44e681c71a4628cc8aa8a390aa602bc8a24105860a0a6c01885d30396041413341d1892e2e7a0e5c1bf0ba61aa418c84431895041689d83b90e96125c08241bf80620a72093c371235103ae0fd844b11b101fe80c849b0062391c00081bf2032005407580a504ce44ec03f82290eae100c10f80051ff101fe07581bf0062099c89d90191c8e125c09f8fd702763c047a482af014a004c8468015047a27d403f838d024e134c7a680d91022086a0dfce47203200549cf8e47203200c40df8049073a096c00841bfa032126c0e58e47203202940758015027e3f5c09a81bf071e1c942f241cb9c8e406400a878300620294846841f07de1c941e241bf83762b82075c1bf1fae09847a490191c8e00c409d8f01055e004c1828257039610040fa80eb23be0be41398729012a433a0e5c27313b1029680c8e47027e08d486782351ff2391c80c8031027e3f5c115823900da00ec6718401093600040cc80a522aa1b4429d81af08961104185851d035a4e7c3c841bf895a40620ddc6f1095e3a7a0dbd189010106d613180230cda085a093d22508bd03ae09391de813b070c075809c82a7125c3df406b8db2054c36d4041808201aa019c033037d05be0b782cd063d06b63be8a4d06c62b7a0cec22905b506560ca8300805f00bc376418986b2062208dc5a100c5033e067811a806700cc0ce40878a2a021a03dc51500f5053e38a814e81f7003c07d41858062008a08cc5330231049e0918126810f14140434133807e078208ac27d05f5025e2c182f90129005609f80150e523f2a00ac185027e04ec15b813f022a4c1400a8135026616742ca85a300624234009802305ca216c459875b0096338c04b8fe70f4e14445538237045a0a3a099c25b022b061409f813b0266045400a813b027e061415b813f035a0b9424b83b8835b195c1aa4115830a04fc09d8133006208dc133913b05b6032601889f4812f4c148914015847204ec09f80310026061400a85a3092e03240da846c802b04ec09f8039006242340c280150f262a541ee88e90ae636543f784071d11005609d813f030a0054236918d012d005624b8031002604ec09f818502a606b45e788db002a17ec08a886a836b13540d8c45d179d06b609982b716f906161c0813f0a6a04ec24d8184835706ac78b84651e1d06ae2378a8e830b08dc0c2419ba4122d0404841998332066c0008a5c8337059c0d5819b161506ae131844713d100be328802e8337297458c81df22aa43c45928b2b092e2c845ae87eb0f6e1fa41308b00833300c4593844b13d1036e06d885a832f0abc1548064832b38143268c98832701f411e408b81162fea0c0c1c703922702088c6f11a7e1d4a080c111020101ee282850f03f20bf200ec5db0039009e0c0802700f610ca05ec0bd085a073c1e6418f8b8a17042e18855253906368e6807b80f6070a06cc0d9184e110450f418b8e1e2e3461c4189829a2e920c3d1890a9210d20c2c4570c5d05e6130832e82db0c0c135415f818e1a520aec125020a12420acc13d0272057403141538d9a1b140a981590a6201720acc0070d9a1b147eb8e3106de12120aacfd71dc238c20a9c15326221b141b4800682a71b3c3418fd70ae238c2030c62f2496091a019c2ad0556091a003cfe902aa106471781530ba6178c2ed8007007607b47ea40079fd638bc745803300c208a479e8fa711b22354003829301ee059c01c8157906e0142030c23d1c5e078c7ea8543168e1574030849282a7078c0a9415583c6177c0a9d2831fa9054613a881307d24ccc2c581c2829f1c4c3878c848287) (ReplayFast.packedGroup 6 0x48fa0eac0312291074601889f6839f00c450041cd806227c20e5c03113f1071601889e4836b00c44eb41b1806226f20d7c03113bd068e01889dc834300c44df419d806227ba0cbc03113c106460188a2e831300c45164187806228a20c1c031144905ce01889e282d700c451b41698062284a0b3c031142905960188a2082bf00c44fe4159806228720aac03113a1053601889f2829300c44e04135806227aa095c031140904a601889d2824300c44e241058062270a07cc031148d03ce0188a4881d700c44e740e78062272a070c0311481037e01889fa81af4c6c02d864281ab00240318445010d033638f8acd21d6096c07c40a584b60e42036c837058a3f9a023c01701f64504023826309ba4e7c69e8b671ace01fa032c313062a0662023c04701f60352023c0fb046a016c15d40398062013c98d822d01f600bc02790cf04ce173c079402d80622752011ce3d200e008c09f8fce804700dc0238e3d00460684016900b1d2a3d140cb80a4806f38f401180cd01f6011c74a840700da0434032803902e6403401b9006819b011c74a840700da04347a2900b019a01940b980d7014b29d40528ffe81af011c74a8407019a01b4086806501ee021a066c0231c7901b6023806d0846107c052ce3d008e3a542038f45200e01fc011813f00ca00e47e782af201a32a4234900308fe21e2036ce3d008e3a542038f45009e3f3c803807f004601940cb8db51952402423484152006482c23f81cf175100b60168e3c808f38f401dc031014900e603290890f861db40e68f44805b005480340238276401a009c0fb107500369828023001a098c0169205002643c409d8497015200e488281211fca021a016c0fb273e008c39285e50b820552011c72501f6098c01d908d03be008c05287ca804700ec131800922aa4c140e090f1092e004c0ef845d027603ec12d9165168e4e640238293211a003401185d319e6067410d82b303aa00b475d86ef0332038406b80eb1f59011e01d826321e2125c00981df08ba1c9427a84bd027609849829155001246ac172862f077201fc75d80df04b6459437780e7035e23cc56d8acf15aa292c123816b031500ee00682610e4a098c0099305000243c427a885b15c2043409d8135092e021c1c783b907b601fc02d801709ca096c16b84c522ca09a43778af9161a0334577400d87e2098439280fb04c643c4023883b0b8602a49ad908d260a125c27a803b2732102401a8e91177a39b404083ed001a135c22382070dce0412023c3f104c6011c036800125bd011e1f8872501f63a7c378804707d60f0c0f788a50a0e19ac02e412183be002428d81b0814b00ec9a980a481af14bc6fd8767213a104406b860b0b19047e34884e8823304541fb40fb8bbe01fc8788015118a013c04840f3887e112c4f0404980620122070d0151e0611ac81040d187060192063c6f709020f6a062c24f054102562ed85e30129030e027871f036a20ea02dd30500b5030631f8824803b19dc2af80170062008c33b85330f02204400e8558817307240e389d2815b0e7c0838164815319d402dc55f002e0702019c2f9260d007e86686d3219d005e00f85450bbe005c8a0825b018246248b0910122c600640199399044e390c02d838d015a4c9411e84dd0265016e00f85450bbe005c2ed82610e32096c8b1918900664e6488091610252006c00c81b70182450416f80a9013602e417f8637223a052426e8351046a0fac132805b10b62dac08b912a81730bcc10e869907a502a67218297027a060a019c01f04b6440413180230171005e1318023002e38442df8032803f43c413185db004604849cc87190186007c87885db04c6008c09082350bbe09848a080c501521c640608149018e48fc09982bd01c20cba063c01f046a0c9a062c01f21e2177c11a809122821c64131908d0026057c01d80c108c6031200fd30521e2098c06880910026176c00f80c70bbe1c64079831f045d03ce00f838d0bb6007c06880910276177c13180c727324554846831f04c20fb4132885b179e021a063c7190a6600cc361805c803f034413180230bb6007c019939902324e8406380908067098c01183b10475007e2ef87fb003e225c20f401f82564e642ef81490e321b6423180d104c643c4048908d002604ec1f681911056099489b803305b22b445ab89f301362dac31f801e81a343c40798263027e03448aa85db00460ed42ef8719027a0c7c9cc805507f203ec74f811b9a22234c19e40fb9c06021a079c71909e903462ed826300460ed49cc87190187046427a4017802e3842059c3790ff502b61c6931c8153144428b850907124812001c4970005029e0f2809c814700240434063806228d40048447010d013e03190f1002a013a050c04d015901863538060803b178c00e409d843e173a043c08717ea00c450d8b07260a30cc04e826721e2125c00f863d185902760188a1b04b633b2043c25f04c233c202ac497239d013e2ef90f10b46013c2f080550b4208dc051826109ea00c4272809d010e38f204ec4970141021e00284470c45013e02a831d0b3a16842d182370146056413080310046170c2f0825b0752013c11682ed010e13d427b80a909ca0fcc1988e3d1e9a11d202ac09d0bc2015204ec2610bc2027423d8261064a165401880230b3a1af40d1872504b6))) (q (q (ReplayFast.packedGroup 6 0x40fd404981f6012428d402b82460504006c02b00ea016409e804f001a13dc37c8e431caa3a7c00182448057016409e800d260a13c47218e550a864e64688802a80eb016409e800d00ea01e49c18e5480f34c1403c8b3500f24c1403a800d0c5e157c72e407980b204f43df407580b204f48784059801a461402480911682003c03a8e47271e040482d4049801e01d4982800d230a0354024805900c302e422284470c2203e2024c04900b3006403c845303e50126021861102860592021c14d08962e0200cce5d09c63922007c00d230a00040878107001e126c098801909da010c024820b0aee143c28b83c501a61954033850f0aee07f41f18b4102310126021800d0092013606280891c8d0126139809300cd010e007849b0202157a01cc001189e010c2724019801e126c00c8027a31a157a00cc049001e03a400c802705a20394294840f010d009e00c850f0a0a009c0078131093600348c28c8700fe2d042a5885105360ef406d401980fe01346438019004e003c24d800d230a2d0401c853705923814047829a809b006416882370a6d0066024800f01d2003400c82d10c9e021c1c6840f01b2016200cc00d230a321c00c807f168201ec1e34019801a391c6438049004e003c07481310936041c087800d230a00040558b41079a066c0dc8019009a02b408a919901662b82026d1cb0de2001471e4049804e003c07481310936041c087800d230a000422e80c7244a442c28885090aba012464380ff017e391c0558b410962409c06d4049a2161444284855d0a2e179c912845d052604cc18f80491c8e11740558b4109624c6c8138b0d021a021c267876e809301245a0931b033101260978e491cb6391470986ad0691009e007849b001a4614013910b0a2214242ae8e30804f003c0748793010e0004086821301520b4425f8fef02ee3a3a007c00d001e4614319400d807a012409d84f701c604e4096803d0df200340fe804d004d00360068066802f4c1404584bd0002005c0028bd5021a05445fb8bfd0c7a03c4043806109ae2fe4419815b020603d45d8831d20ea0ee400683d500fd03c63df8060811729ec0d38061810e05445fb8bfd0c7a005c5ea8001021a2ffc426870b08a2047a00bc001021a05445fb80f117f2005c5ff806114f62ff431e870b010e213420d8b5c80c303c400b800109c9005e03083790e36022c00b811301a503c604590f102a2021c39281630d4601845fb849b17fa18f406b816101220c1407880fd24c22ffa0b0c3f504ee1cec2b040fd90461ddc57c8061060a0c741068c1510bd035e09f800c80c32be4000810d00de058407e8bfb21e2126c0438bfd01ee18440ad865f17f2208441187d90eee08340f282e117fe128c030844d027604f406b40fd81fa0586982885a81fb4c1457c85d301fa05445fb8bfd0c7a110c3308bf3014e04220adc06f000204340a88bf70936021c5fe885b0c2203dc261844f02c1054624b90f10115051e002844703dd01be037800114d6051c5bc80fb039a05445b680c521e24c148c6803f240a016c24b809b088e2dc401a8b6f16d60f846d08061082e2dcc159817110c9054622081cc828f07348aa844716d5003e0078019028d052e2e78108828b03ec452411f86ba047a061c5c3018504ce07d92168223013c99f410181f600fa078c04f02dd031e38180c681d3000409940e581f621b206cc0fb1a7d034e07d85e4818b03ec9cf40bf81f621aa05bc57302a1014e029809081670fc40884089801a03c2015c02b011100860f4802107b5024e39b810880f703ec084822d0b9d01be0e6844b16e9019e0c280d8800f001c04980fb009e01bc03391c880df352c003c237009e433c00380fb0211001e02780070126013c3438e55218201bc0f582e500f63814091824f0096051401e81e6812712ec317805b009e15ac390810080df02dc04980b3051a1444027806e816f024c059828d0c020a2407d90c1021208dc11691170372228427b406fa21e437c03740b381ca03a402781448127013c82d80b305ee013c04940b3809e327c27b40938002067c0a2406d80da065202bce9f1b421bc201fc13b027a04c40488545007e0d1404081b7017e066c02b8fdb016e194c84a815b02d900fe01f9305027604f404885450262000407a80a90126041c08780d3273248142aa839f029603140dd869d021a463424b8261022e12f4885818d0166313c18f800502fa1d543d78e49109a07dc3f48441185502ce00080ad016613920c6c54500322032062c41f031a0fba049c13b027a02442a28001106e203201fc0010266024c09d813d01221514054803f02b60df411a82d5018a0d0c18582ea818b077c1e9403f800200fc09d813d01221514062420b9a22081c1cf40cf803a000c8a080cf0456011c13c81090446391a001c001000502e6223844502bd00c601880b8811700c4045418580621662020c185008106060188180804f0614013402180620082041c1850105081e0c2834c81b300c406c415b830a056a102c031095107fe01883fc83fb06142c241fb80624b7a0fcc0310aa507de01886408157061405541f5830a09720f8c03111ad07be018862283db06141da41eb806242320f3c1850745078e01883d683c3061420e4147830a051a008c0310021076e0188d3c83b300c496041d78062) (ReplayFast.packedGroup 6 0x22c00283f1009e3d3c7898ea5207e4754820862f04320a4c0118171001500ae05d808b000a3d3c789802b07e24754820862f244a0a4c8188469195100ae000808b002e01e41de8ea5152602140b4401d801a022c00e803d027204ec02f804b09650036014800d0116007424b813d26362d04723400d8116381c014802b001a11bc2348e571ca20174723402b837e0092014c08b1ca9009e1b380128007000c0e9801a804b00940208071088e110400b8d23010100960319305000a009c260849d009a1c2c30580250066023c8e9863d0051009604584971caa410405d85f901b900760d7844b005d006e24b81250922376c2ba864b09aa009200cd13b0121001e1688005000e18ba008c04b00a1003e008806f219a001c04d8005001e00d43858063015a00ac26a801d0e6a00640294011801e00bc008930510050046982801103920e9c04d808b0f1a00043d88773041a079400980ab000a042c04e8045006d004602d800f86aa1c442258005039e003c0e580110156348c06f81d1003318f432b924b0982113c01491d28023112c008400f8896003c008c0ad0299003e24b844b000a073c32b81d124964dc4860814903e201bc267818109e213540c580de801b381c2388e5c800f126c8604005a2aa1efc38d84f509ae00340a98043260a00440078007000a450422280191c0e111c05680f700a90066054801b00c2076c00c404380221114031401b9d3e006c02b83230a2e234a00dc40705650046007800522824c14006808b010e043470380f70085003e38d80a502a613d43df840900fd001e0278005000e1c6c982815309ea016436280ed00fe0e942049112800b1c6c002804f0b5213d40078110800b069c38d80050c4218a400886c102a61efc054807f06de07d41614005871a1c6c36c80cb22aa006c043914104f2054c002855100ea034200dc01b00ce0e3438d86d90d2e45543dd807d0e6608f2033c38d0e36006c36c915522823a7c0eb800d05b20b6c18e91368037069c8aa801b00cd01a6031816b0892028a02ec17508fe03bc19a8068803f18bc7fb401ba60a1b24360801b00221cdc03f801f01421cd4009401f8022137498286c90d82006c00f87a700fe0dbc8a086d300ba4d641e68083106e02c4021405d892e395200fd3050d921b0400d84dd00fe0dbc8a081db00060f3200dc53300b9004604480b3003e137426b807d22821b2498290a303c601cc0ed873307a2143c8d98011003502ce26e84d7260a022406791b30e65022626e84d70da61b3c0c9400980120222030c00900c1010e0048042815b002405c40ab80120322018c0090061018e0048062814b00241ea402f801200ba04bc009029d019e0048066812b00242e840938012333a048c00903a9023e0048df4811700242af40818012301203bc00918b501c6004816680b700240af4055801204a2029c009173101360048c1c8083002460d403f801203e201cc00901e500d60048ba28067002460b402b80122e02013c009183d00860048c5c803b00245ce401b8012052a009c00902110046019820280134c1439280110036004c902805b1a4603ec00490f1092e007200dc01122aa03ec982801b240a00240ef90f1092e070400ec0d7007e02fa00dc72501250046008802701f63a7c9828035004203d400d830504c2005c000810d0072045c55f839b0f62206c02a8041003a03140154039803a1c64009801b04c200040868117006a008407a8017060a015401c839b0f62206c015804182ca496c0ac402b84c2005c01080f5006a01540158441160a02d461240398e260594015c4411851008600680351c0e00760068011004e09942ed803500aa05fc00d85e3003a096c04380211c05006e029803500b200ac88980a4802300d400d8091118a00e404080108073006c01a804c8037004406280110b86009c07d82610002006c06181ed0656238a00dc011240a4e6401a85c3004e1c94878800d09ea04dc24b811b1a2236840e183e504661dec1788040802300e400d80270b2203ec11e82cb057e096c1c6853d06561c9487884f5026e139425784a7038601c403b8011040e4e640a240478fe20eac3878ac4807300d4023803900a700d4048403983ba00e412d808f22c24e6414a40398a8a0404029401b807200d4045801b0121022e01c8035008f011c0c78090803703ec2c8802700b6176c12d823d04c21c94000885722c20c7c00d8393012e1d42023c72501a500e6000930502f2048c01c83e70a1e141c05b40398072135c8c6403984c24c140bc8123004e164407d823d07261d4419f828505e20254392814500ee070a013c027006b035c878402784c2009c01a80ab0bc6176c11a808b21e219fc9cc801d008e03ec0598fdf0002076c539800309ea07a401c80ac8167009c05590f10202022c05585db0bc600740ef80090776380a013c0350156022c878867f240a040400e80270002015405984d5001202fe22d8e02816706f40ff825b002100d605980ab0bc602ac878810101f613d402a8417006902ce0558235011643c433f804704c200040ed822b004e000c27284e316d202b60a38e3681571c94062809381a613dc2e08497078e01fa047c71f04b60334880864900b61a12045c04d04b6024446291011c8604049b140898abe008a03dc0e7030e1a3c2d7407983d6)) (q (ReplayFast.packedGroup 5 0xc24b800d00020014643801300160024546821f050608f4027804903c205742a5801a800f001c0028001001a0054009800b151a087c0074015800a001c0058097002a0c141d587b10ee6004c0068199001208a41118017041a11040f2810b089601da00ac0070016004c006819900020014045801500122a341008099182a087c1a3801906c631f46388bd319060c3456c4019957a2ad414c8ad91581005e01f843f2276062200ac00d000e004c114800f84460062003c015023a005400b808b219e001c000827906e2003c5d081570365005e00091a904f2048c190825706e201b200ac2790e5213d4002862f0e520034045806900fe08247a6400d800a022c0068015005e09e40078317012618bc8208ff7027e397200ac00d002a007412b87350002001400b801f0896068200fc00104f2003c38885b3089603ac95a856d0242049c082401d889600540068005011609e412b800f062e00740ce801f0e6a038200fc00f062e1c44002856d025643348d483211cb207647fb401d801a09e4007800501160d9430680230766007a00ac00d000a022c00a844b026a09e412b800f036a0d942d9802306e208140d19091256a071200ac00100410036000808b00260054006801d0043112c0d8401d801a022c00980150016000400283190042008c02387b10ee6007421f81e50216112c073402180160c6400980150e260e5c000800500420d84007844b03de026460a810502aa18fc3478025034a009c32d809f102e16c43cb80e7014e46ea013c60b03f1009631f800b06321c4c1cb85a725fa03040f287ad0d621abc04e808d0b6201ea010c001000a005e225802c801b022c009801500161c4c0008005038e00341b180170632169c0f2843f089607bc04e8190802f002c1af800f06c6000400281350a76110c10f8099072a2c42006c00b038e022c00980150e26008c1d787b10ee6005c0f2801d08961ebc407800b00020014045813500420c3c00681a3023e05ca010c005026a1ec440d81a902e5007618c820c802f002c0e38713075e1ec440d843f000a042c2258191032e0c640d48182802b002c3898001000a00bc01883190736169c3d881e51036005c220801d002a008200ec00b013a042c04a8022802f0c640028039002b06a4031400d80160194007809906ea06b4011400ba60a0034045800b002a007400b807909a50076006800b092e04fc00e80010176022c0128027007600aa013c4970002001427684d500fe0a445d48547168202f4013402b8056221491281aa80572a4c057828a8017003400e802b0a36013c001808b0016134c00b400b801a007401580030a36) (q (ReplayFast.packedGroup 2 0x49424b800d00061cd400980010452001418e88290b9e0242002c4970a360164333801102f6006a000c00700061cd400980bb001a0004002800900d6146a004c00b012e0d440cc880307561ec43b98393065e0024177809d012100260cc826f03ca0832001c0030012001c0068001000a1cd41004003800e) (ReplayFast.packedGroup 0 0x98280070002125c0144001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30104 : (runProg 6 (evenMask 217) (s30104,get4 s30104 0) p30104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h34 h36 h40 h76 h82 h84 h86 h88 h98 h100 h104 h106 h112
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u35 := (R u40 (R u36 (R u34 Z1819 34) 36) 40)
  have u44 := (R u40 (R u36 (R u34 Z1829 34) 36) 40)
  have u52 := (R u40 (R u36 (R u34 Z1830 34) 36) 40)
  have u4 := (R u40 (R u36 (R u34 Z1831 34) 36) 40)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s30104 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,Z7710,(R u1 Z4 1)⟩,⟨(R Z966 u84 84),Z4825,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1934,(R Z5725 u106 106),Z1934,Z1934⟩,⟨(R u113 Z2956 113),(R Z6737 u4 4),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z249,Z4160,Z249,Z249⟩,⟨Z1267,Z5127,Z1267,Z1267⟩,⟨Z2218,Z5867,Z2218,Z2218⟩,⟨Z3118,Z6959,Z3118,Z3118⟩⟩,⟨⟨Z484,Z4426,Z484,Z484⟩,⟨Z1392,(R Z5266 u84 84),Z1392,Z1392⟩,⟨(R u49 Z2518 49),Z6146,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),(R (R Z7142 u35 35) u52 52),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z696,Z4648,Z696,Z696⟩,⟨Z1538,Z5556,Z1538,Z1538⟩,⟨Z2750,(R Z6474 u44 44),Z2750,Z2750⟩,⟨Z3525,Z7345,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R Z7796 u35 35),(R u65 Z28 65)⟩,⟨(R u86 Z1053 86),Z4874,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z1974 u104 104),Z5752,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2998,(R Z6806 u4 4),Z2998,Z2998⟩⟩,⟨⟨(R u86 Z292 86),(R Z4206 u84 84),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1295,Z5162,Z1295,Z1295⟩,⟨Z2318,(R Z5954 u4 4),Z2318,Z2318⟩,⟨(R u127 Z3165 127),Z7015,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4470,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1426 76),(R Z5301 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2540 113),(R (R Z6199 u35 35) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7176 u82 82),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R Z723 u80 80),Z4688,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5584,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u86 Z2794 86),(R (R Z6590 u35 35) u52 52),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3593,Z7397,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3978,(R (R Z7847 u44 44) u52 52),(R (R Z87 u82 82) u98 98)⟩,⟨Z1141,Z4893,Z1141,Z1141⟩,⟨(R u40 (R u36 Z2037 36) 40),Z5815,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u63 Z3037 63),(R (R Z6850 u4 4) u35 35),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z349,Z4316,Z349,Z349⟩,⟨Z1317,Z5185,Z1317,Z1317⟩,⟨Z2354,(R Z6022 u4 4),Z2354,Z2354⟩,⟨Z3209,(R Z7052 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4525 u106 106),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1480,Z5463,Z1480,Z1480⟩,⟨(R u113 Z2622 113),Z6270,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3378,(R Z7236 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z754 79),Z4754,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5625 u106 106),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u127 Z2837 127),(R Z6663 u52 52),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3639,(R Z7604 u35 35),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z194,Z4042,Z194,Z194⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5091,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2134 u106 106),(R Z5838 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3096 u44 44) u52 52),Z6885,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z434 65),Z4360,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,(R Z5238 u84 84),Z1350,Z1350⟩,⟨(R u112 Z2390 112),Z6086,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3229,(R Z7104 u52 52),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z659 79),Z4602,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1513,Z5521,Z1513,Z1513⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6339 u52 52),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3465,Z7303,Z3465,Z3465⟩⟩,⟨⟨Z888,(R Z4776 u84 84),Z888,Z888⟩,⟨Z1899,Z5678,Z1899,Z1899⟩,⟨(R u88 Z2900 88),Z6699,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3733,Z7674,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3832,(R Z7727 u52 52),(R u1 Z9 1)⟩,⟨(R (R Z991 u4 4) u24 24),Z4840,(R (R Z991 u4 4) u24 24),(R (R Z991 u4 4) u24 24)⟩,⟨(R u40 Z1938 40),Z5731,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2976,(R Z6747 u4 4),Z2976,Z2976⟩⟩,⟨⟨(R Z270 u22 22),Z4170,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1282,Z5133,Z1282,Z1282⟩,⟨Z2225,Z5879,Z2225,Z2225⟩,⟨Z3122,Z6976,Z3122,Z3122⟩⟩,⟨⟨Z491,Z4438,Z491,Z491⟩,⟨Z1396,(R Z5282 u84 84),Z1396,Z1396⟩,⟨(R u113 Z2527 113),Z6154,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7151,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z704,(R Z4656 u106 106),Z704,Z704⟩,⟨Z1542,Z5563,Z1542,Z1542⟩,⟨(R Z2775 u22 22),Z6490,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3543,Z7352,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R Z7812 u52 52),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4878,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2003 u35 35),Z5794,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨Z3009,(R Z6818 u4 4),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z309 15),(R Z4222 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1299,Z5166,Z1299,Z1299⟩,⟨Z2327,(R Z5966 u4 4),Z2327,Z2327⟩,⟨Z3186,(R Z7031 u52 52),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z555 79),Z4484,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1433,(R Z5311 u84 84),Z1433,Z1433⟩,⟨(R u49 Z2548 49),(R (R Z6214 u44 44) u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7185 u52 52) u82 82),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4700,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1627 u24 24),Z5589,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u86 Z2799 86),(R Z6599 u35 35),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3602,Z7433,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3996,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1156 88),Z4902,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z2046 40),(R Z5820 u106 106),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3051 127),(R (R Z6855 u4 4) u35 35),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z380,Z4328,Z380,Z380⟩,⟨Z1324,(R Z5219 u84 84),Z1324,Z1324⟩,⟨Z2358,Z6030,Z2358,Z2358⟩,⟨Z3215,Z7057,Z3215,Z3215⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4534,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1495,(R Z5488 u106 106),Z1495,Z1495⟩,⟨(R u113 Z2633 113),(R Z6283 u52 52),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3397,(R (R (R Z7262 u35 35) u52 52) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z766 15),Z4759,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1813 u100 100),(R Z5636 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2847 127),Z6671,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3668,Z7637,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4122 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,Z5103,Z1235,Z1235⟩,⟨(R u34 Z2145 34),(R Z5844 u106 106),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3101,(R Z6901 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z446 65),Z4370,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1363,(R Z5245 u84 84),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6095,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),Z7110,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z677,Z4614,Z677,Z677⟩,⟨(R Z1522 u22 22),Z5531,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2713 49),Z6406,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3493,Z7320,Z3493,Z3493⟩⟩,⟨⟨Z924,(R Z4782 u84 84),Z924,Z924⟩,⟨Z1919,(R Z5692 u106 106),Z1919,Z1919⟩,⟨(R u49 Z2920 49),(R Z6707 u52 52),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3739,(R (R Z7679 u44 44) u52 52),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3848,(R (R Z7782 u35 35) u44 44),(R u65 Z20 65)⟩,⟨Z1023,Z4850,Z1023,Z1023⟩,⟨(R u34 Z1943 34),(R Z5736 u106 106),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2981,(R (R Z6760 u4 4) u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u86 Z281 86),Z4184,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1287,Z5139,Z1287,Z1287⟩,⟨(R Z2240 u111 111),Z5907,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u63 Z3128 63),Z6980,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z502,Z4448,Z502,Z502⟩,⟨Z1403,(R Z5291 u84 84),Z1403,Z1403⟩,⟨(R u113 Z2531 113),Z6166,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),Z7162,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z714,(R Z4665 u106 106),Z714,Z714⟩,⟨(R u86 Z1546 86),(R Z5567 u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2779 u22 22),Z6519,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3560,Z7375,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R (R Z7834 u44 44) u52 52),(R u1 Z41 1)⟩,⟨(R u86 Z1111 86),(R Z4883 u106 106),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5799 u106 106),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z3015 u106 106),(R (R Z6826 u4 4) u52 52),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4230 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1303,(R Z5173 u106 106),Z1303,Z1303⟩,⟨Z2339,(R Z5986 u4 4),Z2339,Z2339⟩,⟨Z3196,Z7036,Z3196,Z3196⟩⟩,⟨⟨(R u76 Z595 76),Z4502,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1447,Z5420,Z1447,Z1447⟩,⟨(R u113 Z2568 113),(R Z6226 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3322,(R Z7215 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z737 15),Z4722,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1631 u24 24),Z5599,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2814 63),Z6622,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3616,Z7567,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1162 88),(R Z5062 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2104 u33 33),Z5825,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u127 Z3062 127),(R (R Z6871 u4 4) u52 52),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4341 u106 106),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1333,(R Z5226 u84 84),Z1333,Z1333⟩,⟨Z2368,Z6050,Z2368,Z2368⟩,⟨Z3221,(R Z7065 u52 52),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z634 15),Z4546,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1500,(R Z5493 u106 106),Z1500,Z1500⟩,⟨Z2645,Z6298,Z2645,Z2645⟩,⟨Z3420,(R (R Z7286 u44 44) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4763,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z5642,Z1871,Z1871⟩,⟨Z2855,(R Z6682 u44 44),Z2855,Z2855⟩,⟨Z3703,Z7641,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4138,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1247,Z5113,Z1247,Z1247⟩,⟨(R u34 Z2156 34),(R Z5852 u106 106),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3109,Z6919,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z452 65),(R Z4396 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,(R (R Z5251 u84 84) u106 106),Z1371,Z1371⟩,⟨(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),(R Z6103 u82 82),(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112)⟩,⟨(R u63 Z3244 63),(R Z7115 u52 52),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z688,(R Z4624 u106 106),Z688,Z688⟩,⟨(R u86 Z1528 86),Z5536,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2731 113),Z6434,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3508,(R Z7329 u52 52),Z3508,Z3508⟩⟩,⟨⟨Z936,Z4815,Z936,Z936⟩,⟨Z1924,Z5707,Z1924,Z1924⟩,⟨(R u49 Z2932 49),(R (R Z6714 u4 4) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3763,Z7683,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R (R (R Z7788 u35 35) u44 44) u52 52),(R u65 Z24 65)⟩,⟨(R Z1045 u22 22),Z4868,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1960,Z5742,Z1960,Z1960⟩,⟨Z2989,(R (R Z6776 u4 4) u52 52),Z2989,Z2989⟩⟩,⟨⟨(R u86 Z287 86),(R Z4198 u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1291,Z5147,Z1291,Z1291⟩,⟨(R u76 Z2278 76),Z5939,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3153 127),(R Z7011 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4460,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1412,(R (R Z5296 u84 84) u106 106),Z1412,Z1412⟩,⟨(R u113 Z2535 113),(R Z6182 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3292 127),Z7169,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4672 u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5574,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u86 Z2789 86),(R Z6571 u35 35),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3575,Z7393,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3883,Z7839,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4888 u106 106),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u40 (R u36 Z2031 36) 40),Z5804,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R u63 Z3019 63),(R Z6831 u4 4),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4244 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1307,Z5178,Z1307,Z1307⟩,⟨(R Z2345 u111 111),(R Z6007 u4 4),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3200,(R Z7042 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u76 Z605 76),Z4518,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1470,(R Z5447 u106 106),Z1470,Z1470⟩,⟨Z2594,Z6242,Z2594,Z2594⟩,⟨Z3366,(R Z7226 u82 82),Z3366,Z3366⟩⟩,⟨⟨(R u79 Z748 79),Z4730,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5607,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2823 63),(R Z6654 u44 44),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3620,Z7576,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,Z4020,Z139,Z139⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5068 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2109 u33 33),Z5831,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z6880 u4 4),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u1 Z415 1),Z4348,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1339 u82 82),(R Z5233 u84 84),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u112 Z2378 112),(R Z6067 u35 35),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3225,Z7095,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z648 79),Z4592,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1506,(R Z5514 u106 106),Z1506,Z1506⟩,⟨(R Z2695 u84 84),Z6326,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3456,Z7295,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4770 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1893 u33 33),Z5662,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u88 Z2889 88),(R Z6691 u52 52),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3713,(R Z7659 u35 35),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4148,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1259,Z5118,Z1259,Z1259⟩,⟨(R (R Z2210 u35 35) u44 44),Z5860,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3113,Z6928,Z3113,Z3113⟩⟩,⟨⟨Z479,Z4410,Z479,Z479⟩,⟨Z1382,(R Z5259 u84 84),Z1382,Z1382⟩,⟨(R u49 Z2510 49),Z6122,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),(R Z7123 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z692,Z4640,Z692,Z692⟩,⟨Z1533,Z5541,Z1533,Z1533⟩,⟨(R u113 Z2739 113),Z6446,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3517,Z7339,Z3517,Z3517⟩⟩,⟨⟨Z961,Z4820,Z961,Z961⟩,⟨(R u34 Z1929 34),Z5720,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u113 Z2947 113),(R (R Z6728 u4 4) u52 52),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3810,(R (R Z7702 u35 35) u52 52),Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R Z7720 u52 52),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R Z4831 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 (R u34 Z1935 34) 40),Z5726,(R u40 (R u34 Z1935 34) 40),(R u40 (R u34 Z1935 34) 40)⟩,⟨(R u113 Z2958 113),(R Z6742 u4 4),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z258,(R Z4162 u106 106),Z258,Z258⟩,⟨Z1268,Z5129,Z1268,Z1268⟩,⟨Z2219,Z5868,Z2219,Z2219⟩,⟨Z3119,Z6969,Z3119,Z3119⟩⟩,⟨⟨(R Z485 u12 12),Z4428,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1393,(R Z5267 u84 84),Z1393,Z1393⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6147,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3257 127),(R Z7143 u35 35),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z697,(R Z4649 u106 106),Z697,Z697⟩,⟨Z1539,Z5557,Z1539,Z1539⟩,⟨Z2753,(R Z6482 u52 52),Z2753,Z2753⟩,⟨Z3536,Z7349,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,Z7807,(R u65 Z29 65)⟩,⟨(R u86 Z1057 86),Z4875,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5789 u106 106),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z3002,(R Z6807 u4 4),Z3002,Z3002⟩⟩,⟨⟨(R u86 Z293 86),(R Z4210 u84 84),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1296,Z5163,Z1296,Z1296⟩,⟨Z2319,(R Z5958 u4 4),Z2319,Z2319⟩,⟨(R u127 Z3166 127),Z7026,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4472,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1427,(R Z5304 u84 84),Z1427,Z1427⟩,⟨Z2541,(R Z6202 u82 82),Z2541,Z2541⟩,⟨(R u127 Z3297 127),(R Z7177 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4690,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5585,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u86 Z2795 86),(R (R Z6591 u35 35) u52 52),(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3594,Z7411,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,(R Z3982 u84 84),(R Z7849 u52 52),Z88⟩,⟨Z1142,Z4896,Z1142,Z1142⟩,⟨(R u40 Z2040 40),Z5816,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3045 127),(R (R (R Z6851 u4 4) u35 35) u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z353,Z4318,Z353,Z353⟩,⟨Z1318,Z5191,Z1318,Z1318⟩,⟨Z2355,(R Z6023 u4 4),Z2355,Z2355⟩,⟨Z3210,Z7053,Z3210,Z3210⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4526 u106 106),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1490,(R Z5474 u106 106),Z1490,Z1490⟩,⟨(R u113 Z2623 113),(R Z6274 u44 44),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3380,(R Z7237 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z4755,(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z1808,Z5626,Z1808,Z1808⟩,⟨(R u127 Z2840 127),Z6666,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3641,Z7622,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4044,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5093,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2135,(R Z5840 u106 106),Z2135,Z2135⟩,⟨(R (R Z3097 u44 44) u52 52),Z6889,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z437 65),Z4362,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,(R (R Z5240 u84 84) u106 106),Z1355,Z1355⟩,⟨Z2394,(R Z6090 u52 52),Z2394,Z2394⟩,⟨(R u63 Z3232 63),Z7106,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4604,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1516,Z5523,Z1516,Z1516⟩,⟨Z2700,Z6342,Z2700,Z2700⟩,⟨Z3467,(R Z7304 u52 52),Z3467,Z3467⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z4777 u84 84) u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1911,Z5679,Z1911,Z1911⟩,⟨(R u88 Z2903 88),(R Z6702 u52 52),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3735,(R Z7675 u52 52),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3842,(R Z7730 u52 52),(R u1 Z12 1)⟩,⟨(R (R (R Z993 u4 4) u24 24) u52 52),(R Z4842 u106 106),(R (R (R Z993 u4 4) u24 24) u52 52),(R (R (R Z993 u4 4) u24 24) u52 52)⟩,⟨(R u40 Z1940 40),(R Z5732 u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2977,(R (R Z6751 u4 4) u82 82),Z2977,Z2977⟩⟩,⟨⟨(R Z272 u22 22),Z4178,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1283,Z5135,Z1283,Z1283⟩,⟨(R Z2236 u111 111),Z5883,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3123,(R Z6977 u44 44),Z3123,Z3123⟩⟩,⟨⟨(R u76 Z496 76),Z4440,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1398,(R Z5283 u84 84),Z1398,Z1398⟩,⟨(R u113 Z2528 113),(R Z6158 u52 52),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),(R Z7158 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z705,(R Z4661 u106 106),Z705,Z705⟩,⟨(R u86 Z1543 86),Z5564,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R Z2776 u22 22),Z6510,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3553,(R (R Z7367 u35 35) u52 52),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,Z7813,(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4880,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2015,Z5795,Z2015,Z2015⟩,⟨(R Z3012 u106 106),(R (R Z6820 u4 4) u35 35),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4224 u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1300,Z5170,Z1300,Z1300⟩,⟨Z2328,(R Z5970 u4 4),Z2328,Z2328⟩,⟨Z3190,Z7032,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z557 79),(R Z4486 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u76 Z1436 76),(R Z5312 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R (R Z6215 u44 44) u82 82),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3317,(R Z7186 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z732 15),Z4704,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1628 u24 24),(R Z5591 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2800,(R Z6610 u44 44),Z2800,Z2800⟩,⟨Z3613,Z7436,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3998,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1158 88),(R Z5059 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z5821 u106 106),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u127 Z3056 127),(R (R Z6860 u4 4) u52 52),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4334,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1326,(R Z5222 u84 84),Z1326,Z1326⟩,⟨Z2365,(R Z6034 u82 82),Z2365,Z2365⟩,⟨Z3216,Z7062,Z3216,Z3216⟩⟩,⟨⟨Z618,Z4536,Z618,Z618⟩,⟨Z1496,(R Z5489 u106 106),Z1496,Z1496⟩,⟨(R u113 Z2634 113),Z6286,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,(R (R Z7278 u44 44) u82 82),Z3412,Z3412⟩⟩,⟨⟨Z811,Z4760,Z811,Z811⟩,⟨(R Z1814 u100 100),(R Z5637 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2849 127),(R Z6674 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3686,(R Z7638 u44 44),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z218,Z4130,Z218,Z218⟩,⟨Z1236,Z5104,Z1236,Z1236⟩,⟨Z2146,(R Z5845 u106 106),Z2146,Z2146⟩,⟨Z3105,(R Z6905 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z447 65),Z4372,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,(R Z5246 u84 84),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6098,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),Z7112,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z682,Z4616,Z682,Z682⟩,⟨(R Z1525 u22 22),Z5533,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2718 49),Z6418,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3495,Z7321,Z3495,Z3495⟩⟩,⟨⟨Z926,(R Z4783 u84 84),Z926,Z926⟩,⟨Z1920,Z5693,Z1920,Z1920⟩,⟨(R u49 Z2921 49),Z6710,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3741,(R Z7680 u44 44),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3849,(R (R Z7784 u35 35) u52 52),(R u65 Z21 65)⟩,⟨Z1037,(R Z4852 u106 106),Z1037,Z1037⟩,⟨Z1944,(R Z5737 u106 106),Z1944,Z1944⟩,⟨Z2983,(R (R (R Z6761 u4 4) u52 52) u82 82),Z2983,Z2983⟩⟩,⟨⟨(R u86 Z283 86),Z4186,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1288,(R Z5141 u106 106),Z1288,Z1288⟩,⟨(R Z2241 u111 111),Z5911,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3140 63),Z6981,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4450,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1405,(R (R Z5292 u84 84) u106 106),Z1405,Z1405⟩,⟨(R u113 Z2532 113),Z6167,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),(R (R Z7164 u44 44) u52 52),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z715,(R Z4666 u106 106),Z715,Z715⟩,⟨Z1549,(R Z5569 u106 106),Z1549,Z1549⟩,⟨Z2781,(R Z6522 u52 52),Z2781,Z2781⟩,⟨Z3561,(R Z7385 u52 52),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3880,(R Z7836 u44 44),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u86 Z1112 86),(R Z4884 u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5800 u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z3016 u106 106),(R Z6827 u4 4),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4234 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1304,(R Z5175 u106 106),Z1304,Z1304⟩,⟨(R Z2342 u111 111),(R (R Z5994 u4 4) u35 35),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3197,(R Z7037 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z599 76),Z4504,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1452,(R Z5424 u106 106),Z1452,Z1452⟩,⟨(R u113 Z2569 113),(R Z6227 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,(R Z7216 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z739 15),Z4724,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u88 Z1643 88),(R Z5601 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u63 Z2815 63),Z6623,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3617,(R Z7569 u35 35),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R Z5064 u84 84),Z1167,Z1167⟩,⟨(R Z2105 u33 33),Z5826,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u127 Z3063 127),(R Z6873 u4 4),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,(R Z4342 u106 106),Z406,Z406⟩,⟨(R Z1335 u82 82),(R (R Z5228 u84 84) u106 106),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R Z2369 u48 48),Z6054,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3222,Z7066,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z645 79),Z4548,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1501,Z5509,Z1501,Z1501⟩,⟨Z2678,Z6302,Z2678,Z2678⟩,⟨Z3451,(R (R Z7290 u52 52) u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4765,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1873,Z5652,Z1873,Z1873⟩,⟨Z2859,(R Z6683 u44 44),Z2859,Z2859⟩,⟨Z3704,Z7642,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4140,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1248,Z5114,Z1248,Z1248⟩,⟨(R Z2159 u44 44),Z5854,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3110,Z6920,Z3110,Z3110⟩⟩,⟨⟨Z455,Z4398,Z455,Z455⟩,⟨Z1376,(R Z5255 u84 84),Z1376,Z1376⟩,⟨(R u112 (R (R Z2503 u80 80) u111 111) 112),Z6106,(R u112 (R (R Z2503 u80 80) u111 111) 112),(R u112 (R (R Z2503 u80 80) u111 111) 112)⟩,⟨(R u63 Z3247 63),Z7116,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z689,Z4628,Z689,Z689⟩,⟨Z1529,Z5537,Z1529,Z1529⟩,⟨(R u113 Z2732 113),(R Z6438 u52 52),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3510,Z7330,Z3510,Z3510⟩⟩,⟨⟨Z937,Z4817,Z937,Z937⟩,⟨(R u40 (R u34 Z1925 34) 40),Z5717,(R u40 (R u34 Z1925 34) 40),(R u40 (R u34 Z1925 34) 40)⟩,⟨(R u113 Z2940 113),(R Z6719 u4 4),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3765,Z7684,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R (R Z7790 u35 35) u44 44),(R u65 Z25 65)⟩,⟨(R Z1046 u22 22),(R Z4869 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5744,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2990,(R Z6777 u4 4),Z2990,Z2990⟩⟩,⟨⟨Z288,(R Z4200 u84 84),Z288,Z288⟩,⟨Z1292,Z5157,Z1292,Z1292⟩,⟨(R u112 (R u76 Z2287 76) 112),(R Z5943 u52 52),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨(R u127 Z3154 127),Z7012,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4462,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1421,(R (R Z5297 u84 84) u106 106),Z1421,Z1421⟩,⟨(R u113 Z2536 113),(R Z6186 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7171 u52 52),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R Z719 u80 80),Z4676,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5575,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2790,(R Z6579 u35 35),Z2790,Z2790⟩,⟨Z3577,Z7394,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R Z7841 u52 52),(R u65 Z62 65)⟩,⟨(R u86 Z1122 86),Z4889,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u40 Z2033 40),Z5805,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u63 Z3023 63),(R Z6835 u4 4),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4246 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1308,Z5180,Z1308,Z1308⟩,⟨(R Z2347 u111 111),(R (R Z6011 u4 4) u44 44),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3201,(R Z7047 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u76 Z606 76),Z4520,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1471,Z5453,Z1471,Z1471⟩,⟨(R u49 Z2607 49),Z6246,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3372,(R Z7227 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z749 79),Z4732,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5618 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2824 63),(R Z6655 u44 44),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3632,Z7577,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4024 u106 106),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5070 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2130 u106 106),Z5835,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3093 u52 52),(R (R Z6881 u4 4) u52 52),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u1 Z420 1),Z4350,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1340 u82 82),(R Z5234 u84 84),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2382,Z6070,Z2382,Z2382⟩,⟨Z3226,Z7096,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z656 79),(R Z4594 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1507,Z5518,Z1507,Z1507⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6330 u44 44),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3458,Z7296,Z3458,Z3458⟩⟩,⟨⟨(R Z885 u22 22),(R Z4771 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1894 u33 33),(R Z5673 u106 106),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u88 Z2892 88),Z6694,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3718,(R Z7662 u44 44),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4154,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1260,(R Z5120 u106 106),Z1260,Z1260⟩,⟨(R Z2212 u44 44),Z5861,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3114,(R Z6929 u52 52),Z3114,Z3114⟩⟩,⟨⟨(R Z480 u12 12),Z4418,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1388,(R Z5260 u84 84),Z1388,Z1388⟩,⟨(R u49 Z2511 49),Z6126,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),(R Z7125 u52 52),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z693,Z4642,Z693,Z693⟩,⟨(R u86 Z1534 86),Z5551,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2743 113),(R Z6458 u35 35),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3521,(R Z7340 u52 52),Z3521,Z3521⟩⟩,⟨⟨Z962,Z4821,Z962,Z962⟩,⟨(R u34 Z1930 34),Z5722,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u113 Z2952 113),(R (R Z6731 u4 4) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3813,(R Z7704 u35 35),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,Z7722,(R u1 Z6 1)⟩,⟨Z969,Z4837,Z969,Z969⟩,⟨(R u40 (R u34 Z1936 34) 40),Z5729,(R u40 (R u34 Z1936 34) 40),(R u40 (R u34 Z1936 34) 40)⟩,⟨Z2965,(R Z6744 u4 4),Z2965,Z2965⟩⟩,⟨⟨Z262,(R Z4164 u106 106),Z262,Z262⟩,⟨Z1273,(R Z5131 u106 106),Z1273,Z1273⟩,⟨Z2223,Z5872,Z2223,Z2223⟩,⟨Z3120,Z6970,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z486 76),Z4434,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1394,(R Z5277 u84 84),Z1394,Z1394⟩,⟨(R u113 Z2525 113),(R Z6150 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),(R Z7144 u35 35),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z702,(R Z4652 u106 106),Z702,Z702⟩,⟨(R u86 Z1540 86),Z5558,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2755,(R Z6483 u52 52),Z2755,Z2755⟩,⟨Z3539,(R Z7350 u52 52),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R (R Z7809 u44 44) u52 52),(R u65 Z30 65)⟩,⟨(R u86 Z1058 86),(R Z4876 u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1977,Z5790,Z1977,Z1977⟩,⟨Z3004,(R (R Z6815 u4 4) u52 52),Z3004,Z3004⟩⟩,⟨⟨Z295,(R Z4218 u84 84),Z295,Z295⟩,⟨Z1297,Z5164,Z1297,Z1297⟩,⟨Z2321,(R (R Z5962 u4 4) u82 82),Z2321,Z2321⟩,⟨Z3175,(R (R Z7028 u44 44) u52 52),Z3175,Z3175⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4478,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1430 76),(R Z5305 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2546 49),(R Z6210 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7180 u82 82),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4692,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5586,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u86 Z2797 86),(R Z6594 u35 35),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3595,Z7426,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3990,(R Z7850 u52 52),(R u1 Z102 1)⟩,⟨(R Z1153 u24 24),Z4897,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 (R u36 Z2042 36) 40),(R Z5817 u106 106),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R u127 Z3049 127),(R (R Z6852 u4 4) u35 35),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u40 Z357 40),Z4322,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1320,Z5192,Z1320,Z1320⟩,⟨Z2356,(R Z6026 u4 4),Z2356,Z2356⟩,⟨Z3211,Z7055,Z3211,Z3211⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4528 u106 106),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1492,(R Z5481 u106 106),Z1492,Z1492⟩,⟨(R u113 Z2624 113),Z6278,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3393,(R (R Z7245 u52 52) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z760 15),Z4756,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1810,Z5631,Z1810,Z1810⟩,⟨(R u127 Z2841 127),Z6667,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3661,(R Z7626 u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4046,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1228 88),(R Z5095 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u34 Z2141 34),(R Z5841 u106 106),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3099,Z6895,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z440 65),Z4366,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,(R Z5241 u84 84),Z1356,Z1356⟩,⟨(R Z2399 u106 106),(R Z6091 u52 52),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3233 63),Z7107,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,Z4610,Z669,Z669⟩,⟨Z1519,(R Z5525 u106 106),Z1519,Z1519⟩,⟨(R u49 Z2706 49),Z6346,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3488,Z7305,Z3488,Z3488⟩⟩,⟨⟨Z917,(R Z4778 u84 84),Z917,Z917⟩,⟨Z1912,Z5686,Z1912,Z1912⟩,⟨(R Z2906 u104 104),(R Z6703 u52 52),(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3737,Z7677,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3845,(R Z7731 u52 52),(R (R u1 Z18 1) u33 33)⟩,⟨(R (R (R Z995 u4 4) u24 24) u52 52),Z4844,(R (R (R Z995 u4 4) u24 24) u52 52),(R (R (R Z995 u4 4) u24 24) u52 52)⟩,⟨(R u34 Z1941 34),(R Z5733 u106 106),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2978,(R (R Z6752 u4 4) u82 82),Z2978,Z2978⟩⟩,⟨⟨Z275,Z4180,Z275,Z275⟩,⟨Z1285,Z5136,Z1285,Z1285⟩,⟨(R Z2237 u111 111),Z5895,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3124,Z6978,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z497 76),(R Z4442 u106 106),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1399,(R Z5284 u84 84),Z1399,Z1399⟩,⟨(R u113 Z2529 113),(R Z6159 u52 52),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),Z7159,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z706,(R Z4662 u106 106),Z706,Z706⟩,⟨(R u86 Z1544 86),Z5565,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R Z2777 u22 22),(R Z6514 u44 44),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3557,Z7371,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z35,Z3876,Z7814,Z35⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4881,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2016,(R Z5796 u106 106),Z2016,Z2016⟩,⟨Z3013,(R Z6823 u4 4),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4225 u84 84) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1301,Z5171,Z1301,Z1301⟩,⟨Z2329,(R Z5978 u4 4),Z2329,Z2329⟩,⟨Z3194,Z7033,Z3194,Z3194⟩⟩,⟨⟨(R u76 Z593 76),(R Z4488 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1439 76),Z5418,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2550 49),(R Z6218 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3318,(R Z7187 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z734 15),Z4706,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1629,Z5596,Z1629,Z1629⟩,⟨Z2806,(R Z6611 u44 44),Z2806,Z2806⟩,⟨Z3614,(R Z7460 u35 35),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4002,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1159 88),(R Z5060 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2083,(R Z5822 u106 106),Z2083,Z2083⟩,⟨(R u127 Z3057 127),(R Z6861 u4 4),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4336,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1327,(R Z5223 u84 84),Z1327,Z1327⟩,⟨Z2366,Z6038,Z2366,Z2366⟩,⟨Z3217,(R Z7063 u44 44),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z621 15),Z4542,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1497,(R Z5491 u106 106),Z1497,Z1497⟩,⟨(R u113 Z2635 113),Z6290,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,(R Z7282 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4761 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1815 u100 100),Z5638,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2850 127),(R Z6675 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3697,Z7639,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4132,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1241,Z5106,Z1241,Z1241⟩,⟨(R u34 Z2153 34),(R Z5850 u106 106),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3106,(R Z6915 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z449 65),Z4374,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,(R Z5247 u84 84),Z1366,Z1366⟩,⟨(R u112 Z2492 112),Z6099,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u63 Z3241 63),(R Z7113 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z683,Z4618,Z683,Z683⟩,⟨(R Z1526 u22 22),Z5534,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2719 49),Z6426,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3496,Z7324,Z3496,Z3496⟩⟩,⟨⟨Z934,(R Z4806 u106 106),Z934,Z934⟩,⟨Z1922,Z5697,Z1922,Z1922⟩,⟨(R u49 Z2927 49),Z6711,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3746,(R Z7681 u44 44),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R Z7785 u35 35),(R u65 Z22 65)⟩,⟨Z1038,Z4856,Z1038,Z1038⟩,⟨Z1958,Z5738,Z1958,Z1958⟩,⟨Z2984,(R (R Z6762 u4 4) u82 82),Z2984,Z2984⟩⟩,⟨⟨Z284,Z4188,Z284,Z284⟩,⟨Z1289,Z5142,Z1289,Z1289⟩,⟨(R u112 Z2274 112),Z5931,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3151 127),(R Z6989 u52 52),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,Z4452,Z512,Z512⟩,⟨Z1407,(R (R Z5293 u84 84) u106 106),Z1407,Z1407⟩,⟨(R u113 Z2533 113),(R Z6170 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),(R Z7166 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z716,(R Z4668 u106 106),Z716,Z716⟩,⟨Z1553,(R Z5570 u106 106),Z1553,Z1553⟩,⟨(R u86 Z2783 86),Z6526,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3566,Z7387,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R Z7837 u52 52),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4886 u106 106),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5801 u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z3017 u106 106),(R Z6828 u4 4),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4236 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1305,(R Z5176 u106 106),Z1305,Z1305⟩,⟨(R Z2343 u111 111),(R (R Z5995 u4 4) u35 35),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3198,(R Z7040 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u76 Z600 76),Z4510,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1464,Z5429,Z1464,Z1464⟩,⟨(R u113 Z2572 113),(R Z6230 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3325,(R (R Z7222 u44 44) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),Z4726,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1655 u80 80),Z5605,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u63 Z2820 63),Z6626,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3618,(R Z7573 u44 44),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4014,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,(R (R Z5066 u84 84) u106 106),Z1181,Z1181⟩,⟨(R Z2107 u33 33),Z5827,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z3068,(R (R (R Z6875 u4 4) u44 44) u52 52),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z408 1),(R Z4344 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1336 u82 82),(R Z5230 u84 84),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u112 Z2376 112),Z6058,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3223,Z7067,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z646 79),Z4550,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1503,Z5510,Z1503,Z1503⟩,⟨Z2684,Z6306,Z2684,Z2684⟩,⟨Z3452,(R (R Z7291 u52 52) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4767,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1881,Z5654,Z1881,Z1881⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6686 u44 44),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3706,(R (R Z7655 u35 35) u44 44),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4142,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1256,Z5115,Z1256,Z1256⟩,⟨Z2189,Z5855,Z2189,Z2189⟩,⟨Z3111,Z6921,Z3111,Z3111⟩⟩,⟨⟨Z459,Z4400,Z459,Z459⟩,⟨Z1377,(R Z5256 u84 84),Z1377,Z1377⟩,⟨(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),Z6110,(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112)⟩,⟨(R u127 Z3248 127),Z7117,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z690,Z4632,Z690,Z690⟩,⟨(R u86 Z1531 86),Z5539,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2733 113),(R Z6439 u52 52),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3512,Z7331,Z3512,Z3512⟩⟩,⟨⟨Z939,Z4818,Z939,Z939⟩,⟨(R u40 Z1927 40),(R Z5718 u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2943 113),(R Z6720 u4 4),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3773,(R Z7685 u52 52),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R Z7793 u35 35),(R u65 Z26 65)⟩,⟨(R Z1048 u22 22),Z4870,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5750,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2992,(R Z6781 u4 4),Z2992,Z2992⟩⟩,⟨⟨(R u86 Z289 86),(R Z4202 u84 84),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1293,(R Z5158 u106 106),Z1293,Z1293⟩,⟨Z2295,Z5947,Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R Z7013 u52 52),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4466,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1423 76),(R Z5298 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2537 113),(R Z6190 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),(R Z7173 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4684,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5578,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u86 Z2792 86),(R (R Z6583 u35 35) u44 44),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3589,(R Z7395 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,Z7842,(R u65 Z63 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4891,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u40 Z2034 40),Z5806,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u63 Z3024 63),(R (R Z6836 u4 4) u52 52),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4250 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1311,Z5181,Z1311,Z1311⟩,⟨Z2348,(R (R Z6018 u4 4) u52 52),Z2348,Z2348⟩,⟨Z3203,(R (R Z7048 u44 44) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u76 Z607 76),Z4522,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1478,Z5455,Z1478,Z1478⟩,⟨(R u49 Z2609 49),Z6250,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3375,(R (R Z7233 u44 44) u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z751 79),(R Z4751 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 (R u34 Z1723 34) 36),Z5619,(R u36 (R u34 Z1723 34) 36),(R u36 (R u34 Z1723 34) 36)⟩,⟨(R u63 Z2826 63),Z6658,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3635,(R Z7585 u52 52),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4032,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 Z1218 88),(R Z5071 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2131 u106 106),Z5836,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3094 u44 44),(R (R Z6882 u4 4) u52 52),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z423 1),Z4352,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1341,(R Z5235 u84 84),Z1341,Z1341⟩,⟨(R u112 Z2388 112),Z6078,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3227,Z7101,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z657 79),(R Z4596 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,Z5519,Z1510,Z1510⟩,⟨(R (R Z2697 u84 84) u100 100),Z6334,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3460,Z7299,Z3460,Z3460⟩⟩,⟨⟨(R Z886 u22 22),(R Z4772 u84 84),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z1896 u33 33),Z5674,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2896,Z6695,Z2896,Z2896⟩,⟨Z3719,Z7665,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4156,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1262,Z5121,Z1262,Z1262⟩,⟨(R (R Z2214 u35 35) u44 44),Z5862,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨Z3115,Z6930,Z3115,Z3115⟩⟩,⟨⟨(R Z481 u12 12),Z4420,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1389,(R (R Z5261 u84 84) u106 106),Z1389,Z1389⟩,⟨(R u49 Z2514 49),(R Z6135 u35 35),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),Z7127,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z694,Z4644,Z694,Z694⟩,⟨(R u86 Z1535 86),(R Z5552 u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2744 113),Z6462,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3522,Z7341,Z3522,Z3522⟩⟩,⟨⟨(R Z964 u84 84),Z4823,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u34 Z1931 34),Z5723,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2953 113),(R Z6735 u4 4),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3816,Z7708,Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R (R Z7724 u44 44) u52 52),(R u1 Z8 1)⟩,⟨Z972,Z4838,Z972,Z972⟩,⟨(R u40 (R u34 Z1937 34) 40),Z5730,(R u40 (R u34 Z1937 34) 40),(R u40 (R u34 Z1937 34) 40)⟩,⟨Z2966,(R (R Z6745 u4 4) u52 52),Z2966,Z2966⟩⟩,⟨⟨(R Z268 u22 22),Z4168,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1274,Z5132,Z1274,Z1274⟩,⟨Z2224,(R Z5875 u4 4),Z2224,Z2224⟩,⟨Z3121,Z6974,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z488 76),Z4436,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1395,(R (R Z5278 u84 84) u106 106),Z1395,Z1395⟩,⟨(R u113 Z2526 113),(R Z6151 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),Z7146,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z703,(R Z4654 u106 106),Z703,Z703⟩,⟨(R u86 Z1541 86),(R Z5559 u106 106),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2767,Z6486,Z2767,Z2767⟩,⟨Z3540,Z7351,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R Z7810 u44 44),(R u65 Z31 65)⟩,⟨Z1075,Z4877,Z1075,Z1075⟩,⟨(R u40 Z1980 40),Z5793,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z3006,(R Z6817 u4 4),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z308 15),(R Z4220 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1298,(R Z5165 u106 106),Z1298,Z1298⟩,⟨Z2326,(R (R Z5963 u4 4) u82 82),Z2326,Z2326⟩,⟨Z3177,(R Z7029 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z550 79),Z4480,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1432 76),(R Z5310 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6211 u82 82),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u127 Z3299 127),(R Z7184 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4698,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1606,Z5587,Z1606,Z1606⟩,⟨(R u86 Z2798 86),(R Z6595 u35 35),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3596,(R Z7429 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3994,Z7851,(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),Z4901,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 (R u36 Z2043 36) 40),(R Z5818 u106 106),(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨(R u127 Z3050 127),(R (R (R Z6853 u4 4) u35 35) u52 52),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4326,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1321,(R (R Z5215 u84 84) u106 106),Z1321,Z1321⟩,⟨Z2357,(R Z6027 u4 4),Z2357,Z2357⟩,⟨Z3214,Z7056,Z3214,Z3214⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4532,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1494,Z5487,Z1494,Z1494⟩,⟨(R u113 Z2632 113),(R Z6282 u52 52),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3395,(R Z7247 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z761 15),Z4757,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1812 u100 100),(R Z5635 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2846 127),Z6670,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3665,(R Z7631 u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4048,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5102,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u34 Z2144 34),(R Z5842 u106 106),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3100,Z6900,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z441 65),Z4368,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1361,(R Z5244 u84 84),Z1361,Z1361⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6094,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),(R Z7109 u35 35),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z671,Z4612,Z671,Z671⟩,⟨(R Z1521 u22 22),Z5530,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2707 49),Z6402,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3491,Z7306,Z3491,Z3491⟩⟩,⟨⟨Z922,(R Z4781 u84 84),Z922,Z922⟩,⟨Z1918,(R Z5691 u106 106),Z1918,Z1918⟩,⟨Z2912,(R Z6706 u52 52),Z2912,Z2912⟩,⟨Z3738,(R Z7678 u44 44),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R Z7770 u35 35),(R u65 Z19 65)⟩,⟨(R (R (R Z996 u4 4) u24 24) u52 52),Z4848,(R (R (R Z996 u4 4) u24 24) u52 52),(R (R (R Z996 u4 4) u24 24) u52 52)⟩,⟨(R u34 Z1942 34),(R Z5735 u106 106),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2980,(R (R (R Z6755 u4 4) u35 35) u82 82),Z2980,Z2980⟩⟩,⟨⟨(R u86 Z276 86),Z4182,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1286,Z5137,Z1286,Z1286⟩,⟨(R Z2238 u111 111),Z5903,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u63 Z3127 63),(R Z6979 u52 52),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4444 u106 106),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1401,(R (R Z5285 u84 84) u106 106),Z1401,Z1401⟩,⟨(R u113 Z2530 113),Z6162,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),(R Z7160 u52 52),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z707,(R Z4664 u106 106),Z707,Z707⟩,⟨Z1545,(R Z5566 u106 106),Z1545,Z1545⟩,⟨(R Z2778 u22 22),Z6518,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3559,Z7373,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,Z7817,(R u1 Z40 1)⟩,⟨(R u86 Z1110 86),Z4882,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5797 u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z3014 u106 106),(R (R Z6824 u4 4) u44 44),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4226 u84 84) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1302,(R Z5172 u106 106),Z1302,Z1302⟩,⟨Z2330,(R Z5982 u4 4),Z2330,Z2330⟩,⟨Z3195,(R Z7034 u52 52),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z594 76),Z4494,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1442 u84 84),Z5419,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R (R Z6222 u52 52) u82 82),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3321,(R Z7190 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z735 15),Z4708,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1630 u24 24),Z5597,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2811 63),(R Z6619 u52 52),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3615,(R (R Z7480 u44 44) u52 52),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4004,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1161 88),(R Z5061 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2084,Z5823,Z2084,Z2084⟩,⟨(R u127 Z3061 127),(R Z6870 u4 4),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4340,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1330,(R Z5224 u84 84),Z1330,Z1330⟩,⟨Z2367,Z6042,Z2367,Z2367⟩,⟨Z3220,Z7064,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z622 15),Z4544,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1499,(R Z5492 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2636 113),Z6291,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,(R (R (R Z7284 u44 44) u52 52) u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4762,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,Z5640,Z1817,Z1817⟩,⟨(R u127 Z2852 127),(R (R Z6679 u44 44) u52 52),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3701,(R Z7640 u52 52),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4134,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1242,(R Z5108 u106 106),Z1242,Z1242⟩,⟨(R u34 Z2154 34),(R Z5851 u106 106),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3108,Z6917,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z450 65),Z4378,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,(R Z5249 u84 84),Z1369,Z1369⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6102 u82 82),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u63 Z3242 63),Z7114,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z685,Z4620,Z685,Z685⟩,⟨Z1527,(R Z5535 u106 106),Z1527,Z1527⟩,⟨(R u113 Z2727 113),(R Z6430 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,Z7328,Z3498,Z3498⟩⟩,⟨⟨Z935,Z4812,Z935,Z935⟩,⟨Z1923,Z5706,Z1923,Z1923⟩,⟨(R u49 Z2930 49),(R Z6713 u4 4),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3756,(R Z7682 u52 52),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R Z7786 u35 35),(R u65 Z23 65)⟩,⟨(R Z1044 u22 22),Z4858,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1959,Z5740,Z1959,Z1959⟩,⟨Z2987,(R (R Z6763 u4 4) u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u86 Z285 86),(R Z4194 u84 84),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1290,Z5146,Z1290,Z1290⟩,⟨(R u112 (R u76 Z2275 76) 112),(R Z5935 u44 44),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨(R u127 Z3152 127),Z7010,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4458,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1409,(R (R Z5295 u84 84) u106 106),Z1409,Z1409⟩,⟨(R u113 Z2534 113),(R Z6174 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),(R Z7167 u52 52),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z717,(R Z4670 u106 106),Z717,Z717⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5571 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u86 Z2788 86),Z6530,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3572,(R (R Z7389 u44 44) u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3882,Z7838,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4887 u106 106),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2029 u111 111),Z5802,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3018,(R (R Z6830 u4 4) u35 35),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),(R Z4242 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1306,(R Z5177 u106 106),Z1306,Z1306⟩,⟨(R Z2344 u111 111),(R Z6006 u4 4),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3199,(R Z7041 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u76 Z601 76),Z4512,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1465,(R Z5436 u106 106),Z1465,Z1465⟩,⟨(R (R Z2593 u82 82) u98 98),Z6234,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3326,(R (R Z7224 u52 52) u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z747 79),Z4728,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5606,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2821 63),Z6627,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3619,(R Z7575 u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4016,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5067 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2108 u33 33),Z5830,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z3071,(R (R Z6878 u4 4) u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),Z4346,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1338 u82 82),(R Z5232 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u112 Z2377 112),(R Z6066 u35 35),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3224,Z7070,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z647 79),Z4552,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1504,Z5512,Z1504,Z1504⟩,⟨(R Z2694 u100 100),Z6318,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3455,Z7294,Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4769 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1892 u33 33),(R Z5656 u106 106),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2886,(R Z6687 u44 44),Z2886,Z2886⟩,⟨Z3708,(R (R Z7657 u35 35) u52 52),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4146,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1257,Z5116,Z1257,Z1257⟩,⟨Z2205,Z5856,Z2205,Z2205⟩,⟨Z3112,Z6924,Z3112,Z3112⟩⟩,⟨⟨Z478,Z4404,Z478,Z478⟩,⟨Z1381,(R Z5257 u84 84),Z1381,Z1381⟩,⟨(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),Z6118,(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112)⟩,⟨(R u127 Z3249 127),(R Z7119 u35 35),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z691,Z4638,Z691,Z691⟩,⟨Z1532,Z5540,Z1532,Z1532⟩,⟨(R u113 Z2738 113),Z6442,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3515,Z7332,Z3515,Z3515⟩⟩,⟨⟨Z941,(R Z4819 u106 106),Z941,Z941⟩,⟨(R u40 Z1928 40),Z5719,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2946 113),(R Z6727 u4 4),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3774,(R Z7686 u52 52),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,(R (R Z7795 u35 35) u52 52),(R u65 Z27 65)⟩,⟨(R u86 Z1051 86),Z4873,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z1973 u98 98) u104 104),Z5751,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2995,(R (R Z6790 u4 4) u52 52),Z2995,Z2995⟩⟩,⟨⟨(R u86 Z290 86),(R Z4204 u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1294,Z5159,Z1294,Z1294⟩,⟨Z2300,Z5951,Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z7014,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4468,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1424,(R Z5300 u84 84),Z1424,Z1424⟩,⟨(R u113 Z2538 113),(R (R Z6198 u35 35) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3295 127),(R Z7175 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z721 u80 80),Z4686,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5579,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2793,(R Z6587 u35 35),Z2793,Z2793⟩,⟨Z3591,(R Z7396 u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3946 u106 106),(R (R Z7846 u44 44) u52 52),(R u65 Z66 65)⟩,⟨Z1129,Z4892,Z1129,Z1129⟩,⟨(R u40 (R u36 Z2036 36) 40),Z5814,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u63 Z3025 63),(R Z6838 u4 4),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4314,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1315,Z5182,Z1315,Z1315⟩,⟨Z2353,(R (R Z6019 u4 4) u52 52),Z2353,Z2353⟩,⟨Z3208,(R (R Z7050 u52 52) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u76 Z611 76),Z4524,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1479,(R Z5457 u106 106),Z1479,Z1479⟩,⟨(R u113 Z2621 113),Z6262,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3376,(R (R Z7235 u52 52) u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z752 79),Z4753,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 (R u34 Z1727 34) 36),Z5623,(R u36 (R u34 Z1727 34) 36),(R u36 (R u34 Z1727 34) 36)⟩,⟨(R u127 Z2834 127),(R Z6662 u52 52),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3637,Z7587,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4040,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5072 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2133 u106 106),Z5837,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z6884 u82 82),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u1 Z426 1),Z4358,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,(R Z5236 u84 84),Z1343,Z1343⟩,⟨(R u112 Z2389 112),(R Z6082 u44 44),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3228,(R Z7102 u44 44),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z658 79),Z4600,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1512,Z5520,Z1512,Z1512⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6338 u52 52),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3464,Z7301,Z3464,Z3464⟩⟩,⟨⟨(R Z887 u22 22),(R Z4773 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1897 u33 33),Z5677,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u88 Z2898 88),Z6698,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3722,(R Z7673 u44 44),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z247,Z4158,Z247,Z247⟩,⟨Z1265,Z5125,Z1265,Z1265⟩,⟨Z2217,Z5866,Z2217,Z2217⟩,⟨Z3117,Z6931,Z3117,Z3117⟩⟩,⟨⟨(R Z483 u12 12),Z4422,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1390,(R Z5265 u84 84),Z1390,Z1390⟩,⟨(R u49 Z2515 49),Z6138,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),(R Z7139 u35 35),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z695,Z4646,Z695,Z695⟩,⟨(R u86 Z1537 86),Z5553,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u113 Z2745 113),Z6470,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3524,Z7342,Z3524,Z3524⟩⟩,⟨⟨(R Z965 u84 84),Z4824,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1932,Z5724,Z1932,Z1932⟩,⟨(R u113 Z2955 113),(R Z6736 u4 4),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3817,(R Z7709 u52 52),Z3817,Z3817⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30104 ok30104)
