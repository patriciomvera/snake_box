import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s40264 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 6567806579146423091212) (lf 57349)) (node (lf 6509830169) (lf 102264245534736) (lf 6509830169) (lf 6509830169)) (node (lf 113812943986823) (lf 131953878499386) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250187) (lf 1004403883113906214) (lf 16846250187) (lf 16846250187))) (node (node (lf 110511187370117) (lf 3178841) (lf 8707628896098669903892) (lf 110511187370117)) (node (lf 4093992973) (lf 837753098675372056) (lf 4093992973) (lf 4093992973)) (node (lf 16040714383) (lf 1117024662405972080) (lf 16040714383) (lf 16040714383)) (node (lf 16443662547) (lf 1062954527366152242) (lf 16443662547) (lf 16443662547))) (node (node (lf 10805715085) (lf 837759150552727568) (lf 6936804527508742930474) (lf 10805715085)) (node (lf 1499191) (lf 9150404811357684154414) (lf 1499191) (lf 1499191)) (node (lf 138003542139083) (lf 122610311200831) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 1098986069003329604) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959644179) (lf 117661167280214) (lf 8707908139066776682552) (lf 3959644179)) (node (lf 35738222026805) (lf 123158724870196) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258181) (lf 882810539720867852) (lf 7047258181) (lf 7047258181)) (node (lf 1958111) (lf 8117197971152999383048) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335435) (lf 3522871) (lf 9002812825677532119052) (lf 1335435)) (node (lf 1466531) (lf 7896134284241535614992) (lf 1466531) (lf 1466531)) (node (lf 15638012101) (lf 1080969471202000960) (lf 15638012101) (lf 15638012101)) (node (lf 131957302051044) (lf 1062972118746890278) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624254603) (lf 3473761) (lf 9002839851673342902292) (lf 13624254603)) (node (lf 11745419407) (lf 13423018008) (lf 11745419407) (lf 11745419407)) (node (lf 131956429357200) (lf 1117010363385823308) (lf 131956429357200) (lf 131956429357200)) (node (lf 139104933028083) (lf 1044940129259290680) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161240211) (lf 109962102767640) (lf 8707746001783609655338) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 927837185985052718) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567305453124927564) (lf 1004400582565707784) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 114852675792889672658419804) (lf 1099000917913403462) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14832328845) (lf 1008919577168183374) (lf 8707854098070271393852) (lf 14832328845)) (node (lf 516155) (lf 16912449588) (lf 516155) (lf 516155)) (node (lf 7449944167) (lf 1044912086343999500) (lf 7449944167) (lf 7449944167)) (node (lf 17249050865) (lf 6936777487219280986120) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 7305793435686459179020) (lf 10000343173)) (node (lf 15503515783) (lf 6715398552731947221016) (lf 15503515783) (lf 15503515783)) (node (lf 120410416439435) (lf 9298140903429819285568) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 945860936517435434) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 3375473) (lf 8707773011286746021908) (lf 1171471)) (node (lf 32439284441139) (lf 9150512885654113337368) (lf 32439284441139) (lf 32439284441139)) (node (lf 5839151175) (lf 8855401038958056620110) (lf 5839151175) (lf 5839151175)) (node (lf 16577880279) (lf 945859282216828988) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893331) (lf 864791194952532022) (lf 8117414167024857743410) (lf 10268893331)) (node (lf 11511308769138242404376) (lf 8265105211006091182126) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1827031) (lf 945860934235734024) (lf 1827031) (lf 1827031)) (node (lf 141304224653501) (lf 1044950569250971730) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 990895282450497676) (lf 1135030262339436640) (lf 9003074065242245660740) (lf 990895282450497676)) (node (lf 17248559293) (lf 13423263798) (lf 17248559293) (lf 17248559293)) (node (lf 66528037642341) (lf 860288693830090772) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326211) (lf 8707709954294892953608) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 8707809035685718540300) (lf 11208417415)) (node (lf 7181033515) (lf 10200973336) (lf 7181033515) (lf 7181033515)) (node (lf 59929625468941) (lf 1008919579651211342) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194345) (lf 846774592856358962) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892706439) (lf 3187075) (lf 6936804525309719674918) (lf 13892706439)) (node (lf 3825639475) (lf 9150593950447406153752) (lf 3825639475) (lf 3825639475)) (node (lf 8120967193) (lf 136354475212896) (lf 8120967193) (lf 8120967193)) (node (lf 136905775456441) (lf 1004411581708681284) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3825410069) (lf 105564055633984) (lf 7453331383668640809016) (lf 3825410069)) (node (lf 94905178124558541550665754) (lf 1008908577555300404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 1004384090159480844) (lf 1925349) (lf 1925349)) (node (lf 1007711) (lf 1062977068226936936) (lf 1007711) (lf 1007711))) (node (node (lf 1319055) (lf 900815592649768976) (lf 1319055) (lf 1319055)) (node (lf 1459221259480481796) (lf 9150666024534118629430) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712081641) (lf 1004418175557320724) (lf 16712081641) (lf 16712081641)) (node (lf 3178773) (lf 6936642381429482881036) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155655) (lf 3408175) (lf 7305676342096147333132) (lf 155655)) (node (lf 1319065) (lf 9150449830861283524624) (lf 1319065) (lf 1319065)) (node (lf 118211393151111) (lf 109964048302144) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 882796792805621798) (lf 1941613) (lf 1941613))) (node (node (lf 13490069641) (lf 3342681) (lf 7231925398996240449556) (lf 13490069641)) (node (lf 892989) (lf 9297996766251510611992) (lf 892989) (lf 892989)) (node (lf 16174932169) (lf 981897974504865868) (lf 16174932169) (lf 16174932169)) (node (lf 16846315731) (lf 1099000916571226162) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 927831143100301328) (lf 7748461266753439596586) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 105564793733166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407790235) (lf 630578720997998600) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980598971) (lf 1004413780866187334) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269899) (lf 131954818441328) (lf 8117450201319434911804) (lf 1269899)) (node (lf 68723570860085) (lf 117653516156980) (lf 68723570860085) (lf 68723570860085)) (node (lf 893029) (lf 891789698409218060) (lf 893029) (lf 893029)) (node (lf 2105473) (lf 6272559592575707807752) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1089541) (lf 3391803) (lf 7453313345080875483148) (lf 1089541)) (node (lf 1368103) (lf 117657408552976) (lf 1368103) (lf 1368103)) (node (lf 1044945627757707400) (lf 7896134310629814681664) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 1004400584847409194) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3162467) (lf 7748479269057321205780) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 1080973871933161496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512453668972421186) (lf 1117015860944044108) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 138555110105330) (lf 1062972119954849848) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1243006692703223812) (lf 1134996726496591896) (lf 8560280135584721895466) (lf 1243006692703223812)) (node (lf 1515577) (lf 1116988373153185838) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 860290892048072712) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852565098911132447113276) (lf 1004423676739420234) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14832378005) (lf 14631067738) (lf 7453376426261984362564) (lf 14832378005)) (node (lf 1564859) (lf 1135030259721961524) (lf 1564859) (lf 1564859)) (node (lf 16040927463) (lf 1062972117002059788) (lf 16040927463) (lf 16040927463)) (node (lf 17249018081) (lf 8707664918298619166728) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 8560172032700990390284) (lf 13221666949)) (node (lf 1908903) (lf 7600842268271616311320) (lf 1908903) (lf 1908903)) (node (lf 1053955576127045770) (lf 9298239982621621616704) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974385) (lf 1044940128319766570) (lf 1974385) (lf 1974385))) (node (node (lf 5301739535) (lf 3482023) (lf 9003001981259928535060) (lf 5301739535)) (node (lf 63225878470707) (lf 123155503644696) (lf 63225878470707) (lf 63225878470707)) (node (lf 103367511432038389123694614) (lf 9150593980134220103758) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577650871) (lf 1044940129527726140) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 1008906383028650038) (lf 8117450195821876772914) (lf 12282159251)) (node (lf 12416639129) (lf 864791188308672564) (lf 12416639129) (lf 12416639129)) (node (lf 12987084341976450695200) (lf 1004423672310235144) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139104664395965) (lf 1098993770618060882) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270351) (lf 6420151563962208682000) (lf 9003074066341757288518) (lf 270351)) (node (lf 565315) (lf 963870381587398710) (lf 565315) (lf 565315)) (node (lf 1621361843598311524) (lf 1004406080929234964) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3227913) (lf 8707745983091911983112) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3408207) (lf 9003001976861882023948) (lf 1122313)) (node (lf 102816082649227) (lf 1080947480969248792) (lf 102816082649227) (lf 102816082649227)) (node (lf 12249124504285601103884) (lf 15034024032) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 17248952557) (lf 1004410480989077554) (lf 17248952557) (lf 17248952557))) (node (node (lf 9346855575561) (lf 3416479) (lf 8707709970787567370278) (lf 9346855575561)) (node (lf 3557187605) (lf 9298275989428408090648) (lf 3557187605) (lf 3557187605)) (node (lf 1549304248956272664) (lf 138555109113976) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 141303956185273) (lf 945863686705791044) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101715094462613) (lf 13087801408) (lf 8707709980683172020280) (lf 101715094462613)) (node (lf 138001394393267) (lf 105558217064500) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925351) (lf 860280996711710732) (lf 1925351) (lf 1925351)) (node (lf 2105595) (lf 1099005860212703327) (lf 2105595) (lf 2105595))) (node (node (lf 1269903) (lf 9150368766067990708240) (lf 1269903) (lf 1269903)) (node (lf 1026930679425286276) (lf 9298023806540972556346) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925227) (lf 1044940126843371540) (lf 1925227) (lf 1925227)) (node (lf 3326229) (lf 8707529812508821061644) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3522863) (lf 8707628891700623392780) (lf 1138821)) (node (lf 10805780625) (lf 981894679593959440) (lf 10805780625) (lf 10805780625)) (node (lf 8486466154191170060422) (lf 1008916280579457088) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389533805) (lf 1004413778718703654) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885787659) (lf 3178845) (lf 9002812830075578630164) (lf 2885787659)) (node (lf 1433647) (lf 105563317338136) (lf 1433647) (lf 1433647)) (node (lf 16175079625) (lf 14362001484) (lf 16175079625) (lf 16175079625)) (node (lf 68727597867123) (lf 882806688410271800) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570453523) (lf 1008895936393117712) (lf 9002839863767970807850) (lf 5570453523)) (node (lf 135802102669491) (lf 9298023799943902789678) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 1004384089891045384) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 1044943978019749958) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 622659) (lf 8560181066288524214332) (lf 14698111123)) (node (lf 8389140541) (lf 13825065012) (lf 8389140541) (lf 8389140541)) (node (lf 15906709733) (lf 1004413776973873164) (lf 15906709733) (lf 15906709733)) (node (lf 8658067521) (lf 8707529810309797806088) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 8707691942095406694412) (lf 4630585349)) (node (lf 1324114369164197927) (lf 136349106503696) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 43435877294091) (lf 119859653066816) (lf 43435877294091) (lf 43435877294091)) (node (lf 7584210991) (lf 882810541734133802) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140957195) (lf 3342691) (lf 9002857866071852417044) (lf 1140957195)) (node (lf 16174817455) (lf 963853888912982040) (lf 16174817455) (lf 16174817455)) (node (lf 102158438020456222074355730) (lf 117661569302606) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 882810542942093372) (lf 2023543) (lf 2023543))) (node (node (lf 1243022086067363844) (lf 102265520603188) (lf 9003074050948594499626) (lf 1243022086067363844)) (node (lf 35737953558553) (lf 9150512897748741242926) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553499295962) (lf 882780300131205128) (lf 138553499295962) (lf 138553499295962)) (node (lf 139105067245757) (lf 1062960575552520266) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12684796045) (lf 16107724912) (lf 8560199085085080240196) (lf 12684796045)) (node (lf 11806208975238779568160) (lf 864791189114060854) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 860278798225293332) (lf 16040911047) (lf 16040911047)) (node (lf 17248821441) (lf 7453313342881852227592) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 8560181039900245147660) (lf 4764803079)) (node (lf 1515657) (lf 8264925054926368129048) (lf 1515657) (lf 1515657)) (node (lf 59928551710789) (lf 119860189937740) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161132323242088) (lf 1062942977796333610) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301985295) (lf 3195253) (lf 6789167522324991524902) (lf 5301985295)) (node (lf 11289920815357093109778) (lf 8043744270026546003992) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1108007568553951430) (lf 131955757547606) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131113) (lf 1062954528037240892) (lf 8121131113) (lf 8121131113))) (node (node (lf 14429905047) (lf 864793393975787578) (lf 9002920932959310135346) (lf 14429905047)) (node (lf 16711688377) (lf 981884780365135924) (lf 16711688377) (lf 16711688377)) (node (lf 843877) (lf 1062954524547579912) (lf 843877) (lf 843877)) (node (lf 9445872513900345000124) (lf 1044956066809110620) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 778267) (lf 900803498021683216) (lf 8707908148962381332554) (lf 778267)) (node (lf 1614019) (lf 1135007169977614390) (lf 1614019) (lf 1614019)) (node (lf 136904835915977) (lf 891817739512496148) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244301) (lf 8707809033486695284744) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188963496839159814) (lf 3162451) (lf 6567788569145960087572) (lf 1188963496839159814)) (node (lf 837765199679471754) (lf 900819991233216536) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322920488879339945998) (lf 981902379933450326) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974505) (lf 909824987639660594) (lf 1974505) (lf 1974505))) (node (node (lf 1224996691971784712) (lf 3359103) (lf 8707755006783841157158) (lf 1224996691971784712)) (node (lf 3825639445) (lf 927837185984856110) (lf 3825639445) (lf 3825639445)) (node (lf 67626206978123) (lf 9298167937122211463254) (lf 67626206978123) (lf 67626206978123)) (node (lf 1121531563521933496) (lf 1004423676336767044) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 101715094446217) (lf 1080969474624847936) (lf 8707746009480191049784) (lf 101715094446217)) (node (lf 138001260109995) (lf 1080969471201902644) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 801717705861644300) (lf 1925315) (lf 1925315)) (node (lf 2105535) (lf 1099008066416705644) (lf 2105535) (lf 2105535))) (node (node (lf 1564823) (lf 864770297587728400) (lf 1564823) (lf 1564823)) (node (lf 47834057990151) (lf 1117002671233892410) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255266891) (lf 1062930883168428052) (lf 8255266891) (lf 8255266891)) (node (lf 3178789) (lf 6789149493632830849036) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 7231925394598193938444) (lf 1138823)) (node (lf 15100813457) (lf 927820693310636048) (lf 15100813457) (lf 15100813457)) (node (lf 110514274869385) (lf 927847081589702720) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091627) (lf 1044940128051331110) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5033517067) (lf 3318163) (lf 7453313349478921994260) (lf 5033517067)) (node (lf 11142328850567594819598) (lf 9150449835259330035736) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123159128375440) (lf 16643981388) (lf 123159128375440) (lf 123159128375440)) (node (lf 13724936103172250681396) (lf 909828286174543928) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14161191059) (lf 783709902542848024) (lf 8560136020396645777450) (lf 14161191059)) (node (lf 135801968418983) (lf 963880283097710638) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 860280996443275272) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889361469) (lf 1062958370959122502) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10403094669) (lf 131952334995532) (lf 8707773033276978577468) (lf 10403094669)) (node (lf 16980091067) (lf 14630469684) (lf 16980091067) (lf 16980091067)) (node (lf 15906676933) (lf 990896930777956364) (lf 15906676933) (lf 15906676933)) (node (lf 8657969249) (lf 6789167505832317108232) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 172037) (lf 3506497) (lf 8117414146134136815628) (lf 172037)) (node (lf 11745419399) (lf 8265123208911926280208) (lf 11745419399) (lf 11745419399)) (node (lf 99740291179273090748661770) (lf 138551351017536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194319) (lf 1004411579963850794) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887797105876965343236) (lf 3309929) (lf 9002893894868871446548) (lf 9887797105876965343236)) (node (lf 1974417) (lf 1134990677303197720) (lf 1974417) (lf 1974417)) (node (lf 1089988771729391762) (lf 136353267253326) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130803) (lf 891816086688284732) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237015) (lf 123156241842228) (lf 8707691962986127622194) (lf 1237015)) (node (lf 66524816023605) (lf 123156980039726) (lf 66524816023605) (lf 66524816023605)) (node (lf 778327) (lf 1004411577682149384) (lf 778327) (lf 778327)) (node (lf 141304224719085) (lf 1099000918181838922) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 846764701211852940) (lf 1008923975214694486) (lf 8560280149878373056580) (lf 846764701211852940)) (node (lf 11806492703664705568800) (lf 8855301946572114755638) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 1004396185324437524) (lf 15503777959) (lf 15503777959)) (node (lf 3195139) (lf 7231970428395444469768) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3195211) (lf 8560199054298754662412) (lf 11208302727)) (node (lf 127555698213000) (lf 837753097467363352) (lf 127555698213000) (lf 127555698213000)) (node (lf 59928551710733) (lf 138551887888460) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200706664) (lf 1099000916034355242) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13892722831) (lf 3252619) (lf 6789203551122010554406) (lf 13892722831)) (node (lf 1089973376620322978) (lf 8265123213309972791320) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798001593970114710) (lf 131956025983066) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121032761) (lf 1098981670956818492) (lf 8121032761) (lf 8121032761))) (node (node (lf 1677910037) (lf 1080966176089964602) (lf 9003056040948131495986) (lf 1677910037)) (node (lf 1531963) (lf 1135007169977434164) (lf 1531963) (lf 1531963)) (node (lf 843843) (lf 1098953083654496264) (lf 843843) (lf 843843)) (node (lf 1056891) (lf 1062972122370768988) (lf 1056891) (lf 1056891))) (node (node (lf 778255) (lf 8264825971336519286800) (lf 8707908158857985982556) (lf 778255)) (node (lf 1613893) (lf 123157516910646) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 909808494965243924) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440913) (lf 6124985642184786214924) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10268778631) (lf 3293523) (lf 9002758786880050085908) (lf 10268778631)) (node (lf 8633913991695749628042) (lf 8264961083723387158552) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714443) (lf 1008926176720978010) (lf 16040714443) (lf 16040714443)) (node (lf 7852679219) (lf 1004423675128807474) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956873) (lf 3539327) (lf 6789203553321033809962) (lf 9731956873)) (node (lf 7852236853) (lf 1135002771930906670) (lf 7852236853) (lf 7852236853)) (node (lf 104576584825608357357895706) (lf 9150666047623862812768) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615731) (lf 1062957277017636932) (lf 8389615731) (lf 8389615731))) (node (node (lf 828746454143238280) (lf 13422395459) (lf 8707773031077955321912) (lf 828746454143238280)) (node (lf 9224227824150620029082) (lf 113263120072756) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 1004403881369075724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056383) (lf 6789032397843495747592) (lf 2056383) (lf 2056383))) (node (node (lf 8191210140627507527822) (lf 1080943082922737680) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504384708614) (lf 1135009369000869946) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726091) (lf 1004396186532397094) (lf 15906726091) (lf 15906726091)) (node (lf 3326245) (lf 7748380185467472363532) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3391789) (lf 6789167508031340363788) (lf 90117)) (node (lf 4362346513) (lf 900825488254566416) (lf 4362346513) (lf 4362346513)) (node (lf 127008023060679) (lf 136351925076026) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250155) (lf 860290894061338662) (lf 16846250155) (lf 16846250155))) (node (node (lf 13490004101) (lf 3211609) (lf 9002776801278559600660) (lf 13490004101)) (node (lf 7315365931) (lf 102264782405656) (lf 7315365931) (lf 7315365931)) (node (lf 131405532717255) (lf 1135043458961997944) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 1062947375842844722) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187981) (lf 864780748316999696) (lf 7231952432688632627242) (lf 1187981)) (node (lf 31339772796967) (lf 7600896323561772761134) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733373595) (lf 127558314950719) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 1099000917779185732) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107127827) (lf 117661167542358) (lf 9003056044246666379320) (lf 6107127827)) (node (lf 4362575931) (lf 131954818023476) (lf 4362575931) (lf 4362575931)) (node (lf 860261) (lf 882782499154460684) (lf 860261) (lf 860261)) (node (lf 1958079) (lf 8559919828922833928200) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597579) (lf 3277113) (lf 6936804511016068513804) (lf 1597579)) (node (lf 434181) (lf 8265069165716397735952) (lf 434181) (lf 434181)) (node (lf 13490495625) (lf 1116998268757835840) (lf 13490495625) (lf 13490495625)) (node (lf 138554573168874) (lf 1098983323579875366) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11476787339) (lf 3490145) (lf 7231970434992514236436) (lf 11476787339)) (node (lf 16040452263) (lf 963880281621315608) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 1135024762163740748) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 1044957721445335096) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161436819) (lf 13087473688) (lf 8707755008982864412714) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 11677564974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846489067610) (lf 860288693024784392) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 114852675792889672658419772) (lf 1004418179181199434) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14832607387) (lf 1080977171206242382) (lf 8707908141265799938108) (lf 14832607387)) (node (lf 516151) (lf 1008923970718318644) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 1044957718492545036) (lf 7047274567) (lf 7047274567)) (node (lf 17249050849) (lf 7231925392399170682888) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 7453367388276404027404) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 7084333434206809341976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509461643) (lf 9150593972437638709312) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911023) (lf 1004418177033715754) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973579) (lf 3408241) (lf 9002920916466635718676) (lf 1140973579)) (node (lf 30240126951443) (lf 9298086838244058185752) (lf 30240126951443) (lf 30240126951443)) (node (lf 7986667603) (lf 8265123242996786741326) (lf 7986667603) (lf 7986667603)) (node (lf 16577880247) (lf 1004418178241675324) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893319) (lf 12215148598) (lf 8560136024794692288562) (lf 10268893319)) (node (lf 12953526455) (lf 9150548926545760272430) (lf 12953526455) (lf 12953526455)) (node (lf 1827023) (lf 945830694914506760) (lf 1827023) (lf 1827023)) (node (lf 141304224522429) (lf 1044957723190165586) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 990895282853150860) (lf 1117024659922944112) (lf 8560199086184591867974) (lf 990895282853150860)) (node (lf 12953526433) (lf 1008916279908368438) (lf 12953526433) (lf 12953526433)) (node (lf 13282196226605860044900) (lf 828743701672427540) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3350935) (lf 9002857859474782650376) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3457357) (lf 9002956940865608237068) (lf 13355901063)) (node (lf 32438747488267) (lf 963853888912785432) (lf 32438747488267) (lf 32438747488267)) (node (lf 12249124504285601153092) (lf 1117005970708299854) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1974511) (lf 1004406082942500914) (lf 1974511) (lf 1974511))) (node (node (lf 13892968591) (lf 3219847) (lf 8707691956389057855526) (lf 13892968591)) (node (lf 31339638579221) (lf 9298167903037351002136) (lf 31339638579221) (lf 31339638579221)) (node (lf 189124053827670) (lf 138553498501216) (lf 189124053827670) (lf 189124053827670)) (node (lf 141303956283625) (lf 909834889686761540) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 2214797321) (lf 107215269232704) (lf 7748479288848530505784) (lf 2214797321)) (node (lf 94905178124558541550600218) (lf 1080966172666970164) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 860278797688422412) (lf 1990885) (lf 1990885)) (node (lf 974959) (lf 1062977062656868447) (lf 974959) (lf 974959))) (node (node (lf 1564833) (lf 783705505100316688) (lf 1564833) (lf 1564833)) (node (lf 11953940561512599404548) (lf 864793388137316410) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175145161) (lf 990896931314827284) (lf 16175145161) (lf 16175145161)) (node (lf 3195157) (lf 7231790286609372577804) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3440943) (lf 7453250294686092181516) (lf 155659)) (node (lf 1319057) (lf 109960827076624) (lf 1319057) (lf 1319057)) (node (lf 8486466157489772093634) (lf 13423345728) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584194667) (lf 1004410480183771174) (lf 7584194667) (lf 7584194667))) (node (node (lf 13490135177) (lf 3359067) (lf 7305712375291212873748) (lf 13490135177)) (node (lf 892941) (lf 900825488791437336) (lf 892941) (lf 892941)) (node (lf 13893181585) (lf 1008919572671742028) (lf 13893181585) (lf 13893181585)) (node (lf 16846315699) (lf 860290895269298232) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 10939924496) (lf 8117396148228301717546) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 8043645202929371578414) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 1004379691844468744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 945864779774967878) (lf 16846315739) (lf 16846315739))) (node (node (lf 1532059) (lf 136352864600131) (lf 8560172059089269456956) (lf 1532059)) (node (lf 8389107771) (lf 123151745384500) (lf 8389107771) (lf 8389107771)) (node (lf 7852564549) (lf 1004411577950584844) (lf 7852564549) (lf 7852564549)) (node (lf 8658067577) (lf 6567707497755597504520) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 872488965) (lf 3440955) (lf 7748461250260765179916) (lf 872488965)) (node (lf 30239724199943) (lf 119856431841296) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663051) (lf 9150512907644345892928) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 860288695306485802) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624500363) (lf 3195235) (lf 8117414150532183326740) (lf 13624500363)) (node (lf 1581231) (lf 1117002668952191000) (lf 1581231) (lf 1581231)) (node (lf 12470404365078690807826) (lf 1135030259721961548) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136355885498596) (lf 1098983324787834936) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1243022086067363858) (lf 11678277678) (lf 8707854088174666743850) (lf 1243022086067363858)) (node (lf 35737953558581) (lf 113261375242286) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305051) (lf 846751503112175624) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792886373586534460) (lf 1044946177043005514) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12684894349) (lf 14631329882) (lf 8707755023276515573828) (lf 12684894349)) (node (lf 1564855) (lf 1135039055815114804) (lf 1564855) (lf 1564855)) (node (lf 16577798375) (lf 1098983321835044876) (lf 16577798375) (lf 16577798375)) (node (lf 17249018049) (lf 9002812823478508863496) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 882786900221427845) (lf 3162439) (lf 8707745985290935238668) (lf 882786900221427845)) (node (lf 12416508041) (lf 95667712540696) (lf 12416508041) (lf 12416508041)) (node (lf 1053962173196812426) (lf 113263120072780) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856946281) (lf 1044928579018416170) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301723147) (lf 3506545) (lf 8707908119275567382548) (lf 5301723147)) (node (lf 63225878437907) (lf 131951596797976) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116164807) (lf 9298167932724164952142) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 1044938474623066172) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 1080963977066709046) (lf 8707746006181656166450) (lf 14429642899)) (node (lf 16711622839) (lf 109963377033268) (lf 16711622839) (lf 16711622839)) (node (lf 17248821469) (lf 1044940126038065160) (lf 17248821469) (lf 17248821469)) (node (lf 139104127525053) (lf 1098993765584724050) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 778273) (lf 684626311687372816) (lf 8707809069770579001418) (lf 778273)) (node (lf 581699) (lf 1008906378532192310) (lf 581699) (lf 581699)) (node (lf 1621361844068098150) (lf 882810540257738772) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3260681) (lf 8707754990291166740488) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9739988966106397196292) (lf 3457359) (lf 8707908114877520871436) (lf 9739988966106397196292)) (node (lf 129205167055019) (lf 1116976278525083672) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 16107765872) (lf 1695823) (lf 1695823)) (node (lf 17248952557) (lf 891817741525762098) (lf 17248952557) (lf 17248952557))) (node (node (lf 10035172900632860393480) (lf 3473789) (lf 9002857875967457067046) (lf 10035172900632860393480)) (node (lf 7852171315) (lf 864786790262145070) (lf 7852171315) (lf 7852171315)) (node (lf 1794139) (lf 8265123247394833252438) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 945863680263340100) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 101715094462601) (lf 963875884313002048) (lf 9002857885863061717048) (lf 101715094462601)) (node (lf 103916399583387) (lf 12885426228) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990887) (lf 765688908842614796) (lf 1990887) (lf 1990887)) (node (lf 2105591) (lf 1099005867393450088) (lf 2105591) (lf 2105591))) (node (node (lf 1564827) (lf 9297942718657935556624) (lf 1564827) (lf 1564827)) (node (lf 1026930679425286276) (lf 109963645648954) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742795) (lf 1044916484390510612) (lf 7315742795) (lf 7315742795)) (node (lf 3359007) (lf 9002677717688710758412) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 9002776796880513089548) (lf 1204357)) (node (lf 12953329817) (lf 1008916277358231568) (lf 12953329817) (lf 12953329817)) (node (lf 8486466157489704943750) (lf 1080973874617516096) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194637) (lf 945860936248999974) (lf 7584194637) (lf 7584194637))) (node (node (lf 5033271307) (lf 3244381) (lf 6936804515414115024916) (lf 5033271307)) (node (lf 11142112669538808283150) (lf 7896071238244798824472) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15101141137) (lf 14630469708) (lf 15101141137) (lf 15101141137)) (node (lf 68727329415221) (lf 1004410481391730744) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10134659219) (lf 1080953530431176720) (lf 7231970447087142141994) (lf 10134659219)) (node (lf 135802102669479) (lf 109962840342574) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 860278797419986952) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 1044943972181205062) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 1597516) (lf 8707755018878469062716) (lf 12550627467)) (node (lf 8389107765) (lf 1008919572671742004) (lf 8389107765) (lf 8389107765)) (node (lf 16443580645) (lf 945860934504169484) (lf 16443580645) (lf 16443580645)) (node (lf 8658034801) (lf 9002677715489687502856) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 9002839847275296391180) (lf 1409392645)) (node (lf 1324114368627269638) (lf 138548129792016) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 58829979639883) (lf 123158187999296) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449731119) (lf 882798991828877354) (lf 7449731119) (lf 7449731119))) (node (node (lf 42332338626571) (lf 3178857) (lf 7453367392674450538516) (lf 42332338626571)) (node (lf 16174669969) (lf 1008889885857775640) (lf 16174669969) (lf 16174669969)) (node (lf 133605361377491) (lf 119860592590926) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 882808887433527356) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876947) (lf 105564055535668) (lf 6936804531906789441586) (lf 10268876947)) (node (lf 66524816023607) (lf 9298086850338686091310) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 1004410478170505224) (lf 1826911) (lf 1826911)) (node (lf 139105067180253) (lf 1062960569982378058) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14832279693) (lf 16644595832) (lf 8707773037675025088580) (lf 14832279693)) (node (lf 11806492703664705601592) (lf 7600923349557583544374) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911015) (lf 747678908379611156) (lf 16040911015) (lf 16040911015)) (node (lf 9482761497348356702400) (lf 8117396129536604045320) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 8707754992490189996044) (lf 4765048839)) (node (lf 1908921) (lf 9150368770466037219352) (lf 1908921) (lf 1908921)) (node (lf 42336231399437) (lf 123158724870220) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792662171752) (lf 1062972119015325738) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956875) (lf 3277173) (lf 6936741474914936373286) (lf 9731956875)) (node (lf 102816619585683) (lf 8265105198911463276568) (lf 102816619585683) (lf 102816619585683)) (node (lf 999917328870719638) (lf 136353804124246) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306077753) (lf 1062952873400983612) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7896026202252887867526) (lf 102265520750650) (lf 8707854092572713254962) (lf 7896026202252887867526)) (node (lf 136902151184537) (lf 1008906378532012084) (lf 136902151184537) (lf 136902151184537)) (node (lf 942181) (lf 1062924286098661384) (lf 942181) (lf 942181)) (node (lf 9445872513899808129212) (lf 1044957723861254236) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 188431) (lf 7600743184681767469072) (lf 9003056054142271029322) (lf 188431)) (node (lf 1630403) (lf 9150512902146787754038) (lf 1630403) (lf 1630403)) (node (lf 16712016103) (lf 891794096455729172) (lf 16712016103) (lf 16712016103)) (node (lf 3326221) (lf 8707854069482969071624) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188963496839159812) (lf 3195219) (lf 6789149498030877360148) (lf 1188963496839159812)) (node (lf 1053944579064422562) (lf 819738700165857304) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12322920488879339913230) (lf 1008923977697722454) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2105585) (lf 1004413779524010034) (lf 2105585) (lf 2105585))) (node (node (lf 1224996691971768328) (lf 3383707) (lf 8707773021182350671910) (lf 1224996691971768328)) (node (lf 7852204085) (lf 11677368366) (lf 7852204085) (lf 7852204085)) (node (lf 51133398212635) (lf 9150666042126304673878) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315186360) (lf 1044942878508122180) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6789122479188201341064) (lf 1116998271643877440) (lf 8707755016679445807160) (lf 6789122479188201341064)) (node (lf 138001260109979) (lf 1116998268757737524) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925283) (lf 1004400582834143244) (lf 1925283) (lf 1925283)) (node (lf 2056439) (lf 5460866824533992112136) (lf 2056439) (lf 2056439))) (node (node (lf 1826967) (lf 9664102416) (lf 1826967) (lf 1826967)) (node (lf 12027736550504854511682) (lf 12482871354) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 1062972117538930708) (lf 7181262891) (lf 7181262891)) (node (lf 3195173) (lf 6936723446222775697420) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 8117369110137863028748) (lf 1204359)) (node (lf 15101075617) (lf 9664299024) (lf 15101075617) (lf 15101075617)) (node (lf 15638012103) (lf 12885524544) (lf 15638012103) (lf 15638012103)) (node (lf 139104396091621) (lf 1044926379995160614) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9597722763) (lf 3375457) (lf 8117396136133673811988) (lf 9597722763)) (node (lf 11745452199) (lf 9298023787849274884120) (lf 11745452199) (lf 11745452199)) (node (lf 131955221397648) (lf 16912449612) (lf 131955221397648) (lf 131955221397648)) (node (lf 13724918087124272316468) (lf 1004418177973239864) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12013723795) (lf 89620398637080) (lf 8707709972986590625834) (lf 12013723795)) (node (lf 135801968418967) (lf 1008916279371497518) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725718605901) (lf 765686709819359240) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329366109) (lf 1062972120894373958) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12684845205) (lf 138549404860492) (lf 9002920938456868274236) (lf 12684845205)) (node (lf 16980123837) (lf 15033172020) (lf 16980123837) (lf 16980123837)) (node (lf 16443547845) (lf 990868890211549196) (lf 16443547845) (lf 16443547845)) (node (lf 8657969217) (lf 6936741458422261956616) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 8560136003903971360780) (lf 4630683653)) (node (lf 15503581351) (lf 9150593946049359642640) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233316286277107722) (lf 8265105220901695832128) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194287) (lf 909832139498405930) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940491) (lf 3342697) (lf 9002902902068126203924) (lf 9731940491)) (node (lf 16174817425) (lf 113259898847256) (lf 16174817425) (lf 16174817425)) (node (lf 1089990970752647314) (lf 138552290541646) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130791) (lf 1004411581171810364) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691192343) (lf 131952334995508) (lf 9002839868166017318962) (lf 3691192343)) (node (lf 66524279119897) (lf 131953073193006) (lf 66524279119897) (lf 66524279119897)) (node (lf 778319) (lf 909832137216704520) (lf 778319) (lf 778319)) (node (lf 141304224719069) (lf 990907373118521426) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990879889287708812) (lf 1008926174237950042) (lf 8707854102468317904964) (lf 990879889287708812)) (node (lf 12953559225) (lf 9150449851752004452406) (lf 12953559225) (lf 12953559225)) (node (lf 9076870068535266164902) (lf 860285395295158292) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3219847) (lf 7305757404690416893960) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3244363) (lf 8707773006888699510796) (lf 13355786375)) (node (lf 1400875) (lf 864774695634239512) (lf 1400875) (lf 1400875)) (node (lf 59929625468997) (lf 13826064462) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507192107241) (lf 860288695843356722) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745222795) (lf 3375481) (lf 6936777503711955402790) (lf 11745222795)) (node (lf 1089971177395601554) (lf 9150566928849641881624) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120967255) (lf 136354072559706) (lf 8120967255) (lf 8120967255)) (node (lf 113643749955258445950943288) (lf 1099000917242314812) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1677910025) (lf 1116994973108994106) (lf 9003074055346641010738) (lf 1677910025)) (node (lf 33539064487979) (lf 864793387331960884) (lf 33539064487979) (lf 33539064487979)) (node (lf 942187) (lf 1099000913752653832) (lf 942187) (lf 942187)) (node (lf 1056879) (lf 1098999268176199772) (lf 1056879) (lf 1056879))) (node (node (lf 86441664369572614215221262) (lf 9150269686876188377104) (lf 9003074085033454960744) (lf 86441664369572614215221262)) (node (lf 1459221259950268482) (lf 131953610063926) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 16712016101) (lf 1004413777510744084) (lf 16712016101) (lf 16712016101)) (node (lf 3457297) (lf 6272559594774731063308) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110511187370119) (lf 3359063) (lf 6567806583544469602324) (lf 110511187370119)) (node (lf 499755) (lf 8855256894083166552088) (lf 499755) (lf 499755)) (node (lf 13893197967) (lf 1080983770759037018) (lf 13893197967) (lf 13893197967)) (node (lf 7718199347) (lf 1044940128856637490) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187983) (lf 734170311808974864) (lf 6936777505910978658346) (lf 1187983)) (node (lf 64325524299797) (lf 7084369475098456277038) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439179) (lf 9298240000213807661152) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 1062957271447494724) (lf 8389615707) (lf 8389615707))) (node (node (lf 828750302635278472) (lf 113263120769102) (lf 8707809059874974351416) (lf 828750302635278472)) (node (lf 9224227824150619963546) (lf 1638452) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 860290892316508172) (lf 1876069) (lf 1876069)) (node (lf 2023663) (lf 6936606350433440595976) (lf 2023663) (lf 2023663))) (node (node (lf 1318945) (lf 1134986279256490000) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 8265069188806141919290) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 860285396503117862) (lf 15906726059) (lf 15906726059)) (node (lf 3162407) (lf 8560036924712169029644) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 6936741460621285212172) (lf 155653)) (node (lf 6509830161) (lf 105562780467216) (lf 6509830161) (lf 6509830161)) (node (lf 118210990497927) (lf 138550948364346) (lf 118210990497927) (lf 118210990497927)) (node (lf 15772246187) (lf 1004406082137194534) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268844169) (lf 3277145) (lf 6789203541226405904404) (lf 10268844169)) (node (lf 7315218445) (lf 8264979098121896673304) (lf 7315218445) (lf 7315218445)) (node (lf 8781650092016033906830) (lf 13825065036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 1062972119552196658) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187977) (lf 109962102702096) (lf 7305739408983605051434) (lf 1187977)) (node (lf 65424633159703) (lf 102266258800686) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003407855819) (lf 134155384815679) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 909835989198389318) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 119860190535770) (lf 9003074058645175894072) (lf 6107389979)) (node (lf 68723839311931) (lf 138551887888436) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 1004410478438940684) (lf 7852630117) (lf 7852630117)) (node (lf 1827007) (lf 8707493781512778776584) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1335443) (lf 3326265) (lf 7231952416195958210572) (lf 1335443)) (node (lf 827445) (lf 9150512881256066826256) (lf 827445) (lf 827445)) (node (lf 128106595131529) (lf 1135012667535753280) (lf 128106595131529) (lf 128106595131529)) (node (lf 138554371817700) (lf 1099000915765919782) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624270987) (lf 3514795) (lf 7305757411287486660628) (lf 13624270987)) (node (lf 96218744414351) (lf 981894680130830360) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033618214931) (lf 1008926169741606988) (lf 50033618214931) (lf 50033618214931)) (node (lf 1135043461982863588) (lf 1062954527768805432) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1220629) (lf 1008889885857701912) (lf 8707773023381373927466) (lf 1220629)) (node (lf 9076653869361651826838) (lf 963865983540887598) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567320846287716428) (lf 828737104602660872) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 114852675792889672658288700) (lf 990902981514461258) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10805747853) (lf 1135020366734786638) (lf 9003056046445689634876) (lf 10805747853)) (node (lf 516143) (lf 1080983764853276724) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 1062954524816015372) (lf 7047274535) (lf 7047274535)) (node (lf 17249050817) (lf 7748434226463977652232) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 7748515293456293724172) (lf 10000375941)) (node (lf 1515687) (lf 900815593186639896) (lf 1515687) (lf 1515687)) (node (lf 1053962173398212802) (lf 9298167925027583557696) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 990885382885965866) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973575) (lf 3441009) (lf 9002956945263654748180) (lf 1140973575)) (node (lf 63225610018867) (lf 117657945423896) (lf 63225610018867) (lf 63225610018867)) (node (lf 7986667591) (lf 8855419053356566134862) (lf 7986667591) (lf 7986667591)) (node (lf 16577781975) (lf 990895278490615868) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282175639) (lf 963870386754863158) (lf 8707709977384637136946) (lf 12282175639)) (node (lf 106115288719513) (lf 9150593962542034059310) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843297) (lf 1004418174752014344) (lf 1843297) (lf 1843297)) (node (lf 139104664527069) (lf 1062964968028889170) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270363) (lf 1135039058432458864) (lf 8707773038774536716358) (lf 270363)) (node (lf 17248559289) (lf 1117002670965456950) (lf 17248559289) (lf 17248559289)) (node (lf 13282196226605860044900) (lf 1004403881905946644) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178761) (lf 7453367386077380771848) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3490125) (lf 8560280119092047478796) (lf 13356032135)) (node (lf 58827831894059) (lf 981868287690702872) (lf 58827831894059) (lf 58827831894059)) (node (lf 12249124496039062568972) (lf 14362935382) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177961) (lf 882810542271004722) (lf 16175177961) (lf 16175177961))) (node (node (lf 7600842263877932630150) (lf 3375485) (lf 7231970444888118886438) (lf 7600842263877932630150)) (node (lf 64325255864371) (lf 9150666008041444212760) (lf 64325255864371) (lf 64325255864371)) (node (lf 189122443132952) (lf 136355548954736) (lf 189122443132952) (lf 189122443132952)) (node (lf 141303956283577) (lf 909834883244310596) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3825410057) (lf 927847087293972544) (lf 8117414170323392626744) (lf 3825410057)) (node (lf 103916399648939) (lf 1135009369000722484) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876163) (lf 747674510333100044) (lf 1876163) (lf 1876163)) (node (lf 909407) (lf 1062977070374420584) (lf 909407) (lf 909407))) (node (node (lf 1826977) (lf 95667175669776) (lf 1826977) (lf 1826977)) (node (lf 125357748953282) (lf 105565599039546) (lf 125357748953282) (lf 125357748953282)) (node (lf 16712016073) (lf 990873288258060308) (lf 16712016073) (lf 16712016073)) (node (lf 3277077) (lf 7453151215494289850380) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 9518817189505810874372) (lf 3457327) (lf 8117333081340843999244) (lf 9518817189505810874372)) (node (lf 1581217) (lf 13422952464) (lf 1581217) (lf 1581217)) (node (lf 7896134315035445444742) (lf 963880284305670208) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742797) (lf 891817740720455718) (lf 7315742797) (lf 7315742797))) (node (node (lf 7379382255801213173892) (lf 3391835) (lf 8560090972305744085012) (lf 7379382255801213173892)) (node (lf 7315365901) (lf 864774696439644184) (lf 7315365901) (lf 7315365901)) (node (lf 16175079631) (lf 1117005965339246668) (lf 16175079631) (lf 16175079631)) (node (lf 16309182643) (lf 1004406083345154104) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 13087408144) (lf 8560118005998136262698) (lf 5570207763)) (node (lf 101717107957927) (lf 8265006131814288850990) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 860268901815189512) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 1004418178912763974) (lf 16846315707) (lf 16846315707))) (node (node (lf 1794203) (lf 113260637044812) (lf 8707746011679214305340) (lf 1794203)) (node (lf 4362575925) (lf 131948912148532) (lf 4362575925) (lf 4362575925)) (node (lf 958565) (lf 909832137485139980) (lf 958565) (lf 958565)) (node (lf 8658067569) (lf 6789068426640514777096) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 8117396131735627300876) (lf 1409359877)) (node (lf 56628540203047) (lf 123154966773776) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033081294923) (lf 9298086860234290741312) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211047) (lf 1004403883382341674) (lf 7584211047) (lf 7584211047))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 8560136008302017871892) (lf 7453250302387237781643)) (node (lf 1433745) (lf 927825091357147160) (lf 1433745) (lf 1433745)) (node (lf 12470512451469747699730) (lf 1117024657037197388) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 138554908754148) (lf 1098979471933562936) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10182836929063844724740) (lf 13087653934) (lf 9003001993354556440618) (lf 10182836929063844724740)) (node (lf 31339772813337) (lf 7896134300734210031662) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353243) (lf 1004406080123928584) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245805) (lf 1044946171204460618) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14832377997) (lf 15033983072) (lf 7748542345840383574084) (lf 14832377997)) (node (lf 1564847) (lf 102266795671606) (lf 1564847) (lf 1564847)) (node (lf 15638257863) (lf 1098955282677751820) (lf 15638257863) (lf 15638257863)) (node (lf 17248952545) (lf 6936804508817045258248) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1105927) (lf 3211591) (lf 9002893890470824935436) (lf 1105927)) (node (lf 15637880999) (lf 7895990173451506008088) (lf 15637880999) (lf 15637880999)) (node (lf 8634058124478159274122) (lf 1638476) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186217) (lf 1044957720505810986) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3154239495) (lf 3539313) (lf 9003056024455457079316) (lf 3154239495)) (node (lf 11289920815357227335731) (lf 136349643374616) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 118211661586583) (lf 119861129461846) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 1044957721713770556) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 1116992774085738550) (lf 9002893911361545863218) (lf 12282159239)) (node (lf 136901614297241) (lf 100060658843700) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101304993) (lf 1044909887320743944) (lf 15101304993) (lf 15101304993)) (node (lf 9445872513900345131228) (lf 1099000918718709842) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221207) (lf 6715299469142098378768) (lf 8560280153176907939914) (lf 221207)) (node (lf 614467) (lf 1080963973643862070) (lf 614467) (lf 614467)) (node (lf 1621361844068098148) (lf 882786897200971796) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3293449) (lf 8560199052099731406856) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188959098322862084) (lf 3490127) (lf 9003056020057410568204) (lf 1188959098322862084)) (node (lf 129204361715851) (lf 1134990677303001112) (lf 129204361715851) (lf 129204361715851)) (node (lf 12322920488879339946054) (lf 16644636792) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1974509) (lf 1004411580500721714) (lf 1974509) (lf 1974509))) (node (node (lf 1224988445433233416) (lf 3506557) (lf 7453367402570055188518) (lf 1224988445433233416)) (node (lf 64324987412501) (lf 109962840145966) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 8855419057754612645974) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 1004418178778546244) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88520954912905) (lf 981890282822516800) (lf 7453367412465659838520) (lf 88520954912905)) (node (lf 138001394393259) (lf 981890277923356724) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 1004396184787566604) (lf 1892515) (lf 1892515)) (node (lf 2105583) (lf 1099008064269221996) (lf 2105583) (lf 2105583))) (node (node (lf 1826971) (lf 819734300642934800) (lf 1826971) (lf 1826971)) (node (lf 125357547602052) (lf 13423296570) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742763) (lf 1044957719029415956) (lf 7315742763) (lf 7315742763)) (node (lf 3473695) (lf 6272640659568023879692) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3309875) (lf 6789203536828359393292) (lf 1335429)) (node (lf 15100813465) (lf 1117002668415320080) (lf 15100813465) (lf 15100813465)) (node (lf 13490512069) (lf 1117002671636545600) (lf 13490512069) (lf 13490512069)) (node (lf 8389501005) (lf 1004418176765280294) (lf 8389501005) (lf 8389501005))) (node (node (lf 5033287691) (lf 3277149) (lf 7231952420594004721684) (lf 5033287691)) (node (lf 11142328850567594852390) (lf 8265006119719660945432) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16174882961) (lf 15033172044) (lf 16174882961) (lf 16174882961)) (node (lf 68727597867061) (lf 891813887665029176) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10403094675) (lf 1116982327450206224) (lf 7305757423382114566186) (lf 10403094675)) (node (lf 135802102669463) (lf 927851486078681134) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 747672311309844488) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 1044957722384859206) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 119857706909772) (lf 8117477222917199183932) (lf 14698111115)) (node (lf 12953559227) (lf 1135020364117164084) (lf 12953559227) (lf 12953559227)) (node (lf 15638241477) (lf 945832893937762316) (lf 15638241477) (lf 15638241477)) (node (lf 8658034785) (lf 6936723444023752441864) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 106501) (lf 3440961) (lf 7231970430594467725324) (lf 106501)) (node (lf 1324114369164140550) (lf 8043744265628499492880) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 99740291233317385855918146) (lf 131954281152576) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194347) (lf 891817740988891178) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140957189) (lf 3211625) (lf 8117450179329202356244) (lf 1140957189)) (node (lf 1581201) (lf 1080947480969445400) (lf 1581201) (lf 1581201)) (node (lf 1089990970954113218) (lf 123159127523406) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986896951) (lf 1004410481660166204) (lf 7986896951) (lf 7986896951))) (node (node (lf 10268876933) (lf 10939367476) (lf 7305739413381651562546) (lf 10268876933)) (node (lf 66524279136281) (lf 117659421818926) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 891817738707189768) (lf 794719) (lf 794719)) (node (lf 139105067180221) (lf 1062972121162809418) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14832607381) (lf 16912769148) (lf 9002920942854914785348) (lf 14832607381)) (node (lf 96718788228421268288241696) (lf 105565330604086) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 1004393986301149204) (lf 16577781959) (lf 16577781959)) (node (lf 3162371) (lf 8707691939896383438856) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3342663) (lf 7748542315054057996300) (lf 9597689991)) (node (lf 1908873) (lf 9297942723055982067736) (lf 1908873) (lf 1908873)) (node (lf 59929625469003) (lf 131954818023500) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200723052) (lf 1098983323848310826) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731956871) (lf 3309941) (lf 7748398214159633039398) (lf 9731956871)) (node (lf 133603213631667) (lf 8855401009271242670104) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951382) (lf 138552827412566) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131065) (lf 1062972120223285308) (lf 8121131065) (lf 8121131065))) (node (node (lf 1253401) (lf 12483584058) (lf 9003001997752602951730) (lf 1253401)) (node (lf 16711622809) (lf 1080963973643681844) (lf 16711622809) (lf 16711622809)) (node (lf 876647) (lf 1062972116733624328) (lf 876647) (lf 876647)) (node (lf 9335178535360133824700) (lf 1062970471157170268) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 778263) (lf 83572547584016) (lf 9003074068540780544074) (lf 778263)) (node (lf 1663171) (lf 117659958689846) (lf 1663171) (lf 1663171)) (node (lf 15638257865) (lf 1004411578487455764) (lf 15638257865) (lf 15638257865)) (node (lf 3375377) (lf 8707908112678497615880) (lf 3375377) (lf 3375377)))) (node (node (node (lf 84122371432583) (lf 3227987) (lf 6936723450620822208532) (lf 84122371432583)) (node (lf 1053937981793255562) (lf 7600878297068635340824) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100949364644899552838074382) (lf 1080981571735781462) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1990771) (lf 945860937054306354) (lf 1990771) (lf 1990771))) (node (node (lf 9731956877) (lf 3473791) (lf 8707908129171172032550) (lf 9731956877)) (node (lf 64325255864341) (lf 981880382318608430) (lf 64325255864341) (lf 64325255864341)) (node (lf 104575551798932480008470554) (lf 9298276023513268551766) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410180968632) (lf 1044942872669577284) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 720660063086346376) (lf 1135012670153392192) (lf 9002902921859335503928) (lf 720660063086346376)) (node (lf 7010609527555859234970) (lf 1135012667535654964) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 860288693293219852) (lf 1990851) (lf 1990851)) (node (lf 2056431) (lf 6272523563778688778248) (lf 2056431) (lf 2056431))) (node (node (lf 1564815) (lf 963849490866274320) (lf 1564815) (lf 1564815)) (node (lf 12027664488512300269574) (lf 963872580610654266) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040960235) (lf 1098983322371915796) (lf 16040960235) (lf 16040960235)) (node (lf 3260709) (lf 7231871351402665394188) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 8560090967907697573900) (lf 1335431)) (node (lf 1368227) (lf 1008885487811264528) (lf 1368227) (lf 1368227)) (node (lf 13490512009) (lf 981890277923455040) (lf 13490512009) (lf 13490512009)) (node (lf 1135039063399416036) (lf 1044957720237375526) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10403029131) (lf 3408225) (lf 8560117993903508357140) (lf 10403029131)) (node (lf 11745452175) (lf 109961363947544) (lf 11745452175) (lf 11745452175)) (node (lf 131956429406352) (lf 1008923970718318668) (lf 131956429406352) (lf 131956429406352)) (node (lf 13724936101522781798452) (lf 990893079467360312) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14161207443) (lf 837759151089598488) (lf 9002857878166480322602) (lf 14161207443)) (node (lf 135801968320663) (lf 1117002670428586030) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057741) (lf 860285394489851912) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329366077) (lf 1098987173548294214) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14832328853) (lf 13825761358) (lf 8560235109484052758588) (lf 14832328853)) (node (lf 138551351550138) (lf 16107044916) (lf 138551351550138) (lf 138551351550138)) (node (lf 1099008067021611204) (lf 1004423672578670604) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8657838145) (lf 8707628889501600137224) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 565253) (lf 3547567) (lf 8707709956493916209164) (lf 565253)) (node (lf 12282290311) (lf 9298275985030361579536) (lf 12282290311) (lf 12282290311)) (node (lf 99740291233317385788735498) (lf 9298122889031309770816) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 909820589593149482) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940485) (lf 3244397) (lf 8117477200926966628372) (lf 9731940485)) (node (lf 131954281660560) (lf 7896134288639582126104) (lf 131954281660560) (lf 131954281660560)) (node (lf 8929206034056095482002) (lf 8043744299713359953998) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 909830485197799484) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691175955) (lf 138549404860468) (lf 7231970451485188653106) (lf 3691175955)) (node (lf 66524816023577) (lf 136351119769646) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843423) (lf 909801897895477256) (lf 1843423) (lf 1843423)) (node (lf 141304224719037) (lf 1004423677276291154) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 990895282853200020) (lf 1135026963804553306) (lf 8707908145663846449220) (lf 990895282853200020)) (node (lf 141300197728441) (lf 9298023804341949300790) (lf 141300197728441) (lf 141300197728441)) (node (lf 1908841) (lf 801722103908155412) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 8117414143935113560072) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3260747) (lf 9002920912068589207564) (lf 11208351879)) (node (lf 3959808043) (lf 109961363750936) (lf 3959808043) (lf 3959808043)) (node (lf 51132458639373) (lf 963883583377424462) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194349) (lf 1004403883919212594) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892706443) (lf 3449251) (lf 8707664934791293583398) (lf 13892706443)) (node (lf 1089973376418857106) (lf 9298140881439586730008) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510272537) (lf 138553095848026) (lf 6510272537) (lf 6510272537)) (node (lf 136905775554793) (lf 891820491177246788) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31337759285257) (lf 1135009371618508858) (lf 7231970454783723536440) (lf 31337759285257)) (node (lf 32439015923739) (lf 109963645501492) (lf 32439015923739) (lf 32439015923739)) (node (lf 13060808272824844976194) (lf 860268902083624972) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 1056863) (lf 1098999263142862940) (lf 1056863) (lf 1056863))) (node (node (lf 1319067) (lf 783705503489703952) (lf 1319067) (lf 1319067)) (node (lf 1459208065340948484) (lf 136351656640566) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 15638241481) (lf 945860935041040404) (lf 15638241481) (lf 15638241481)) (node (lf 3490065) (lf 6567707499954620760076) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13490004103) (lf 3408215) (lf 6789167512429386874900) (lf 13490004103)) (node (lf 352269) (lf 9150404799263056248856) (lf 352269) (lf 352269)) (node (lf 16040714439) (lf 1117015866312949856) (lf 16040714439) (lf 16040714439)) (node (lf 16577896691) (lf 1044932977064927282) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940489) (lf 89619861766160) (lf 8117369126630537445418) (lf 9731940489)) (node (lf 7852171285) (lf 7600878309163263246382) (lf 7852171285) (lf 7852171285)) (node (lf 138003542139091) (lf 9298276029010826690656) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 1062972120760156228) (lf 8389615675) (lf 8389615675))) (node (node (lf 828750302635262088) (lf 1638563) (lf 9002956965054864048184) (lf 828750302635262088)) (node (lf 9224227823600260169882) (lf 117661166649396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 846753702135431180) (lf 7315726437) (lf 7315726437)) (node (lf 2023647) (lf 7231754255613330292744) (lf 2023647) (lf 2023647))) (node (node (lf 2214797329) (lf 7084369458605781860368) (lf 2214797329) (lf 2214797329)) (node (lf 118211393167559) (lf 117660227125306) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943819) (lf 1004400584578973734) (lf 16040943819) (lf 16040943819)) (node (lf 3309863) (lf 8707610877302113878028) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90119) (lf 3359023) (lf 7231889365801174908940) (lf 90119)) (node (lf 6510092321) (lf 8265006115321614434320) (lf 6510092321) (lf 6510092321)) (node (lf 127008023109831) (lf 9150593969139103825978) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 882810541465698342) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110511187435657) (lf 3293529) (lf 6936777493816350752788) (lf 110511187435657)) (node (lf 499725) (lf 9150422813661565763608) (lf 499725) (lf 499725)) (node (lf 15101190345) (lf 963883575726948428) (lf 15101190345) (lf 15101190345)) (node (lf 16577880243) (lf 1098983324385181746) (lf 16577880243) (lf 16577880243))) (node (node (lf 1319057) (lf 89619861962768) (lf 7453313361573549899818) (lf 1319057)) (node (lf 93696104730989123407855654) (lf 900825490267832366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410684874907) (lf 860264503768612872) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 909835982755938374) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269907) (lf 123158725419104) (lf 7453367414664683094076) (lf 1269907)) (node (lf 4094124085) (lf 622644) (lf 4094124085) (lf 4094124085)) (node (lf 7315693637) (lf 891817738975625228) (lf 7315693637) (lf 7315693637)) (node (lf 9445859000902036996286) (lf 9002641686692668473352) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 7305739392490930634764) (lf 7158066364012550996100)) (node (lf 160535408967684) (lf 9298086833846011674640) (lf 160535408967684) (lf 160535408967684)) (node (lf 15638012041) (lf 113262583201856) (lf 15638012041) (lf 15638012041)) (node (lf 138554573168868) (lf 860285396771553322) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 11476885643) (lf 3539297) (lf 7453331363877431509012) (lf 11476885643)) (node (lf 131403384971431) (lf 1008916277895102488) (lf 131403384971431) (lf 131403384971431)) (node (lf 63228026183699) (lf 1080987063388209228) (lf 63228026183699) (lf 63228026183699)) (node (lf 1135043461982863588) (lf 1062950674377728056) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182836929063844724740) (lf 1116982327987077144) (lf 9002956957358282653738) (lf 10182836929063844724740)) (node (lf 9076653868811560468630) (lf 1008901980485681198) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567320846489067596) (lf 1004403881100640264) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 114852675792889672121417788) (lf 990902975072010314) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12684894357) (lf 14362894422) (lf 9003074060844199149628) (lf 12684894357)) (node (lf 1581247) (lf 1080987063388209204) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 1062926485121916940) (lf 6912794663) (lf 6912794663)) (node (lf 17249018097) (lf 8117369107938839773192) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 8117450174931155845132) (lf 13221601413)) (node (lf 1368201) (lf 783709903146827800) (lf 1368201) (lf 1368201)) (node (lf 981897982089117834) (lf 9150666030031676768320) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855513644349823500462) (lf 1004423674591936554) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154255887) (lf 3457393) (lf 8707854076080038838292) (lf 3154255887)) (node (lf 32439284424723) (lf 119856968712216) (lf 32439284424723) (lf 32439284424723)) (node (lf 5839052823) (lf 9298140911126400680014) (lf 5839052823) (lf 5839052823)) (node (lf 16577781943) (lf 1004423675799896124) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429659287) (lf 981884785264377910) (lf 9002857882564526833714) (lf 14429659287)) (node (lf 136902151184567) (lf 837769590141796404) (lf 136902151184567) (lf 136902151184567)) (node (lf 8657838173) (lf 990866691188293640) (lf 8657838173) (lf 8657838173)) (node (lf 139104664527037) (lf 1062972121699680338) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270359) (lf 1135043456478969976) (lf 8707908146763358076998) (lf 270359)) (node (lf 9445602264933595545760) (lf 12214435894) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621357445551800420) (lf 860290892853379092) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3211529) (lf 8117450172732132589576) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 8707854071681992327180) (lf 7305658333200028598407)) (node (lf 10994736881380318601226) (lf 1008889885857579032) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 12249124504285601153036) (lf 14631370842) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175177961) (lf 882803389875388466) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187857) (lf 3391869) (lf 8560136018197622521894) (lf 1187857)) (node (lf 4094074931) (lf 9298239960631389061144) (lf 4094074931) (lf 4094074931)) (node (lf 1549304248956272664) (lf 138554572243056) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 136905641238713) (lf 1004413780731969604) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 84122774184073) (lf 12886237248) (lf 8560136028093227171896) (lf 84122774184073)) (node (lf 103916399648923) (lf 109964048203828) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876131) (lf 1004393985764278284) (lf 1876131) (lf 1876131)) (node (lf 115457138689183988937637950) (lf 1099005865245966440) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269911) (lf 7895990169053459496976) (lf 1269911) (lf 1269911)) (node (lf 109964384813188) (lf 8265006138411358617658) (lf 109964384813188) (lf 109964384813188)) (node (lf 9150666052579048063176) (lf 1004423673115541524) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293461) (lf 8559955859918876213260) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 8560054939110678544396) (lf 1106053)) (node (lf 1843361) (lf 963880281084444688) (lf 1843361) (lf 1843361)) (node (lf 8486430125394151096454) (lf 981894682815184960) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930637) (lf 1004411579695415334) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1138699) (lf 3490139) (lf 8707664924895688933396) (lf 1138699)) (node (lf 1351139265865924620) (lf 7600923333064909127704) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 15101190289) (lf 1135020364117164108) (lf 15101190289) (lf 15101190289)) (node (lf 2007157) (lf 882810542673657912) (lf 2007157) (lf 2007157))) (node (node (lf 3422773267) (lf 981874338628845584) (lf 8707691958588081111082) (lf 3422773267)) (node (lf 101717107957911) (lf 9150449847353957941294) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 666607518017028104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 1004423676470984774) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 1335372) (lf 9002893916859104002108) (lf 12550627475)) (node (lf 68723839311925) (lf 138546787221556) (lf 68723839311925) (lf 68723839311925)) (node (lf 827461) (lf 909804096918732812) (lf 827461) (lf 827461)) (node (lf 8658067553) (lf 6936642379230459625480) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 73733) (lf 3350935) (lf 8560117989505461846028) (lf 73733)) (node (lf 1324087980348203014) (lf 131951059927056) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 58829174317131) (lf 117660629778496) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584211023) (lf 860290894329774122) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 3309923) (lf 8707709960891962720276) (lf 1155085)) (node (lf 1974447) (lf 10201169944) (lf 1974447) (lf 1974447)) (node (lf 12470512453668770955282) (lf 1135043453861691468) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 138555110105316) (lf 1099000916973879352) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1243022085866012676) (lf 100066497314868) (lf 8707908131370195288106) (lf 1243022085866012676)) (node (lf 66524279136309) (lf 8265069182209072152622) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980386013) (lf 882810539452432392) (lf 16980386013) (lf 16980386013)) (node (lf 139105067245789) (lf 1044957722653294666) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14832607393) (lf 16107462768) (lf 8117477227315245695044) (lf 14832607393)) (node (lf 1581121) (lf 900825490804703286) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 1099000914021089292) (lf 15638257831) (lf 15638257831)) (node (lf 17248952513) (lf 7231952413996934955016) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 7453376395475658784780) (lf 2617319431)) (node (lf 15637733513) (lf 8043564126041450856472) (lf 15637733513) (lf 15637733513)) (node (lf 51132458688581) (lf 117661166649420) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132323242088) (lf 1062954526829281322) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301723143) (lf 3178869) (lf 9003074038853966594068) (lf 5301723143)) (node (lf 11289920813158069854226) (lf 138548666662936) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 135804116066455) (lf 123159664394326) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147497) (lf 1062952873400721468) (lf 8121147497) (lf 8121147497))) (node (node (lf 14429642887) (lf 1135007172595253302) (lf 9002902918560800620594) (lf 14429642887)) (node (lf 12953526425) (lf 12214255668) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214564941984) (lf 1044957718224109576) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872513900345131196) (lf 1044956072647655516) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 221199) (lf 7084234350616960499728) (lf 8707854105766852788298) (lf 221199)) (node (lf 680003) (lf 1116992771199696950) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 1004410478975811604) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326217) (lf 8707773004689676255240) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188963496369373188) (lf 3539279) (lf 9003074034455920082956) (lf 1188963496369373188)) (node (lf 129205167022219) (lf 7084369463003828371480) (lf 129205167022219) (lf 129205167022219)) (node (lf 12322848423038629232654) (lf 16913072252) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 17248952553) (lf 909832140035276850) (lf 17248952553) (lf 17248952553))) (node (node (lf 1224996691971784716) (lf 3539325) (lf 8707745999584586399782) (lf 1224996691971784716)) (node (lf 4094107701) (lf 95662612316206) (lf 4094107701) (lf 4094107701)) (node (lf 51133398278171) (lf 8855446079352376918102) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153058410315284664) (lf 990899676537126980) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715631349909) (lf 1008911880586788928) (lf 8117450199120411656248) (lf 101715631349909)) (node (lf 102816351084699) (lf 1008911876090232884) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 860285394758287372) (lf 1990891) (lf 1990891)) (node (lf 2105567) (lf 1099008059235991647) (lf 2105567) (lf 2105567))) (node (node (lf 1237135) (lf 837748699420852240) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 1008916280176803898) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 1062954525352886292) (lf 7449960523) (lf 7449960523)) (node (lf 3490079) (lf 6567788564747913576460) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 6936777489418304241676) (lf 1597573)) (node (lf 12953329809) (lf 1135017066924834832) (lf 12953329809) (lf 12953329809)) (node (lf 128106595147973) (lf 1135017070146060352) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016824881924623630630988) (lf 1004423674323501094) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5033385995) (lf 3293533) (lf 7305739396888977145876) (lf 5033385995)) (node (lf 11142328850567594852366) (lf 8855301930079440338968) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131956429406408) (lf 16107044940) (lf 131956429406408) (lf 131956429406408)) (node (lf 13724936103172250681444) (lf 1004411580903374904) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013707411) (lf 1134996725959720976) (lf 8117414162626811232298) (lf 12013707411)) (node (lf 100617327796375) (lf 13423198254) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817037) (lf 1004393985495842824) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072701) (lf 1062958376529264710) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 123156241842252) (lf 8560199080687033729084) (lf 14698373275)) (node (lf 139101174472891) (lf 14362001460) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443613413) (lf 1004418175020449804) (lf 16443613413) (lf 16443613413)) (node (lf 8658034753) (lf 8707610875103090622472) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 7453331359479384997900) (lf 4630618117)) (node (lf 12282355879) (lf 8265105194513416765456) (lf 12282355879) (lf 12282355879)) (node (lf 99739700883462732043010058) (lf 136352327729216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194343) (lf 891806191083634730) (lf 16175194343) (lf 16175194343))) (node (node (lf 5167521805) (lf 3260777) (lf 8707745989688981749780) (lf 5167521805)) (node (lf 1974465) (lf 1116976278525280280) (lf 1974465) (lf 1974465)) (node (lf 981902380672499858) (lf 131955220676686) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 891817742196850748) (lf 7986667575) (lf 7986667575))) (node (node (lf 83572884127876) (lf 119857706909748) (lf 8560118010396182773810) (lf 83572884127876)) (node (lf 35737953542169) (lf 119858445107246) (lf 35737953542169) (lf 35737953542169)) (node (lf 778331) (lf 891787499385962504) (lf 778331) (lf 778331)) (node (lf 139105067049149) (lf 1098989367538212938) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14832607373) (lf 16913031292) (lf 8707809066472044118084) (lf 14832607373)) (node (lf 11806492703664705601568) (lf 8265006136212335362102) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781927) (lf 860280997248581652) (lf 16577781927) (lf 16577781927)) (node (lf 3187075) (lf 9002839845076273135624) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 8117477196528920117260) (lf 10134560903)) (node (lf 15637880969) (lf 819738698689445912) (lf 15637880969) (lf 15637880969)) (node (lf 51132458688525) (lf 136352864600140) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200723048) (lf 1098971775352168490) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11745239183) (lf 3342709) (lf 8707628905994274553894) (lf 11745239183)) (node (lf 837769598262853778) (lf 9298122867041077215256) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568553853078) (lf 123159932829786) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8658034793) (lf 1098983325056270396) (lf 8658034793) (lf 8658034793))) (node (node (lf 13745439023113) (lf 1008908582051905594) (lf 8707908135768241799218) (lf 13745439023113)) (node (lf 1116998273120780440) (lf 1116992771199516724) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 942183) (lf 1098983321566609416) (lf 942183) (lf 942183)) (node (lf 9445872510601273245884) (lf 1062970465587028060) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 516111) (lf 7895891089861657165840) (lf 9003074072938827055186) (lf 516111)) (node (lf 1728707) (lf 119858981978166) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 909832138022010900) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408145) (lf 9003074032256896827400) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9731907719) (lf 3277139) (lf 8707610881700160389140) (lf 9731907719)) (node (lf 1053944578863022218) (lf 100065759117336) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893198023) (lf 1117010368754810966) (lf 13893198023) (lf 13893198023)) (node (lf 7852679251) (lf 1004418177570586674) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956877) (lf 3506559) (lf 9003074048749571244070) (lf 9731956877)) (node (lf 4094074901) (lf 1008901980485484590) (lf 4094074901) (lf 4094074901)) (node (lf 104576584825608357357961242) (lf 8855446081551400173658) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 1044957722250641476) (lf 2056315) (lf 2056315))) (node (node (lf 828750302635278484) (lf 13423108172) (lf 8117477220718175928376) (lf 828750302635278484)) (node (lf 9224227824150620029098) (lf 13422395444) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 828739303625916428) (lf 1990819) (lf 1990819)) (node (lf 2056415) (lf 6567671468958578475016) (lf 2056415) (lf 2056415))) (node (node (lf 1826959) (lf 1008885487811067920) (lf 1826959) (lf 1826959)) (node (lf 12027736546106338197510) (lf 1008908577555447866) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846266603) (lf 1099000914557960212) (lf 16846266603) (lf 16846266603)) (node (lf 3309861) (lf 7453232280287582666764) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204363) (lf 3473719) (lf 8707664920497642422284) (lf 1204363)) (node (lf 1400995) (lf 1116971880478769168) (lf 1400995) (lf 1400995)) (node (lf 128106595147913) (lf 1008911876090331200) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135039063399416036) (lf 1062954526560845862) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476770955) (lf 3440993) (lf 8707691946493453205524) (lf 11476770955)) (node (lf 16040452267) (lf 927851484602286104) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069697294480) (lf 1080981565829988428) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 13724936103172250566708) (lf 1004423675531460664) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12013756563) (lf 864780748853870616) (lf 8117450191423830261802) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 1135017068938100782) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839492374438441861196) (lf 801715506838388744) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 68727329235005) (lf 1098987168514957382) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12684845197) (lf 13826023502) (lf 8560280145480326545468) (lf 12684845197)) (node (lf 532543) (lf 16643981364) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 1044940126306500620) (lf 1892455) (lf 1892455)) (node (lf 17249050873) (lf 6789203534629336137736) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 9002857861673805905932) (lf 9463472261)) (node (lf 15503646887) (lf 783709901536215064) (lf 15503646887) (lf 15503646887)) (node (lf 129207314800843) (lf 8265123235300205346880) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 1004413778987139114) (lf 16040943791) (lf 16040943791))) (node (node (lf 79174300680324) (lf 3285391) (lf 8560199058696801173524) (lf 79174300680324)) (node (lf 1466419) (lf 8265069170114444247064) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 8265105228598277226574) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 1004413780195098684) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 837769597188259894) (lf 7453331380370105925682) (lf 5838921751)) (node (lf 11511308765289750364184) (lf 138550143057966) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1827035) (lf 1004413776705437704) (lf 1827035) (lf 1827035)) (node (lf 141304224653533) (lf 1044950575089516626) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990895282853200012) (lf 1117015863829921888) (lf 9003056050843736145988) (lf 990895282853200012)) (node (lf 12953559201) (lf 109963377213494) (lf 12953559201) (lf 12953559201)) (node (lf 66528037642343) (lf 1004400583371014164) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293443) (lf 8560136001704948105224) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 8560235083095773691916) (lf 13355835527)) (node (lf 3154468875) (lf 83567984410648) (lf 3154468875) (lf 3154468875)) (node (lf 59928551661581) (lf 981897981886939214) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194349) (lf 860290894866645042) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745222791) (lf 3539321) (lf 9002812839971183280166) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 8855446045267516456984) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120885273) (lf 131956428636256) (lf 8120885273) (lf 8120885273)) (node (lf 136905775554745) (lf 891820484734795844) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1677893641) (lf 109964049014848) (lf 7305757431078695960632) (lf 1677893641)) (node (lf 94905178124558541550665770) (lf 12482723892) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892581) (lf 666609717040283660) (lf 1892581) (lf 1892581)) (node (lf 1007727) (lf 1099000919389798492) (lf 1007727) (lf 1007727))) (node (node (lf 1319063) (lf 7084333429808762830864) (lf 1319063) (lf 1319063)) (node (lf 11953940561512599404548) (lf 9150593966940080570422) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136905372803273) (lf 945837291984273428) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522833) (lf 6789068428839538032652) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10268778629) (lf 3473751) (lf 6936741465019331723284) (lf 10268778629)) (node (lf 892971) (lf 7084387477402337886232) (lf 892971) (lf 892971)) (node (lf 13893165199) (lf 1135030264822464608) (lf 13893165199) (lf 13893165199)) (node (lf 16846332147) (lf 1044957721042681906) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940489) (lf 819744752043212816) (lf 9002812842170206535722) (lf 9731940489)) (node (lf 93091568025198314593337364) (lf 100067235512366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733439131) (lf 9298276037806919712880) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332411) (lf 1098986074036666436) (lf 8255332411) (lf 8255332411))) (node (node (lf 1269787) (lf 1638595) (lf 8707854095871248138296) (lf 1269787)) (node (lf 1548349) (lf 119860189937716) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 1004406080392364044) (lf 7852597349) (lf 7852597349)) (node (lf 2023615) (lf 7453115184498247565320) (lf 2023615) (lf 2023615))) (node (node (lf 4362346521) (lf 9150404794865009737744) (lf 4362346521) (lf 4362346521)) (node (lf 127007486189767) (lf 123157785346106) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943787) (lf 860288695038050342) (lf 16040943787) (lf 16040943787)) (node (lf 3326247) (lf 9002758782482003574796) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p40264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeac18f432387560c8a16fc22105bd0b6611082d885bb088416e4279843e09e2209c3d30825103e1e9840e88170f4c205440d87a61032224c3d50891112e1ea844a89770f5c25d44d18a821342269c54109a50f1e1d383c68a9f14f42a745138a7e144a287c53f0a1d143629f850c8a2314fc28851f387aa47ca983c3d3260d4c161a69304a5d30f5c97452cf843e4b3a91ac5412469070e11081c2a47f0eac91f5213808e484a98ec04924214c6e2c986a6a63300ec1f05317825e4adc1f0481d91ba207298ac05d03f14c46988869aa6271a6c1f09311908e2352987c29d014609d2986c66f11a9186e30c861b0af14c2e0ca922ca61301640328428a60f01942dc841281bf037c06d802687c30f241f0530587561afc0a28322a6071c1c296875089730f5c25c52f7828e4bda980c70906ed0fae02183ea8c6b18dc31a8578a5ff0eac0a2831ea5fb0a6c139505d88a2117c82e52fb8ed61dcc3a652f9879200ec09692b707c112e634684b8a5ef1504362840309ad12e609184b8a5eb1e8492f92e70af14bce214847708254bc629e82150f46153a1bcc3a906f14bbe0ee81e702e54bb610a854ea5cb4b9410481e703794bae08c84baa5d314fc2a084b4a5cf16dc2d98786a5cb08240b952e387ae046425c52e18e120de292fc7a124bd4b7e3d283c6a5bb0f5c25c52db8b46014496cc5c925af01bc914c8b90f9b22643e64807a452201a96ac0c705310dee1d4837aa5a70ea4384837aa5a3062c0df52cf8c0a02ac13b52cd8b021722965c6430c7e15e2964c42908fa104a82bc4df09ba31f2823c16502be3f7a5b9cb7320ae411c2289066a0af2dcc82b844f20954b1e2c083e0a0af11545b9504388f211325b9d05b20ae116c8214b579f32057c83e4a5794de295c5b98b49067a2d5a5b9c331066a2dca52bca6f14d6295c1998a5aa58b1dcc3b486f2a587051c26a52c1875219fc341837ca377115c22991baa57f07740f38174a57b161c1f148479132211a3f3c1dd03ce05ea337c8990fcd198633786610f0d4aee2cb87470d4d4ae63a486a8a56f21243f4c82f0fd14ad622d845d1f091c562b4856b0e294ace1d387b104360f1a958c7a50ea54abe31883a5018e0a5a956c78d0df6183c28d87270caa4aae47388e911850ede3c7839f040e0e441db52a98c62184432a52a78f220ed2952c5350f321522951c8130fc14a8693c879f0f0d4a7e1e985430a82104a94ec16502be425294dc6e10dd21e1a409c8e110254a66308861319554a5e2c68589238105f62bc86a10c3905e60bc81df02f94a5609184bc86130e8c18452938f8e2102948c4dd155d49a61cf926887bf00c41ef528f87a6017c0718412a51b1374567528b8142111a944c18d0312111a943c831250b23cc403528384264a060a3817aa4ff1e6429a862f08e649f632b927ba452219a93cc7050e0615e293bc5fd0c8d49d60508448a4e71c1c2968752a4e30284225526f8b2217e4310526d8a6a081c934854924d720e4451c8a5114549a610383b8a4cf011408a8026a4cb0514109834502f5498e380818506c149861d4871124bf18d43c3525d8a7e0ea4389878687d301241f441c38d1a048c16d41c1838207740e1525b85da042c09752598b06089a92bc5a700a60fe292ac21102f5494e03692518fe61f1e47187c6a49f040c05f46f58e121e1a378c6f50ed61bc2926c7a10e99492e073806ca4931edc41f52478e361a72922c03f01fa02fa921c20902ed49060cc81a503f122f646c88bc8e3b0be438e869ca47f1b240a8832290af215c470883ea47b05b40b381f8a477162c01d83e287db15d42b183eca4731a2c38982dca46f043409752358d92054426a52338fea1f9645f87e4a4631b743718786a45f011c1f4522d8e0e143a915c3d50c0a02ac2245227813e0a6c13a4115822a044c0fc5221899e1b2a8fdc5a5244e17243fdd2210ff51d5e2a1864509090f9e1e883e68eab1d543b487568fff08848fd47c38f861ffa429c89910a548a647988c09097238442b47b78f6e212a913c001244b169411952239096488647088b290c72324431480191c2200290fc59907d94876426885890ef051c0fc48258f8620923dec7bd10ed22d62d183f68f771eec45a521b8b92155c34b484d8f76213290cc85b11b221d290bc3d107d548561e883eca42716541e8842107d148461e8859b07d9483e47087faa41b16942e4520b81e6482645087db91921f6a313c14b029e009a311c6270ac2188a903c14d0292009a902c1430282009a5ddc707031a143a54cc0c701e1075e0eb81cf0dfa0d8c393882711e6239253ec39f076d1abe08b82da8d531abc2b186a894df29f454c833b065e29ba54cca7d17760cb454c4a7d86720cac19b8a7ca40708741528270a4030e348ffc38717c947f65188a2d09b628a28fdc1170d060b6a8fcc1df03ce06fa8fbd1f722de114c8bb51f788ae11748b64ca1956e32a426e8ca0a3eb08240a2817aa3e706240c6844aa3e347c48bc845f22d947c622c845322e147be22f9186a3d707840f481bea3cf08742b582d5048547968f391eb23c947b680b82eb207d47ae17982e1228d479e17791e6a3d31dc43b4818b06f147968f291e785f20b9c89d51e5a2660bac8b551e380ba01840fc51e1808e0fb21eec3c907b9477e0178039006a3dca8eec2070769) (q (ReplayFast.packedGroup 6 0x1adc16093e5861220844584b318192031c59853e383fa4eda0ebc25d03ad4b1e3c792c6a7b7097495793db06c54f8635b8308a7bf065428853dd80d203c29edc82910114c8e3089322a7b30e8441387c106c204e415f8322a7af1eec455418183020d829eac5c927a71eec42053d18ef21d4a9e7c047243d4f3602092a7004d4f2e02183e6a79316d420853c7828a05da9e2c18d0a5606fa9e1c5610ade1aaa9a9c27504e218149a953c18572188a9dfc5930d552236446889ca77b20bc27c53bb868a4aca9dcc0c901dd4d9e9b383e0a76f18bc064926ca76b183c9c053b391460fe29d8c8070ca94ebe0c38189004d4eb60c681bea7571a0497153a98fb61faa434c88d10d14e9e4608654a74b0d3c95953a38f62153a9d0c18b25a54e2e2cd86aa8fbf18c4063886f10ce1f7c40888c127154e7e31880c71136228494287db118e4e2e957938b01dd4e763b587730ea54e6e3c8839126e14e664338470a72f1b043c35395885a4e4e3198470a7231a1c3c3538f8c660a5a9c6c20d25a14e2e1428654a71317249c3c7bb0fe54e16388837aa7071c1c2948752a703031c318926ca6ff031c077537d8bf609ca9bdc59b242d21de2a08876a6f31e449bbca7d26eb1c9c9b9c8d310654dc610180b726ad4dbe09a8133004d4db6103932ea6d7011c1f35369844e4d9e3fc8848a6cb4a143ea53638e0210b427c5361a40e0c929afc0d108e54d76308926ca4bf497c077535b8e26144a996c62f26594d66063935794fa4cd40775355a64e19529a9c1970a214d460c2870106c54d3e169831ea69b07840f78174a697051419253498f1e147430a92c7a58e0fe29a3c59907c94d160c68510a687073c9a0c62f08e14cfe2dc8410a67b1bec27c53378fd22222991c78d266e4c7a47ac6fd11ea18c412e88c1250a209c991829683af1bf439381d711ca4cee94282968cb3065c38985108ca719643ad8652a66f227445088d3118e4cda99cc79b14f94cde393875f0ca94cd63ee8838a667201441b53318f3a29f2997c79d14fa49ae93583f8a65b032423852a981924aa2995c8c70cad4ca63838510a64f20ec46653258f6a20fa991c1cf06c54c4e1fc92fd9146232a97ac63305314bce3de8844a5ab07bc0bd52c78e4e234c44e52bda63e4aa690480f0a417081405b920b07f14a9e02a805703f122be0ed88aea4db03bc32a925f8fbe233292dc58b2625491e1fe84d6a44f0324078521b82461a3416e51dd843a4bd28ddc3d525e5410e1ea904282fb165c0be48f98afe486a47bc08724a923d63c692a891e71614923471d8b1a1c72478c39f24d923a622c91ba91cf00c496348e38e0a497a470c21d25f923761d292d491b30e7c95348c987924af21efc3c907bd22d61e588b4914b00ec92d4899843e489a1dcc39f07710a5e1d28296887b0f3421e454984062a621fcc5350a910fce1e583f287470f2c1fc430b87460c2a14cc3a505310a4e1d2829288730f3421c430787460c1a1afc3a106bd0a561d28294911f0e7c8ee43b5873e0ed21d9c39f07650ec61cf83b0907b00ec1ee43db87920f6a1f1c3c907c512b61e784ac87eb0f2c1fa43f787960fda1fdc3cb07f512a61e784a889630f3c25844ab879e12aa27ac53709e913e629b84f888e314ec238483b907a20ea416c83d1059208641e8820902320f440847df907a1f7a0edc8a503b52196452886490db2294436482f914a223a3eec8a50fb90036417800c8ff320bc3fc47d3905e1f4a3e7c82f0f9d1efe44c87be912f226444b48879132221a43cc89910f1231e46488c690d72324435480d91922032402c8c91009206646e881891a723a4473488d91d22232430c8e910c120a64748828900723a440148ad91e622b23e0c8f30f81222e479888a90f723cc43d486791e6219a413c8f3104d206e479881a917f22fc4694895917e2252442c8bf1109208e45f882291272364449485b91b2216a3e8c8d90fa1220e47188829153238445447b591c21ed2438c8e110e11d9e47a8766916323e43b348af91ee1d9a456c8f10ecd1576456855c915722ac2ae48a9915215723f7c8b10ab91fb6457855c83b71fbc0ed47eb8fda076a3e0c7eb03b500363e0800c8f7f1efc00647b98f7200323dac7b500194c86024921486c30e841b0436387420d8a27bc53709ed132629c84c888df14ec23744758a7611d2236c53b08d911ce29d8472886f0f3421b443b879a10ea21ac3cd086912be1e784aea61f087c987521f87a2487a985c53f26154c061d4930087d70f441f5522d8a7e48b296fc3a725bd4bb629e92eca3c30f448f052c38a824b0a970c3a925c14bae1eb92eaa63f081495252698f3a49a2944c3d525114a2e1ea928aa52b1a3494a527187aa49c291dc3c9247548e61109238a4c70e84931527587aa49d292bc3cb24ad0fb602383ec87d30f441f4522f87a248ba5ddc52d17750aa61d682a8890b150c2424271843e09c213ac21f04e909ce10f82728a1714fc28543e587a20f92226c3d50899111e1ea8446888b0f5422246af84421aba190c3ab06410c961d58324864f0eac19344b587ae12d21bec3a906f90dde1d4837686eb0ea41ba4243843a090a13bc21f04ed480e051920285af088416b42db84420b6a25ec3d7097912de1eb84b688230f4c20844d98a82136226bc54109ad13562a084d4863f) (ReplayFast.packedGroup 6 0x3cfc6d894c6950337742608dd0948f00bca5e83e5084201a45fa94d9148e2abc0b282451b81291e02883cb07520eac1d683a702be2a345408a4714e601bc3e387f329ba39ec08587b904ba023c1388e48a9bb0eac1d3858324b24b6c19c82c10d9a536e1ab8e5aa9b33744735815f05d2297aa6bc7b529ab1fc411354d3897e328426d84df156553462b48448a99f0cc419a8c22a99b090c00792149713344c0348bf507520eac1d68b89242a003c00982430ad60b7a5fac1f103c62f26990817497130eac059877f1a2652f40f884d717920ea45fa8ab102be48540248dbb05822e22059c0b31a251efe2bf82ed0f7d532e1d18557095953263de8850a713160c9c49258a98f014403787c50f6e168ca6283a309823d22a62c57f0da24b6aa61c53b01a2076aa5fc2711c4d48ce1398e269ceb0ea41d5815f1c820b647354e4182160ba491947bf8cf2525a059d4bd03e20ea40f183ab0efe0eb490a83e5001e004400980290092010c02382430ad215ac2cf85d504f21efc224848b09ae05d496e80b31aba364c6c38d0702be130456240b38efe07c426b94c3297e09f41e592dd1a32390473a84c1016628a271dc8790fed1efe1d483ab05be1efc71d83cd012652fca608e75298709f471a54c184fa3462a5fc27d1b6d39d602883a907560b7ca5f87b70f6a0e8c086810b097e4b7473a54bf8f8a02dc0364e3b84fa38ea3dfcd9f1aba361c6b78d8d1a0e35a41e582e90216014404c92590f7e1fdaa5ec3ab075a52ee2dc8065048552e601c82f102ba48caa5bc5df0dd552d62b48019048552ce2fc9270a9630eb41d3866d295f040c15e54ad82ca01baa55c595264152a623b922aa94f130466954a58b460fcaa51c4fb24e1528602d8410a93f02642f9843aa93b199c311549b8b36526621183eaa92f1b4434d54958b36478257dcafb066a290aa49c42107c9524634086a4a8c316541f24e2387520eac091868d05bd38662fc861c9c0f311c19a8bb89c0719c415e4dff87520eb4a454dfb87520eb49be48158cf2042c6fd82cf102a204c33788cf025a0cf434d4dfb86660cc4096930d0d3536c634182d89ac71d2c0dd4d13a8c237ec68982eb1c460b9c70182e91b620ea41d3839d03621d1c6b14d139bfe094c70c85831a26381ca47c03d26cf4d9c92c4e138e8a1aa2706c6810e8a1ab2689cdff1a26384c70c85831bfe0eac1d3802f24b21fdc3f987cd0f763834366835702aa523a706c5c90b463832a47c06f00a2383620a8e0ca91b0ea41d3839ca917027c1385233825a48cc92c54878d9a0d5a689c2511a25384e6ff83a70756384c1ab83e528bf1dc43bf859b0dd5384e70c8dff02aa0d545cf945f1a2600bc92c87f70cde521c711859b0d56485c34080491c2636c4a44c10d024d521e70c835528f71b445cf54698b4601441d1545f87d6166c3688e229bff37fca3494751c0e51ec5cf945f1c320964369808b1c4652162cd83eaa8bf07c40f1945f2907022c0bd5481807251fe096947da466089aa3dd46b0bca517e2ca81f103c6517aa3cc5a3259951de1d683a7057951d601e858f28e74d9c11354718b5a1042a36c67b022212b2a34cdff07560e9c52b946d0bca51a2a37c119026d51b61d583a71bfe295ca35c7710efe1bcaa34c3ab074e519e5a58a5d06622d9aa32c105011951861d483ab074e0b6416b93ed0d0604246d88e2305fa00e42c682270fee1fd433788bf025a51840aa86cd06ae295c6ff4e1f917e1fd26b1ce1f0516358aa2ec42528b9518e3a3839ca8c30ea41d582d90cea1a0c34d8e22a8bf485ca2e804902e551762ca83eaa8b71a0497554598c621952a2bc38f11b151561c2813f0d6e0b04195830911b2206c41854538f364d5e1019356a7231a2c9c85451842a051c2a7944f8ed6135a9eec5bd27ba10a2a26c5fb0c394e4e0689392a897051c0ba5449805e1634179925180de49441135447809e00c40379445a5260f72a21c1970e26143aa20c7a90ddd50fe06980d5004d50f63d49434a8774cd41dc54398d8e0c9aa1bc78f0a320fe2a1ac20f0a9d50ce10293b8a8631adc09f830aa85f163c1f04cf589c2137467a52998c5e1952933c09f043e499a67dd29919f61854653542da85a460436a91daa85b1b4436c9184a857137c6675429954e415e82b8c72a84f1844395542582a21362a11c6fb258d31dea118c7709c22a8aa11c4db09ba2aaa8e7c187037146be5b988e9235e117c8e7412189c2328208ec121023a07e2a10c61315cd507e0df92d1031209daa0ec4232795506e0ff838f0f220cdc1da53778f221bec28d9376a8330ea40c581f8a82f062c1bd540b84ba502aa0ac23705514f8609f93e0a8270e0c9a8c25d26a150460d38114a81f4fb48f2540d809204daa05c2c121f54cc6103825d07061c040c2933106c70d8c4148832a813027ca0353d5a7aa0f8a999d333051d501e2fd8274a7430e649d05405840e4cc2a01c18b25c127fe19589fea8031a0c35553ff83d24c3c1bd53fd8e024f6a9d3c8ad274d482690480eea7f7104424253b78f3208149db53a9a75203ba9f9d3f303220b5a9fcc04f04694fce0e193f305b14fde30182768e4f1bec39353f58ec60c229f9c68b0a1d4fc6020808ca7df21ac45052638582498a9f3c13f27cd4fb608b82d6a7d7054426b53e9828e135a9f3c5390742))) (q (ReplayFast.packedGroup 6 0x4c05f4de387520eac6d88329007a37d4a2482270fee211c1f194f91bde116c0db8de29e9304247a455019dd200f4a7b8e230206364c6ae94fd29ff53ec6d554fd85fa53faa5ac591296953ee1d483ab1b613ba6a7b8e23057e3ba46e5803929f653f4a7fc2270cee04343f887f70fea21c433788bf095a04b426f869aa9fb0afc6c354fb85fa361aa7cc3ad074e199c15e54f787520eac9f64265845a099445454f586660cf45204d358ac634d2a79c0b3045209629b3c6710bcd3b8e027806e9a1b0ea41d593ed1a193956369869a9a1b3b8c72a8d5d007a0f2405985a507560e9c9b38d0d009e239c41f88491082483c3e787f90f7608d40379259259a0cbc0aa86cd06ae37029b3c03d016616941f088410f7653cc2e34e559dc600f472a93669edb19bc91b4e5587520eac1d682fd05ae0b6400f856f0d0609e46d58e5504fe52c47b64ee3857e0ea41d58ee327da361c17e8dca9dc7388c77483cf1b0202cc2d283a907560eb416b93ed05b2042400f8dcb0cea15bc01c827924b238c43f88871115212bc2f685f309d63be4a598ee2a9e719241d683a701fa0af2a78c10328ed53be276843aa9db039ca3b54eb80da48a42e354e99b0209f471854e78db21722a67cd69299e3632a70c5a30b8d537634092dca8930bcc17e8dc09e0b0594a244d139e0a089a059cd13049202caa6dcbaf066a30527a4c10d07520eac71182df0d063d22a5fd29307c152f601883e1252601b2a5ac6650bcd521e42987eca46700c442488410f9e1eec037833525993c761d483ab075a291e13994b504e102ce0598a471de7160c2c78ef2948f02cc5238d129e2f15a430e4f118c9218822e2c7bb0b893bfe2cb94869dbb157c2b486209d6f516440388dc9a8317e493a4d358ade1892697c5970e8a1a92523ca471a8252f43b8877f1a6a34bc7888f1d1d1f1baca3d4d2f9a5e00f4a394e35807a48cc1134dd180a201ba697c7710efe3bcc77f94bf1a5e092c74786ed0da62e7a69aca471a8252f476e8d35148e350401c94729a7700e40ae92509a6b291c6a094bd1e2e34d40348d3b29b637a40f8877f09ae10a45be84c127563cfa69dc0690d1e53846a094bd1bf638d4a5e8d3b1cb63ada69dc3a906b610a45ae4d35a97a34ec69a8dd09a77091c6a54d359e2e34d401e83c90b2e1de40f583ab075a089c3f887f70fe61edc42387bb07c651e436686a90d561d142b586750ade1a0412188a90a1e013400c805907ee112c2178d3a9e2f52f476ecedd1de63c5ca5fc5a307560e9c0178051044e1fdc3f987cd0f7601bc2e481550d9a295c1ab8e8ea90f1874795c56f0d4d35067958d411cca52fc17382e905c23bfc7588dcb1d1e165c3a394e69eb70554a434e5b8e8e52326a0ce5b29c20b9c17482e11a825374a468f5aa9cf0eac1d686ad0d5215ac121835529cb003c00d81369eb700f4a5e8f5aa9bb00f4a5e87471eb73b2475b8e8b07c253741258d289a8300f4a5e8f1d1ece3b5c6fa8eab0b46092c6ab80511a820f8c0da81b11eb611746d554e38e8e1ab2a70cf2b1d0e0ea41d38dfb1c4e09eca318e5e9cb73cac17582f3048a396aa5fc2eb1cc94e1e9c385c4a4671fcc3dd9478948f291c91953d780a20574037523387520eb47958e8127ae15a413f9232a7af0ea41d583ad0486006413f94be9e570ea41d583ad05b20b5c2b58ea18036090a6c3c3a907563bfc6d88e64948f291c7798f61048e352c01e8d871e5611441ef88490ff2091411382e11d41392604f82789b0f533c13f8e48948f291c6c34f17848e34ba6c3cd87048e35426c3cd871e2e091c69d4f17a99e091c9eb4d878856361a69ad4bd07560eb42cf85a30486016469a4d878ef20ea43c183ab075a361c2b48607048600641384f058fee211c1f14dd1848e34d26c3c3a9075a09fc13982471a31291ea5e8a471dba3c5c01e94e11e0a11441f188490ff2496417482e70516374475b81b11b0d5386a5e94cf04fe38d2523c5a300a200bca6d8ef9148e496417482e71b963ac414594df83623602a6dd4dd29b60f7aa6ec02f0b4601441d683a7109221043e787bb00da171c07386490579536e01785a300a20f2c473883f109221043db87cf0f7622d4037806d0b8e17240fe80c9016e1e4c309862f24d9533e1d483ad1c77181405582789a830eac1d3884910821f3c3fc87bb00de49642e4815506761b341ab8eaa948f1fc43fb87f30f6e1f343dd83a300de137c2e440b39a2652f41d483ab075a02cc2af857b0ac2158c2ca859b0b32090c00c801b00b209e4a678a471eda09fc72a4a4787520eac16f83ad04f2291c713827f1d01291e1d483ab05be07c43b8877f09ae1bac96e8e3b148e1b446a04e3b8cf23c4479f802f05d6130408882271c7612b2a6cc02f05d64962a67cd5127af09fc68c4e6ba7ae172270fd3870b8d35062d185c911761fe41d583a7005e4b6c92c815502ca0baca6d4a479e2239ac78e802f0cf20bac368869b1c3e4962059cd130166291c3bf94bd03e2135c1d583ad242a003c0098043048634d42b592dd1a82531e2608c908243534c64e8121156139d6337812e971317cc21c4a478166344c5238b8897eb2adc540d4cf179d291e990806907ca10845fa94bd005e291c7118a8102be531c0af87710efe3c4473a86830dd63c743688ab6a98f388c1d483ab0982) (q (ReplayFast.packedGroup 6 0x15042a18cb093af275c3e485411922150c29e84991792108c77b8c9f1e5e11443368f64979307cc0f2817518523d4c28b8bc8985330a477b8c9f1e5e114c0d98da2993f14fc2a1928b2a6a368c22f8f64985314fc2a18bc9264210b42b084451e5d1f2629e8543093a1f245e4c5410a7e33323e4c9d703e614f42a081e50a7e150c3e48cbf193a10b47978bc9092d1f264eb81f30a7a07942a18497010e1f240ba47d1aa7e3d0a3e4c5410a7e150c3e4928b1e5e1f44466c42d19211f462a08543190e145c0d98f528f93275c29e8543092e021c6a78c9f0f32039c19485411b461f24643851711e20d3c61447c98f3215040f281ed0c5e195c46588cd114620ec3e483f9286e145428b8ca326560e6c0df47c98f3218bc32b88cb10da00ac0e4927f08e20144216809300d602e43e887c8993f07cc29e854103ca14fc2a18cc1193e33b42168f2f092e12745e4d28b088a54d40438da30ac23d9422f8bc91ded553e3cd862f04062b4e56983b8aa9b1e6498f92fd0cad552e3cd83b2a65715049348c2e95a74cac41b49d78a8214f45698543157a0ca4aa58ad50c5e1e6432b88cb119a1f7441d926915260eec15a8ecd13ae0a1ca19554b856e0ae41578a9313ae29343ce82070772032441c88310fba4a149bf827d271d4f8e103879d0df614641c7945726e61c9282bc6cd0a7a15042709056a41b368c2c0920d007a0f846d186d91af21824128884910821eec3e7883f241e368c36b85410a86342caa593071b164f8c6e8554b9a16368c36b8d670b4a013c11985c700de01b4063863102c649b2906d20d1b45552608c84bca41b160490695479172211c01e83e0aa8b192430f4ba389be2e8aaa1c5410a7e0424086810b1b2e35cc34684bcaa83150429f953caa7f1a04974553d823212daa9dc3d7252954e617e8226a7c721043dd88490f9e20fc3db85a31d0e01442e393e300d954de6c593071acd54d629f85432a6717e422255318a7a14fc3a58530aa5f016c206520d8b0215042a194791b164c1c9068d66aa5b1e8c2979434aa571c4c0cb837aaa5315441f0533f80ca4cfaa93c7a70de51bd63d086f4aa4b0d24192552387b654869e985c6aa3f1604a7354978afe525aa8ec35904ed546e0298232a9df024c22b94eeaa3309f47ce551785d60bf47c555158b5a103aa89c56f04ed54461b292ceaa1f1b4434b550d895a00241d14f118bf63c42a85c4a30a2a142c2768457192554262768c92aa0f17ec31255058bf61882a03c29b280d3c4678885c6aa0719b431055018bf21122a7fcaaf29fb138464a54f98da2170aa6bc605089509e613c82d0a99f063429854af8a6251ce0c68512a8c716940278232a84b0d9416e4f4987320b72743c5a300a20fda740c5a527f139ee2d185c89cdf09fc8094e658c1e31aa713d0cb05163f9a6ebc45f07c5372e36494249b2715842af8477081e006422442c7806a00bc7be422b8ef207ac6b7822b05ce35ec0da8d99058e364ca2d85110856533c72d827f1b490b1e1738d7b0b1e00f472d8da5058e116c6e38dbba5e60f8a163c2e71af6396c6d284ed04fe533a13cc279044d08aea7c8d7b036a36eca6783a907562d3c5af82c7045536ee6cc877903d610ac288945b1e92364a6b4c6811abb13ec9754bad82ea095c0bb42658b1e00f4113422d845a0992164c58d0cf2089c167827990261fc2132cd810e3a39946e582e9075a2bcc6ff8e31075209745af422d84f21c745d68d5d0e3a35bc1328d6902160ba42c7803d07920ea41d583ad169e2d7c57982c9044e1fc43fc822c9b6f11446d247c18f8220c2115c0b307520eac1d68b4f16be08ac5794bad9bfe163c01e8bad1c4e51cc6db4bad9bae2eb46dd8e7b075a0e9c33894ae9b7736ec74382fd1bdd375e5d68dd728e9098e333926e8457098c1154def8b1e523a6ebc2eb05d237d25d6c3a9074e375c5d6827f073a1d1c6f74bad813202cc1d6827f1cde0ba40858bad15e608ae2c7803d079208aca6b4bad87520eac1d68bad04ba2bfa737c3a9074e518c7404dd7a9fe39bca7e8dd6a9ff09fca7f8def1d0209962c7803d05d2089c1e48264a9ff1d1c9514dc78222371a132c2650fe1371e33d84ae84f31c7413c8e5f1d62371ca7ec03d0b1e51ce1749472a9f71d147b6c5970d59099605983a907560eb45a78b5f15e60b2413242799eda53e2116c0b307520eb4116822b0fde1ed42f4808f04f153e613d82891ad237ec6d24f6d8e3a3db298bc15f00dd4a8e2cb85f90c493db61d492a31b760b9c5af835b1ed94a8e1d483a705ee2d7c1c18b6a968f0c0c5a34e0d8b2e38327b6cdff1b6d237e41d88de9ecf1e5c1dc4f4989da2e6279fc45b11913cae01d93169dd321141f04b4988ee028427d8446968f2d1c1c18b489d5715847954e7589da12ba711d2a3059d37a6009801f249d370633386209b0f106c2f34d0d8d3a3db446a471d857e1c742c7858d1b0d1c7668694f71dd2540438e94ff1dd253dc68695010e3a35747118e751b251c76711871d1b823cfc6f48e75807a53f26f4d4fb1ecd370601e82531b820bf4a394de3803202fa6e0c03d1e9237046eec2271cea1fda6e0c3a907560bc416c86831d551c766f4871d04a6370238ece231bba00f46f18dc705de089c3fa88bf2a0637d433b871d29f237baa81c3a907561a0c16f9449803e) (ReplayFast.packedGroup 6 0x12b629e854111990d8ea4a81e503da4c740dc40cb9a1a032c77b8363263a37b21b1cd0d01963bdc2cd8d4f06c511d63a485308197163c01e80ca83ef1d1c0df415980a6169c1fb40cb87c21df43b781590a7a15041b1942b19c21bcc2a18cb51a1a54fc7a183cf107e14fc66b8ccf094a032c26184c1108a22540fb871708ea3d4c3a2955b192911d62768527193e3cba0fbc53d1a1a2e6c1b185430a823c549838cb50a7e335ca9f8f431a061e040fb853319c61becaae8f5309da3cbcab282a9167218cc23a886f10d620ec3b3941b0e3230cc1dd8ecc82b320fc1b1876f0a7a15043be853f09ba13846668cd30de6056466a85190a623d4a0acc32906c613742a084e119a614fc6668543196208044388d0d2a7e3d0c1e78d030a663dac25680cb0cf639fc7b28ded02b249fc1bf874907363d4c61784ef0a8e1f041da527f9a1a15040f281ed037a51f4aad8c909ecb3d946864f6b9a1a54fc7a1810d022237b473f8f6586961ffa6d1cc6509ba31a2686c53d0a8214fc7b5927f286e3bdc64f858b2aaa3cbc7b2844f08a63d4c6d1853103661c5c6f6803b05fa34347a183d7252a4ba473f86752619343633b8d0ca86f49fc29f85432aee368c9458f2f2af23d9422a94371ea555e693f9577279e368aabbc3632ab23cbc22c8f652aea16646f68d4fa932057c6a75571808e487ca1b556f82061262ab3c4dd19c149fe1b181550a8249fc6484e4d8932387615c8496919b1384a1547c98fd222921b1d5671e5e38742f583631dee11443e48f532ade3d0c2768e4d119a3dac33b84af0016001421d88571191393622885eb10ea1ef442d88450876000c46448cd919a37b41b18ef70f923d4cab78f432ace3cbc2768e1d08a217ac01e88c9107e212c438843b1b8e026473f8e4d0d06045c16e836505123b32466c3631dee55bc7a195671e5e3874228803b021a2332ab7ce1d2ace3cbc1b18ef708a2150429f83d7252a39fcaa08ded0076042c466cc2911911f4602d929e8f933874ab38f2f06c63bdc22886090f921ddc3b7853d0a7e14c43e88da3036606dc6f6874f007654fc4648c931e86212425287e902511f4629f853d0a62145470e83631dee559c7978451051a3b341cd8c9526da306a1b1c53d0a7e1f4429888cd06c550de3bb876f0a7a14fc29881b70e9d1f46a1b8f430fa23dac70e86092ace3cbc3bb876f0a7e3d4c3a684ed0e3633721b1d4371e860d8c3e481f303ca05d426095311e2950deaa0836303e615040f2853f096e4ba40098563242e108c0ba47d18fa2166c1b187c903e607942608f152a6205d40249436aa6315042a195709c3b150429f8e1d1e860f5c94a9541096e4ba4a9f8e7f1bda004c08485631ed60bb490a8ef70b164be2986c2ed0a7a14fc9e785311dee1c5c2c5869d261a229270ece1d1b463d9429e853f2aee3dac33b956f1ea64f3c29895311dee1c5c0d98ecd0b1637b417d803b1d4604c2ab7d5772ace3cbc3e484ed2add55de7b295671e5e1f2429f947d1ea613b42608f1518ce1054649844f1ded38767b295671e5e14fc70e947d1ea6115ca9f95091e8555c602d8419081955b698e81baa8fb1d14aae4e1daace3cbc0498f651ed651f47a9956d2a823d0cab895751dee00dc2c595731c3a20faabac599264155ce22983e2aae355047a187c9094a55be29e853f19ae1dbc3be86eb09b6336a70ec5430a821f242608f15260e3874ab38f2f079a0d8c3da804d009e10340458d4eaadb02bcab5c1e503da54c40dc547da8fa00ccab58deca8fb3daca3e956baace55047a18f2f2ad31ddca85547d9bda163417e947d0261559e29f85432ace4a2c6d15567aaca3934a9a82851ec9559629f85432ac702ac302844caac3045caafc68305b9557629e853f0a6150de20a921686c750dc1b18aaf2ab714f429f85311eca1ddc3b795551dee556479784591b4606dca4a874eaab314fc2a18447088a0044aabc5612429555664f84511e5d033e239875b07f1032e06580cf0f69554e45f8696a4ff1dbc29e877d24fd50dea9a8f2f0a7e150c5638aaf085a2aea93fc6eb29a50d8e1b18f530a7e49fc29e8ac8a4ff14645634ced86ca0e721b1cacf06c637b47a987c90a7a07940f6853f0a8606ec53082e91cfe29647a18ced09b62b64276928b1e5d33b61b18ded286e29841748e7f24fe0e6434182d919da0d2c566543786c637b47b582fd14c129662a0853f2a750d8ea1b8e7f24fe06c46d1839b07320dfc676832906c60bacaa98f6a86c714f429f8a6714ca296452d81850e021e74103827d06c60ed2aa9c1b11b461d1c1458f64a86f49fc0d88da307321c5c7a9811705ba19d43418f6b0b1a00d4a1b86cd0d2e23544239551281a3bdaaa8c45d07c550de3e4853d1592136c566527f83ca07b47668a6124fe06fc02282e71cfe4cae08b8136a4ff07940f681bc9d474c3434e4ced99da3dac75182f314c133b65308ea305de0bc41708ecd1bda39fc0d88683022e368c16e836504fa3932660c6830d59328e068938e919b1ddc3b79321036a4c742cc874e8f931f240f9854103ca2b144668ef7283a05ea466c8cd1e5e150464f8c90919b14fc2a08ccd0a8623346584c29a56e04a25e4c4e513af220c42047c98f920ae429e85410a7e150c4eb8cbf19d632742168f2f088a111c64f85610022485477b49d793ae)))) (q (q (ReplayFast.packedGroup 6 0x483c1198e8105220c0435794090cea129c72c547b8eee07b418692d92a154836122920ca5b30c34357856f113148361f8955b0172032c3b7877d241a05540b886eb25b255ec2fd9409013e0a4413b83652af251ec017804f00de55fe119957da41e1f12a3dd47b1a5955ee1a4877703da542ea8593eca5b3160c6b38d0b0da24b62abcce0528f70be4a3d520d87e2045c05c9579241a50346c25579822e55de0228136aad3013c2e487fb0465559e04f8274aabb17ec44c54e38b2e538aaadc0b90bda5556aa28d60a5b300bc02792d8aaa715042a1952eaa1b01143bb81ed022e5584013809f2a1706c41bd5509aa120b841778e62aa133a341738e5ca59b1f3c42a5251889e54227a1c02f009e49426f9c53d0a822e8e6f98ba314cd37ce26d84e114c535869068d848bdb4c741f8c0b9019635842f68df307e23d0a788c5970d550fc62c193cf1b9e00f4a8588410f76165c1f8950d0cea3c446dc92cd0d9a09ec95d8dc8aa8b14f42a1866d286d542e29f94b31bb60f8c227947d1bcd50ae2cc922e9e8737dca15853f017235842f68df32966376c1e680cb0b060fc4a858dcf007a55142b083e1107e212445487f91e85551601e8df72856160c1f0950d8a7e52cc6ed83cd0b060fc441f884111521eec2f98f111b71542e05c8d610bda4f3c6f94f118b060fc47884f438be636e404f8277044e0bac17c950b1b7d17b605c8d612a1a17b47a18df72856032c1f88583079a22ac3dd80b91ac2040c065858307e214f42a1849d0da219242e14f438bda032c2c183f1017235847a185610b36373c1e4803d29f6376c22883e3107e212490788a90ff209fc6dc82891b9222646da8227013e09dc13a829106ca36fc1628230a9f714fc2a180a1089917b62f585ed1bb655946dc4f439e8602e46b080cb29f647846e754fba9f654362778ddaaa170d946e454fb8b060fc41e7803d08a20f8c41f88a90cea21043dd92cd294f1b34355543782061272a15c5410a7e19dc33c8de12a7636fa986cef707b549fe29e85432add35b66b695651b213dae16d837c9ecb3cd42768f469ea719b43114f43aa7e378277bd3d3259907de2a085430b4a168c0fb40b981723bdc729d5651ca53c5615e82450551394e145827d1ca53bdea9a80b88b8b17144204ed5826e05540374ca182e204da0fbcf1b260e388205ccca103ee02e414581b5050e3b526f6c6d305e62e7a650c0b903ee00d4a3e82871942032c2c183e11bda3b360da8eda9bdb032c0da88410f7615042a186d128f23aec9838e050b4a4b32650d575050e06d475a47d38bf609da253c5f3115111d6082849885771a0ca7d40b983ee376c15d8dcf006e032c2c0845307c6210c45e88490fa6024c057853d0a7e150c298956b0e2e37cc05c85eb1bda185a15dc515015e0d8c15d84592ad637ca15dc1f303ca0aec2118175094d0d8e29e853f08ea0d8a253c0cb0ede14f42a0877d1bee1bac3688ca0857714f42a184970932314c3368df305763024146936c88671ed425388a883ef02bc0f281ed03ee06ea1f8c5410a8616942d18db5260e37520fbc1f707e210cc7668ef708ae1dbc3be86eb19313bde1f881f708663b34aa0853d0a8214fc7a986d101953b360658f391dee1b447664ef78ede1df43754ecdaa823c8c6368541082a529c7844d058a82150c2d285a31c224c1c78448118ab61554a8646d78a82150c2d285a30be3382c9838ee088670fc40fb80cb0ede1df437584331dce3c0c36885f109da550477645f18a7e336a2f7c4f309e222ba219c77d03ee1dbc37583f1019610cc36880370b02554442087bb1e863b32219c0cb086616942d18f2e8867032c01b85812aa220fc4258f391dee21043dd88490f9e1edc1e4877d0ede1bac76686d70d9e1b647578f651e2a15ac2f783ef115210cc71285f120ae092c6e88d5a8be3092c214443387de14f429f925702b2136c26f843315b231e40b884288bdf341490780cb0a8214cc2a18f2f1e4222a42f985ef0be222c4408840b253e10740268d5b0b8e01b495782329ecb14f42a0853f1ea73d342768cd709b633327a1c0370b0214f429f85570b4a168c797955119b6338442285192aa53cbe2a085431c4a4c1c7904ecd9d9a3ce4aa0853f1e9a13b466d4f158a8214fcaa44ef78a8214fc2ad867529de55247a64ecd806e16043bb876f0a7a14fcaa88845117e3b3466d8ce10a321a5c67486750cf219dc3a8839910d639da766c5810a8214fc1eb9295023212f433a856f0ac61a5c34d87170e360bac74295450b850fc60fb83f09bdb039c324849c894b3524a988f0e87e300d47af95411e7a19dc065857f1e52024c6f695751de2114c2a0853f0a8632446498c8507c6129421983f1107d37b67ac84591ebe032c3b7877d0dd61b4464c4d038a82150c2d285a31c2e4c1c787486f8e8e3b1a0fbcd03263a07dc6f643f190960f3421c87b5115201341f8886e9bdb0a2c13e82871eb2391c38c8ec683ef37b43bb950b03ed39fe3a3950683ef115ca9f80af051607dc7a34ded9dce0a2c0578f2908ba3cd40fbc53d03ca07b429f8c93192a14640fb8c9a9a9f0d540bd4d0d8536090a681cddb1bce54fcab48de0993f13b46e3486f8b3e4a7c787486b822e0b723e0c30d0ffd1c662fd85970e8e19b430f44ef8a7e150c94544c3895a14f42a0956719a5) (q (ReplayFast.packedGroup 6 0xfc46b3954109de385470884c118ba31c42168c4e8f7f12b425380910b7a160401e87bf01720fc46b392d907961504260898113060f8441f87b710e220441d188a9009a19dc33d8e252a1a37f23dfc03d0b0212b4253854107c2211445f87bf1c2a1f062608c648f7f150429f87be8b8700041f044ad9a72382c2c08a6b1c22129c2a0853f0f82359c2568e17089e0f6c42288bf0b86385426084ed1999170e2a0853f0b7a0f5c94a95412a7e37f42e183f08f8334e47058581094e16f45358e110a8214fc05c80332ae6114c42288bf298e38543dfc3d7252a54fc6fe85c38f7e3892256cd391c16160425383ef0b7a10a4048853d0a8603fc24e864903660fc401d83e1109221043f487bb0b861f04256953f0252043470a4d399bf2359c69c8e171c1f5254ab84d399bf2359c0238a6b1c224f3c71084550ede1df42de92150b3634e26fcc1e503da16f405780b9024a06ec2de80b9024a02bc6fc956b1c4137e65358e1108b20d8c3b7877d0b7a34e637587c1193129aeab28df92a6a388427782851acd235e021876f0efa16f49bd86eb18da1f063688e248daf0bf417886d71c4a092c75746d785e2526c705824b1d25185e01693d68be305d421485ed82be2a822acc02d02be04a2253c5bd14d60fc425395411e19129e2de8a6b01723b542f68d39005e160c04883cf0f823cbc33b84a71c1e156445487f111ae089a2acc5e929f6156478444a78f823cbc33b83cf14d616f41f880b91daa160c2f68d390122150429f8543260e38e4a598e11094e22a42f485f31bf2027c13b86170fee211c47395750be1185e2f68d39005e160c11394d905f2185c1b286d6894f16f405c8ed50bda34e401785830fe2089c17984a70fdd1f061e78a6b0b7a0fc43e0931d0be11f0653585bd01723b541f885ed1a7200bc2c188e72ab621243fc82271c721f0470f4e398b7a29ac1f880b91daa38841448e1f83621b5a2f8c5410a8617c236bc5410a861b5a535c5ed1a7200bc2c185410a86057c720861714b23c34702810d0fde29aca3f82f70dad38162c18e0185e252e40048d3a94d704942f681e503e605d469c815f0ede1df42de8e011e5e1bac17e86d114d538062f68d3902be00bc7208617048a160c04886831c02171c2e486490d9a4aec710853d0a860a2ca1b8ed49c0317b469c815f005e390430b8a591e1a043445c866f02511f0617382ef0c2e1f043f745ed8bda542a682ce1f044d22f63a3861e8bdb1074aa945598be6226471c44af807254e20fbc81311520b442f4951c8123167c2d285a3012234e43e881f7095e17b43f744af8fa222f20fbc5a50b46024469c84af1c1e0bc412587ee812312bc2d185a50122185c17485a50b4607dc70780910c2e12bc2de80b907e23b541738e0083ef16942d180910c2e12bc2a085430b7a4c1c17482e701720fc475d81b11da9024603485a30b4a07cc3b781e50efa16f404887ef02f61bcc0b29578812312bc2d185a503ee024417e8f2e812307dc257868305ee16942d18a591e1a07dc086815f005a15642cf85410a863a5c983929f28f63414702804d00361f1476a87b505ba02441b28df89a0b16942d18a591e1a04340af802d0ab2167c2a08543260e4a7ca3d8e05009a006c3e287b505ba0d946fc809909de34120fbc5a30b4a16f405c83f11e723b540fb8e551e5e1ffc1868e0f0512380272ac5bd0b4a168c25788d785f2483230bc5410a8656022f6c4af0b4616942de80b907e23b5417781b11d7512be2d185a5095e3a3c79744af8a7a15042578b9b09ba2e5a257c617095e17b23f1c7c70fc517b62d285a31a7215442de802f044e1fdc33787cd00de002468185ec895f12bc2d185a511ad340e01c812c91af54c445ec24b1c1d1b5e75d93071c09185e36b8551291d130e42188bd0c2d12be2d285a32b0a3c343f785bd2af60fc405c8ed5008a1b643be876f0de615442ab948f0dae13bc68284c31e5e395446788d710e21fe41138005095e13b40d98d02898707cc0f2859b242e130ca418accab0b16f4abd9583aa820fc2ac0ce6d260e37f2abdc1f303ca04940bb85a30b4a1fbc0b0877d0b7a1dbc37995798db22b32786c5410a8638549838f0caa6f021424c4e558aa2155c72a550b848e383aa3dd29f009a01ba69cc5410a8634e49838d169d1f1a3c3b7877d0b7a3a3a906c3f101723b5417987ef1c023a5e1228e0e9c0315042a19307036238123f7c5410a863a5c9838e00894f14fca5983f11e72129caad87ef013e48323f7c0cb1e5e1fbc0658f2f0ede1df46fe82eb1d1d1fbe2bf85410a864c1c7848e6d1c720f3433c85f30fde1fe4a6c824b1a713ce6253955b07e202e4065853f0b3e15642d285a31e5e3b54a598d051e72383c6fe929f009a006402d8d17005e53643f8920d1bf202643da811125b3550470a520d8eee07b42fd827703620de279cc0cb0a82150c983955d0b4638e40d8827b1d753b562a085432a6d129e05c80cb0a82150c25385a50b4654dc06584a70b4a556c1f88ed503621ddc0f6837b27da0c346fc827b1c093b5602280cb0b4a168c797859f0b06045c2fd92d9013e383c13b929f06ca013402d8e051a2e0be401782270fee1f3476a44a781960fc408b955b017248346d7804528f6389409b853f29663ce452c8f4d079e160c0aa81711ab600bc027806f0f8a) (ReplayFast.packedGroup 6 0x137c6774ad589b62b52b1ec5b1082558ee22990b6ac73183ca1156378d060b6ab1ac2eb211d381e53d8333152d2f865f08e069a77162469d561180c25842b19c4df18c958c693f8c76ab3f567c5b8562f8b62102ab16c2190a9d588e2af9622a8530cf46314c7798ee50a2af1d5e92bc558ae19e833914b958a619c8bc4ac4f1e5c3cd8c80a5934b242d884289633136c58c55f58b2257d2b12c7830eea1e043b6920d2bea588e2b08646ac431e4467e561f8b0e55cab08c7830eea1e043b69610ac3b17f4224561b813a026c0fc5619823e0d9c16b56178bfe09d2b0ac2c127c1584e05381f8ac234b9c1214ac589b62b12b07c4e11865583610f822112da56644a8560b8032103ab04c139064d581e2ff8272ac0b18443098b8eac0700742075601810a05141a49254abff15ac2b78646abfb0cdc5cf51dd8f061dd43c0877b0c6a477410f82212bf9530e1bb94c306f157f619381e706f957ee2fa861eabf308741108320abef17fcab355f58b52179aaf9c5f50c4138563208e14abdf0544af78dcaaa8f4664aa3918cabe34fa4a7d93a2abdf1a3419355ed828e02141aa9254abd71354268814f081d57a61eb83d309a1579e11083d70d1a15e2af2c5e50de5578e31384d6abc31a0435555df831a06eaaeec0e503f1576e1cc874eab9b135cae684d0a6c7028c13a4869a6c621a49ca541b8a26079c26c526b8f3a07fc28e926b283557662969344abaf0d9413955d5803e006c07255d382a20c9aae8c76d0ef61baa966c05128d24b340364be1867a0cc45f055cf84163952ae6c14b09753a4e00f81891d25572e09d908a8f731f1c3dc55c9857e422a285c5110a16064496e55c78f3a49ac447430b903a0c2a46cc8d926e61c9aae2c5a32711570e26e8cd0ab830144abd94e0ab7f04540a955bd89c23052addc3fd0c8d56e691591f1a3e240c48128451205156de7ea8fcd08b23e0aadac5a707f556ce22888c8ab63054419255af87321d4aa8dc5a72a3556b68e8906b08a646f2ac5c11f2b1556ae08e84baab533e441748fa8ab4f3f040af90aeaa2f545c7c982e91f555696175901e99f300041f14cf399f22b9426e8cf2ab472a74604833d18ad56864fe832f13e1567e54b833b188d567664b86111935566e3088c24ab1b56346725599832e0df2acbd29300e556560db9434ab27013cab955918b4a518cac7c7fb0b8d563656584e119bd562e1b382dca7df4fbc550557faafe01b2457c6b3027622baac4c45107bd561e3fe885324ad561622c8470a86320d440e9430ab030144a5e557ba45201b2abcc23706494f1611b93c4aae700c4ab9441f883e016ca8a557380da55c694983deaadb062c1bc556b86b6455aaa9c847253d554681b84512069551e229903caa73027c05f5525a3824754229906eaa430c3ca8fc11b05b55476018804f28c655f4036550d841606e2a85c47924e953ee02d840ea98f54841f154c3814e09d2153c2a704e507163c881c4a7ab16049ea481585ea2052821c5fd208508ae38e822a85930bac16454238a32508a720c0391c813ade3188eb69c6b160471a4d3b85e234eaa13c78d284d23d61c588f4a6b3080c9ac50578b0e415a708c2051c21204601c8810917b165c45e54b9806e55caa47c58126311bd61d486f4a8ff1694a8f547b806e5542a3cc3a529854fbe2708c6ca72b03449ca5363830a4d8a9f5c20326fd4cbe102932ea7af163c1ed53c5828a5492163c03d058d4ef610793c4a747085494048e78792239a447c79d111d2eee29f8bbaa6f7088410f92d9873a4aee0c5837ca53f16041ef52958b160f8293fc6c927d548362d485ab0f0d422e359830888e70fe49f78472a0af11441ed4f39831a143a797c06308193c360f381df03753b562d8840e9d771e0c3bd8541029e135c74bc05f03f111be064846e9d2704dc0dd498182162602747ce8f05d60ba485d4e8fa1160bf48a74d819b02456417e908c9b030bac17490cc845708ac6c04e75a7220b7272ac54301b207e271cc20703fe2b82710ce2108b611448ca4e21a31211548c342ff85820bfa70fc605015614b42254e158c7a15e2708c0c724124c7a478c79d11e1382e308878d0ca937f6064862f08e5086e10d93a29bf3027c13b4d678eda1dd43a64d398f3e1baa68bc517263d071628d86fb0e4e4ddc47681c5277929ae10683c68be30ccc1988ae0885f1edc454842f1d0d092e2f8824b03ca07b41b1956c8daf02e409281ba8be3525412544ad821a39d2125cd390b7a1b5c1f89541094e17c425683ef1a2e16f405c8d67094e12b4535824b0b0200f41f0883f109221c43e78dd11a8a34846eec4c128d9359e2c084a71ace415caa394789acf129c25683ef0b7a345a69cc4a707de16f436b80b907e212b43ff830d14d6345e123842894d71df42de876f0de631b436c927f1af10d161a281768daf1b5c12384ac8daf129c1f7853d0a8216f42148da3024a07940f98175094e0fbc2de8429154117c625383ef03e607942de8a6b024a1b5c2f88d328daf1b5ca9f8eec8daf29ac253854109821b5c5cb4a6b894e16f41f895411dda130425384ad07de15042de8247085231924c1c6830d4d260601c8ddc91af165c2fd88bc90230bc411347bf853609c2256c4a703e607942de84ad0f7e382c408812511ae345c0ba85ec9023150429f85430172))) (q (ReplayFast.packedGroup 6 0x5d3e2aa85c8ae9b0284ba5c045017d5d2605080beae8f5d1c1f0443785fa5762001c84f0f6e216c41f843700060f8aba3c9d709c55cbe29d85372e5d5cf629b85352e795d1697983e0ae870f8497997418a6e14e433b84a8ae7f0284013573d8e36147ab9dc5390a6a057c272972b2e7321c4440573780224852b9ac88510a110d629d85370bd610d2a52c53b0a725292b99c88509c95cc612988111d595cbe0498436ae5b00ec1ee92f32e5714dc29c810d09555ca621b972790962242b92c05107e9495636c85cc80eb01d492a53f98bd610ea919c5a5009e20fc919920f27f15b5606896d4ab8f081cae357238d421a8c70a572187561afc3c354d78156535ab8dc0652e35173e2eb85cf0af15c7e00a8021017d478e8f18242ae3b0bf41759088a0370bac80d571b8b72103a9fbc36d27ed5c669c882d898db31bc5bd869518d95c5e86390b7089e4302344c6890d0a1e1ab8acc9b170e1a5464c57138cfe19f43c357118dce4ae2b87c2032e1b0e4453e570b84060e0c53e52f581a24bd2b84c5910bcd5c1e35d86b90af15c163af8722ae0714ac97645d984061762b80c145042a1afc982834d02ee5584a20534b869a4d2aa1dc5df2a4d1766a1d80f086131afc9e242c385860c222e8c5d10bb15bfe38387030ee634e435195cd080649e2220c441090917662ec9278adfb1e7c3a64d638416358ca8656fb8d4234e2b7cc1bb015e08b2b7bc4cd00c610429f3c6bd09ad01ce19593e680e301cc0008070914b162c45286791d455bd62af85632bd6573425d801b081d5bce2da8786ade3034440356efa41a179a56fc5610ade2b7ab76d2bf03755bae2cc9216add32eec38393ab0e995b9e3d4854eadcb04d409983ad01be07e40c4936e95bf1c1456f56e3843a0aa2b70d2cf05515af612296bcadbf080cb4356dd80be1032b6dc34923e95b661c4838f17c95b5e1018a7ca7b320c41a493d8900f18c432a880705315b56319939326aa0a62b69d43b01dd5b460a28172896b1a0425a56cf8ad6179a8ffd1ff071a0e0c5af51ffa3fe2daab01c56d2c052e16b678b6707222e12b67c38d0726305ab66c62f2d0d5b2e3178130ad930324a294f178abe3c5ab63c04907cd5b163008444ad8717dc30f41cd906a20c440e8827039a0c22b60c34f04265afe1cd92dead7b091c0b956bb848a0c9ab5cc5d70b9e49e2b5bcca327264d56436880e8497092c06541318f364d541d9412b82620014095464f885a18bc3c6860f0a361bec32788cb105e21b427c96b5839e11c2b59d4cf2a195ac623c922aad5f1e643c78c48ad5b00b41f056ab8b0252e2b3fc65d2cfd57d632d95f4ab970cd4ae555ef8d9257ba9afc63326bd0a9e2ff82a6ad5300c494a55d9805e4962addc7072bb156c636495b0aa1717f4a8554038732500a2f7c5370bdd10ce1e78432a59356ec9644ed588fa3b52b53ccad194e138455a5655919a59546705661a00a5982b52cc692d4731b426d8c64a00f0a2c13f9006a00b0a248025679acf241aa802c28b04fe4012b50c05b1da95a7e2d48646ad3b0ff493f55c3ab86337ab4dd03b04fa4462b4cc59907d5224e28f88439126210ab4bc58f1a2700f4689569584f60a1c8035693802a4852ae1d5c315954c4e3cc93130ca95a0eb4183b8ad2309fc886568f850e4042b46c58300a2494ab45d03104fa443ab3dc28b2cf55a262d8847d0c8d5a1eb419338ad0b588caf95683a64e594a5c4c09917115a06143827b1fd93dd613d8f74a6174c2ca80567f8b3257ca97cc10d25f159f60af94c4acdf160c8ed565d8b0616242c791bcaca3438c13f90d09f4b042c0868fa48d3b19e434e4ebbaca2315a27fc40b1daa5974b3784ff1d7559ee13f8f7494eb0ccc53a567984fa44baa8cd5191f0959de0279252aceb013c2c49253805e494c1135673a24209ec8c65671a40a05eaacbc3df0062565ab37ced52cba006c25d50f180a2013c87855a18d1a5682b36c589044d59ae13f8f98acd309fc8815667904e504ab07d60f18452ece19a8bb2accb07fc19e83b8acc70a2c81d5661a07a09f488d44b7823a12dab2fc25d194558ce550963318d959763bd85b12bd658ba5efc20703fe2a9a2f8c5f117be0cf453c55ab8f061e04ad555938b1e564a1dcc79b0771596e199833d14e54bf697e8652acb3087412c5657986e583eb078a90acab334c26e8acc958b16949c448cd919a2b1456456538f361952b28c4e1153956ee1e983d1085146ce233886111392f7e2f88bde965b165c4c14b038b6256ea57ecb2d15fa5854581481990320bfa8d7c51d07f12dce0f381ef015a4812416c5fd08f211121d0c3a10d660cbc16088b1104220b41b0d08b039b07341b048e996e646bc474846108ba46cab27c053046959362959344ac9745748b4845122c159263f488baac8f03240638b2e903f203440f5645aa2e36049668e8eac23424c1749132a62b1e0c3c09611262a090ab1fd63f1515568609184ba941314a43a649dbab42276c504833b139d276e19b833913b556865cf89f1067a272a4ffc9ff2b4228224ffc9ff06720ccc4f649ff93fe2e7aadac0532b69590e01f808c8813102403353efa7de31a25a1c4dd16852d0627084df168159062008066ac7f0cec5b3541b8eea1deca0d4cf38ada15cc3234adf8d561d3256accf32c7e2b5456f563f89c2) (q (ReplayFast.packedGroup 6 0xe2454857878e8a5dcabc2d21b247d5e0e0a387218d7a1352328c5fb1bf1033e06480ce85cb1c84955865082af19e41728156aba71b24ae94ef79dee4a7abb5c4fb2b41539e2d294e6ae6705946e854ad809e52b293bc47924ed16e62dc8245247e090aa32c01900225192b82d2290b911816055860504e95b8e34484baac935ccc428561f814a11ec22356138ad6158c2f345018a025b12ae4cd9308ee485c007801129a2103aadfc477081d55962cd86acaa5f1d2435654e98d0213ec25d54df85d60be417e9086a9ab535417482f7228d535685882e72121520e10a81450692520a9a5c6bf26954ece99a80eca72f0cc4b4153698f565daa992c5610ade1ab297ec08b0112272a96fc59529254b1ea4a81b896cb2d941c18b74a00f15bc25d4f5f8a824e5a7acc51d258d3cf69c882de9e53158c30e4f0f82a21b2411b83269df3133c20941c9a8060de438686ac81e72f8457240ed81da07240794ef183c607c40ba488d87f2223427c4ec78e124ac2758c58129793a7e2af856b0d5938c61c99322918b4bf498f4389855623120eac38903a923165578a4b1c622b3c15a82b713aa2b2c05b86110f1a23d4a2c93b51506231446081c7040a062c1ca881d250a2b2495792b304b60ca41a1835106ea29dcae48acc9c6338c415a89d49c630adc7184e7fa4f64e5273cc7992765391e0c695bb0a5a06f4ba681be9c630e6c10692df159638c41a88acc9c631e4c1558a4b0c6238c49579285118219543098aae9c63096c12e93a11505385e13880a32c25379e1a38dc18d7e1bca4b1c96312c2009a55bcdc12bfa2ada6e0c339067a297a6cec5f9089535265468bb1065a2da2680c5d30bb615e25fcd5bf03f12af62b985670c492ac613d901093b315b42b385e691cb0e441c18bf891c35c748a682e92171071621681c49193184c30a8ce690df184c30a8cfe905715cc2b3861c903715c42b2861c902f15a42b085e68f7f087cb7144ef8bc21e9c1a586f2882f4ebc0dc4361811605e21afd007224209f48254307860e0d7c1164307860e0d7ca6f8eb086bf02bc14594e91bf63be2183c28904f63be46fd8e3085a311dc20f42cf822a010409b819d247909e60ff820313b107de050924482af169418185c91166483c409823500120b3a04bc4c128d102560fb82d11de20f2401e858f04f235241b08f29012a36741af80b90126114c18383df082e4c9204ac3611e5209e46a482d11de2163c01e83c903ee340429980af2a8a3d64144958908a23b1c41f88490f9e105c037961f03fa06c46f3830702ae1ed404b80952751105e027824b0492385a1b0c1f72aca391c13f836125463d6213cc54304f23c3c2a0841d2a5d09e613c81f7082e092c02980cb01220b44778858f09de4f5cb4b883f1082483c3dd82350b920cbc1288e9e89df559479484531b3a129604f9244882f109c29e854306be367407f8671093d0d7e0fb8593051609f41438f591c8e3b1c3a3866528990b460fb859b05a23674145827d050e3d647238e7f1d8d0b460fb953f1e7a166c0f9854103ca14fc27780471e52485ca4c931d082a35246f381751e1e057c16884c115a210b455842d19a9254fc79e812503e615040f2854302be13040ba8abc83ef07dc13cce4704fe09f440b41f79ebe1634ab28f29103620ac01c82fd03ee367414580931eb209e47789369297109e62fd82fd00720c1c1af858d29aa559479483cd10261ed413c88e11c2e014c02784a484f30d641b282d11cf107de7af882b05fa0c1c40d95651e520f341af858d013e09e44378e791192204c0fb82d10b3e105c1ac87bf1c2d232617e80390b1a5352437c09f05fa00e4ab28f29079a0d7c2c6836504ee09c42f485690536385c20b88a929a9105e2a085430122169c0658f0f082e102a13cc09f1ebe20ac17e803910365594794858d1de209e473c83650fa621ba13cc82b1ebe0bf401c83072aca3ca41af858d04f221be7ac845126d2232213cc2fd007216343e9835904f120ae40d886f019620ac46dc5910bf63702415c81b1bce3d64145882a90df379c2de80b9105706c46ce481b9d8e0a1c14488179b3a55147ac464b8b22199c30f436184fe09ec4378f58860f0434085830686bf19e433b83079cf2296479e42ff8f221844b82813083ab0cbc16086fd0f161a541b088e50e460754415827f06bd075634a86fd0f160b04197836111ca1c8c35988db0db615f440b82ff0072207418395cb211616940ea813d0742192c09496490b8d0d8640d882706c1206640c882aaf030634107852b03794b861cb92e0aeff1af4268522d8b5a102a0cac529245906460ca8190ae7f00fcb9f577d828e5dee1048174aed35da4391577990861482bbbd7652eba1442bbad23f2b4248d2bb9c5970c395dc6bb28579087e1442bb7c67f0d023ce2bb6c1970e260de2bb5c35304260f1abb4c8ef107629f2bb3c59b07c95d761ea85972eb939966378e65189906460c88026a6eb4dd41da44d983de13629adc19726b55d96385870f0af15d0e2c59742aec7183c77d57618a7614d465a40038a7614dc001575fa94a34dab9cd7392e8122263fc8888aebb17e42bc575b806e5cbc42b83e28cbf197c3c357598a7614dc04c85f308795d5e29d85370a7214d467583fd19855c9e21a97272e795d563d397538d7a1baaba8c1b31be1) (ReplayFast.packedGroup 6 0x253c4de834f10160adc4e249bdad9a15dc11085670d4e479449e4929844208741a18321063e1dac0ef83c6901724a40fe96cd138e1efc06389bd101625724dec7930f7e18c41d28221043e065c1bb8375137a22be37b817f0a6e22ba405c9292d9a271c3df825d255e202c40e95cb2e1f0b0449e56cd86a25ae63d58a6aa75b08349d6492b882610a23dfc92b055a1efa4b0c0b712c15ad6b5a8931071624f2b5ac393070e2572b3dc14727cd55c62de82588f7f24acab887bf055e1272b35c7912e1d594e3179682a577088410f92baabd3087c710505b84060ee24dac975071625424b8c971070625623dfc92b131e0abc3df49a9a0b60dfc4d4899d136a18bc956505bac9a14ac4d1c769286923ee10196cc8f7f0ab42b99571004211242b3971f0c4254b4ab887bf0556268a3dfd571043e184c15588fb016e416c808827b0f7e2694b6489748f7f02dcab8878d0f7e57a44b247bfa736080c06096870c521efaaf4c62f019210b4b64926d12da07f4b26852b2bd2247a47dc9091206245c3178391255a5a1c48781ff2c9a14ac47d95e98ed24bb24d1c913134625c44e295e581924e6aab8c0e30c8a1efaaa6c1fd0f2622baa92c2b90c4154661039686a96f19b415e53dd8e0e1d429a1c5e504b14cf63c686110e454ac613e9020a1fb08841759084832f065c87e47598ace15dc356472b8f2e1762394c72b0eb21ca2954c0172d7219828eac39b25610b3611a85570599472e1bc8375238b180cab351b5831615941bd868b0ed20b6c1a18a6a8aab081c3178ad28987155426151ad8cba19a4b8951ab873206f28d4c5a50b061722614c03b1851466e35d85baa33300ec0868c2998520f82896cb8111e22d9a2e7c0170e1a1c442e750fd8442087c389837c95a71e6c56950618b22187282ec35320d141561029380a09f1e9ca5b5041acd63ed273fc6311cfe594a81bc7450c4939e63d397d89c4359eca8c4bbb8eea1d424dbc7ab0f4e0af24d9c7a92bc926c635f8324935b0e5453549ab84261e941cb83c6934f00c4ab8499f872e0af24c9c0b7286525fe8fb902c92d31dcc3a8492daa4a41748da84592099248e81a844f206d20be7109199231a113c8d0481b8f7201ba327c1ff077115d69118e7a8ae341ec17590828acb0e54bf444f9a1fa0bac89644f5871e0ce4447446d877642c21ebc3bb2cc1008e436882f085a5ad499e4017802e008a1e8ce791195005e00b83d087ab08240dc81e702ed0f4e1aa836087a30f4c4d6857509b6264c1e883d30a2a15942b883d708da18743a583d488db15d44c9866d07a10f565dd846c87a754b42ba897f0922206c4c983d187a20f4c1eb84f90c9e0f5422c84f5208913e61e983d7124613e422990610982414a27ac4c120810f561e883d307aa0f5c27a464f88be1144327492387a20f4c1eb91b7098246aa486c6312559193e1e983d507ae413c26090548aeb264c4d38923121a269ca9697cb1366206c1e995e90ef60f541eb84d303de12140f387730a265f2c2ba85651356267c4d889b70d4a10b4327860f0da24752486c9a7121a248ebe989232f7a5f2c4d9490d892225fa2efc453233511b61e883d3136626b44d584dd124625fc9b48969040e1e7423685df08521254244806907f22434954899e88db25a43ce820712fe26c4952889b1142219c44587db118e46a4496899f268611b2496c969040e26c495288a10fb60f441e997c9091624b44868631018e4f74aa651a9885a267cbe4848b125a2434a2c845927d513e61e983d507ae472c26091c489eb46b426091a888db13e427a875f098211b2bf9c6bf0ddd5fc6888827d206552e62c794b8afdf4544810845322995fb636a91f09b7707b43c34c9f807a163c2278dbb193d5fae35f8320afd3062c1ba44b18a7214dc25857e78fba4faa919d233253d13be35f84eeab13161cac457e5a4920f82ab8d57100dd5f8e3b987690ddd5f86276949eac9f169cb2757df8dda5f763b9874eafb702dc07657d98bc21bb2bebc205241348241fc41d78716075aa6fc63126255356a6f94d4afab081498956bf85d24552834c20d2d7d3dd67ba8f7aa037406c83457d387a60f5cbe8c14709a55f3e9ee8656af9b0854b7357cb8d7a57a2be4c64507a60f540718484af8f079c0ef81bcaf8b5eacbe1d1a104fe445abd5c27b051244aa011c0172f5619b401157ab87a20f544748992804715942b883d107aa5eac4c940178206008c00b80beaf831eb4a1a475781c61d5abdfc2af04e95ef627089aca153429c85584ed21515eee2ef9754af734dacb6381baa78f0d349e357b78c1e4c4abdac2092831577e10495deaf67165c31057b1a15e0bf48d357af8e7e1ccc3c357ad9702138452e550188ee5402bd5c62111d15ea691e81baaf4f3d8422f8d9e9e63117c2298f30af4b16d435e94a09e4b11742298f24ad4318e4b504473840211cabd1c5f50bee1e1a239c0d10c6611caaeed61b2bb95e8634086acaf3f1e7c3794a97824648d253dca7b152e0cc41968b70af3b0bc4a3a579b82961c82bccc68109755e5e05180a50c0d5e563bd876d0de5379e35086a30af12ee63d58de6952f29a41958a9696ab0824b72817694f72d5453d833717715e4e13a82712f23180c1bc578f8b6a1af42094ca180823282bc6c5810b4a531abc5c15108255e26340975c9523))))) (q (q (q (ReplayFast.packedGroup 6 0x4e4c9af8ca325ea527c42f87c32c9d259e0e8837f0f7e25bc4d0879126b25b5c41c88310fba21b4942854926be4bd4015821d04422524ae989b92c9e202c3fe89bf0f9a258e26f8dd08e4f07441bf87bf074a258c4b789a10f2214ec31993592dae20e4418883310da4a1446993931946259c4ab92bb032e1bdc4dd8285115a1c9c279882092cf09743df49638f7e07441bf878f12ce50149b69359107220c428e85190fba21b49428549005626744acd39326be328c97a949f10be21643e7884d1ba2137492b402584420874ae9880b12d6136c4b9401d803a07441bf80210ae6087c224971f004a0e6c55e875912b20f5c4b182b71331258e2de892d23e21bc46f649598ace5a4a012d71f0ae6008422487bf0522159c00a82bd2a5a2af4248921712ee07441bf88e90a5624144af8985273225ea00ec7bf0522159c0108573043e0054224971f12b20af4a968abd092219c490b967906be0074228845f20b100760e8837f0f7e009400e8021002a258c4c68907133659ac3c8883126b24a141428ca292b35c7c0e8839507362af415b89130f7e087c4cc8959138a185405b825d20215cfe47a8900ae4723d44ab56f983d6078cb7c53738b261ab274bc0631d2d1c8e3c6869506721c8c9b9954aa54b1474952570fa75e06ea8d5c18b23554e660648203016e4dc421680ef0eb64e643ea5707a966112c3008752adff082497781b8926318bc49845af84524b9c2d7824a9033206493150fba1f609fc8a256fb81c2009ab79c20903ce06e4b72c0bb017a481246cc7910c2a0e4446c52bd840a4af2b5ac4d124fe1b0416d55258142011c05f85990bf25492a43c1e100aa4a021fbd48707ed5abe03380268047146c3178022ad1f1474bdb5587809251ba2e6d5872c9d172e2e685510b954c5e01693168b6316c4b794b5584920aa200bc01716a9379e00b8de69a03005c6805671802e5ddab20c0172e7d583600b9770ac13005cbb24191802e064220bc017082d4ebe00b93ae8ba3005c2e855c9802e5bfaaa6c0172e0d50fe00b96e4a6c3005c9b0540b802e5c8a9fec0172ce12dce00b8b729c2b005c70a51dd802e47729edc017287d4dbe00b936ea4cf005c93352cb802e4b2a9e6c0172799186e00b861a8c6b005c31a52a1802e4a820bec01702f949e600b9278a40f005c9035205802e4812313c0170c4d009e00b80268af3005c2bc53b58a56086a9bdcba3173d4c560128015026d43b622c845f21d9247e110821d123e25027f6c27f05163fb2980d0d704fa3ff277cc03707b936ee35e952692e307ac6dd495d8f1a4ed22dcc0650b710b0e229975a827b04f41614955a6f607424a5c5b51df1251e2c5947a927f160c4084075828601d213cc20704f124de35c96fa92531e74b57491b813e4fda48ac4152b91037e00b82910f7e037a27fc5b109fd23fe2d993148d4f0384b2043a18dce1a9a185c30b1069074610f891b03a219b449f41d19236087c0e885670ae61884081966083a3255448d87bf0442087c4de81d11252252ca05893a83a30e840e889bd041a391c4aa891b0f7e088410f892904ba43ec47f8947058224da47fc18527f90e860e889bd20d21efc489863106a20e843c98914874325540e8820d1c8e243c380853720d2246c1a88929122a23fc1d088fc92ab088410f81d1260225524adc79d26b124c63099686923724c4324891b0f7e159c2b9895b04ba1884081821f200a25724adc9310c92246c110821f03a24c042b385730c42254c309810304f62572498c91b0442087c0e8930112620ad44b849318572246a48ec5670ae6540a48dc91d0706246c48e838712652476110821f03a24c0448d893112a1246e15b8221043e074498087bf137a41a448d890112b2031c3188351069e256c48e879303fa254c497c0b70c2649b248dc38703a226f41068e4720d21efc1d288fd127624dc06386310a6e06143808351069e0d0c5cf891b2a9a24ba498c38d126141563cc9054a7071e8c9c153b192e6202c4a049c785ce41c248fd2ff123d270e31896868ecf14d43df83a5044208743ce9405107220c40ed8767115926f63df89b585220af24aec21f2d1d253e318879927624aba0e8c1d1043e2af449fd66102065c7a0e8c93f03a2088410f83912fd226d249fc7bf03a2087c4ba893f12ba0e0c12e89bd129e202c11090fb0aee159c353893d05d644724dec7bf03a2087c4ba893f12ba0e0c12e82212e1e43ea49fc221043e5fa2457c6f70df61bf4b06482190624a1441c83a5018e080c46e830503b5202e110821d06965faa3b3c6b12c110dde869827f21d1074615a87bf0442159c2b9821f1252202c0e882b71296159449f861f0c220e2c12e911a83a3074415b880b0ece0ddc49d476783a215dc110856723ca5ae435343778f7e088410f8a6b0ed20ddc1aec8f51261074640587bf074a0d3c1a889bd0c621e344e188fd173e246c06386b303fa271c45789310dfa4f6c0e887671162203441092af06ba572a9edc7bf0c62031c0fe88af27b624c2457c7bf074a088410f819706ee0dd44578936938f088410f89c69387088410f89c3138f1594b5a49c390160d442b385770d4e26f432482210ae6087c2b289c30d2a187c30891a693871efc110821f2816256a4dec9bd056e24ea4dec221043e0adc4e181d50aca2562405c929122e) (q (ReplayFast.packedGroup 6 0x1a40f9876f0a7a15040f2877d0dd605d4b2a4495892a2416a9a8904920f24247738f3508ba55146c846d7892a14540f281ed2a8a1b5c6c84495885e14f42a19437120d10be29e853f0a86192424a8445085e19c4065866d120e3cd408189090afa126420a84231e1234fc02880cb0122171c45988b90f6e1f3404b93172b063c8a488c04f00a2129a217c42f0a8614fc24a84450a7a19b4ab78906885f19b422a844f1dfa105478d84231aaa19c432480cb0122160c21785c70cea22cc3db809725d23d1a217c3cd0b06171c21788b2892b19b424a490f801e378a3b3c0510ecd242e33b86791dda296473447819636147458f44958f021ddc4828607120e12544848f35089e3bf2484c45b08aa3b9a24ac0470ac248bc24a9538920f241c6d484571e69241e23084551b21241629f8543251655644828efd08c23612482c45b08ba36a2481c51d11e12406064938e91fb5a04869827d1fe5197e335865e91830bf4b1a48af85fa3fa2414d06f04fa44c2407ca4b09c22cf2405d401022e1ffc9a581368ecf13040af810d09ca22043db887129951496b5a814b09a513ce2c986e71305065e36883db01e3211442088bf0f7623e200ec0f111fa065c078801d03a224f4279839b126513ce279879b0f3a24ec246893889e71efc06381d106fe4dc449a435d84ba031c4078839052e1d6cb854197803a0d742448487032e1c5c07887bf0a4a18c427982052d1e24d21aec01d032e0d7424682b712ee07441bf876712de22bc3efc615040a3d623b3c1d106fe1efc3c89359116220a21aec35d0a4b03c449d435d8e2e03c43df835d03a20e543b3419783a20dfc3df89070a4a244c31892ad121e065cb9f4525920e00740e8837f091a244428e936d056e240a078c0f10a4a088410e87df06520adc46089011016247c19c892725fe2532405c301065e202a480c3290bc21bc2460c33b065a0cdc9d848b18a3a4db23efc0f1056e03c43ef88b10a4a07442b3857312020e64b8f862511820884482827f2b49241613f906e92031efc07887df116200740e8837f091a241412e890112a2256c4ab490581e21f7c45885252e3e2306110821f20020bac80947df8f5e1f7a458c0f1056e242c0788525003a07441bf87bf116212344148205118224143a683990e0e25841d880b71062254cb338994920b07441ce819703a20dfc4b080b726da266c28c89949183123441481d106fe1454ae38960916319b40784829816e265a3efc7690f4225522e6d03305d64052078c7df0a4a074411089bd0776173489d882905d21ac40784829843e5fc22e6c7df0b99208617e908489e713cc4cb480b929a0cac4b948098d7a1bba3efd71f05e614943ef827d0a4a088417090208fbf088410f82e121fd1c9e3dd8e810602060a358c1b103a1173629285cd03a2088413e82eb05fa40540d890fc8b9b088410f90f905d64442292c5770ace1aac29282b7003a07441bf87bf1016123424489050b9a25bc4a4899704060cac05b83b1266a4dfa2e6c95f0f7e07441bf879d26b202dc4bb45258aee159c35681d10f7e0a441cd82bc89e71efc31881d106fe270430796df104225ba182c3bb05790a66307968281e308840e8909105c20eec85040258dce4efa00ec1d106fe1efc00e86310e4e0094063829901e25b7ca29940510624a1414292ae853308143cc87de81e30074078802510524cb46fe85250e4e0094102801d0f3214d43df939f07f213c4279829905160fbc3df8631074a088410e8eb70caa4e9c46586b1098a51e409c8305064e135c4a24299840a1efc06387990a6a18c41d2943327521f542639285115a0a6418285cc8a4b009400e80f110524cb439382050f7e1e64404880f11964abca2c88b1293e21749cf88950a4a0fe2458c45508b23842414c82903a120263df81d1101220a64d2839b12c9202610280c70fba03bc3cc88a307f24cb404984570a4a224442593f9293e253a012c0f103a2245c012839b1205009607889090e4e1efc00e81d106fe501441892851946009412e890081e3242c00e87270f321efc31881d106fe031c102968f1012184432a93812846232c46087dd10da4a14078802b10521efc4ac896490531c9c102801d0f321efc3089381018e18c432a88cb0fba03c403480af03a20dfc75b968f0e2e151432485670ae6087410f861f07ae127c12c968b08420594a23835e90131efc00e863103a20dfc30896de8ecf1efc31881d106fe24f449989350c1e5b7a393c7270ece0074404882183a21efc4e083952e4520263b3801d004207442b98395089226a43df899b11ea254a3b3c1d107361c9e3df801d0c9226d20c1c5c91eb601ba012c64903a21efc148899f122d007600e82b7135d007600e890b03a21efc0128727030627044d0839912ae0974b5b8ca308562024add8829282626ea0c1c7bf018e07441bf879d03064dc44c641838f7e07441bf879d26b2501441c87dd0a9200ac418928510da4db4319939326be328c97a84570126060c2788958830701441e681d106fe501441d879d040a14d43df80c7074a22c4262925710aa213c006885b293e060c3b3882112851c9e0e8837f0f7e25944ba839912a20974b5b8ca308562024add882926a225b2012c72712ce25ac012894092d707441bf940526da20e4418851d0a3221b4942899d0f7e) (ReplayFast.packedGroup 6 0xa2c77e47d18b5e245c2f18e690d060094039952f0129178e0128073012a2334065824b0b0602443a481b52a7e245c95c859b2a621b3435685c90d0622cc73b85e30f6e14ca2d7c8cd0496032c2c180910f6a13cc01c802500e602543a4953f07c220fc42087b70f7646a42e386cd0c92236c59689830abe1f442d7828b1b2e14cc6c548db8f6a009448b8d73051609f474288d71c5123360128073012a5c443c247b580e602540db802489e7009403980950e9206d43c2891707e213cc6df40258f0a09443da8785122e01cc04a88cd1a5a348417b86831a2206cc68580250171233649d80cb0f6a092c04889170b062294092891f2ab623342e488b3241e3a0418088da919b1e1448b853d0a8223341a488db8ffe0a2474248a58196244404881f30a7a15040f283f102ea4c5c46697048f6b1ed476d88a5051209ec7b888db1cb1229617b8df700e6025405c88a48f6b0be43da893b84a61e1249ac02f1dc51ed617e891e8f0b1ed43c28eaf126a0be474649358f6a1e1449a8eae9273007c13b493580e6025417e81b51b891e163da89171cba01cc04a81f30efa1a0c49a824b04520c943ff82d90f0a1d241b28e2d1982165c13f8ea8926b1ed448b8e5d126a164c3418073012a1ab43a48784926b1ed448b8e5d00e6025415d81b31d520a2c6bc491785ce0ba448b412982be04a248bc2bf0f6a01cc04a8917126637141f897110dad24ce03981b50129245e48b891f9b9201cc04a80b9036635fa48bc7b504a63a32484c9cd0656273a3dac7b51212247a3dac3290efa07cc3da8325122e092412547b5922e092c2c98073012a54fc19481f30a8207942a187b50f0a05dc3a48933260e093c1788de11baa344417084c102ca36fc4c185e5154524ce1788db4922f0ca40398095122e1e1448f874905e20b841f88dbf0b26330248fc2f105e637da48bc3290efa07cc11483250f6a2426039809505e60bbc76648a5836636ba3dac32900e602543ff81b52a111e163c28dc505de37223c2c2f105ee3a323bbc4c10a665324a3646b78b1e0bc4689469d812253e2094c06f0fc604a230dc5410a8648b22f1cdd505d239b22d7cf470a663c6a1eec03b025e4adc1ee45338982495a276c53f0a821b5ca9d87b51bc112562c682eb0d3910be2a0853f1d0a54ec7a342ed85da22921dac15f02c2349a1d0c0c90c5e4d721c3cce3251a3352159c039271107b62c5931107b5076e3b7853d0a821df40e6c6ef2ca9071e26d8ce8830b1adc19582c1039a0ed2039c4950a7a10bc5c5853f0a82076ca9d81850a7a10bc24a8ca500e6150c0e3928b1eca09fc14482b309da3afc0f68e3e856714fc2a0953b1d86390c0f6c365013e0abc13841db830a14543bb876f03b61d3448441db8a7e150425a81850a7a14fc2178495194a076c0e3c1c71ca60a2c7b241db830a14f429f842f092a32942a1928b1eca0a240ed84ed1d8639dc0d882e91bc1076e75f8e7303620ba46ed41c79b52365c13f84ed1ad9061629e842f092a01cc28a81e503da14fc2a19533030a165c0e383a117ee0e1c0ed856f0d0218943a381bd2aea247a0edc53d132e0acc0ed8bca87431ddc0f694032a0e0df2159c5970f0a1ddc0f9876f0efa0c8c19382290b5e092c30d83a083b714f45fb83870582398c3a382b70739071e0c28683038e558403982af0a2a07940f6890929c64e84a0481be838f0614341851503ca07b4a7181bc830b242429e842f092a01cc0c282b3065214f43be83391cf232a20c2c53d085e125429f8ca50eee1dbc28a8751030a178c559837f0a823274299877d03b6074c0e3813f17960e6c1cc8c1f17ee0ec438093d883b714f421784950a7e32943bb876f0a2a1d440ed8185830a0e645fb41db892a14f421787770ede14543a8837f00e60e6c60f81db04060ae450e42b3856e307a0edc39f0a7a150c6458533076220e4a3c81db05662c9a2f1c42f092a178c03942b381920acc50e45e382aa150429e877d0242413c62944a7956e308c546833b16d1125624a842f122d12560aa80730c9210bc28a853f120a24cc49a85e30196125404885830b8e22e43e6884727ae34cc0178dd100de013c25344958eee07cc3b781e5127212543a6493983ca07b49e79575037524d629e854305721262499c53d0a86022ca9b4927983a1464612491f8a7e3afc75a92511d8501ce0398909885e14f429f8907920a3252039c907085e150c484891f00e6182464b8c85170e306c317838d2a3101ce28a842f120e24243bb876f0ea60e642a0877d0a7e150c64b8c91192632145c38c1b17e61e643178701266201cc59193c5178d247e2178909122f1504489d2911921242629e8c94920f14f42178c95085e14fc48285150eee07940f691d5073655140df49059936146464947b585fa3d3236bc6d71bee0bac6df46d785fa0ba474444318ade158c310442f8dae24144838431084210bc29e8543092d1b5e217853d0a86125c227845508ae1b5c77e95451b091b5e2108430892b4c740ba4431920a1b5c22b84952aaa125448286d708ae10bc218853d0a86125c20a95451b1510c624a89050dae115c217853d0a8610c424b84232a8a342a218c495120a1b5c22b80cb085e2424aad802d00a20f3429e8543093a039c03687c50f6e3a1c21887b52a8a550a484c495121255d41f84909824a))) (q (ReplayFast.packedGroup 6 0x54c0ed4d278b2e40da690c20910ed344e8b582fd212525d6b5486d112ea2102688c7390d39342e242849c9a07166431040f18da203c4b544ce98d3a15e2670c18b0d3530762c094c697f30bf481f4be1809e1694a754bd3960e291419e8b1c979f1b5c05f4ba38bc21e9c96284ef172f0d8c1214b2daa4e1bc42cb954c957b045c0134ab7820203d40ed4a638b365e8252cc5830b1241aa4e6c20b031606ea4e2d20524852706169826f004d26febd68b9e937b064428749bb83d6078c0dd49b9803612f24dac0ad004d03ce5f08e0701e526a6615833117a512be2c684ae9333266496749a58c4e134a4d0d73509c5267e44284e2933b1af4af5499b80e62e7a4ccd4432ac522be457906e932b150416d498d931a414c13e9122931b09fc1459008930b582428849838752173c0f2497b8326063c01349778dde1ae416d49758f76172a4afc4cf279105b60b3816d12be066420f49738152112a4b7c5911c3125b6198833d179d25ae1d5814503b5259e06e80d3093d259610584ec92c30d9490d495f803a1b5c9b7495b8f4614a42a7495983ca009476a4957842a051c0bb495581be0aa24a9c29b0c09254623b9306929f15fc1759252929b018402e81da9293162c98c4945803e04da4a1c19903b5250622797e0927b3b5c1758e5e9277029c0ed4933841a062c1ca81b8923f0d540bc49178892111c300850e92234ebc0ed490b8b2e3db4992867d0cfe197c30f48e38d7a1bca46dc6a5119a19f433f8558919b5b3c3524025804a3a5a2d8c0250b61197e012865e914b00948d64853804a4aa23f7c0252e311fb601295dc8fd30094bd447e1804a5e8a3e8c0252dc51f0e01297b48f730094bd74017804a005a3dac02517f11e1e0128e168f0b009479e42cf804a0b3a25bc025096d1df60128e748edf0094b7746f5804a50fa36bc0252c351a2601286888d3b0094b89469b804a478a330c0252e41186e012923c8bc700949064559804a19822a1c0250de9150601293908a7b0094a0844ed804a506223ac02524cd0476012811c885f00949e6441f804a4a9a1e7c02524810ed601288e286c7009497342b3804a4a6a125c025254107e6012923083e700949304115804a04520f2c0250f0d076e01281f8839b08247868176821b14bc97840cb8e96188a05cc0251d2e103a048c7a92ea5021e3419424804b092c01281cd0a7a150c211847480e72e0426d8b7c804b0244781890b039a01a401280730ede14f42a0877d0a860ed406586eb0afe1b44b2a869b19c232e4b5288d1010e1eec8fe869d01924af204ac5a711510246039809503e607941e780b91b0a024408681b302ed043604881552a7e0f3c77681cd004a05c46e7810d0072340c3f287f506c60f3c0e6809102e2373c01281552a7e3bb40868d030fc221c42a1841f0b261b9c7708ddd280239a2048c1cd0a7a15040ed8c77084e150429e83cf00e6025405c8d850366373c01280cb01222e8c15941db879e01cc04a80b91b0a10bc0d98dcf0dce076a217c3cf2a7e3bb40e680250ede15043be85431be62e7c379841f1dc21304531842709d90d8e92c80ca81730d8c05c83b5804a2dec21381cc86c700941e785412a7e3bb42a181cd06c6107c77084c1172d0d8e0e6853d0a82076cb2a808b2d49076e0658091004a1b3415941cd876a00940e694751a650736039809506c6073419481f303ca05ec0ed424b804a51d20e6c1cd076a092c6ad861b004a1b3437380cb01224e24159803d1a221564699424b83e607941258175085d092e34795411a8a19dc2f1824b0ab301cc04a8e0f2aea342c1458d54849734cc01e824a876b0ed42ac861b804a2e7c2f1c0250a7a15042d7cb9b09b62e5a2acc5e50ab110be012853d0a822e6c5cb84dd085d156636680250196024401793888a7f303426e8a8a89db009429e854116fa13745c043b5804a2dea0e6c1e503e613b409281731a4e0ed401780250a7e1f2c3f281cd29123a6a0e6c76f0a7a15043be953f039914fe01789351ba21fba276cdc500e602540f9876f0a7a15040f2877d02f6595437781b51d1a01cc04a828928fa3aa2217c02514c10fc62b586aa84970094699925b1ab5009601283f10a7e14f42a0842f0496186c2f296548497092c6ea82fd1e4110be29f842e804b24cc01243f184960094039809507e206d427643f18a7e0fc4217c24b0ede14f42a0877d0dd659521f8c02500e602540da83f10a6610bc3c2855905fa1ed22acc24b0f0a356c71280970b5d0fc60128073012a06d442a87e9085e092c36b83f11bee356c086855887e300943c282fd0b1a19dc68883f10bc61ed61268db48bc7014442a87c310a60f2c2d387ed046617a414882612bae36e22d7c24d019514fe0128073012a07cc0f2842f036a05d2279c02f0fa250ba217c2510f090f3e03983630129092e12585af119a032c2c1802500e602543a481b5122e166c3568683114a3482125c5af119a092c06587b509e600e4a9f89170a7e150c21795331ac2178c6998eed1dce057c48883cf021a024c3dc89348bc723343da891700e6025401284f30196092c2d7842f0b06024401c874907c221043dd91a90b8e1b343248eab117910be2c185e3085e342c0af96ad0fa34a4c49a442f8b060a2c2178d5502be46622f1c8db1b0916be3da85af0bc636143e8859711b7) (q (ReplayFast.packedGroup 6 0xd401c8fe2a8f31dcc3b486eaa8b3535cbb68e3a8297135c268814b29d1511e5918c9718362f1c9cb8aae897b15ac25e543f8b2e1ce4a1bc7e10c4150ce1b185789e5315bc794542fa85e0bdc173908ca85f450c17490ac8b8b16042e283e09e3b077c0dc40619e3a01824e0c21f1381236628d88d8a72f07fc9cb441783a2105a37ac2090de948862da92209db707c476d542983a25bca5aac64516a94e3e2e895c8a69f1a2c9c7414982924d3aa12c03d285d508e21196989297018c4a55421810601f4044801d004d0d8e1148362a8331e3417241c9831607229cbc631272d0bfe1c882fea36b0e548da40cf840a033aa09c52d2dd1504610496eca7b30bdc17c90a09e9b0ae400e8f4ca79b07449b78db8a6c357e49b053c9867630da9e2c339066e2b326e4c33715552ede6e4832b2c5117c62f88bb694e3519c195833714e145de2289176a763047c0ed4f559eaa116c22e8da49eab3d5422f8d989ed7136c64a4beb83a24f6a0c9c01f03263daa0eacb7718ae2fac62c81d5177d4dd63c89374870b338c5ff838518652f0e5e18c7e9f9f189c26a4f4d8c6a3d32546c20115193dfe7e78f7f08a23e127e7c45f08a63f3a9d4c11d0fa14e9e28e8c38a3df47bc54e53998d7a5e7a736ce6d03c94e463d08752a71f0da416c53878152111a9c0c0bb017a009a9aec3690ef925964b2839ca6a31a749df53358e124022998c7750ea54cb63cb83b2a633510c25c8ecc86c702cc1b153118ad215bc36581f2a5d327341ce4e79a51239e27cdc27d1f35445e143827b201938be6fd8e2e9d173a2c13d8e2aa203408c13e9100a073445c13e9038845708ac11652e7af4a1bb2954c597255138be6bd827d1c5d4b769c39258a57b2b1c5648519159d4aee16d92d89943045465052a98d3a1a92731c6c51cc54a9e9d780aca207440c13e9024930755344c152a18752076a94dc28904fe4462949c063028e104a948c5a52b1e3a02869c27f0512434a918c58317c13e769188f9ca51b440413f9168a4cf53fc64c52618ad2104a92dc03d2f19490613f828b201d48f613f82891f352ac6b30828715610a0e8018283204548c613d8fc0a45b0bcca3a520dac9e12fc1808be2a21f443c13d9168a1af435c13d90e8a3df137462751e3a40a009c08a8176a3ab180c13951ad8c0607928ccd73704e145ae7bc828b1f6943f614390309d6f0a2414590229d6b0a2c8b8428daaa211648f74285850a0a34140910e850b45a4142910086d73ad41d58c2d06d63ada860d5d32e3649fa75ac3ab04e61e1c3018eb4a10b5a2c145827f200540de13982710ac23c22809cc5326da3022808c1470d9530966169011075216c4808836b01712f8e2d586ca91cb23945f1838b1849404613982710ad2582a804c7a10e9d3dc67b88aab14e20ccc54550018e6a17dc3124fe58d7a054a7c4cc511626314c604933117d53dc6a6d8331067a2f120e2c61503892fd6a148a9e950332544788c1a866b2fd419a965b15190cd619a8a809edb05840b28f889ecb0124b754f5f89c22e6a7acc4cb03c93d3630385789e8f16443104a5194a22d045a24f3dab16076a75dcebb18a53cd62c987310edd390e1be870d1c853c8e05084849e433a3c47095812a2d3c6e2c897091e2e1d0439a876e9e13004490b4f038ef61db437747118e1a1c446804a97952e48fa77ec3a903ca39ce0f98e729bab37543c34eed8bf22dca773c7470b2e3b8e3f0861e9dc3116c22e9030985b180c6164edb82362652766c7132b313b0e04f839504e122962cb88a50d5937de0d58df69d7f1eac471418f831e076c08d837c9d6f076c75ac31503c939760128412985b0db41394bef8d124b72239cb11153611cc6164bc397de2f0c72e8b809d5f157c34d4ea9af0a48d2751c02508213a8639b87072d8a23a274dc3630d353a5e48b88e89d1b3a8416d4e258e6e3892361c6c303c93a264898c949d0b00942064e79834623a26f6cded213d39de3cf86608a4b070c2924c459862306c28b8c32987b30f46224e758bee39ce38685789cdb3d7c362857893db27c44e5833113d930f654d84dd187939a65488c2f09ba30ca731c4030b753716abe806e976f2edc6e28c429cbb075463e4e59aa2e3604ae08e8e9ca712249834a2b9456146451949cf8402273a721c7110af138fe0b281611f2138b6818902908aa40b2714c11d25b938963a181e492db1b44817433592da0cd270bd63b21812ec67f18fe908a23f9219ac3351761384630a94209c1f08240dd46c78b62103a361c6c70d8615e2703c2910f7e0eb4134836b240a076a6fbd449017e054c36b4df38c0207926f6c2e92271378e36f86e503c91fa610487e89bc317ec2bc4d2d8a7a069c0cd8d2c9bb715043574dd586d6076a29fc53f1821373e39a874103c937265d7832f1829371619a8a9492bf018c4af4dbf814603926c8cd910db21b548d24db9841206e2580cb010662294a6dac037183936be23b92889b533a8c0974d978c4a1c0c2bc4d91a2d61b448b341578da615fc0ab4d8b8ea21dcc6c2c5bb24f135fe3f087b90c4935e604f91cb04e135ce3cf874e9adb07a40f081bc9ac31dcc3b486ec9ab706b40d081da9aab1b243f04c2982be5ab46148849001235163e793169a7f057c41e929300e134ce1789480879f011ca9c4061879e069403084749a5b) (ReplayFast.packedGroup 6 0x10a21b9c30f06220dcc4b881da8bbf47b4c1584530bbe0bac89f5839890a5bee06e96fab06f1f84b4481e497771db45dd478582361e124b4c76b12d14c2e9859532b06b18c40985833b0021352c18d82102e960be0b481da8bbf177c81f5821835206740ed4f5985ee0be485c494580222512618d2eb09fa3d64c104be598622c245f28869184d60b63688ac4936b100423f847713693d7e7af8a609d931b44764582ba27a0bac8c75829a7da1abc345941696a72dbc5a98af714ce4e5c5d3437383b60dccb2d5827a40e0c9a8dfc58f0b1a160c8df4e638eea398ac12cb6b173a5b2c5c8582385ae1fbc16c811b090257fac10c68925c548e691c8f38b03f2e8428c8b98b03b2e6428b8b86a30f115c22e9186adb35b6461c838118094c9e99383b8b0371464633581984126012c06c76b3019605e5b588f11735605691a9654b02706342865811adc61272c07d1f9300a0c9ac04d809085160363b9877b1cd9602e0df818926dd60261ff849cb00f1abc16d814102e960160e092d110d54c9e9938652b0073f8422990a6b0031dcc3bd877f1cd925ce2fc8972a5434a8416d4cd58b6215e20e3ccd5038e338a300c60124e9290e5758b0f0676290abffc1a5179d1fb60d681a10fd94ad695a8fc908c23df2977c19b25dd24e6301837112721e12289d6090a255fe60da92fa976b2ed4bfc833906562f72af2cc0b189a283463795e518b52ed6bfc8bb5065e30da5c0cb8118fa0ce4608516f809e16948b757fd85225642bfdd4dd0a255fe65cf8b6b06662d3abfbc0c727355fd601d80311f1d5f8693c874e817300940ed80b901ba009abecc02503b6028c0134bb7976e5f6249dc0a312755f665cf8b4b06662d9abe9d3631ba95f2e5668a9106722982b74c20326ed242648489eca8cf006c072811a975f1aecb744a71a8ce29c4545832d175d37de05f80191bed5da63c89768ac7f5db4298523da47a3e72b15cdf324e110260a784089f8f117c7e34dc9ac7e58ac6e48b9e9e47026c791440981c210228d6cdff235a37e2be4ca15067a2742b1fd63f182945e63388258a2ef5a448c04c43a2f2310c8bb8a9498870cec19b8c42af5b5eb4be4845d08be45fabe4d03108b640b2b62d4172a565b12bded2d32a564e1a8bccb9f16de0cf4533517786722b828b6d17922da116c8bb5179a2e245fc2279178acd300c4bc644c387c6130c60e528dacd245c2887d10f05124a32bdbca710a7d5ed656b8ae309b62ba2bd7c0b727d54b5ea938a898d7a368a53fca8915360e2c53f516fa5ae171a8b6d16f08aa45b2bd6d17122de118481257a99f6e0bf47c656af815a2dccb5757a38e8a188abd0d6c702f15e1616e94d4aecb5d94959577789225dc6a968622ab2b1eb4aca576584365d6e33680caae7f06dc10d4325ae360c92b9bc11b05b55cd6964929908514a4e94984288f5f084c3d783c6ae47257c24244f984fa13e2b90c1b103a25b92b8fc21f2d155c660f181f102f55c4e1e08c2d03c94b560f092d4ae2316b475156f38abe4c82b77d32102f15bb613682a88b5f16bc5cf56e18c8a1d5c07196e0aaa7178c2bc4325ab62102c79785b506495476a31951d0ffa02dcaa956e38c8a5b8ab74c6bd08215b8e07182a89ca7394c2144a8987220e0c544559b89aa595294cc1e50b621b2a035c03100d543f608183ce95732ad43088ab8850b17fc30181f885070a1414190309d6f3adc87e963c9843566c610520387820efc6168a472c0e480c0f2831d1ba949ee0819538933f2114368899e8d3f33f426f8cf08d331a7c2a986988fc71f8c0954dfda53249ec6fe56cf906e231cb40496d92da40cab5bc3fd09395ad62cb84310d555a6604f9693853e585a1e8c3d10ca55a3e934883311a60bfab45c6e30dba092c34e9372a67b0e4c99e8e0aad031844329533d8ebe4cf2b33c11f06f559863d78a6aacb7046c16e563da0460a2c8b4563b85b6070cbcd5635a3f62b12b14c2e9227915c62b882e905fa43fab0ec28720d5586eb3191a28e2b1c542084b7f96fe2ddc5b38aed170639fc5bc560ba0ee0ba486e4d058b0616946825005a8e64d6c38582de9b0b359c6c24ab1a00a2ac21b6c36d07390d9e187836703b528a65148a2d09ba2752afed1db051641b2afcc2f905ce453238ac7150b611b0e39c872d0d8557ae322963cabbb1f4c1544f1d83ce3c72aebc1af0346076aae4c6f10d7a5dfcbcf8a62ab831dfc3b886eaab4b06ac0cf81daa7630b74aff877c8237046c9d85599a87e188a731ce6324f1563e31b85baab07045409b55818f521e8c3544dc18f523702a7cc6bf0dd51bb63bf87710dd947de1788bb092ff47dc4bf94f9089e40a270bd09d05d244da5d8cbb11c2e116422f90b293eb165c3f0872d0c3d272e4fb89cb09ba27d2abecdf3088955be3078ce2aac715bc222555bac6e1a0c950c11f02364a8416c55599be6112aaaac79f0dd955463569545abfe1a726f9c5fd1be5368e6d18aa0aa874c94bb95541867a57f2a9fc73128f154de3979478964b2c9426e8b26aa6b092c6e781d0a3df47bc62955318d46092aa8cc6030bfe378aa84c7451dfd53fe311879f287e1baaa7cd1f7204951f601e947ca6f31d7c9bc54d188ee5344a7d54db8f3e1d42a65c1e109091b0e1d586c2a9935734b2a54c7ac3a1124223870f1bc5522629681c0a8fb)))) (q (q (ReplayFast.packedGroup 6 0x42f622d845121793f167e48fc508b23df2292d27f0a492d060d68bce880309442004a299fb212bc7ff44018cda007412994770802165c48587390e5a28a436f86a119aa10a2514c4010cda5ad2285c58107b510065148f5316821e7ca1a8a290cda2d041a882bd1ea61e7c1aa834b0e2e094c8df9477048a0ca421495d128f234e449b85b129b61af494782a92952142c24e840126660e64696865105b22384a8b8d81185203c47448feb08ba5afa999d6b7302d28a67a9866d16820d4415e835528ee091429785150c120ca4c41849d15021af4b718a2904b602dcc0b8e692b860e343cd933307652d067a9866d28ee094c5478b4106924bc408684310e821cd49ec4b418cda3d4c547810d0e8250d4336987f06ae18241948b40abf357e4c1557ef9dba1b2ca1f41fb83f606ea9d3cc33274e306a493c9270a3a61e24e7c205139d4dd61c89374932b5fbc4ca588799c6146c66b57ff808a5ffa66ac7e119a962162488622b1071ee4c40c645093961fe1dd810cb0bf026c0724a8f8e96043253aca75151d5336a66985e997f14d429c853b197d0d8e1b18242b0fb1b649ea587b987e146c60f5879924e145c62049f193e22dba431c86311d561de5b495c7171561d65cd8b870a3a2e82c39c2a51b7d61c63d486f2a28345041709164965b199c596586f8f9a00240375803b006428a5d9c5e50de1260e28b851d19b9175e2eb898293532ecc4d443a18f1a0e82a07d40f1a255b1691596c4af7b48acbde54d1883a53429aec76926b92e963628ba4a71b0e549c6570d8f52238ab76c7912e19036e06d96ec96ab038c5aa52a78a2a23a255ec2211579378610f8de09313007415c8988935f007415c89ae9e6b00649534ce1875233824c1c7a7130539e60cf8e789d431cf479a48db8e6a3a821c0c59311b506161c08184ae0f0284b834723871e1c8ab38c5972ce14d763ba935cb0d718ac31688a8b03f607c5cd581dad2624e265cc6c125d52d06b2a969d2b1a2d043178abb957632d42708cb8b023344c35791e49ceb39d4a0b4bb3867a2eca580cb01161d362e3d28d8ab0134ebc0df56d184760aa2abcd57903de5052b4ac2452dc60af2b33d69303c93bc616d966705b139767788e5ca2030a1c880500b850e5a5413d844f201557763ab82bc832f15fc0cb44cf899e076a16fd44927420b7a49cc93903c94f7615e82453021397695f8429289639729ecc429093a11f41fe9298823f0b6c16c811f25a5391e11b82bc8d4f1e8c29493dc821b10c431186a71c8e06cc02289692e9254e4add93a12bba043497592c32d824f642d756b7b03a2e6a9ecc86b008a02fc04d81a527b205a4900893d128557763538e47222f0114a2481369c8f1a9ca2484310c46391c086808b2efa445c2d7513f86925b4288bd4d51a260d2416d4e478c4654b472394d51ebd391e35394490862188c16d82dd27425024a8295392aba0a742cc85910106096418784ed041e10a4b5b96548d4f1a9c7238133026a08242188623003a5b0415e80df2072500c88b91f9177606fc37a81890472577288bc6a71c8e04d409980df075a188c0868431033a6084690816927b216ba81cc86b0d5e05143e14e47b0761a9c78e87c31b7206243e982090c460434b6096bd30220af2353c62330d6083483483430556391c12982512a5a1a9a72ad117207125ce72a85de8d4f188c10686a723d62eec0df8973093a12141fe96548d4f188c21886a70f4a0e9caba8733227e10a4c0496b70d9561ae311952d30d60d5c24e969d2ca961ae15e86a70862188cc3591f912d255e4357986da3ca3d7ac35c6a70c4614b44a28d9d2caa12741fe8756b01708dcad846a78c4607042979489307661b4c358357041a06e4122825112e61a9c2cc95f31a151a9e78e804b30161a9c24e586db0d60d0c19483ab0c4607042978515057a0914c36829f0f720c44a6a9816b0db07042979810b0d7188c0e0852f1a263d7e7af8b9ea7b3082400e91e51a2621ac08b86af026a062c4b596fb093928fe51f8b9e9a2761849ec8d12b0d30204c33c07b004d60063b5980093e308144f8586588361212c31ce7506f5618617882ef05e642c2c2fd309048561761218258b0b710a42438412a5274a4c0bd56ef88465bbac2cc42104b128fe521833d147d615e08d82d696072c0c2684ba5880613425b6c24500cd2d4652f8b4d16d22bbc9cb8b8c95eb1d7c09840ad831202b2532cba516da2d44532939715e95afeb5f90c89a17342c2505855a69e586474d5853ab1606ea3f1c15f0fc5085610a8174b0a30854a25584f882a49fac1cc01d082a60e424e584d9cc647ac0334a2b945628b2685c4151a15612e0d3819b083d4c362c0930cb08f428c17e918eafdf0ea416b41918322144a742c05b083a3b5272ac2f905ce5fba293c8950a4d2d0e16781b896835634c23965694a3395474243bd877a1eca526ca51168229345294b4194a22d045a158498146017c072476f8e5a1ce43b7584784f25a0a3f1c7e300dd602e1068416a32b462422991949cc70744c0594109863398c7364a4d89b6138452646898d1230c2c22c30106ad610e2a58ee2b03753545bd4f6bb03631ba648cc991ed63242c20cf291e2e165cbae95fb090960fe971953d0ad62612c1ec34b048560ee0f481e103710c9e4a28137240e045c193513fb06e) (q (ReplayFast.packedGroup 6 0x182406a8c0b162e60d463540d580d607c406981f5074e25940da87790ee21d3430480852e32094c194837f07520eac9f680b302aa0ae4073848b2aea0c1c7798971304a34741758d5681a701ac0f88211010a05d2035c21100d602f406980d483934dbc0bb4159833660ba06cd605173901d65c5987526da2da2035c0d5026604d403582530492021415682b901f603640ac81d10ada164c40581c91f8a174cb4580750fce3b54b0392772d5d15b60ac80d900d603ec15a82530492084415682b90ada4d2c2bb85b72a5a14ac24787a92e6e4794831457780d605640e880d5026a094c2bb45b780d615b42ed95ed02b2074406c80d501f604d41298211057260840ce92052e223c0cbf18eed057235cc24b84410a6115b60ac80d901aa01aca5580fb026a0ad412982490572584c81c92ff23ca2e7c2db98210ada051c295848f0a962f8ca87985d2afa5fb22dbc1d1026a15de1088075301115b68f28b9f30420dbe0a3807282b3036406a806b057206d41b78fc52f9a036415c849708d60dbc03580d51f8a1b8c36e8ee70ba604cc07d821104a60214977887729ba5c440da837f29560ad412482ad02aa039c0ac821f0c0a30b41428de711d21444202c40520250566710898d00e201443e287b707ea056426090d504fa3fe2202c90518a50dbe108806b01b2094c04292ef01f621dcb8880d5026a01d40ed896b036a52ac15682b906de50d4a1e848f0d0a1da44ec88171e3626f422288e918990dbe129808504920ab4b5297e31e0606d4a55813501f60ae407384972a1e121494b96fd0c0a3994710835f21e252f206cc0d500d604d415a8253010a0ae42f288f723ea543c06c8bb51d6d03660358253056a0354a5585e509260844042928123ea06d415c813511ee543c15680d70c0a23a464840d7976a421206ac06b04a602140bc406b810a01aa069c1330ad901ae08184051c525b1c7148405042201ac06980fb01aa01d40bd92810822257cc4b83f081ab08440b487c303b6066c10882ad06aa1e1c1b78ab081a701ac7148133026a034c75787e723ea084415682590d36157c2b583f10b6e626a069c2b903d2034c06a80d701b24b549ed93cd0ace15dc67987590d5654fc6f1406bac020ab44cd94bb04b2266c714813502660ad407d82112c0210140b48beb0f86076c108819b1cc601349f6815501ce36bc0358b7a9337101471480fb1d5e266c37882110fce0ad415696010572096434d8edd252550a6bd68c4ca52731345da97ac933706d415c96010de20844156807530564a0415a899b2a5a14ac24793c125265b145c286f11b220a3462b5293a81e418e7328b7e933706d43788f7f281e266a7bfd4032c7d3abe0998135042205a41228beb03b6066cc264beb836a2facc104e29923e08440ba9429057205e41dd837f065210147bf848f311538963b687750e9d101620282110916389471486f1263a4a4c214855f0ad616d4c4d4e2986aa1012712c91f080925ce1b298568adb5c844a181b117d5101610884052502122c156856d026a096498391f508521f9c757456d86c210161a4834f0422124c245856d02d2040c07d82ad048a60843e181db0f0e615c0cd9289080a1054c2644058422398c02681550572039c21484050b5e01acb3c8ab080d725cc8ff806a8adb122c24983490422055415c80e7289605d49a68141285215b420a8103055a504495c80cb077a5cdc71490630b5d15b610881752852050ca25848b09260d3c15c84291cba4b244a5856d2dca50441de8e250b620e743898530b13b094c0bc5791a6c65e443c35879aaea4c842b09332aa1f2474c3c4685a5c61a14a20950e9d5f08447579214b1371bc4bcf86acb1334dcc39781f8b12f5e7c74f4ce98b361b94a8c8ce8b12b1e8cb1658938b621042c45cc6b1816622cc4954bf981623c463454398ad6562ca1c4fc5ac264efa7bfd44b2d4925c602794be8a133dfc7e243bd8e860ef2054c0a90a1225c2199cbc719320ccc60d5893ad96316ac48c8c122b60ba486752978b1e4a5a8bfd10b04fe45fa894c27f2251623e2cd83e8b0c70744c31588d8ade21aa284c5090895622e62698898c2631aa714ce292bfe2fbac41cb1717da31ac47a8c6e87e3157c1f8436f85725ad2053c0a706de544cb2d587f85163b42b9bc11b2e6d4f463b893d0a24309ec1449120abf30b9c17c8faa80d757e4c3f806b05d63f0ac3fd5f900d63e82a22c69b04b101ae018944500d552fe0358031297d61e62c88eecafdb5fb4496585d973e2d345b483331d6d60aea8786aeae6f5cdcaff8994afdf140c9c356eb851a404a930c27104e60064930562f851a0be44965547a67e0aa4b71962e851b0a34aa356bfad7e4124835845b20c95afeb5f91bd08ba4762b5fc46108be46e22aac555191959e677f84312fdd3ac61af91531d6238824fac7730ed227d2757ceaf04b1543e2b585630bce6172929d0f124a5418e8ef95171b023a3ca6292cd0982418a457c27d04fe22ba9fdc57f2a1d3ea67d482eb1fad406e5b888f1174d13e627c901aa7b3166431095f31dba5bac2fc800f27f53bb631095051dd949062cc9504a2a74904b3c5063a3ae0a2c83150c7ae6e4d8c77849cfa18e0ba48a9427984f2273a947c279251e07f4503533384e62ac2947c279139e2a52889c27f22253e9e7d4845b1f4d) (ReplayFast.packedGroup 6 0xae476e84310c46040c0358357062a082c12280fb12b26084aba814d02a20c3c48e8c7692b325a4c07431580d60d5c49486a711b20ae431187410e6a03ec15681070336076c18a8dcf306e5a1424596309253236415c9770923b01ac1ab95d30421236646c81030d4e01ac10582ad128a247415a80fb06ae2ac44b882711efe1cda48ec8d90d4e01ac105819b056a03ec1ab81db02a2595246cc6a7020601ac10582ad128a236415a80fb06ae2ac44b8890d84ea09c4301956c91b3124c247806b04160ab415a824501f60d5c4ec95d32c6523263018274862707941898b969183488421493ee8e6f47e496887868e532fe47f046a784a6034a24bd475092d16de2af85631d1915b678b944d30c5125e87296771f7111ce89491d88817018c0a94409919256720fdc44f2d2d063e3098c4881a7034c0fd818f01f6040c08382b90862266cb2d418f83f6063c03594d5081207eca6a818f01a6182419482b5055a040c1de851503810ef615c83bc88130d2c1228a28877b26f480d436b8402081c52d41fb820e03ec1228103055a034c15c818f00d6188c48e874103f60d2c1b5848b1372574cb2a436b8572188c3a0806b092e0dac0258d63275e102463b43b3aba631da1b5cd031aaa4f620fdc0d30572188c48e8245056a040c156818f065201ac1ab81fb09165a146e786bd09160ae4311837f0c1201ac1cc95c31cd21e6c1d996cb026220d4318881d15fa2bc20fdc2b900d6188c24b93470096358c9d784091b45063e069860905720864249848f031e188c21887a30d4e0ab4b4282b501f60dac1b981fa86d70ae431186a70862086430492a103f753545bf418f81a60ae431180cb0e8258b2069c0fb055a040c0838ab906d60fbc0838103055a03ec15a832901ce102c0c7848b082a46fc069834b28f207ec38b879f1a725bf4394894b2f1e454c710835f03b6013407897ef125a55ca0fdd1bf06fe0e744e6851508e607ec4b983bd1f5223044708c29219d0ef615c8b670b6d07ee710835f185215b2069c36b031e1054245840b020e040c15680fb048a0ad403582b901ce23641ab80d3077a1cdc39489b90b62574c209804d1d61034e1bf806b01a6499c73c81fa81a701ac15c965724ce034cac648d989160dfc19488d88adb4204457947488e701ac15c8cfb0ada1854494936d08e5236603582b92cae499cac688c92d962aea394c41509160ae46168dd50b62018c4a5821103ca13342ff8b02831f102c1b5810702060ab407d82b5065201ac5a5834b28f2387423b818f151234e20c7c37f00d60ae41ce8965031627344af89590a2a1e240c789730e5214fc26694731826404c60b8b07121a303a394c06b057223c41d98cfb16a620cc46088d30e5231fa0c7c39d06fe01ac15c8e21031e4b6480981c3200a236460b8c111516303c0b19639182523664788bdf18fe236463c4b67ac0a26f25a5c40b0eb1294697d8d3888170dac0838103055a039c249848f2c062d2c3d48091184a10342058f2f14a2454c007855f0b06485c5b34b4b891e124c1b58107055a03ec12282b500d62d2c1ab4b679c42012c73c835f275e0134ab94b4b93b2574c2058f2f287229421b5c10702060ab407d836b15732ac478e878713373c742764971861e029c0ed475980d64fba1b5c10323be041c15680fb048a0ad4035897106020d2c1b5875913360c3c0ed958b2bde59524cdc06b01ce3a3ca8b8d812c8a266c028806d0b061f1472c920f1d02534c368861321ed1d6655c830f1baa1d6255cc06b1453574c9bd436b8602040c8ef810701f6039c24789d915723a3ca8b8d8100a201b42c187c50f8e483c3f98e81145209f42b88f21091e124c083810301f60ae41b590370a96273255cc48f09260dfc03582b916ce2ddc52e8b8316f207fc498436b86d6585cb118f0893b30ae418789b90f4625924dcc30f02364ec416a8f3c92e30dfc08191df020e0ab407d82b5065201ac15c80e706ae1b344dc897112e637544cd81e7037614542db89bd0c2661da4dec06b05722d4c4788a5b15d60804a6f4971931a454c4b88e20937301ac1ab86cd23be0ae40738493091e1ea4b9b899b16ce2ddc5768a5d17062d2c309939693373a3ca8b8d8112e3168c028806d0b065c12495cc8b19462c9a3acc0e70eb123de4378caf0c2232b2405c06b0572384403582b915711d664c691532d1a3882342c6bd1a7116de5b895c7174d15b667d95c7184114be3a692fb1b090846245892a83eb26e420940d58b4a08d2069c93115750216abd85c880d714bc06981f501aa021403580b304521de43b88211057209641aa86a90ada06ccb5a87528adb1aa41d481eb074e06fc3a2931d0ada08aa0fac1f50a5f021403582532e3107d608180d5010a01ac059822903d60e9c10882b9037e145412c832906aa16dc0fa86230a5e52fa2dbc06b01a60214059822904b20d5419480d5042207ac0df851507520eac9f6877f075a0e9c15c849330f2122c0fa8623086214b49759533258616bc8ff85df150107d63bc87710e9e07d42bb8da51b3e36ac368886e8aef0ea41d3856da3fe61fa0fac3a9074e2394b8a8ed681ab01ac06981b1010a5c6406a8e5b04a606d40aa80e7263a0c1c779822b1eaa565c1458d5081ab01ac04280d32e320ca40f881f5074e25940da837f0ef21dc41d682b90e9a))) (q (ReplayFast.packedGroup 6 0x1eec7ba8f9b9f560944a3f913a9eeb00f42c183e310821eec42487cf107e483c19f90df0b4a013c9198e8122760c041dd81829eb33d64810827d051643fc8ad8f6b8cda49027acc103079e43fc13f93cf22b53cf632894030c453cbe01f95389c0b014498b433f867e09248ac433f867e0a6c87f92b1067e091489d82471f560a6c87f8e05212209ec0d89146867f3cbc19f9091049245641228e0522750cfe19f9021051609f48ad90ff280e251419f90211e7a0a1c8a3828b22b60e5403594b69e7b0a2c13e915b26fa43fa19fc33f1e7a09148f24f3d867e451c79e81991af209ec87f4f558d7e555279ec2471f5609248ac90911e7a0574122913a9e7b00e42c195d910475204c3787f6867f091489d824922b2091c7d581b1212224fc178815d0fee1fd43e688230c2e453ca5d83010db20cfa797c2471f553c860cc81a5083d3c6e73698929e2f486cae94f09a766416a776d7752ca9290e23b8428947f28fc5218339066e294a773d7cb1dce4f149e44ee7973e0cf45b54eb58d0640e499545db83a21e7c2e985db2fc13ac63508d009d5f1dacbee46db8f2e1b6a746cf59308d38a6714882e9cbf397ca2482dc9cc71c24ad74e5fb0a6070272dd5470ead3966a2481529c575c5c85e90b508aa42ca714d1212f5609ec144844f2249387624982bc9c2308e415e4db7857a36be15082589b534b2c15e484390860f8a6c2d6bb06ad358e1c18b5c9943040c88b4bf984ee09c42b485ff075a092a5ddcd610e991e0e3bd8783177650fc5324b69857a0d448344ab98c5e2da23a8c52d0e0e1e941cd87508bbf07bcb914497a1d60bac86d43bd869e0af218ac4d709a61dac3b985110fa10846020817681f309f488640d3875657041ab404b8cda012c31140778de24fba025c5df092e2fe4105806b0b32165c2c885672a5a01dcb7c810500965c3c06986f104b24c249f74077aa5a177c24b8d8517f2082c03585970b22158c304807703ce07ac0c68105033625a469c8315055a60148f2832314ae0ef203bc5df092e36145fc820b00d6165c2c881bf0e822ae4108807729f20c5407c8ca080ef01ac1ab8d390d7a024403b80f90f6908465fc806b1b0a125c2ef820b037e2ae41cc856310d654b42cc85970b221bc4105806b0abe358c91f80fb020a076c0a6821118ed358e105855f020a0ab4a224ab98b2e16441d595c11bf6295c1ab8ab88bbf040c5fc449797f2040c5fc80fb0cda188c2968bf900d6125c6b189451b3a16442cb952d0ac64bac6d4873301963614105859903b636bc3dc8d392d26505c43585de9b5f16442cb952d0a5a158c9758da9022a25146ce94e50e661cfc2cc877b17be36bc2efd6571ebe499c1c685de9b5f0c6c3574da98efe07c4ae0959a892f19b40658d8517f2082c07385990b2e16442b385630af607a40f5819d0312062c0c381050096009c8ff965b3036535498484969b0b0ad45fcc66d0b322fe420086e09aaf607cc0b4d55a97e3dac6344bf98cda2fe4834862297f3165c2c886f10cda16642b18f532a5a128424e810d0e6a1d045fc8259085251dc15e823907fa08dcb9a4bf99ea6165c2c886f10cda54b4250810d073212745fc82471a5b5b8415e4d1d89a65952679c1670de90dce1b992a0995f1d149544b8b84a62e2a656c7a10b261cb430c865b1a22554a624c1c328864fca612d16122c64594928915c98431d549fb96fc981f09642c985d32e3d2fe620e84a097d74dbcb2a421d845202cc10e953097c719947a34bdf8cc23f923d6c54f0f5a126a5cbd22f07d650425c5c24922f12e0e1608e5e96ff19e40858da896f30c9493f42998c5e0a625b4c0c903fa0cf4b328b67ad0620e43ee886d2b0a03ba5a9c5f92f652d4620d9514969b0b5c16c801f2a252d2e75a902496074fdcb334ab39fb609fc7f44a8d951a307c0ff8ab2951b081c5464afd983e2acc19b8b8a95e33cc46db8d8c957335d413e8e2a94cf0cc419b8b4c919b164c4664a658eda4cc2236c46d2141296e2d6841b2b7d28a608e94e893b314aca1a49cd83ca0c443f749bda6b648ac76649b980f21f9a4cdc21f240a09dc13a80df0f852566336947692530154072491d880e135a374d52d09411b86bb884a08d4f3dd41438f9a831f308430a818e8817114c87740918d4e0c5404882b908161b841a580fb0572188c3cf820b00d61ba40ce94e52ea61ed2374c2b90c4651e4a6d46e185720c54048840b0c461d04ba986a7062a01ac1a58928877b01ac15c83bd16a22d4c28b8a648817176c37086e9286d02461298315123a0244a3c8d7281231a9c18a82b50696040c10582ad123a2564048806b13361454a3c80fb304204544dc8429081613345588605295d26e65c296eb0c0a2ac24cdc10304160ab448e899a8123024403594e5041650f40ce80fb0f69256648e8103062a1a9c035958728f235cc4ac89b92d8e4c84a5789450916158422449b984160ab44cdc7371561256624996c6923b0c5435381b514a20c5435381b528f20ad41ce891d0336040c156834b00d603ec29e895911d2181495d837d0ade1a3491c89450895256603582b92b3a511a494d4e501f634b248ec6a7036a0ab418a82b500d60124a3c96fd242a4cac09b856125b24d8c29e406d80da48a473d436b86d6299c0ff8b6e91b321c4255431584a60ad449486a711b2) (q (ReplayFast.packedGroup 6 0x3c6e050801d007e33cc9028d5a9b2737d422e84532192430c6c985f908ee140478d50c5a4b6091c83c4419a27642e420c90bb228e22cc3db920f04a2091c850907924ae14ccb2784bf224a43128a3c255219a44ec85c84192176168c2c185c90db20944850513b848e0f64044913b219e100483c91471fd6095486685a5214200f436c8ac527aa344c170827d08a60cfc84195112185451e12a90cd20f2169404183d9011244ec8678401214200f4ba490c30db22b149ea8d13089e06dc864513b81120954866828b1fd600fc89493d710821eec898c251048e4284a3f9078a253117c2288feb2e92430a892c4b906060cfa797c03f2e9111b683c85bd00d23cbc2368feb05160a1c13e90cf2162420c33685fb1a0642e4a8e95930e4f0a440738fa888db3cbc83c85bd00d211b476b90ce88db040c2c1802f009e169413f828921060f3c85c929f246620fc4248841214211b43934f2fa0f216f40348f2f224a3fac0818ed7219e09fc144908321620f3c0db90b908b6432276bc66d1dad44962c1802f21ff02dc5f04f2f8c92184c8678ed71fd60a1c13e90b12106032c92090c908ba42e276bc62302063dd4a9684a108020962764c45b089e433c8618e8b88ee35026ffcdf51bfe01a474590a1219a059436c8bb302f22b326ffcdf50842109c7c98dff21423a2e04884009bff108420d90b9217600c4b9987cf1092509485c4dbf8b32524a26cd41b28e612143b984d899e7590c02a80571ab52a765bb83371539332e0f481e1037532b699f96e32dba551a647c27b22610c869838320970720fc42488410e4f483c3e78726927b06cc3aa4771a73a299412545e1a9e202cc11485e104a609548bc45e1a96253dc3b8877f0bc21bac3bc83a9074e06c43a7826f927a2e7c1378ec91dad24f61d483a72db224f237fc255171651da2f0cc8f0dfe040c12a94772e3217845c14c8f84a61bfe37f8c8f036232b4035835503661aa49e893cf080132b6a7882b9222d323e37f80b304520964045946b170737fc1d583a70362295c74546ff87561ffc0d8988f060e0ea41d583a717822fb4a3a91ff17050b2e2a7965483031bfc1658180981f2e9c15c89f6825f00ec09792b707c51dbe2cb8cad0edd2eb629284b896cb0824035801d010201ec0b595d72e1d1a1e104806b003a36e48e79869257d175eb6c826f84de2d921bec20900d600740de81c1257e02740c3803f30cd09be1c5839116b5064e10481930d0e2eb40c9891f0d0e064c0f78c0f04124f1c0c5806b02d6093cbf18f0304de0df415489b71db509be03f8193181e05acbf18c8f072a3c0c34381ef041201ac00e92051c0e09bc2eb82bc991f05ac03583d51e5e505a607c68703261b9c388c25502f11a1e0c9835502f201fc104819306aa05dc0bc93c70de24b140f785cf0d0e0f541cc97950e22549c499806b003a481405583d30bbe25de03595e48fd31fdc337812a8e23064c1aa817900fe064c104835502ee05e49e386f1258a07bc2e7868707aa24cc0358e0705791a1e0358f2e8b9f062c87f451b84060ec441c87dd01de03242e786871916146c66146879162146464445cf991e331c28b8cca83270d5409a813303160ea4104806b003a10bc00c897719e6064c9a586bf049e26dc37941938752062c4bb861b0b9e08240998135085e026c8f5938d00d6007400c8cf30fd24e84607871103264b643418687136e1bba4bbc7e904120ea40c58133026a10bc2e797cd00d647d46df8395181e17842f2897716aa127a607c6f1258a4b040c947e984120ea40c58133026a10bc2e7809f014609a4137941f271a25ac3f4839912ee5e543788c0f1d3e1a6a4bbc06b0bc20af2217c06b003a10bc9fe45cf8266062c035801d036a4da44bb85cf1b7e44940d981b5026a04cc0c583a9041201ac00e80df04d22d0c9fe512580d60af26dfc18b30520dd24bbc1350266062c1d4820900d600749a591f512d6253406f96fb1b7e093c96294168b9f1e9c2e783790ffe25da2e7c5cf2589448615e910d8536096287fd55b06f943c614f969ea1bf079c0f58dd4899f133c0f243c7b06607c47364217842e0f1a2a0c6bd24221baa1b9c54106e5435686a828b05123fca86ad0e9050e3ff285ec2eb305942d633c82eb0da207b2859c5f91a0542466898b9ea0c725ec96941d78c6218440eb50378af24b2c06d50218ef61dcc3b5800f00262f7a80dc76b06222652802c50902ca47c23f6c90f0fd93fe6c0684d09b2f17dc6cb4fe583c207bc0bb4fdb942a283c26d8a129f8b007c008826912a9258e73d896328d13eae2cb96c32bf6378c77f4fa9857a0eec12c4f9b80b610640464d459a8a21527acc41526d50cfe7ac833e9eeb19b4311804728565494a24967f2a5a60e219fd14d1f3645647d4833f21be3e6c8ac82551f5600f47ba87f70f9a52b27cdcf750fe61eec3fb8847067e437c4738f9a9eeb3dd48ac8fc520420a2c8ad85910ce209f4a8290fe9f8b3dd48ac9213229a163c7ed9147036242444088fa984a644ea7bac33f0b7a3d648a682651f5240847e28fab1fb6451c7ba82589fb70a2413d915b21fe19b479e4f75820606dc1dd8f7522aa113c22d915122b635043368f3d2d293f16128913b23ca24fc0d890909f533d648a6828b22b60a1c8a3866d0196455422e803d067e437c2c183e31082) (ReplayFast.packedGroup 6 0x1c746b782eb04a62d1c6ba4d8d8bf25e1a5c5c10b024d2bc60fd911305161bfe1438e2f1da107ee37f80e704a60954889830701660ea41d681fb17160a2c13e8d511c9e38ec5789592971702cc1158dab1aea369468382f32ce907ee12a91130dfe039c5c58253060e07c40f183ad0b223dd406583cb1e4a08ac6d58d751b32363417981fa9e4b02cc13e8f252b263462889c0af21e3178411646f38bc61bca836c6d31cf54196144827b2101323e55881030846484c20a923d03a2243c02393af258e323c0e88ab10206243c02393af258e108c91e8415242600bc83295a72346464ca6291a6a0cb00bc94d827f20fe4454b3e911c991f00bc144827b191e448c89786d105f257126a2cd452ce504a60168128889715bc2255063a95224b282fc47724e93e9e27d94d69f473e9c7d15051841a06e2803c1870a0e401c8f94ffba30e46521e5c5f92a0501b6028806c812b0f2c04a4fe784a642b27c1c8470c264a7a5f0c04f00622f8430995729a8b0a248894ce98c265bc2482c98312091f8eb0390c88c1b22bc2b845df8c0a1e1c8ea96070bbe07921aec0b72fce0d722bcc3ab0d920ed2164c2c9001208d2260c57924f21f843a944b98d0654ba239c117026e21ac0da96c52df640e21fbc459122a41442398fe7263a41b41e5858908b21824306828922a612e481d922b259e3fec23583650b4e014c80e867907ed11ce22c891520a250747c180511a8a11ca25cc95322a511ce2c48459122a4144a0e8f8300a2057c304847307ea12fc260905f09724074174810b290111ce235922b22a5116630487e308a21164239906320920a248a9903b036a3f9ca0e8f83005e1624674902f05e259b43fb87cd20ca0f9c1f280110ac242fe8868274a0cb105430b905099d3087c6cf906520da48443a492b900223a7cb498ce8a0cb06d47f3941d1f060bf40af8822a0c71f8c228906308e606dc144918a904700e441184aea0c711cc13f8289020606dc1e7911888e71f8c22a84512372182422c906502060f3c2395059af3648d416d47e38fc60a2c82c4fcd8cc612823f1c7e32362116c8e681b720c51f8e023936b242a507420a859b1f9a470c8e98051217e0bf401787e2a17f42fc0d890638512465a6edd4f71bb540de0e890628043008481b50df83d2437a2ffc5ff21e13c862f08f20a29f00c4a564e5b81c6396a8a6c5e12ffd05b62f0816c88eb178423a514791924d4a504c7a31411406e3bd901a8833107420c4f9b80863e6a5c5c2551715177e3bd85de9d8f0e5c763491d8d8a2472220c0dd088109e6947854504f144c602e9872a2531de49ae463fa22254e206dc63f01b5444615c9078a19f06944a1c5e112852d0e5a181be9e6b004479a44c38afa130a193d315064d20ae4159840a19b087cbec50c9874e5c4a862c1d13011430e2c9971e8d87165c36150bb9bce5bf285cc7470e8a42aa504c707141142c649d8274a14307441049808a1070d543785079809654127c9d1e70af208fc16d4f758bf637ecbe94e1d8b2e5412365c5e50cce095436583a7075602cca3b80e700d60cd4691959308420c1a365c6670bca1644af995050d9638741568b55282a55e40f0876b1ee9387636586670bca095470e8f93057a49949334f938bca3faa365c5e50cce1b2c3d287410f461ce408682ad20f11b2e3338edd0bca3d1c2fb85912be610c40f286cb1f26199c70e85e504aa41e49419266a0f30af47f5c06b24cd3876bb28e1c9f27092433385e50b2257cca8282ad16aa0aa40f08f75893a153c547d7a3151d37fe03584a09beb0adc31182b50dd131f6177969683af1e340eb45f58bea191a26ac4d509a616d42074159841205623cacc7d0f2a1e5c6084c7d98fa1e7460a4d939646325c64d88f517e511b61aa9642882309fc888411da94613ec2b7961f097606b408e416b82d6433c2088f7502d6433c6fa90b91fd643342368f9301fa00fc1288247214241e42d2912930f911b67f590cd02d6433c2368d930c2637fa7f5cdf52172095412482531f2641e4850816509e537fe7ba8df5217205ac867858707c65a5c42488410f9e1eec7f590cd1bfe44c47c94dffa19a05ac8678289216209fc84180691bfd3fae7ba82550492094c7c99079295a42826ffc46d221a37fa7bacdf5007a42e26ffd48b2176428220cc47729f505ae0b581031fd6012c861416b82d637d420c8f931bfe1b8220cc16b08321b827a4c623086251247a44df59eea433c2cc8df51fd6430e0b5827d2a0a420a7bacdf508213b2636c816525b537d608183cf1eea37d4841446d848a11b26c9c069219a05ac85081790de21b640b28ae482d719b486784111b2605ac5c590cd1f2611b412290a121720abc33690cf1d92420c302948b21861144b4b8d1321770b841b2833e9b2742ec7f5866d1b2542ee764908305720f3a764c66d1beb09fc867416b883205ac85d91472846433c9b5841185163faa0b5cdf51fd610740b5841126d642e26fac41d02d6104485c94231b270a2c86744118c92095486290cc82d74f2c85c8255219a160c1ec914721765a8402d82b9003a05ac7f5828b219e19a46c9416b807a0954866805b057219246fa803f2c863b24864816b0fe61eec2e3859f0822051c5a0416b807e49645a081b702d6344a8a3d0b904aa43342c1864929c222e489dc8472849)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e7c5dc882583260e72411c24926951dfe277877e903f0824b5e477fa69601ac72347798086082436b83de85ab4c141a686bf0f525c043778dc105aa4dca38ec2030c5e03245b3905a8dff1dcc73946ed808607a414e97908d870aac577409180860224048466b94be0cac539464d94ce3522305c043041224422f0c04302f201fc8f14577808655421efc209082d0eb602185910dc61b742e987e11bce3b8a1d4d4bb246a4c1a1d3d819265503c619790a3075203c485783a71fc209fc1e7907e8683011cba4432f86823e3c1d480f1215e0a2c7f0803f2a7209fc83f413f8b4e014c01e858707924f5c92d93d52d2e20fc305827f0f6e483c45488b50746546cb278ca3065e0b1409f881f21150d0601880f1215e161c1d690ad051609fc83f83df253e20fc42488410f6e483c41287cf0f76258c852834120ea496c5f09463126a031c95781fd26ca03ba1a0c0f1215e0a6ca5d82450602424c0b286d924aa0d0403780710c9a03149ab43df81e242bc13f907f075a42b42c384510c26429c4a986052ffa41d21d6c2532126059412484f320e90eae02193508753040c7f083a781e20a2c85741f5905a11e42948e4c81e303c47c7942301e23e3c0c181f530060c1e02583ca83eb03c47c781f50cda041437041f583ea42b40788f8f074e424c1838fe1048e020c83a85a504fa41fc90f90a32d2e36d4c3086491c390e9e07882511f1d0c1e0788f8f030703f433686230dc21294a968251048e4e8420e849d20d234b2078c0f11fc24f3c0788fe100d207d40c182451dad060e84990a303ea03c47f080690cda040c311843120d23b5c723955d05be421c170947481e303c4336924104fa41fa078c1f5215a428c2c1806903a219b407890ab08ba5a5c0c1827d2b2655cc83f907500a217ec14d90a5048a02cca5d8d1304df1b0cbb940f18cda07d485690a32f4605ac311871701e107d66df90a30cce16441e590a704aa092413781030dc2188c0fa85e5089e42e4086426fa146600c0fad0750b1e3e3c02789a704a60594849418387b23e3c13790752466424c0fa818284df3e3c9eb88490ff257640e8826f1fc209f483f9407053617ec00c801f048a4df48498d1305c2165c7c9908684df3e3c9eb88490ff2576407388410f7620fc425858f2fea0f64aae83070b963074a70859f214a010caae907f03a251241d3846b1712429c2fc94b304de120ca95866b0efa5354bae8d272edd0e9e03286cd081e4c1c200977d21260cec253966115690c1e83f80e70c9209bc8538b8908d6188ca96849c84df5d24a59801308622d4ca95978483073e3c94f88492fea21043dd87cf107e483c2c0804f0b4a3a041808df5030507d6851840101ce02247c781f5214a0144137858f2ae507d613784010112428c7f382b903ea2d4c16441f580860ae421886231dba16047c783df107e212c888907f214e527c5c484eb08d60b243a295992152132c0fa42c980860242137c40104de040cc01426f857217e4116c04b0c4107c61b891d483c7078c143828b234d078e8378289207d05ce02190b082af01e40b940d39caa402c7fd89228167198cb4440858c766202021c0b3045208b40218259010a055c9e5404384de010c0ab83e70109010e0428049008608b40f881e3074e05d4069426f82ae5d9c042422d810a055ca3041fb85fa208a0f5c9a914ea2b020abc085016608a41d68423084207ac0ab849309223ea20abc1570efe021420a81f109ae10840fd8047010a5954a2f921483f7055c3bf8085082a07c426b842103f65954ae0931d137507ee0fd81eb02ae1dfc042841503e2135c21087492b8259520fdd48d03d707ec04293cf03c607ac0dc9575010907ee0fd83a7010a108c21080b3045209640ab80d283f702141d481e3075a166c98e9199191d055e0359477010a108cb8c81e303e205d4a7b835508421de41d483a70cda4c740ab839d036a49320abc77907520e9c804826e810b07ec0ab8085045a17846cf408582ae07ec0428d4b168e055c0fd86fe82af0b240ab80850aee07c40f183ad04a20c1c6a88f7529810c1e14582c982ae021411685e104a2341a0abc1571a32055c164828b1d490b260ab80851a45055e4ff8b4702ae0b241834157845a17840ab42c987520eb4164845f1e6238ec13e8e4e859300dc059822b8b4a61f20abc22b02ae0bcc6d5415781661694183871d045608b401e92590bc21fc46d58d6f241e0c0c1644085860e00c40fd80b307560e9c77980850e3a08ac11685e11b3e36ac6b782eb02ae3d0c5628f5b1ae902160fd80b3060e01a42bb822907560e9c376894f01ce01ac04286cd06ae09624a7c30703f63bcc2bb86ed129e01a40598229075a3ea24a7c0b30062192487f978c8ddb1bb4073894e8ddb1bb44a7c9590dff0a2c7b046ed81660ae4ac980af2f4e11740658f4e8aef15dc30486ff03f615dc37680b3009e1c74115822d0bc2367c6d58d6f129e19b4a7646ed8aee1bb45788d23968e348a68cc22d0bc235d25a3c10512b12bc62bb8dfb04a234a413d8d188ddb1bb407389590aed1bb62bb860903f61bfc37649ff83f653ca376c32907560e9c11586ed14ae01ac4ff46ff815e1bfa042c04f006216042d280848aef15dc11685e11af60a246d2422ba1e208aa0fdc1fb222602cc1d483ab074e2bc41158dab1af6) (q (ReplayFast.packedGroup 6 0x1aa48df86fa80cf0b5403394110412153c3b6806b0f5a4d34242977b2e92011cbe0952d0c46050495f817928a21da4be684d50a1e537494b86fb8c4631b4732816b1fae30a48e044d58a9e1db43d684852f82086ca6b92710ac215bc768406785aa5144104806b0f5a153c3b687692f82086c00e8133026a5bec24284d51e72535c37d860b1c22019a37dd6c7026a04ccbe6952d041201ac00e81e7028a05a49028bb51e4606fc95d8f292851135609a806b003a04ccb7d8485041254f48038441240a076a16ac52b05aa051c26a8b0485ab2c241d7852b0a2a54b463282d52db62edc37d42d5961201ac50682032a5a31bc0c982d517da2f04a2a8b7a8df70ebc0358c6f141a319caf282030df6123473293749613302c1a78179036a4aca25bd53d269a12da582c4d72fa232e4bbe44d5828e01ac00e82092ef636ac0998135033a017cb7d80b909aa15ac9754affaa5a3d4a360c2af04850b3e295806b003a08240a3928112ae04cc09a82cf290e5bec26a92eb0ad61b04af84af3aa5a1aa2525c4870836107472e480f85221dba011c02314962c8c4078ef31611279641d96d693675b3cb35480f96460ca4834880f16460ca40118a4b15e60cb457f86bf13ca2ce44d98b1693cb2cfc591880f0f560ca453589ad160a1bf41bf876f13ca008c52581fd1e9d2c8e58b8b231672203c59b8b090f56008c52585e509ba2cd41a888e296472c8ca968b3e96472cac58b876f13ca03240118a4b03fa12445918b3b0c5e1e344974b2b9656121c58b4b37962e3c6c243849116562cdc59d4f1b96721dbc4f28f1b0f3a3cc459580c926e22c8a798cb170ede0ebc24482bc966f1dbc4f2871d1645008e0118b168eff16f4b40438b9a024b12108c1470412182c108928086a70af41a9808b2685008e7988b3b101e0e2c59c87a9090e2c8c595862f2a5a2cfc70588cb2e06008c59b438b901e0e2c59f8f5b0bca1dfa7adc38b167e203c2f2880f0d760d34045908306aa1a8ca66825887171dbc4f28205101e064c582838b0dfa3d3e9a48b229e63124459c876f13ca12245918b2b01920adc584879d101e1dbc4f293710706064c5824b3da3c210a2407cf5b1e622c5c7ad880f09222ce2407c80f167a1e5c7a7876f13ca082457984db166a23c41c68b230a2e4dc459b80c1031a21da7a7cb3d1ec23d3c5844f61856e3d6e7ad876f05793d6e59d8f5b14963d844078b389ec32c5c7b0848716553d863b789e503fa2cf43c980c90c5e24bc5914f5b962e3d6c3d892ed069e4acc0da83609eb72ce41098b17167a022c1a7928109b62cd27a7c33915e53cc615b8b088edf0ab43b74b4fab1a184c9334a77969e29dc1958a609e4b0e341c88ba0969f0cdc1988b4e8edf3c945918b1705722cec3b7806b149607fc498848b16553c963b78f1b871a2bca779c33715e53b8e30893128edf0ad41568b088b771d1c0e8876e847f08fc11e9279062513069ce85bb09811dde80a902b204e1ddc7f84ed1803a0af49658f149d4b0a8c15e4ea385c20bcc19f4ea185162aca74dce4f057939ce5bd8821904205ac736c2e9067d20861758820995b32b415e4e55afe20bf483e827d1fbd393e32196d09c7727cc5ce8b6b2d922e42379d71502d5010e02186f28983010c26045df8086177a08ec043023938be02195ce899f010c2674e1d8086560a217c043085d2d960218b649bf7010c78d4159808605623b8c0430ee11dbe021876e99e7010c6794df78086612a3f6c0430fd924ee021893a9beb010c7d54caf808632ba18ac043062937ce0218ff89bc7010c9014b0380862c0a39bc0430e6d37560219854939b010c4e64dcf8086624a4b8c04312e10dce021837286cf010c1b34a29808628a2189c043062536d60219790814f010c0534973808625ca6d5c0433061369602198989b3f010cc2b4cd5808633526ccc043218d2d060218b409aff010c6fb4d7b8086607249cc04312712d0e0218b429aeb010cc21468980861a226b7c04330411e1602187849ab7010cc114c31808630c26a8c0432c55352e0218d5a979f010c5e74d2d8086433205cc04301711c5602187149a53010c94c4bef80862fba691c0432cb5348602190c2850b010c1424d198086556208dc0430235344602195d693eb010c4fa4d0780865462647c0432b49307602194fe97c3010c6f94ba3808654d25c4c0432a892d9e02194c6968f010cacc4af180864ea2577c0431b9d229602188a49583010c7364ab78086375255ac0431d4129d60218ea28d8f010c3634a7380863a6a533c0431bc5297e0218d1093ff010c69049c180862e8a4a6c043129926ee0218d7e9353010c55b491180862442485c04312150e060218380804b010c01245b1808616c232fc0430cbd214e02188528fdf010c3f747e180861f823e8c0430fa11ee602187b88f6b010c3da478780861e1a167c043059d12de02184b68efb010c3be46d780861b5a34ec0430d391a6e021869a90ef010c43b461b8086186a2f1c0430bc5156602185588a7b010c29e441f8086107a1dac04307690ace02182b28497010c12541f9808607e208ac0430229079602181e483b7010c0ed49638a5a536c0864959a0fa0ba487c494f85c20bc4846492385e605aa45ac0432762007ca33477f86aa5e7a1a6c34d26d21dfa411c9c127090d361a686bf1046) (ReplayFast.packedGroup 6 0x7643ae85352a5a56ec67b926d147108de33683710a9e17e4a928d41296607dcba6974924de18840148623086215ec38b852d0ea254b415e96e3046e091416f82ed2e3a37345bf8e6685db153c328863f1bd60bb473e46518a9e14d4a8b8d251a1e347c40a8b6e8c7f14dc29a88e7108a210445f88950f76148c47c86d31d390dc6a0482af0c7e194488887e31e7a188c37c836506e2258a31fd771055e50222a7c54f1ede18fc3d681771b591f8e88886e082ef19b40bb47ad84fa395c2a78f6f0e2b19b483c46fb80aa590a31fc54f1ede18fc1838f368c7f153c7b7863f1ed2109c20d85910cca356478f8687109e216ca8297591cad18fe37d8dad0c7e356420e84a51e3e395ca52921d2eb118fe38a8f010df636b431f8e572eb2212c41f93d704f6113c76c81b71eb918fe38a8f010b1e1bec6d6854f1ede444431f8401008a3ab4700816a8e2b1bec6d6854f279e3dba37dc54f1ede14e401a86fb1e02508c20a84211ab23c7c7b494a5259a213c42d80b72e5d1bee2c782c28df31d9429b81cb03b21d7429a8ca5147224bc67b46f38b0e375a2a7c6f30df23c042a7913b0fed1a1e29d85392e4910d622884348a9f1a1c7b481030b12153c022973102d51a1e37c8f010d0e576413f82891cae3b640db81b11eba05ac22d82e92e5a0cfc4b08f4a8df30a2c6d680470206153a343cd590d0e1bce1458dac8d0f00fc07f854f84fe54e472b42cd86060b8416644d5a89227643e844b78a76306429a8c1f090e3022222c2c50df24f92167c2730fc61e1c2b4856f028a404210ad1a32ad644ba0bbc1030dc104a65c38c93178e20645f9406784065b4a02ac06b00aa1244a9686230412019c09a81d5025245340bb93bd059e086cbe692d1218a47ac0df84870bae01ec3f39387042a10545b642cf82ee01ac0338129026a04cc02a84911ade037c16793bb05790b3e02a808b00ce04d409981291ade037c035819d229a05dc02a84912a5a188c1048ab11b6a05cc2b7980682ef019c0da821b00aa1244035813502660824094819b02ee076a094c067026a04cc02a84912a5a0824035801d03de05140a39205025206d40d8854f04361da415e839d090e381c79a92bb2632558a094c06702d24acc0ea805502ce2ecc0a281ef026a1244a96806b057a04a490a85630b2a40e4c08910d173e5fa42eb8d90825301ac104805509220514033816902ce4acc15e81d51766007409a9205028e050c0f7952d0c460b3cc148e4f23ca616c5aa8445015e04a2222c06702d24acca96820900aa01ac248862303aa07bc0a1801d026a48145d982bd15620b3e23a80ab04d2175c10ac28d2e2a078a0eac067026a04cc0358055092254b400e931d0d5256049928e9f287a064c24389d9036606d4222945b26d25e0c0ea814302ce2dcc167985b053e34820eacd6f02ef037c15e406780ce01540bb83bb06c107166dc81890d0d05de9d2806782ee0154248952d041201ac045977d02f20854a418253038a121c0338f1d015e0754a6a812883ab050cc038edb07da4b22094cba116d60e4471d406784120714a1a80550922022cbbe89d9096e08540a1817900d6094c9a682bd02ee54b4311854502aa0dfc0db91df02523c54af580671c42454c4c694c502d638844c688af0ece449a094c0550922022c0bc806b038a50d40db91df06fe08244ec848704a6520c9a68215057a05dca96836d053e25cc0f2894b00d6055403395171b023a3c02894c502d60cfc0858128838b0154248808b042a050c0bc806b04a6520c1aa934d2efa05dca96862304121da43b68f15038a10a4c2d965d0a9652a42b5837d2c9a601c1bf80672a2e23846148e2b0de5071602a849100d6022c0bc934d0eda3c5410a81c5079e3c720e2c055092201ac0458179269a1db478a82bd2a5a08241ce8e07008e152ca08417780aa54b41e986a882832e1c5d08b99172207145b5406796d62e1c5d08b9913e60364b74405580ce094426a8209028207bc0bb81b52566019c03580552a5a57920a0c14100d6075424d42cf80d60074222827316e5075615b81412a5a25da0a0c06700fe13542a586fb00ce08240e4817700d612340f3852b059e54b40a081930e2a07546dc87ad073907560db8dfb14d657720a0c4d50a96082403386fb039205dc0a0806b003a009c24682cf03aa06dc6fd809f14d6396c15e41d589aa152c246952d03aa1f0e4d687ad8556620a0eac06709aa1bec0e4820902ee075424681452a5a2ed462687ad0c4647c23d6c06709aa1bec0e4852b04122bcc0bb8145176a152c4168edb1ce51bee035801d001e00640a18d6f13891356033807900ce082403587ad09aa01542a7876d2f82086c00e8211039205dc0e68141007e59040138485013e32b20e4c06b003a04d40b3860a80ab0824035801d03de015406e81c889ab094403342d580d6007403f80790c1507569e5806784120b5403381d52d8e5df495f8b970abe29d20eac20900d60b543d6806708ee5f0410d952d0c4607542de84d511d2243ca388147229a5df226acc591812282c4d98c5483ab019c0ea93a3267e09620ead6db05aa5f04a968623041201ac3d6806708fe11dc2a787692f9a086c26a86fb282223a40b487c303a91beea96820900d62f3ca24953903ce051c0b497c7257615ac53a44d585aa5f34be0952d026a))) (q (ReplayFast.packedGroup 6 0x3cca45bc54f0b16116c4678895108a0f6a457c24d007a224a095c8af020608b409548af849a08b445788b69087162c42148af806222ba467c45b2e7922de0818d82915f040c449c54f0b1608b40198da71b36210e22d88432e79205677285eb08790c1e050809f060d093640a8033049a3bec0db885985123aca3e0cd0f1be23764343845100051b56018803b1a1d09363e088151126216469e81b31a1e153c01d87511a9a14e429a89492e8620fc4228d430f6e221427d84e325161b5423b8d251a6e1bcc1268d1490b3153c01896a910ea20fcba187b70d0e21640d98dd91692377a449c54f0066224c018887510325d42449c0331126354a42cc1b31ba51f0640a81b310b200cc6f887c11bb2224e21a885720ad1f062a7881501fe007401f80a129a204746e98ddf134a15d43e084271bd521662a7881501fe00cc29c853500762524ba18751108a2214272815519e6109c7b18f41103204747964815845a00cc6d38d83102a357c01d88191b1e21647d3827f1ad521d629c85352d52057c5e44859845a153c6c18d5f00765d0c6ca4819886a215cad94815845a00cc6d38289036a35f2116c28b04591f8e4b08e668de714ec29c95b485f7024c29d853708ae5ca417d422d80661bcc77d854f045a3c6440a8d530aea3d8c2ca87e2902b00cc3798efb045a3c642a7853b0a7214d402883f510a2221427184e50da2057c7b194ab1be108b601986f31df624541168f328fc700cc37994991df508b601986f31df608b404980330a9e14ec29b85390a6a0f942bd85951ec61b442718881110a212c45b974f08791bce11680330a9e162c01b82c31e661be43798f188df300cc2a787511ec614e429a9295107e21143db88850d0e138c6a986d504ae3a9a379c53b08ee316a34cc2551aa5194629d85390d32214437986511e251bce29c85350da2529427197391e151a6629c85350f7a2214ba084e30da23d02116c22d0066153c1458efb082a108478c8f630aeb52942bf86d10ae918fe20a841b1de908b62a780370ea208b401b80330a9e4a5441f87b70a16117c7b18f19084e1a1c6a9450b8a6a08dc2438c94846f14ec642422d845a153c2c582c3006e00cc29d853708364a5428588451ec63cb444a845f2e7a11dc11b8f508a17153c01b8750846f13ec644422d8a9e00dcba180331e8a1bcc41f87b7045a3c2c20d87511e8108b6a5286871e82109c6a140338a9e08dc019850b045a19b414084011aee14e429a804b20f218846b586d50bf2138c6c7888110965d62140c53b0a6a124c2458cb4845b00cc14085f9045a0bd629d8535057212242488c8b016e288a140c66d0a9e142c17a858b0586188c38b87e31e4e1d2c140450b8b3200cc11b854f082a108431f83cb0a1518fe21084150b3214ec29b85390a6a18fc6c48f1301261b4427188811106212c4689759087a38dc2ad95070d131c5c9fd463f8b32526429d85390c7e5294328c3f500a2353231fc851109e221442d97590bf61c5472545fb8a7214d440a450b8a7214d47968f070da22684a5242f5806614ec29c804b05ea109c20d8d311dbe01441fa884f10b61994a82926f060f38ccbac8ee485eb08dc6c180330a9e3bd43689777006614d417a84010de228ec05b8ca885eb00cc29d85350572122c3118cbf0d0a3322159ce09049e34c2095c1051a1100ce0959347046e153c02580330566162c1618d9b089e0c1c6d0866527ae14dc29a883f108a212c44a975905ea147a183c5390a6a1b4427189d70a150ace29b85351b063bbc22b972f10ba225429040338a9e08dc9a3812b00960c1c01982b30c7e14ec29c85350bf638ccbac885d10b2221442684e3294a0fcc3668ef50b3e52d22fdc5fb0ca2189231fc2b30096162c44986892eb218fc6b546898a7614e442c884b109a20fc2e183f485673b7c4498d88806719dc025865d025600cc9a382370a9e1a6434482b31dd65d0443a885b2eb218fc71942b38cee012c32e854f046e4d1c019812b0d321a244dd85b511263654ba082b310ea1c5c42d8d352eb237846b546999b9a224c6af46778cd21cfc311465d8cba57ca159c54f046e19dcba087bd10e2211446796a927f61be2095d347060e08dc2a78d8f1dca00dc0958f270ea23cb433280cb050341e475e82811c7904ae3f18717006e012c3a88f2d0cca513413e8e3c80674d1c18382370a9e04ac15980330d323b943a8c5390a6a1d4234cc54f046e0c1c9a3812b0afe0acc161881910ba5cbc22b869890330acc095857f0586225417d86999dde5d6c1438eb28c7f19b4a8242fb8a6e14d422b8520856704ac6c18d8f007615fc774866d112a22fc31187170c7e366c0658d7d05f61b4434c412b8a7214d40958d8f1b4216443328be32a0a57cc2fb88171ad60acc36697591aee21740b0888509cd0bd66b58717289904ae40c8f2d0cca16445f195f30bee205c15986cd1d320bd409548199032224e2c582c29033024c77a86650b2214ec29b949d17c657cc38b85e90bee205c21e86cd0566217474888bf05ea1a6240ac6d109c51f8e29b8535128e117444947ada49252923a8c99f252904ae29c853502c2139c99b812a8df3368412a8d088da71ea44044237820608da328c5370a6a54b4add8cd68c7f14dc29a844f0a3d08de336823706e302bc30482ed8c460b7e3b285370396) (q (ReplayFast.packedGroup 6 0x14d41f28c690a6e14ac63343e5802a00a429d85351dde0f942318c6108ee3b9422b8c5288c700547778195005214ec29b820f0376063462f847718a2115c77243e5802a3bbc0ca8029006614ec29b83e52a5a083c0dd81e9031a317c2468c511056118477d43e5802a06547868029006614ec29b853518f231844c3976f031a0f942cb857487cb2474b064015832a00cc29d85370a7214d42cd80150a2a0f942c2846318f2318463989872ede0634b068e150376101ca6544638a2a3c34019841508c51616786853b0a6e14e410781bb031a161420a8487286a513c65e43e58a2a00cc1f2820f03764a24243976687cb00cc2cd83e5122a1454786803308c7166c22384d327ce5782223c51503820dfc01487650a6e14e429a8ceb193a32fc0c684610912122c0dd8cef146e0834b6f8c3a802b0654019859b0cf65d9c90884150022005438c85bb08561c6c3d68463090e14ac2234463832a00cc34787610eba14e429a875119e20dfc392886308c51eb66f9977f1d55118e29c8535193a32fc23184890c1e33ba3a8c0290a7214d478e96b309a628dc05b8c9c8e3700cc3a287491c3e2ac22ddc0330a6e14e429a85bb0e9256eca968f1d09a633aa2ddc0330a7614dc29c871b0d4a3aac33f8df3295e51cc2dd471b8a7614dc29c977f0e3616ec298471b8066063474f85128e3300cc90880132f3214b4531467b805209f41458e451ed63d5a332c8550f9e3812328c7472a8517ee2518f188b77121c65e4585aece00ca0cac03300520654258828b050e09f477d8eb30e3238ca258c415311d06560198195049f4c7476f419580660654258859305660a2c77d824f0cca3b942fc8e192f0e1cb43a3873903a2178cbc4975d261611e452f42b38de61a1c15944b1832a12c42bac28b1df512c60ca8ef5294a00cc2cb824f07963b92127c033109e216c29d853701265cbc21e84570bd2349c7774195a63a00ca095d4a50d0e3532014c0330256357c014931d1b0500a61278d890962366c0148d950a9e04ac6af80330a6e14e429a8195083610746d08d0911ce20fc4228871110a371c2718d710d9a08843ff86a9128a539491a952d17d512c60958d5f006606d40148d950a7614dc29c85350b1e00f41f0883f108a212c43888851b8e12a425584e31ae2156c00586cd2ac210f43548709282e387c6c74029806604ac6af824f1b12153c29b85390a6a4c54a3780290b1e0f8441f88451096221444a84b109c6366c36685230e2e1aa2127c24f0ac71edc41f9424849f1bcc34394a51aca093c684454f82aa093629c8535049912c60958d5f00664eac340945b0996357427e8d8f086a5d646d38d6b0b2e1d1466a86692899093e1278da0822319ec08884b087cf17e42dd864a85a316041f0422d8b025d14b9541958a760b42095c1951b3614ec29c8535045a360c01d812b1b4216041f08503108a362444284e502be342420e82d1989a316c22784771b1d04ae1688427083604aa168c255024a14e429a8d0902be31a4632985115410656019822d1b0600ec1688d090a9e36240ca8da70e8a0f9c2818da087cf165c33284272bf60f9a281c7ad291d06562c388191b1e065421383e10f5a36820cac53b0a6e14d462d8c6718d213ec281848d032a39922a7cd831d0a14ec29a851f1b4e20646c7841908ee16d465a85010a96079228fc033086f1d147a943e78cca0e0483085f703f10b461168d8304af14e429a815f049b13944428845284908b6019976729361054095cd0909463622019c54f045a04ac12680331abe4b7ca0e8da11a1210dc3fb88870bf500ce095822d049a00cc68484232d8d00ce116824d025652ac6d0854f0066369c2c296c7082a1b446c48e7b24461a1a126c24d0256484c023854f283a0f9c20a851f05a2095a28fcdeb0aea374a168c4a302be3c4c1688889086d128e29c853502be592434342d18a7214d436884e6849b04ac909941d049a153c16884a30ca10b4628f812a849b04aca0e921305a21edcb638415049a5d7c6a6424d82560b443db871b2d8e011c90a856325c6613c20a92130066153c3438f191e2614e429a86d1049a1fdc44384e28e3704aca0e92130a72350c7a094691e16147e20a96c685a300cc1688f45051206c476042d191661fc4095941d2426011c019854f2d8e485420a857b0ac64b8cc278257049a3d8c78c86d11cf5095e6a685751a6d093614481b11d961abca6c8e608257095c095824d0066153c168803111261c6c3a888432e9a3ccc227851e8ea3093416882570062224c095871b008a00cc7ab88190e3f5d24793451f8a9e162c1f18845112a00cc29b85351086147c38f81b11da51c6e12682d104ae00c42a788750066153c6f288431be10b4612680330a9e14dc29a8efb1dde1c6c16888910a450b462a780331df60934777871b0a6e14d429180331df608b46c1889711aa0b440d8885885a3153c3db80331df6093477782d11dca1c6c12b853b0a6e14d46e687511dbe11dc65a8cb3141232ea3a8c53b0a7201441fd855705fa23ca12bc12b049a08b4019854f04ae360c77d8eef1a620b447978ee485a31154b934257915e093401982571eae351c1688de503621be61448ec485a300cc1268f57025600ec40c8f2f1e4d095e019854f116e354c01e87511ec6095c37c8ea71e320bcc1689697089e) (ReplayFast.packedGroup 6 0x5401985370a6a05f423182e51ead05f62fc86670c9605f4c4a801c83eb00a40fa843f05ea5cbc425883f1df2005217ac1f5087e052c00a85370a6a3c9c6ec82e58a422254422883c83eb075c0fa85290a2a005401482e508a65cbc425883f2d5600a400a845303ae00dc019868f0eca1d8429d8819190a326ca0c848d192d0b960eb81f50a520054014853b05ca3ccc22f8c85091a121c73242e583ae07d4294853b310a316c0eb81f50a52123431141f583ae005401480330a6e14e4172845308be3ccc2cb8745199a07d477f86bd1ae90b9629b8c9283af5d840a5801507b21d9429b81cb03b21d7429c853503ae0704786837f05ca118c6528c9d031a38bc0dd8a1d041a12dc53e8839106e1f744638c5309120ff4be78ca685cb052c0eb81c1006614dc29a85970e8e189480085f9268a10fc65241d7806610dc0eb41f58e8a22920ebc1d703e90b0e33981e483eb14d463441d78a6e14d466b97610912145400a802900661a3c3b287610a6a14b40eb8441194e32ac3088f332832160416141d78a5a5d8424485150a6a11dc67d814b002a00cc34787650ec21d7429a8df11e32140c66f82e519c5052e00a8029006614ec29a814b03ea075c229845f087e3ccc15d85970e8a39c40da8f7f1d7a0bd45fd950706b638f217ac1f50296075c21f803300520054229845f1e661d14a67846105ea0f1c203c4890c450bd60da81d10b2e3834289840709b1075e01982f50d024b8c23081f5029614ec29a8c8b03ae11ec99481e708e61a04971877b08fa135a239c1e90a7614d46458473090911ee01982f50d02075c0fa85350a76322c971846102964d143ba847b0972121223dc03305ea1a0497181f50a7614d42398c8a83af07d429a853b191600cc17a868125c611ec25c803305ea1a0497181f50a7614d4645846108f606d46558515029635bc26681510eae12143ff8b270c725db465381d717ed12e60f7847f27ce1aa223dc461029656ea17ac14b03ea118429a853b19160bd426c847387fa314a230c1f50a6e14d463c85370a6a07d429d8cc3029612242208ca4888f4864088443f802a00a4229845d1e4d07d60a5853b0a6e10fc2438491088232240fa853b0a6e14ac6444441802a00a4019845308be117479997a31e4d10fe0a58015005210fc229845f08ba3ccc28f8f26887f14dc628852b0a6e31440a581f5934659320a5c03302960f940fa43e780aa53921f2d581286907d60a581f508c614ec29a8c8b08ee11ec23c814b03ea118c17a801507b200cc29a83e528b614142838441087e265c22392670d7a07e4af1804107cd111e29a899705ea00cc9f4861b3002164c1f3ca4318a50f9623b814b03ea118c17a85370a6a1344269877303ce143c66b42f58a7214d464e41f5806617e41d6859703ea1a04971945b05f614140e88ac10c6a57ca0fac0330bf20eb40a582f503ea12245a943ad8b2e1ce4334861c83eb00cc0a582f508f207d41e385f90b2e0eb43a3872d03a22b021e3c5390a6a31ca1d6d2a300650bd62fc8597261618920fac033091a2d4a0a5c03305ea052c243848d075a36340fa43ad805200541d3c45f189907d601982f508f2052c2a5869d090e35a41d381f507c9052e29c8535199e0bd423b8479006635a41d380150052052cbbf97d10ed61dcc95c8caf03a20eb422f9266875b11e401985370a6a0f942c983c7087e335a17ac3a7006635a417a83ad2456052cbbf867d1a5e4ae455842f5875a1404bf782f50a9a152c295961f105a133a17ac033002a00a429d85351c9a322c20d845f07ca1d142fc82f52ee50f960148015006e3d147418f6302224bcc16843ad8a7614dc29c8cbd0a5632fa1d3c0330a7214d411087ff0d0655841d38d6908e600441d683e508ee121c6e58cce87cb5fbc224922b0ac212e49c243ad806635a429d8539075a48d462e43ad806635a429b85390a6a11dc6e58c710a5631ca1d3c0330ffe558429b8539074e0f94a218447075a31c21f2c3e700650e9e01987ff2ac20e9c008868308c24b8c364857507ca00cc3ff9561074e00442308575175a5404231853b0a6a322a2bac0330ffe1a0cab084612d3a4b8a231c0150052117c22e8f5688c314dc29c85352886111c23b848708c10e9eab08683074e4cac1cc81930d5111866e58cea888f14ec29b8539246a32f21f3c3e70022029475a43e78d061ffc97186c902a20f9c23b84d687cf39341f2c4492b022f821d6c4771b9507d69b993bf03ea369217dc68129c5065645e8573075a205a0bec5930bf20f9c70c86e302fa1cb42f14015806600541f2857509120654bd18efb002a0f9423185750912065417d85370a6a335c66f852d2add0bee29b8535194a329c2968cab0c46184477d4195802a111c1f28575091600742318029032a00cc29a8eef1e1a491c48e867d05f63b94bae8efb08c232522bac46300520f942ba82f5093915d60ca801507ca14d4231853b1b9a01ac0448abf02be34c2231c195002a0f9429d8537090e1244a9698851df6118c6628c890c1e331a223c3e5002a14ec29b8539088e15d4243852b197915d629b85390a6a33ac65f852d0912327467886232ec633ba223c3e5002a06547778447038214ec29c8491090e54b41078623190e39e40dd43e5832a14dc29c853507ca31c463984638a56063410781ba87cb)))) (q (q (ReplayFast.packedGroup 6 0xa402c81110006374c019853b0a6e14d46308c7908ee11f46ec806314cd044629d8c5b001200a402c80031ba600cc3b28537039607643ae847708fa12346ec8a6700c62844628892f18f5018e00284fd1bca113c62640599bd6343c29c853502f2370c0b286d915462a9cb868aaa80530024687801d0006374c019853b0a6e14d42c985ad083662741298dc302ca2a945538a9f2c1211f424681f90015002600a80031ba6017c02d841d007e007429c8535275e01546398e4d08fe27fa002c003002a14dc29c85350012377c6e982df0052017c0aa805909ca001446c8880805300246ef86d51a1e00a46f5805902ca094c6e140298012343c36a8ddf00b200a40b28dc280bf107402d9642805300cc29b853911ce20fc9078871095604440848dbd2c6e0c04186817c8017164c0054009802a040c004400b8b5a361a004c01d006600242c98015008a000c29b85390a6a509441f8845109621c4442889509c61b340058f0b0b5a106c02f85e714b62d440c8848d18f1002e29d85370a7212ac254800b0ab619d421e8015008a00cc29b853503664c6c38b85230e3d002612681550012005429b85391e82509441f88710051017e031805f219d02e6031801b008a06640d280b8825705b479093f080b314e429a84e50a6e14e4440888510e22114254855307c1002602c8009002a0236035816c80b3002400a80451e42000c00a85390a6a03fc046841d284a2114442825109c61b6474a4009802a14dc29c85350012350ca12883f108a21c444284ab09ca04240aa9576805312ac08495768013160401883e110821eec4228895107e21c400a80af0eca14dc0e581d90eba14e429a8029095612a40048557297a06c40d985c7125e49b429086f880530054022810303625d24760828903ad000e014800300b20a0409587b7107e0b946a188e71e810b96172828100b21b54001812b0f6e20fc1688281000637ac2518d4c85cb0054022946f0066516c34092e307de0054035967b27d200743b587730d8a06c40d986a9033259c43a9428180060b94140856300b10b9602c856329490a0637982471c3501660018059002a3bd4a52884f10b60c1c14092451a610a0602c801500063bd4a528281036619946e6428180b2000c01980291dd61a041f780150a6a0a042148d310946052c6e6804525c6516c08c8525026e06c493f814728a24f9c26b976d273a2f0a140c05900063bd4a528015109e216c1839244800700cc14080030cce164c159c65d1dba27d40fc97088007000c16f82b30d310b7e08180148503000c21382811aa6005408182b380b23bec34387b7107e213c42d801505663cccbac8e512a7201146f8858f2d590ace1f780152e9201142fd8df08503000c00a80af0cce0acca4e828105bd0ace5a980328007095400141f5802a376408e8de48007016400a81f5000634c4028868710aa1f3c1728eef03660aca172c059002a00a4775850b094611546e68ee52a1600cc340859328b614140fc86aa800707d4014800305ca0bb422d850a85cb161c01897e50d0d08b641f83e083eb18242de81f5045a114422d858700520b94176c0151a86351c08e8d3c85cb00c4343805110aa1f3c92586870f6e20fc014801505ca3cecb5681b31bbd0b9634387b7107e0054b5682e51e4e5d346f242e5802a04740d987c085674c5c6e6422d802a19c4081801d00b200cc0148eeb0d02164c00a84a10936385473287a309a907d600a80af0eca14ec0e581d90eba14d46298c4b091a123c62a8a0b24be195a001c53b0a72161c22884350006212c1fa883f19f1075e00a8103015e3d1433682ec8297005401981030cda2d4c1b840598066166c8f08014805300a400a85390a6a052c439884d11061bcc0eb81f51b9a38242518d3109ca529401f80ff00b2055477a8427011907d60a58873109a0054019859b2426526409541d790e621340148033263a52941598ef4829700a429d85370a725cac25584a9001204242ab83fb10a2221429c853509ca05540a5417d9d0236ca0a5c0152aee005401994951b9900a629d85370a7200a425584a9000a075a014c53b0a7221cc3de884d108a0fcc1fa85510b8500560a582f5045a00a400a80370a7614dc29c817d095612a40ebc0090aa65f941fa417d802a0bd41168029006e14ec29c88730f7a2134422952907e5052e17a822d006607d40be81d70a9a0d6c0a580151bbe128c2818d431e82109c2c982e485eb00cc0fa817d03ae15341ad854b029600541ec80290a7611dcbf78501004a16c4363841914961244bd182f51bbe350c7a2815f08be2ab217ac03303ae07d423b817d0a02152c2a697ef004a1b1c24897a302960054014853b05ea37c422f8c8485eb00cc0eb81f508ee05f4280854b0a9a5fbc01286c7092216c4bd18419002a00a4b96973b08be354a116c03303ea05f40eb854d06b6052c0148015006e374c17a8f0b045a3c4a1adc4fb2c3e28a217ac01503ea075c01480330b260b94243849116a63c6422f823685cb14dc63381d702fa07d401985390a5213ec4be87ad18c905f60148015029605f46f2845d05ca31320bec029002a0b941d3817c85cb07d40eb80330a76121c2488b5308c632120bec17d05ca075c01981f50bf20eb4a1a42e58052005401b85370a6a118c7ab8f632ef20b420bec1f503ae) (q (ReplayFast.packedGroup 6 0x6a60c8818b2a1a41443cf92732806568435090591cc6064c38481d10d4654b4125979f0d7e08da0ceca771cd106460e886a10d4606448348215033a0704397821d03520904125c6dd0ab236a46d24241af3e096435f8ab10477443452341a9832254b48348215033a075c0d482552732091c4d882379cd229dc75b421d83221e7c10a819d03ae07040d4927303a2082ca8691cf2f32075c39081890e5e1a8ca9682ad04e208743bd954d0c0e5fbc2458da2843b1a84351879f313607942f2940b1c9906a6c1d82d52dfd067610a819103a21a84351879f033a06a40358135043a1cbc0f292cb0c6a2da210ec1d10ee2428403c85d3048209620d4c19d042a07443518236833b558410a81910f3e49cc0e886a30ee61dec35e954d0d761b749ce86bf264206740d4821d29ca1ed40f786ed2c3e181a10ec1a9033a01ac0998135085e0064bcb8b4304b2090c157910d0c0e46ec221849a842b06440e8879f042a06cc9ce87530e0a1a843518eb13135085610a8247042a0644081906903a21a8c124803b1b6e0af47238ea51c2208ec3b8821d1a961af40bc8e58842b08540c8906903a2092c08186a10d461e7c12c86dd10a60af475892cb0e0a2f84303424b842a064435086a3049607446f380fd20d2491404d8eb100763a6a125c0fd0ad21c149228f2f01b63d345b442158322522c6fc829b013e0a14922825883230d4410a824b0322341c6fc41918dce00ec0818190849f48f4126cd451852419419741918dbe074435086a30f3e0af476892cb032235b2125c6e7042a00ec0578351048a09441aa86df06521e7c93981d10d4654b4a72894528b606ccabb8199008a06945fc87712f36044c488859f1352030413c82bd052248f4ae18e69077220e43ee80ef13960e341bb804f044655fa10ac3550dbe07443518215038208de4a28bf9156108560e886a10d461cbc53392cb2c0e2ac2107c20905aa353c3554003800611120fac0030fd5079e00188ac83b31cf439881e483af3c743a48f0c83ab082449d899a839707e41d541918e5e07920bacf0d041205d40dd81e905a905f602785a5170505b638495da829f5fe4757405780ae4fc20a5c1350c1504960d8893c8223175c4178404813b00ec33f86ac80b35fa42eb97c31456146c493987b187900ee15c809d222e0ae4351801d0d4218d43d3803b0dbe092c04e8543235a299c3838d510e6254dc15c801d0c6a19b402c859f0696091408f919b00521b340888d45247a38a477b929b285e08545ae411185720074248938f1c523a2204ec3550075018e0b4816f128500ee962803a80b3091c02f919a80771a8c35087a70572007431a81e50d761984336803b1e9a0ae4797890f0d8245e201dc6bb00670ae404f890f248a34348bc4015831a5fea004c90f2c865e940ea8f231c99001e0a987ec800b0dcca6a4003802a01640018005000e00cc29c85350b1e00246a6803b1a4a0584338800b0d9a204444484e68077002400a805904a6353200ac00500c6057c02c800700760b4441f81611a4a21c4b958d430b7a00541228def05ee0ba476b8d2b1a3e354c4b0827f1a35018e0028007007614e429a8bc905a1016600a8003000e03fc2a7805e8007000c0048d37000a001c126816104a23a52004c00504ae001e00180150066001ca4a8ede800f002400a80071a6203fc00e805f007e0014092825104aa3a4477a893f0fe2212c18389c4800f001c0048005002a00cc01680631dea02743738e9105e205dc77d80592cd9027601986710015018e00480052e763bac02c806301390166002815f0a7214d43fb888709c9001e0048005002a00cc29d8537083a18fc698973b005a057c77580590ac2165c77d80630fe21fdc42587cd00de417c003881480c709fcaec8e3305ee0ba43f18eb280b3002420e8d31002a016418380631dca52a4a808e3304fe3bea02cc033000a5cec775868102be14e429a805910b9018e031809d82963bea031c033000a5cec775868102be14ec29b85390a6a17ac21e8007262e1f2c02cc885294e13a2004c01500b200ca002c003002a00cc00280091b9a374c02cc59b005310549174009802a06940028009002a00a4035801d00b20664012936e80b30054019809b013a25ac43b87ff275652541838eeb088e399a014c009002a0114019853b0a6a06cc70e847f07ca32d2004c003049e00ca002c003002a00cc002868100124b8c02c820f00521b5c03184cd03623ae2014c015008a00cc34092e30052007408c83e7004d018e00a80330d024b8c001809f0dae133413d8e3680b30054019868125c600a4031805903be4532031c01500661a049718029003a046402296fb2ec1016600a805903ce433a02cc01500661a04971800303b6053c2668475036238dc13d8eb88053046402286b1033206949c093db029e076a004c015020600140048d0f00520164bbb8df10222145403181f4822300a402c97771be2121c6f2845b046d016601480091a1e000c6e983d9002a14ec29a975700b237c42008e8b02f2370c0b295bb080e2afa02cd7610006374c29c853508ee0ff46ec8451193900a6004802900b20444bbe93ee82230024687853b18b6000c6e98477091a37643708df100c7562442b843480b31d9429d81cb03b21d7429c853518e63174507848d18ea24bc62740298012) (ReplayFast.packedGroup 6 0xd6e0ec86a8865f0adc19584150572100420d965d121e0444244841d0172104cbbe8357013e026c0a88c8f049d0cae08884910912105420e80b9057245e40bc93070656004404d809f01420abc1d484cd1682323c33682f48657122420a841d22f24c1c20d9309022205e424880b90572198c3368673055e0ea407284cb099a323c6a5830703ca471417a430da2da20bc715816114fd0bd671492668223122420e82b9008a04448bc80bf260e069436b84cd055e0ea2090ce290241044602282b9017e018e04d8063128902e605c8489061a01140d28199048250ec08881ef02d23872088c2b9229902e633887a705720c3405c830705ea011433686eb2a4e00ec0d981a5033206c4a1e8fcd1c9a11fca9c837303b65fa40b482b728de604c08840b9803a1aec05c42f5803a1054909922f0962157c37580b981720bd2187d65d049d0c3618682b928910c36338830d083a1224187978f209e00ec74f84132efa3d64a1d87a7060e1244195866d2cba0ca401d868f09de0d44b1b824f036e0e7432c8d57065e324c60d8c9527c6326a197ce2b05d23e8c614815f257a4522186c2b9061e0cac7ac866d0f4e0bd418386eb2a4e00ec74f8329061a5974207848d06a2093c0db839d0cb23552195c09f06561224bc7904f00764c94bdf432b813e1e9c76a82f503ca180cbdf4311a21e2bf448297c4861f0ae4487430d80b611b2183cbe120bd0bd63b986bd1b9d0bb6a4286f085cb3e141448f7a858331b45e08b7b17da0b0419f42df857200741ce86ff25b10b6601c84af0fee19bc17e923685a7590c0cf81ab083d0a961788922850b0c740ed423984721bd2140d6090a1e12ccb06411b83521df400f81cb023509b64b8955a823f0ad4081811e84af434c86b411f823e1a0c788806b023e0ab412b8357061e4f0c083817284af004c558411f80261a0c36f879f06960b6c08f801f1af5083e21485b104d9004e12b86832b161d1c0098043277e0fc4107814904db0224214810701f6122c012978b03b5083e1cc8db08027095c341859b041e004c16d420f8d061aac35f834b041e626a12bc0430e921cf43a381492c5a1d62125c4c3260108ee8bd91731f6a1d9c84f4215a2a638844c68dd10f9e22ec2c194e08027004c908420f8bca4efa0a4c1490d060e6416e82d9003e1cf4398839b2a5a083c18889cd1606198c9ee420f82920e6434182dd003e0b64009921b2ac2010ca968221138a60520e5c29d04e10526a9680430292486c34182d9302a1a0c0a482dd030e5584a248db88293072c2b0868327421c240c581490476083c10a423b841a0aac1a18d98842b08540218237aa5a595210ac215008605241ab82d30d0612eca9695bb2f7a5a749f742158292010c91a83568293062c38493a10396164c2b080432a5a1a0c1109069041e4ffc10a8237048e08ec13481492a3e0b6c0e18a57002659547e7939d1a963ada0a4c14928424fba11dd3a12a5a559c13a9489003e3bb416d4237a0d2443412c82bd0b6e1e8418c821d8cc6079210ac117026e251402090be841f0824987896b2ab5072e0219400833b1cb439c812903ca197c2cb95f2832301acb6082bc825319f42cb86ab00871a8c021872d0e8e074409486192a9a197a098d3cf2aea0702094c79f00861cb409481cb0e8e07443518a6727321a840f286bb2eba56ec25a86611bc23bc49d090690e8a54b409893cf032206748ff914128e906768c4827b223d0646b5b8c45240230941958bc717b2145c5eb413183a2079435d975d1bc207048fc91eb263a083c0698e888253010c35195f280871a8435181910e9208dc0ce821d00860d54094813116d2082c93b82150c822d9a098c2b9003a18d2094c191073206740d487310d421a8c09486371e9904a6add81910d461a840ce821d008609441a58329073206a411b874906fe1a3c5b480e7026223a41af8e211a7e04a2098c6a30d42067410e819116d2082cadd82370736010c07d95ab263a075c3908355065218a41bf952d1cd2570c09886131d11010e0c886a30d42067410e83990ef608dc3a4873107361e7ca96989b008615642f292772b765d9c4748f88833b08dc0c887490e62299c35181d90f3e072c12581cd0d7a19841cc952d033a08eca4d88e91d1108ee12c96592a9a08ec303419d846e06443a4873114ce1a8c0ec879f0396092c0e683990cc21af41cd952d0339092e3cf866107320e6ca9681a70336092c0358133026a10bc00e954d2f2e186c12c8a7304da0abc30384430939092e00786bd04960676967819d2109092e35e93150f6a55340f78607053a1e1a007c00f0032006c21794e484830094bc7423783221a843518237043a076435d8241048e0084922424183221e7c39886a30d4208dc10e81cb14ce0ab40ec82910f7e55340d88179221a36bc3038c8f20425d2211bc191033e06ac398879f046e072c5338661007629cc5b480fd04b108de0c8839b0d421a8c081801d0c6a0af210ec2910f7e4b2a10ac0111d2506a614f960683231e7c0c88e632742500c38481a9013e06b492296930396299c0f2866104b21aecaad82a519c106a63cf92730322500cad086a120b2064c9d0870903a21a8ca9681a90ffe4caca7293211cee4774020940b0bfe4b2472641a983221a840c5870903a21a8ca96950d0352299ca0586350939))) (q (ReplayFast.packedGroup 6 0x10a42f2804b0c4217e431186cb00d6040c17ac2f512fd038683c967f2166012c065977706da0ddc24e8d0b2cfe188c76e8d030bee1054859875701c20c4c2b9843128461084b4a8fa906a21aac6c54313b07a0c4c39c874102190dde1b68d030bee10c4b3f942300960b2453386aa86db1084a1186232cfe42ccbbb836d1a1641a46db436d8842508c9e798590862188c83c967f00d6041c07d83770e8e2bbc5d9836d2aea0bd44108015173e1b4407c896c86ef041c31193cf01960ddc0ce806b2eee2eccc364377886260121b6c3192541085e12c82ad06e1032e1b6848b222201ac28a97770c120ddc02580cb2f4619dc3118edd03a2085c9818e7517660bd4156806b24ce1dbc5f288f11576337c73f8cd686ef0db404497a305910db6bbb849d0c465e8c1b6804b0c4219742fc8bb30802342c0718b6886e7022c3f34371a60e132c1d4436d951e188a193c32706ad0d6ec1f850c868f147456441f995d2294c47a8a8682033fb498040f583920f7a018c6d108b250b200ac01500d205e4004815f154200242108415230645d4028815f1c824c5c19f87c50f6e025c5d6917c802b50747db4009806200241b8909e801300547ef8009036e0402004c00900633f7c00ac28b01ea427a004c35b06e20024213824700610026004909506b6426c1b8909f08b6040c1b9801504fe0d1c83e8289013e5a4c84981f9123644341b68429297626dc330437386b6026c84b8009212a426c1b8909f08b619c484e85a30c92161ca9143718cda10c43118009212a040c38a9449033a4e8416e882128e90d6e0bb909b001242541ad909e86db027c44c829b1d5609c476382bc86b7116c626400980124f3c84f40098206011ca9c800886a7028418dc047249d07e69eb883f241e42747c690732b261c9ca3140159f1a0f6400a81018512424a07ac27d0e2a41f2018c41d212e108c84a8089213e03d47ef803f213e41cc84e813f006254e488740f5a0e6427422f813e8063117c1b84015806241f40fc8671212a0054311926f0e964264227909a802b42540188671002a5a5c4108e550c4600ec2188f4915de562c07a810113520c6c9504031802a00c438a909e806342541458fdf06da0d1a00ac671002a235c01841f984fe427a00ac651002900c684f9095006209248398353051620fc7ef87b7241e027c48d969303f2002c1ad90970cfa483492b437186da3f7a1a3d0952d2e09fc1a3907c86db116c0db909a86a7161c1f043479a2620841a2c3651bf2027c2b781cb0356348a195c2a52f510c8691f84130b6a0c82188c0b726b10c3e5de832d15350c3617a832900861bc4183c3070bca0bd2183c2f500861e7c19490690dde1afc5384129a73a04a44b442f5865241a477342b1960253d457d424f84a20b2210fd2872cd507ee035808b0bca0d4c3f392c514e507ce30c8b2c832b382c1c992ab284d04861098145068902fe2bf81fa81731b4401c82fd095e4e243fa8557117e525a04ec1d906da299a02cc3ef0ead00ee3b6877b0fc23d1a019c03b091e00ca01dc03b057217fc02c81030b520ab42fa8ab080770ad408182b90c7a11e423e8f4704a600ea02cc253056a01640818e4d08f211f401d40598eda1dec12a82b9032a57d416486ee8077518412a848f0c7a01ac01d809d1a023c0c02c868111d25dfc744409dac623aec7b891f080b318f43ba8f031a02502c34094ae8077087caf4908502ca2482019c2ad0572094cb128e4d057254b4b1195ff0d5a3c0a00ad09f001309fc83e400780660ae4003800906aa0d4433880b90f4e0074aca8663048a466c02c803b0dbe0e7477e925d0b3600542148da280b3001c15c819f036e5124019800906a20ca4277866d0ce202e43d386eb28f21ae497d92bb079e0482019c25100110056bbf86812b99002600384ef0ce20ae4a9386f1258a1ae435d803b056e512401992ba800f0abc33882b9000e243c4e08259057219b433880072f2a4b1427795270d7600cca0b94490de200ec35e82b7248a3cbc00480150116124421185310622445c186400784a2001c24880bf06aa0ca415b84ef0cda0abc33880b90f4e0ae400e80af0852011c2a081f32a72243ca249749275e26540a987ed013a51e43aa851100b10276533859b013907ce0d095d0800f198c05f8e4d06aa1e9c15c952d286a135400340bf89de19b4157867101721e9c15c86391e46491405f9449008e01144ca890d061d0686214859b1679001e05c977f0572512448795e505620d1c00341218f4e10a4baa94792ba250d45f7850f1aa9044602e985e81cb1e5c033409b8ce6026c15c890f0912417c0509289060e15a44a584130996245c15787ec81370abc20a82b90656106c3398663121e04442488489083a02e404d80e5056e0684647894b160607cc209856b0b3e04820f9d77d02a20d5a0d0c0b9083a106c20a84890922044419586630ce6026c15c890f01ca100412781f3035a068426791c5061d07cebbe82b92892100417a890d2916559c80d81f2865f4d94480424f8572243c20084130ad25efc187409b813e0cac20a82b90802106c33181110922107405c832f0ad6167c2da84030136048612796db2ca9026e04f809b00225dec5a08c8f0241093e15c84012cba5124487864903be054cc03824f036e0d6c2d78d8111c2545ca918c291c55) (q (ReplayFast.packedGroup 6 0x13942d791e5073a09a472144e59e524fb4345826906f606c406b44d989ae179435482090116094c940817b026604d43f3842f2db617743388055055613648da84e505ae02844b785af281e0dfc35485af1d460f5a272c6a9026a0154035801d16e606c4a0785ae89b31aa410492810fce003c0998135085e015404f944d09b206d42d784e39d6e0bcc0f144d984124e3416790c489af19c402a8dfe89ab01ac0d884d397660432268cab51199100e1449662842f0ae410b41578696100a0a1c14302ad133e2bf906c88bb0a6c6f140a997c202a221dc0110875072e1cc845c8147028c0e540ff833a052201dc65b0075017e07f805e83bb077486f40a783d2029a049c2b90125132e1968aae86eb505c0c5868b06e9130e2c0952289772f7c0f244b98f3e2eea053c1dd014d12de4ca831906ed0b8e0b5833f05c6208225ac69d2eb90f5e1eb908489670eec258cea30b9912ae9bc9686895318c482a97d5015e14549c644a38f1e46ba22ed4030572052499a444f90d6397a1fac6bd2f761e9c9c789370d4618d40f2437387ea0dcc227926686e70abc22e808b06c20dcc8bc8495a642157c10496db0d351176a0e97a0889f124462643f5a5be0fd4c3886b90de2010cab243f5a5be113c378931d084605e420a83f51d110576710908502ba0eb2227d4612ece1bc20b9d01b02e50b96172828b050e3f0221dc01f013e255221cc0c727d64d5c20bc7d50eb64cea0c2c70103090f9eaa08ae9067229b21eec00905ee45a21edc03f03623c8401342d18b020b421e5c2292ae10ee6acf954114d20ce4572436d94fa4ce41dc432b9a921934335427da0ce09f4895416780862eca02bc16700ad0bee0b382d483e700740f98b6885bb157c2b586bb313500660088019128a105a110d77d2d4907b60d8801d007e0b4c12889c481f33ed414490411f5a03e408183cf1f5e02fcb4b40f9868a3e7c17481b1001102fe7d780bf1f66116c22e844f1f6a3de47d8866d02062d4cba6832b28e902fe05f8f7922d609f438a8f98817f02fc7da8289036e3eb205fc017036e188c7d6917904f655747cc409983ca4b1469086ee812b1afc9b040938c7618e4aea4065806e1c5475b403781324404842866d05ba026405f836d220609f488580372fe2165c45e82fb079617a488491072972215ca774037a10a19b405f836d2206026416e827d221611742c78037128e20fc425806501f202542f4856f0bf2441c04994ef087644242759549097e1b441ee4095928e21043dd8845117e117413e866d009642d436883db0c3e43e48d487350e820884a1990d080cb16441e591070126251c42288bf107e212c22e866d00ca4424a7785e91e8d01962c883cb220e212c0f685e90ade10ec21c809509d611ac33c954900ca43e20f6c5910c961c5c39a8741092a178caf390f8812b16441e591071096163c1e4866d087610e445484eb08d6167c0f686cd0bce106c1249105012a43420f6c58f03da1a5c175871721f23ca4a9d80658d5e1494ad8806516a10f76ba38519032d0f6e33a86891e510db62cc836d07d102fe842866d07b6188c3a397f1013242146df80f90cda508c13e80bf1f310f6e004908505ba0264881858f04fa442ca3d88490ff20f6c25797f087b7002413e910b0b2e10fc87c810b05d211741ee42dda10a005c7a94099a10a19b404c80170c45026684290030946409425490330b1619b4816804b079640a44bf80990be612ac1ed883f109610ec21c83e7128213ac2358221022e40ac346953b04f6408c35782dd0a4a1b24ad8836919aa5c6c1e08741310a2ecc3d943e78b9a0f9a1edc3db204912ae2f98099205a40cc8128009247620fc424884b08762504275902b2b421f2480a44a98b2e0f2c81485f3013219b4bd184a312fe40b4812827b0b1e00f481183e3107e212c21d894109d640aca2d8009095210fc80a44a9807a163c1f188490ff20ba411344a38cda188c13d90230e8e36fca11902f1ef240cc05fc0e1017e3d94004447b8b0e3a049488f830ff90456b4d827b050e403a013c1d1013e06640d28abd004e35e414e811488eb3644378909088e709448b44427884e5aa2236c0f105e25842231d61b08c30a24b0e444781e20a248654445a5661ebc6ff4443840a18c40638a9926ca0a5a220c17903a20f5401f89c4887f1a0c00986ac886f058469940bf82be02fa21ac03d1e7d109e42487cf229d07d60fa880d052d10662b985670c410b46a7393d305a1103e0a2951e8243084c0908fe52ab50ef603583bc82e70eec96c416f82d205bc0b944038bca3d5200bc74508061bc4336874b03a2032ca9693ef2d4a08240c89281028e01e400b44079726594c5d34405992202dc8fe44038cce032c39f87330bc616449b386672a5a1284201806b15121ee2201c0331f990fee31186bf168e3d521fad5c908510fce04d842887e319b4070934687cf51d48124263af5a098c4bf43e5a10a06c488743e1890e32da1efd7ad251645b21e3d2e903810ee63cb879119fd0eb67508ab304fa42021d4c2fd054a00521d3c45923b10dde0f283690ef900160028d1286270bdc17c816a85b33f447c882d91fad0bd6310849d0bf21d5a10bc0890916188c189841b05ea085cbcf42f581c2188c081804b0c4217e4065837700d60bd21bbd7771fd50c4e06580e10112) (ReplayFast.packedGroup 6 0x325217dc0f518360bec64c8309178e132c5c34309989a17945dc42fb955e0cec5c340f5875e03d45578337170d03d6626808b026a003c104913f06650206007941080f701ec04080f485c7003cbbe42c389423f3416142dd88224612159c00f123d00ee3388593056600ec33885e51dfe1ce41d542c1921e1bea13ec4b323d9024e04987ee8497003c0bc423980aa2aba049c2d70126367a10bc00f2ef508560e6840083f71c2c387838a83e70a2c73740fda83a07cc8e0821501fa04ac0b5979d03f5085612a906f03e6476c10a810504a250b437880b7142908568e0803d252e0f8c42087bb048e43dca3f81fb84a246120f9c08b03e609548ed41f383e6470412891850b7a1074a1691c92f3a38d40b58ea301064caa0f9c251230a02247cd8425285a47248ed81d51cf622cc3db920f048e43dc92b85332c9e12fc89291d683ab1624b3741cd842e0224164819d057237d20e4cc81067a304a0cdd4fd193106161fb906a82f7045c007940c82eb0efc15e416f90420bcc17141698556008a0acc9ad1b25052e959820d031a4eb403181bc826b003c1e94133801e0732098c58322dd037e02a8c3281b7003c0ba40d7801e5f1c6b682d52ef5029695a80a480c7040c031974a81a716948fd93d481573c3c1ab40a59f023f1c7e9408d88aa4fe202bc0ff0d51008613e827f05164032007c133026a01ac0aa8021001e0d540b88169069e015c04681b31ade037c05280ab1c26487c8df82c70d4e045412282bd11fa19248b740ab80ae029404681b3156102960998135001e05a40468d6f01be082449d88c90149023602b800f069e05a41aa8133026a0824035914d25a247ac0df81890156036c15780d3011a1aa42eb8ab103c6075496797150ac24c8414640d38fa6188c3c182a88157082402b806b001e05a48a681bf031a0624968834f00aa1cdc05581311b3a10040698f888157015c104806b001e05a48a687371561029602b800f02d205c41a48133026a08240ea87870ade062cc038378811b015c007816906aa04cc09a875514ca064412293c303aa255202bc00f02b201ac00e819b0412015c012936f014a04d409981691a5a0914b7d81b1036a0d3c0b8834906aa008402a81551c9a105420082c72cba23a424e86490ce6198c6ed808d0b3a1aa438b91531c420d7c8b7824a811b23a4035801d011a1f4405582df08262b7c61840ab974a324202bc00f00d60074099813502b25bec0b8802100aa015c0528e4d0852555c2244057826604d4007815901be066c0d881b502d205c41aa802100aa055402b83990322028c32480ab085255d4710802f042902ae33183152d49015e00781b5026604d40ac80df06aa01ac00e96fb033606c41a7834900aa015a046c06b003a0d6c97b898480af1aa41bf8169065201ac1de839d0ce6198c32c8995062a4c440b785af23fa13e4202851b274d003e00782ab001e00841048057088a022cb6d8259015652ec2af96ef0851015e00782b7004204cc09a80550412066c217808d00ae5b6c12c96f30155023609981350412066c217800f056e015404680578116015a046c00f072a5b0404686a900425b6c12c93ed297610a4160408d801e0d349b4819b0f560aac15b8021026604d402a820905ba07ec217817b00af259c30d400f8042003c8418043121604cc007802100ae420c104804300d60c240c98135073a037c17d928129ba1f9c88682590bae4b149f680d700aa0abc250808d085204e62cd96ee811b00749838415136a25440d99473228220bc483405780ae0824010800f05ba064c8419561260a02ac0358139264a0e741398259011a2ac202bc2090042003c16e81932106558498280ab00d604e49928055003a0964596808b00f2015c9b78967029505ee0cd869b04b104e6021955503e6053a06bc139001e064c010805500d6420c02180d717522dd44fd85d7265d04e609c8717001e064c010805500d6420c34780d70bae05ec37e936d16b505ee3c7872511da228c0bd89f107f105ee477883b040e29f209cc717001e064c010805500d627dc5b78b61070a1e4437e90830d1e035c39289e511dd035e02a987481571a6c4dc8242801f035c11480ab00aa08240358185001e5b6c0bd9281027216bc8fe8239040a07246698c2f17aa13d4359830a8393136c61b81c917b908e66198bd9199e080c0e4d43128ad003e055800f00aa082494081c6830b02ac8fa8bb481af02ac0108258815b08240bd40ab80aa003c045806b003a01e4046936f039204cc09a96fb00ae082449d80ab064a49fcb5240ab8d5231b45db97f0801f04cc09a805500d60074007808b00f20724b7d8498801f47d4007805504124a04b52400f8fce08249408bb50042096406b92d5004201ac15e910d1c9e0f9496a82090fce003c0998135085e4a040ce84d5015602b206dc06b003a08e206bc021055e125472940aba16646ea010c67109ae022c2f296db04a6092401096c1026604d410487e7085e01ac70180db25024b5402a91fd1e8e2ed4055910f013e3ada055cbb50b5e16f40da81b10732035c14f80ab265261940c28cdf196a553c6194185840a136426d8c371806336c5ee879d030913666178cb12a9e3342010c4d70412022c12992810fce04cc09a842f04925b6c2ee85d50bca19c402a806b003a1aa426c8e030042))))) (q (q (q (ReplayFast.packedGroup 6 0x2e2427f816d0aed0eae16482b90f520864b7386df04a654dc1d584fd2dea15da1d5c2c91d3e267214cc21900d60ae463582990edd0e0622c95ac85332a8462d8c0b03fe193c14c883918de21b44ad939518cd0de62499766864b003c1864169856a05a2185c00f26550b5e08b8365034e028c4b882d6860f19c41f942bf96de303c4e18af684c75bdc26684bc84770bc4170908e81330a7c49c400b8b26026433883ab0476074400586ab27861a046f9403b84c60c9404c84932caa094c2c980990ce2040c01d823b03a2002c19282bf060e3ada131c263013219c401d859326ce16acb09823b00160c941c0963327065732131c099064a4fba11dc0990ce21344129809904920eacad88379064a295c11d83e109160ecc1bc867101320c942de8263155e583cb5384e10aa9098e129832504760f84081842100760ecc04c837f06f25eb428a936d2cad08ee1f0810304a6164c04c867104920eacad8842100760ecc1bc832504aa002c34785bd0be20c2cbd682630e92524467d823a861717c4546960f19520c2c5e543e1864a02641d9926707660c941bc809907c2595a131c253036a06c413143e18ce20ecc04c83252b1a0ecc192837904f20dfc2de9339106e231c309865287570eac1d9c09915e50de615583b307c21ec41bc43e187560ad433883b3003a02640058593057d0f4e352856f0cfe1a0ca6143b384a641a21d5c099064a59521c2c16505c90de633880990b261a944668487171102663388099070a17940b4837881330e1412985d30dc61b7404c829f057a26b40d443858ba60ecc1c282550076094c1d5835b03620ef6710816521090ece2f286dd0dc6094c019809887570e142e982550bca00ec1298103006634840ae438b8a3a2aba1c2c5e5064a2a821bcc2bd16aa126a1adc10315610d3608191f0867b038cc32432584a6003c388430b8d661b6c46f8f66857f52443d642b3a0ca03c210dc62f24fa4d020ded39d076905b64ad95cc81f303e48b5416982d206f40b6821b01125b341ca839b075e2a441558333004613741c388f517f9086e0b480890f560d4415589ad20d2008c5ff88f519c505b611c87ab06a21f0a0b4d52d02da05a43d58c6f090e086c07a93b51976145466e8869056630120b6c16d011206f407a83af152207f405b895d02d105b63d5816d14020ace1a889ac82db05b4044425d91ea008a0dec05520ba064c9b4837f011206f46028bff14024c8c28e80f4837b417415580890046097447a8023011228cc671844300d20aca0b6c8f502d10226635808902da2b2c02a8cdf06160afc0448a2f02da2b2c02a8cdf040a06f428a878f07f2229c41d96ec82db05b461a832519be54b46738089145e03d49cd80c907c10c96192854502aa563419995c2864b30d45ce80f5066e0224481830b864a339a0e2c00f038906f60de82bf82da30d20dec089145e015466f8205001e08243ce80f5037a336428b83f9114e20ec15f83b719cd0afe0448a2f23565c2c60041bd81ea015466f800f041206340de830b057e339a185c37f11610afe15f92f119bd0afe044830a82db022451780f5016e0aac01180c702da339c15f8acb00aa337c1028190857f03d41558089145e008c05b81fd26fe03d4155816d19ce022451780b70046031c0fe819119be0cf43d884090fb21f5c40e8803051e096c12e8c01135a15941a18351057e2f6cae58ce4867b0e4c5ce41918f1e1474904416d811254b40c88b692b19022615a8c6b039a02240358acb186a2e7419b835b071a337c447834d106a339c40e83790f3e010c0b68157059230045ed833d2c2a33421bcc06b15960d6c66f84e119c90d6e2498c6a849f1aa4127433d826a2b2c2f293992e1a337c19e8c34869b240c07a433d99ce2e7493580f4866717941a88ebe864b1514185958d2b8631ac02185e50d090c2e4d7800f0616094403c808b1fca084411c96a28617003c48f977d19ca136c668423f801e0d8210ac66d061608520cec19d0c45085610a84a1049e165c0e68215055a0ad403584190c462d1caf98739023e1b7c1ab823f07650c562d293d4842b012c10a83150c461e8c3a2962c862b093c10ac325042a188ca82849b062a5a52192c30b268d0c56a9682b5056e1282185c0e104290bee00783d484730564374419b8f3e176cbef4159808619c4336815928f249320acc0430cda19c40ac81af2a6e35ca0acc66d0cc654b415782b71c9a1454021879f02da001c33885df1a721bc4a3c814f06522734306912c81eb066c64b8c4d02b2306c07a82392a5a07fc64d840907225a1c3178487190903d60ac8c1b0336325c07a8c4d131e264464a8a8124d2145441b88c705f61b342f2813512261af460e830919365a3c70596810afe18ac3168e6b0d262e1a184d38f00865bf217dd2671922022c17141598336325c0ac82fb0612499a17dc159033654b4204862305f60aac6c942fb99360e545c386a92e2a0e4c8d3415983360d443d582ab20d205620cdc0f5056e31341858aaf09220bec003819a861731340458491001e5df41e98c9085f70abc0118c1b0ce231344c78491091232545408c8524d2145441c883101b621b4942926712264e4cb2f83f508562fcc32c890681eb03d460d82fb056e325a17dc0f518360bec184c2ab2d82008c0358a1b0c9210246c984a900aa) (q (ReplayFast.packedGroup 6 0xa620a8c3db00c609620a2ca670d5104e61d281f4823f005c082807f0579041614881051b9201545c04105820a008a083c00f248504162a28bb70652602cb52407f820a01fc08382af16322c72083c07f023e0abc58d407f8272047c3ca8bb7020e0514082864913120ca40a88203031e01a403c807f15321f6c41b8a7d06fe003c3bc89c4831f0ca408391f5176d054660a8c0d09b6304209cc11f020a0ae47ed411f80aa041e0828107020a31dc15c97c90406568c5db82af17a60c04194848d17ea18cc06386710cda0ae432480b726fe1f54942886711ba0a5c9af822900a6169c11a825b241e22cc12c82c114b253848a94107982a2a2c26f8c0c820b0414083848d27dd041e5db832916f104161948bb72b620544007881e82070e4445840fb801e577a07bc51d2366128a073c0c701922c52070d85f307502f615794ba8177160c96e40918b724c1a036c66d01c101ae23682ef05ee002201dc3a9001100ce2c681d480330d5401985e5003100ce00c81390de1006600c86f1311e166c1f58178803316541f4817928ba0bb200bc0e701ea005c00c803300da041408182c90075005e00c80430432005c07b403baf5a00dc70f834c802f039c048848b017a005c01d806b0c265b2cc1a82ad165d01ae01d80e70122122c05e82b5002e01ac15c8613071a0dac05d403b8066039c05e88f105621454048848b00320ad4036810500d6082c9448103007606fcbd688db0e7a083c1ab40e7803201ac18640bd817a005c15a8c32817b02f40358a90817b0ad45b5820101ee02f428a80f50c26047a05ec0330032039c02180fb041602f415a96fd0e0e041c26e9235185d041e0218d670f3e2bc207bc2b90111039e15a801700d6595a05ec2b500d602f41ab8a6f04020ad4019806d057256f4270848b188e308c61586130c5e45c498981031dc102f600c82b5002e0414035879f00860b245d988090a7d006600c80f48177101c5b740198572006406c82b5002e01ac1b580bb16ea2eac1568af91e4a270a05dc0190572036415682b5002e01ac1b582b901ce02ec5b78b7115d614743188ee281770e4445882be80330064019806d0176040c1a68037101e181205dc01700d60ae405d80bd066e0e344058ae315ce4db41568106817b0ad461c40bb81760cdc15a8017186602ec30a851d03d502ee0358a910726005c03588b1159102ce1348b0280330ce415c82b5031e093c019806d002e01ac9d38e690d7a006408188e920ce0f1c98a8021050e5ac4a6b8953245652a48d08253013a06348cd859d0501006603582b5067230e400b8e69049e02ec00c839d056a005c0358e69274e0ae40c78089002e14c4389820b006601b408280e701f634440a882c90b9e1a3c01d932514ce0ab412286052cba18a40598509032a494a00cc0bb002e533c1058033020a01ac00c835b01f6076c0a882c92ab60ab448640bb81ee06dc05e80bb1a960744313433986723c9419482b90ede60d404443398572102203bc723071e2bd2019c1cd042a005c03580330672242c03b43398066040c10a8339056a44440e6801700d60ae41fd939906f100ce19c93c10f3e08542c8800b039a00cc08182b52222005c03585d32fe62e8c35e8379af6e00da19cc1cd01210ac60368103254d086e30983d08433005c7f541ff8c222f320f5c201023f0ae404494df0edd041e035820713860e2c52a40f3a8b20a32048c0170eb101b608280e725be047c0e68415020e0244164942d01e646047da9173230a15fc017806c81e7047c0e692df020e024408282c9285a1bc4245801700d60ae415a82ad03fe613c0f580f30be20ac40688799100e08a4c2c41ff802e01ac15c8ad52cae293471c89c3071a4dea048c091002e01ac15c8b4e8123041c08f92df01221bc20ebd7b519ea1a7a0b6cb251256328c26e8c86820f041c07d8103263a05b40eb81db031a061c08f806b0086105400b97991a390726078815f05c905b65318103056a4c742cd811f0916005c0b685312d6610fc4de839c82db040c98e81c11e1a03ec15a8964823f047c08297670591047e96f801700d65d9c03b4017856a124c15680171626123c6258633023e0ae4a968e64823f0ae462a8c0900d62abc0ff8a9d2d05005e08f816d2782005cc4a416d823e040c24781c902da0ab40358493076629142478a9f01a2086415c82b51516589c554811f020a0ce421596d50796086a19cc49300d608641d98aab056a2a2c19c81c9055a040c24781050a120de47a183aa8767072408f8103020a4014082848f0206047c91583bc8393086408f82ad0206124c15a848f020a0ae496f825904525c6c1d583b30392184cb638e3e87670ae4073988923023ed48b990310b0600ac96684df00d90eae03582b915162a7c5548a452c4e33a21bcd2970076597210cc219023e124c15a806b14e20b166e086bf0016510210cc11f0206123c10c816c853348ac8424219823e4b7c1bc86f082db47c49158036823f123c15a8493055a047c0b68329053105b6194806b05722abc62789791626312c6048c5503fe193c26f863101a25a0c41a883918ae2b4c2be881d10da0d2c238935f177e2ddc2f585a327c20b14735411f82da124c08282c9056a123c03583572182047c354416d820a0b2415682190926123c15c87a90dbe5b9c1d581e52c46) (ReplayFast.packedGroup 6 0x1fe15c86710cda00743d0859d0a5e026c01ac2af006a083c32481d6806b084c0ac820f075e01fc15c8035142a284c27088f113a23f6c28a800f0412051c06d977d0dae491201ac0230572056410783af00fe00d41bf823310721f742a4806927d602dc75d800f044101867fb828b21e500d610783af0cda00d45c281cb071a358a01ac03502b2083c1d7807f0ce219b4324806d00c2443c1288063048a48f40788257005a160c11340618572056410783af00fe08cc41988030ce201b401a80af04b64714ab38061051e15f4066822f03d5033612d82b902b2083c1d7807f046620c494288390fba19c403680af0c92080c06680c701d6086414940cdaace47140578159041e0ebc03f80cd01ce123458d8b1311e208bc3c040cd841e056458e8797075e01fc0334061806a096c15c8159041e0ebc03f823310624a14338806d015e192403c82591f5a160c0178229019a278458e8aed0f2e019cafb8605238a0ae406080e700c21234242806b05860c64a5d40cd85260a5406380cd0b4253aa119d32d0762080c50a40358cda00d45584219805e089a01ac159041e0ebc03f866d043209cc8ea8035045f19b49e190088433056410783af00fe19b40e58035970a58f4338820f075e2e14036825b0b06086401a828b0ce219b4036820f075e05643248251048a3f048748227a2de4a440aa9844843319c40368583041e192412882451ef63fcc017923108725642109c2af091a056410783af00fe0ae4a968a17190631640738797016e019a108c20503fa304402a8a8a841f0adc60541eb9416185450b4159856e302c0ff81eb056e0564108832906aa083a108c2b702b22e1415c82b703fe19c40ac800703d6084428a813325ad0846809936d14265fdc63f420f857209e45c2820f1406304460b8c09018e02dc0c8420f85720ec410888390fba083a108c79d057231344818311142d083e50997af18a507fe0ac848d056e0ae4af241eb855e07ac0ac8b1e83d70ae415789e1056e2c1c101966b072220e43ee8b13016e22c49dc8b1b091a2c520ebc08907220ae415781d7189a22c450997f71635075e0448717075e0ae424695e483ab002cb8641cd86520c3419292e48383500c1cc80ff0ea9064e00b84a082c3002c12c414d85120a1c825411d83fe2f4208cc7a925cd04561748980822719648a391d527bd01b608980af00da459c10a961a8227005c81d8113068240ec036916700c603c48c581151f7e057c279824521cd0456036814c822701b48b382152346116407a406d8326029c078806d2316044c22f903b08b20bc422d919f0b0e058408e92f92339044e036918b014e0ca48d1866d022a044c81d811908a6465c2fc978708e9045605380f102c2468c1948aaf02f21c540c18114832701b48c580a70d6e03c208cc0a7038101b603680a706525d9c23a406d823201b48d14119a83a3efc20a919100a2029c69d80f0814f0464053866d02ee06cc0948622814f0ca4053929b2345054612880ba829b09448b3413782be03c2094c66d042a07340ce81292aaa043208cc4630e2a0452053c3db1f7e00bc38a8027234606940cc804d129a439c2c49167014e089c08c87f12286483c4098303045e0b34148835929150466201809f008a2af40d28199129a0542053c403013e0464022806322ce0b841799143234a2af405387ff029a26a486780ff261e017404a8eaa8233100c078942f05e20bf40539167234a1a0c08c9521135104661789167048a439c17e91a5079e462c09b826d0786077c3048d4b233e116c21a883f241e21c40c982912a364644a54919702323efc0278233045e155c18084ad038646720c9d699013e471413a82bd14ce4e4475541378d064c3c2b08d070d55009e02280268233094435b91668227468c3368113033a4692089c2150cda005c34784d302ed02ee05d808b00f102ee15b80bb03aa063c33881130f4e12244718007084604647444113817607542448113031e0ae40348aaf2c1e0abc09b84e10f3a287c59885d8826f32a40c98a1c8227063cb2b8113026e2e7a089c1d5031e0ae413c86491ece20e43ee8113026f075421184890cda0ae41c681191e5e45b40db964a823319b4adc81ea822701a4bed92fd09c2303a05dc18f05720c3415b8279055e091c05d84a713b6295c6218a3f016e56c4063819103ad02ee33882b7048e0abc0ea80830846122433686f1000e13bc1958113003e58dc09b947d032a48ac5d891f702c202ea089c0830572007403e93af0cda50844948109041e04640898d6f1d2d083eb2e947d032a48ac5d891f702c25202096d01d0516455a05dc66d0072083c14580bb1c82042c87a8437025a0c0c2a98e22817719b432490dd0176455a107c0390cda192452c948102163fbc80e80bb8b4a1b6405d420b84260b3a100c365023507d600986a88327591c39540798326075403c81f51fca063c15c801d04225a920fac00f03a907ae336908483ab063c9f78671031e4b5a0c9c671283a0adc0ea800f05720754003823903260e741ea41d5831e001c15b84ef1b760de4336818f000e0abc15b84ef1b7647bc30297b723e1063ea0e818f09220adc03f84ef00aa29c20cac35f22a60b44080418f8922123415b82b900d20abc160866d0572063c8f88a0b1896302458990850a92096c197418f8cda))) (q (ReplayFast.packedGroup 6 0x91c06681ef01460c7c1eb802106be116c265811c819b083470e82b4803f51f41ca820d0782091c0ca827104e61e1c0d48c2d003e12ec75540c18a620304938408581fe500a03bc2e7211100e603b8215036e0704a9680cd00720c1412283bb00c604a404282ed2dc210ec1a28df907fa030461080f5011216bc30998908183010c9e14077819a00e412982510776067c0db8063035602bc10a8329028210a41f781450b3a03d4204807702520bb41ff8a43057600f41a289cf302d01de02a8487287a50d43c4808906fe0854194839d07520d5cc488367018201dc6fe9453184d01de0f9820f00ee084a0a2c1b7028a50f4354414580720c141dd8129010a0bb448d8144828300e41828245077606dc023831b24f610ec176876d286a04a2066c039060a37a412883bb033e06dc0318215032604bca9680550c8a0bb4071891b21fa323c066847712be14440f282630f521aa407a84091c5617b416c40cd80720c1409783bb05da096c0c980552a5a09140db806306fe02bc10a83292dc20d940448e65287a02ac066868f02820a3c402880311d620dc461933d2a96305a0a0cb9f14ba137c5be40cdb1222dea01cc0cd033e06dc0d597b91bd200e48948773036e5f0487e80070ce6001412282530776018c1bf821501361224ac7839d05be1c4c386859b2b9a03d40a081c70c2a624201cd0fd0cc619cc0028de902e6079200bc0170071070600b81c080af005c02b4309802e242200ec01d06110b0600b82c08473005c11c41fb803a07ea0bac01702e90c1600b830483db005c0f642f5802e0bd21d5c0171c0504ae00b812a85a7005c1694111802e044207fc01701fd0ea600b8e3a874b005cc24438f802e22d21c5c01d0bc1021600b808486f3007485d4377802e391a1b5c01727e10d6e00b8fa8869b005c6db4341803a609a19cc01d1b2d0cbe00b8e108657005c5b44311802e113a181c0171e290bb600b969484f3005c13c42cf802e35fa166c0172261043600b810c8593005c51542c3803a5bea15fc01d18610af600b890e857700744c242b9802e27b215ac01d2e1d0ac600e8910855b00742e84299803a553214ac01d240d0a0600b82bc84df005c4ea426d802e27ca134c01713dd099600b89fa849f005c4ee423b802e27aa11ac01713c508ce00b89de845f005c5134227802e2882110c0171449086600b89d28427005c519420f802e28c20f9c017140907ae00b8a1883af005c50e41d5802e27e20e8c0171469073600b8a14837b005c51641ad802e279a0cec017139105de00b89e882b3005c51e4149802e27f20a3c017140d04be00b849a8253005c24e401d802e007208ac39523d226b2085c61301e903560ea86d2819708ec6f6403d9306621a01cc40d12ae127a000c001007201b41288041283a032c3368597007a458c8ae90e1284a20fc42089f50f6e21c43dd85332352457c366805b2a123bfc8b287390b62035489986832ac2378481b40d583a251b464f84bf22c2104c24184b4807b0104a0e82e101aa00f407382d121b5039e020830a81ab165c336858303a2439489e94e70ffe558415d88b30602483c06a804d12f615b4411878304dd032ea0e918d21d200f416884728003091c036941d01960854000947522b900062c186d91bde4394a738ac51166000490780d506020c0c3ff913c81af19b40ce40cb9bde463201cc041001e51ba018c03105ca1c54353403181ae00d4065803100da160c00b80d70c92001404d8fbb0b4600e42e388bb0ff209940948fb8807300e47e182fd05e603c40318fac807300e435440d7802e51240658fc101ae06cc078810b1f86039c204410b806202e403640e78a5a06cc07880cb006201b42c18017292a0524bcc8fb91f423e941748f2a81af005c065803100da160c07380d7039a05247d68fa100c6045407840d781ae3ef40658fc1007200c403688f70db23eb403180f1025e3ee40658fc108b600c403686d91f5a09147ca85a50216130a097c0cb002e04a61e7923c8217116c41e8611155e2114270852681cf032c7e08039006201b47e187550da223da065c0310cda05dc31180cb025100e601c80f100c6039a01cc0e7042a3f04366803100da005c01c8245247a3e541e785a51f724f5430985c481cf00c43788007033a48f4b5c803101c3005c890403180624b7c7dc403180163f0c01883d9245a3ee203fc035011100c61298fac805346141759138802b07cc4144005800a005433687a1036e00a40a88671000e49cca9683f3292a3d641f68eaf2991001600a81b30572243c33687a1055e06dc014848901c2054433880072a5a06b4bbe83f3292a389400285ae8053054400a80072a5a06cc110952d27dd0056336801527221c1c0de92710e121d543d08a650d3a0ae400e8671055e392407f803104a20914031807f0b3600a4260407f8ce219b4324965d1a8a48f412b8e292cd2111ca17929b025e042c8ab40318cda00540de93910e120abc72480bb039a443a00ac2b90ce2001c03f81b1289202ec0738373008e0d040bc830d24221e8433692fb1ace00541bb803102de2e7a073c07f0ce202eca9680e701d7122401a40e787e6393203fc07f019b00d4128830680ff5254003866d0572493497d87030e0e1c2448d81b1048a54b40d5819f089e01fcbdc809b2b9a16bc2b8827f3121) (q (ReplayFast.packedGroup 6 0xfe41cf866d0c6603449af939325ea328c26384c50bde08a412d825f011a049c8bc40df8a8a03ac7268151019e014c103879d07f214541cf82af0cc619cc01586710cda1924091863301be21543db87cf116601c42e586cf0db249a407c883910620914436928503ce4d7c9c98ca30dee13c4a70842b04b64d14303857b05920afc0e840df855e033c0a8812300a600ac06f80ad0db249a2091c19d05c606b206fc151019e014c103879d07f21454157802b0cda19242e580df117202b43e683b7280a01c4084c15906fe0b92067c053040e1e741fc851501d60abc015866d0c92138426e85cb11661edc0a880cf01be02b41db940524d205641bf838481bf08d40bb81ad0946007411d40cf83d6088411384a3003a08ba056c839106221b4942935f24ae4bd2029c05301d60adc6134053856e0abc02980ad03062c32056c2af056e014c11980c901ea02dc06f87db11421f5443380eb0cda151410281911c9a2c4400280ad019e11bc28a842b08aa0b6447440ad8ce219b415782b7046602dc10280c903222c440028a5900561924a7088b31172483c3e6951b024618140568061085a56ec58540ad800a0abc15b802b048a02b403281710db22c3a056c245048e0abc3028005056e08cc05b80eb0ce619b40ee8c2d032a04240ef81af015a38b40cd8a3e8247040412382451c42421430b83250759014e06f87d510ce4a1407a863301a2597c14b92f5272a4d7c9c9825b0856061407582290306393415b80f50ce202dc09182050322014c0028be91882054412c80392a55014e01586710cda192452c94e11172211c029942506bd014e029802b0b4a1924338866d14b2538445987b7074622e43e684231c42137449a412380a600ac2d286630ce60adc338866d0c922f9c61f86592a564d6c76681b702462964a7088b30f6e0e8c25f8bee81bf0adc07a8649031e051c05b93b903fa01fc24880df1529068631981a126bd051e15b8183028d06869aa8296831f03d44c98185856e07ca0acc005000e056206bc329064a035a093cf9d00723882084c2cd129a0a141b140cd9fde0ba47ec40bd87a6078a05dcf87010f0a2c07e40799956075c10f892a80a3094403c402b810e014401a802b0136108c13d408780a219c4015825107e600d2028c0f5006a122401586710cda063c9158459019a0e0415682af08c60c840da86632196014453392b880a3057c336867123b60bf43f484ae8057192403f80bd063219c40d08489066e00ac22c922b031d00ae18c86710cda061405d91811faa471c015805102ca5ccc3e587e51e0a476c98e90cb05e2049c5c5915308c604240439156866f105405ec0bd03430c6404d81a0817b0c64336867107025afc05d80bc831f19c43369152817b45e43388429031e02f218cc0bb06310c862318c2d22a50c66190917906e619c433682af0ce6198c19683370516412463e969700da0b8417891531c4e30b418c901c866f198c33986710cda46f463e969700da0b8417891531c4e30b48ab8319822e065418c8994865b4604145902e864300d41b98306863710a403f41a18c9201fc33880bb0cda10a41a98459238e46047ea80511e0a06848ed427b8ce200e403684290cda43f41a9831b08b209ec897431b80720adc18d818921fa001c002849111ca0dd41bd952b0ee6573464843098da20bfa0c7c47712a248d420d93092ed60c8204bc259221a052414080350912025c21486630ce63adc1b88c2d03c9025e12c80bf221a0a0401a8953005e052420a8649206240a42f583cd017e40bc2be90270b46538445988b90f6e22a43e69469012e19d46e884bf20564b8c8234183892200d20b9c2df02e602fa097c18f025d05ce184818302e50c265a584a52519063e0c78e4c85eb0bf400442dfa83a02fe05f8faf05be0fc47da42df8c1203e205fc3d9017e03d216cc41520a50ab622c8185074e115c8e84241806a04ba0ffc0430de10206007803902f101ee0078133199601ec04040fb8a5a03ea0c9c0350325068e05b8e88829f068c02186f102e200e469c82150472053c1288a4301ea24b41c080b91761068e02186f11a72085497d817103fe068c0d78251048210a20ffce4d03fe04ba0cdc0430f3e1d3415684b882e3010c0b882151d5e176c69c4171808605240cd4169856e05a20a1cfe5028501ee0b8807a85773db45ab401d803a08e215cc00f088100f601e8906856b003c1be42638352504a108c20304210876322833c829714ac0a5414f8352053a092c1a90249084e0078db8841f06a493940fd81fa3f5a0e0c1a90381072e33681ca838f06a41cd87a524e506a6a96804a813b1b7c04e40038d6a000a0a1c143071505c60b88b648127024c6ad41958ce608720b9c715006d052657f804a828b2d541d5410daeee012a06bd6ff0619012e336862301ae19b410a81930e2a012c5d9810d0e8241a433681931dba0ce432e843102520a0417a80e3282a0ff4694414198ae02dc0e6411385720c2419b832d029103663028112819b56dc2118380804319b43248e2122a604c4080401f856e1824106839b06fe036401082ab019a007c0dd81dd07ae047617883ac819b01540458192803f0084a4d820d0346107c155839b04aa18241ca837f264a09cc00f83d68043003c020931d036a0e54ab08df707360364304837f0776) (ReplayFast.packedGroup 6 0xa2c41f828910e2091ca37830b083a1ddc0d880a881b3022c020806902e60434a12883f0f6e091ca3790e322f614cc20e9172815344cc8af8ddd22c501c608e908480cb54b40ac807100ca0d4c0fb8061028a290a032c071015a0564054806503d2061c0c4818d2842410c06c82a925de053a032c071015a05640d480fb0ef61db43ba806508f217f4321874d06f203fc0a8830d02da251401b844d0156098a0b6cf0d1b0a00da0a8c00f1c1d03ee054807102b24e84a968151011604d417180fb001e082489f81bb0e9201843a1961f0b5e035c3c2816e82a301c405681592a5a053cb718060829f0c341228036815301c40ac952d0352053c03080d7050501c6054807102d902a61cd81c70f4a08340d48eaf1c4a05440548d190372084c4a2416d83520e6c9ce8a65038e1e941069707015206fa0acce1f03824b3a0a8c1a907361e940e38eaf1aa1053e19482fb0619051e14880ac816302c4061806681c315140c94005800a038200bc005002d02260028088826300140ba4129800a0c12091c00506d9042600283b881f300141c740eb800a0dda074c00506b50396002834c81bf001419740db800a0caa06cc0050605035e00282ec81a3001473240cf800a29ea060c00510dd02d60028646815b0014140409b800a2d8a04bc00503a902360028baa80f300145c640718e761d2410780710e921d1406094d7156101c602193c30e921d1429494d724e22ac2032c00508f220b4294812880c300140944053852a0c7a028c2e7067d00f60218a50806b43b420590f28033006495c402d9fee3ff42288ff4805757e401840219e2e48d200ec29d25b1001e9a2803c800b060c028801d00a601c410180eb055e00ac336864900c201a40028007048a00b45588101131a0dfc1d888390fba008436683550b9622cc3db920f24ae518c25f81a327d500863368671055e03ac029807100a201840348005000e0914016820315620dfc1d888390fba00d40aa800f23be008201ac203011a03bc05b9266805b0abc075805300e201440308069000a001c1228649005619b401c806304ae0acc0af802d0261001e3369085221e02bc00381b7010202348bf80350a8e019a002c649003a19c4030806906360144038805301d60abc015866d06521b640b28373016e00144c68a59005e3b22002c005000e2cc49cd824b15d10186028801d00e2014c07582af005619c4336864900c20ca436c8151063648f4710837306fe02bc002800716624d5c9cd879d19f90186028866d02a248f4710803901f101460a8805100c243f41834061855e181412d805300e2080c07582b7005619c4336864900f22964032837f0872026c04b83b1048a20e441987dd100603bc076828f0192591cac88b2111e21154030409b855e019412d805300e201e41bf84390c920074338831b01d600ac19486d922f20dcc114809b0192591c59888b103fe2cca032c6710cda01e452c864904b601c402982af00560b94032832924aa05948bc88b904521f3404d80c5005e01ba04dc25b040603bc3ea92850526008a032c6710cda2964038805300561924032824521aa564406393eb082e019a03cc649003a19c418d825b00a2014c038820301d60abc015866d016e02d41b98329048a01e4074809b038a2abc143815b0cda19240e4858307624c7486a88351062078cac89291103a4a1485e93f5052d026e12d805300e2080c07582af005619241bf8c2d076206544189285125623c428a80db155e13840b684dd0b961af44598c8d16521edc056407984060b941bf83b110721f749138549164101460758e4c806b02bc002800701ca5884033401d806a014400e805301d60abc015866d0922026c20a82c7019e18141d280d122f2037c4a5807911d2344406b40798652096c03c88f10a2a036448240df80a20abc07580cf01a245e4194860504b6026c20a82c70922007402986630ce600ac0ca8c2d23aa497406b8079120a23c206bc66d0c920a3486a838d1a0903461b8809103e20652067c09b00a2105416380eb055e00ac3368649156238841af8975002a033c194917906e252ec9838091032a2a5c1b4955e819f19b4558837f0ce259740298071040600ac32490850762091441c80d702021f7405b93eb2b21014620e8050803b007420a8034803b00d415780eb019e03441b891790652001416383ef00e2014c336849101ae096c06f88f10a2a4e740e5801c81bf591c59381a11915007615780eb24c209cc2bc83a506e245e44a582b70cda085c688801d06ad035e015866d0c920d7cbc6810081a3001438b82af0cc600ac33683b50a8609cc558835f03b2065c00a40cf800a03ac15786630cda192403f8415019e06541da854311b64cca067c6490ce20abc075807100fe1054248805306e2252c8bc83290396085c05b814f011a019c072879d180e0d745a2408d8192031c598964709c22922038c183037a014c07582af00e2226c453928510760edca02926906fe0ca40a891790452023411792f50475023600280d680e3033c02982070f3a0fe428a854501d6393403881eb0432128c03d8005045d01c62a280eb1c9a05440678053055e00ac336864901be136c2e588b90f9a01c4068808d076e0424a0240d1833a04d40bb408d90624a1441c886d0c9200ac02984db0b9622cc42582070f3a)))) (q (q (ReplayFast.packedGroup 6 0x4cc1de8058812f022412382450292254c0db81b502ba023612580588113091c037800b0292254c91e8ab10142493c1a980452cba0932037c06f12a6052403c801505e601ca042d223099d01e6122908480df02846f4924f2a1601e4037804500720204075807302de0b6c624844a81030f0403984b702dd01be050924f008a01ba03cc0a1249e01140db806f848a019a032d069004e5ae4037402780c601cc0d896b920d2009c08b86a923c9009e0079576804b0e540c5802506860aac1e291cb1bd22654afb91b4804b062c4d6876906f6027c15c82ab2ace15bc302876b25665b3410680650366009c9a2802529910196155818b135a1da41bd95672d9a0194755806680df1aa4033cd1300e50196a9687a5072e1c2402580850e9d0166557808904de016405b861300ca0e24033807915220d6405682910f261b341378081106e231c32a86530c5601ba040d66b07ce416a037c203107220cc3ee880301da03bc01780c3018a01bc3e287c710021fcc133828f071a496203cd52d1591019e1c480650f26184c13780b700b201e4a96830d124a09e454a8a8501623c2482d9683264e019c1c1802f10621704062806f1036209c3e2818130d501e6541805900ca0e2453f80790c2609bc05b86fd0102249413c8a9507424e6cb7689b30e464ddcb439769018620e42df85c128ea18ac348886508ca157442d843c8103184c7a9838914fe016403280790d9a01cc1ce869515e6469a03cc26f15362b8c101808c80cb0164137807906fe025c032808101922a54571879b2dae08e41cc804310622e6c04d8157150a209c56c926314f10326032952d159d0196566807900ca0dfc06480e18f522762032c05900f2025c1bf861300c9025e155839b072a05a40fc407980b2025c15596cd010201e406dc39300e501e638b8a5303f22b843188079255a2b6a04bc61300b201cc04b80db072609bc4928279152a5a1c4d9875f0c5a18ac1128e6b0d265da206dc26f016e184c38b8f5300e60e4c81e8ca12f020326548861304de080c9bb8ac6812f01cc1378059010205c45718a9b04060e34046c9311586121c637408195d254b4570406584f22a541a384aa80b309bc05b826f0c26415402c8a4504de184c82a8059015a019452a80db14a641a41a18a410d6601cc18689190f32026c52785171a2e482cbeb889f01860314017881d027a206a032c26f0a3a38c403940598a8a0184309826f040a016407083fd0eae10ac03280f7159d016602c808115ae2a8c309826f276e08143cc809b15a2145c68b821b24165f5cbea889b113a073c06180c5005e1d7c316862b1116218444684f708d2160404b408182060aac54940598c2609bc10280e100b221f443f887b10c21f6c463889b01da194c98f8d17254a01a42de85150102290c21583d908c9016613780590a2a147428b808100ca2b3a040c5450096087426d80812b760e1a040cadd007a2b6a02cc613276e08143cc931f0436482cbeb97d5113a074c06180c5005e1d8c316862b10c211a42338581012e10ac02c84c880f30e540a54073811201cc5bd8487172218bc13680c901ea01e45b58169173e02043c5892f03fa0154530407996f601cc243807300aa54b403c8a6d011a2e5203ccb9101fe09b403c861111f501e603c80ff0f2209b4064937081ff01cca9680ff07222e5207fc07300aa54b41c88a6d011b2e3c039952d011a09b455c871d173e0ca419882c516b10206039952d174101d6962800b2fc501ce044810b00e601d45d0407380e605c47af80730102145415a8b7a8103020403a807301fe2e7c0b88b8e81ff2e6c136931f114e20ec1028799273e231404086d924d21b0c5b5408197360204136409b80ca56ea040c799263e5f5446280b72416226c44e875f0c5e18b431597d7111621840e780c3018a00bc23384690b02025c27b843d0102217a04bc097087a212c1164097886608b2040c7f92bb101d65cd87990c2209b4102807501024c7c44e939f10c21b0c05b947508d1020638b987480eb2e6c38b8b6b072222c403a40738102025c5cd8073077641a4046837f072a026c37e87df00f1020603983bb01fe02048348264810303fc5cd8799010201cc1dd906905562be431880c7125e2e3a07fc073072a03fc12e8b5e81ff0aac039408180e60eec5cd8205012e41a41ca826501fe0aac127407397362dac1bf810704a24db40398b9f020e094c28a804b007a61d2039c5150d9a01cc7af807b810201ea039c6cd00e60b8c4df4107823a2e7c7af8107047e0dba08ec11d026a02241bf8b9b16d6501441b88c71066234c5d082ff0d1e1dfc3784135826a2dac186839d028a179453b80ad01d61afcbf583652f2a55e20a2c0ad14e2602c6d14135904a04d411c411d82ce08e205fd4e506d502a605480be81ff23d413440b5854602d207dd463009e371206cc2891fd102a60348173284a21043dd80a90012043406c8255230203ec1ee80cb05fa03f4123801321c646a436686a881f701a4a3a817281b3043406c80fb04aa0cb207dc0d900d205cc054828901f60954a3a806d068a385a07dc0d904aa5a4206cc0890c2602a4004806902e651d4174827f05160a24086841d048e036407d813f220a44d41a2915e81f70364b2890e1068a436206ccff1027e409a054c0d9011601040348173284a) (q (ReplayFast.packedGroup 6 0xbf416e402989620a2c01440038006003c05f400384a20524039800300f63ada001c0db0006052403980df017a0484065805500e2082c4d580d081bf0524001807328ca036c05e82ab00e20efc1e0820104ea09c40ee92e11d55036e0a48073054a01e603c800905fa0a2c81940d785be5214152407b85de01ea01ac94f1c2d00b601a802c81ab0354078407780ee0bdcb14407780ee03c206ac2e921b50056710801522a61b4404b4061800a078c17290d500c2094c52c846301931b440374061800a435417282591d6e4b7c2138060818b48f40af82b2818701641a7823e806f05240028037002a0404710842706bd000e3668002817b0154056403b854a00ea05cc14905163f2205bc0fb21d502d60a4908f05163f7203fc1492bf901561558c0b00fe0154637407f816a01fc00186cd020a0e449968837118e20cc46983090ca502d602a80d08167052400282e523be03ec86a40b1816609ac14c40a39fea0a2c87740a182923f8c14590b6813705248a5828b203102460a4814c811b00140b04085a28a0206145901680bb02b416b80aa80ab54b40c9404d829240d4145918c800701fc0c9952d18de000c02681690f6226b45f882ab11ea2c72026c0030326013402a805d015a0014b7182552a5a05241608eb7277a047ca6b80d50eae528474f811880bb0134001812e80ab09040c9837f00aa013412a80ad0006001432280e32dc661c4bd2848501c2535a02ac0ad032654b4068807f000a073460a8211024623ec4198c6310060234b71404d8006064c0268055001654b4068814900e601e4042802880ab01340058003032654b40688149000a01548b4803121d202048d34055832654b45c2404d800a0964001c1932a5a31bc0688149000a094c00182511faa3e5c2c185a5235222cc907805d015a0a44b1a92252a3608c41c9804d1f960c040188055073a0d5c3d48baf0166049a02ec2510776036c018400380ba02441dd819313160ca403f952d18de1e340688149000a036c1558343069e01b48748ecf00e62c745e28aab0b0616948d4863102761eec00188ab0bd2098488d86a904ea2514bd84091839a064ca968c6f01a201fc60a82110722048c47d883318c6200c06b808d84b60504147405d80d2064ca9680d106a202b41488073170a01741ce822501420234031809105d6026a050c35100e60894a9682e90072026e0a48005012e33b4096806f21b9024612880ad029200140488097053e02748ed806f21ed025e0a4800522a601bc0804091829203f471086e50dbe02ca046c149000a3e44865806f20ed02160398149036233b484282f3002900a675180288103013c782403f807e10ec927407b85e203c203cc2a505ea4612037c0ad05221694ab4405d829200140b8806d0062034487491a90ff6518a002c05d2a5a3d4c122805d00de091c002406f853602b4959839508b901860a6903480bb0174030806f053602b422e8365012252ec098847f08fa2adc18e90c880df01740c9841d00960016002807906520ef4046406180960014558805d0096001414d8245015a52ec1238eb705ca499404b405d80960014030846b048a0924123806f00f601743ab8245015a00148348933022a0e544d681172d9a1db4242930f05861584755804900e602f4b17971480df38844c6803722a601bc7438085002901ee02e82a701461212032c27f12b2001e13f82e105e241ea002c0650102001c005805d02920014984809b015a0914075824705420a6c21481b7191e06c403d8de900b2054c15d83fd099a09fcc098e3f07be03d204dc00500ca0204003800b048e0aac21494bb177207d40028247004e01941dd8361004a11740a48059057601cc13f80ca800b001c0a4800b048e091404d829b000a0094a45409b800e002c0328247048a026c96281ff0142039404492d88143026c122800700162ee4050409b80ca091c122809b004e00940bc80a11d525cfc63b40a1804a009c03980071b62032c83480d08137001c00580812cba0194123824501d6092c0d88a5700124104614928c80cb0914032406b80d601ca032c065048e05241258247015a0a6c91e910f012f059402c4081a92a001e12282470102019c01380ad0536001c9e7910f247a05940078058800f09140408067004e02b414d82470492039407580df00ba019c01381a5033204940d9800f0f6a05248878e292f8a0cd406a8d61000d02061238249048a0204056829b036205240bc8059057609fc71f9185001202e48bb40818556025c0888481048a009c6f48080812f09140138097077e0f0401282ab033e076c18b88ff0f09025e0b78072811303ac0d5955a80df002c0a48e2122a6168c74388550f6e1f3c4598617075a4c74b2e82c700e6172419d8dd080bb01742fe85b308f202d202ec089048e0914037800b01360394150805d20d20f0404b877306c61afc3544097812e026c0f0806f0112091c005824501ca0f0434e839506220a8402e906903de0c8c74f82428137025c0448247048a01bc00589530136028492783530362323c0d580b101d602dc3b4860106a650d45218192816f173c05b873d073902de005869d03ca050ca1a9021118102c6044809b191e0af415583c101621dcc18e8362816302241e0824520d202840378d1903ca07ec354409b812e091c122814912a6) (ReplayFast.packedGroup 6 0x5f40af942501410026001824504a6002498e8073000a0004a178007002e160c01780ad00de0a4436680fb02aa004426f80ab071a30ba004c0390006094c004931d042a01cc0028001285e001c05682910166006e0e4815f00330b9c05a4017800a005c17b89c6802f001406a400980064c7410a8073000a00040048015802a0a2c7b982e91eed005600280012b510026001859b04a601cc0028009015a089400a86cd00861b9404b80b10739005605680ab15e65952004c00300024afc00c8150800f0014000803105ee0b9c7c54003842a01cc002800900060eeca6a806304fa002400281e30516001a001c00300c601cc002803929a9000e10a8253000600cc1228001017a10a400a801720c652a41c0802d0192142200bc001058e08540198073002e01fc05d801b07c605f487b828b1ffd006e8e0828b2099005e00082c7000a0bac04d812d0da20c5486e828b1fdd000e1228253000600e40318020800701cc004821504a600cc12280050002000c231802b092e03240f14009800a0be40284003800a094c1228003001e002402481a7015a005ca3c92d9053a387200bc39d0006069c0da8049000a02ac1ab82cb0ed61db47e28340801301240da824504a6085401e92fb064d000e0398005000605ac17580b4800b005c004801b279e01cc1558027004a522c002807b221e006c00b802505560f0c1e283430125001600b82ab00124b7c000800501d1005e00b8009006e007a00bc009003e006c96f8039002d007e004801b008e007c01d830b00cd00ee00f80090036011c96f8245061600860398001062600c403680f1002200bc17e90eb028e03ea00fc0090036011c039801f061600ea00fc03900370084004801b003e0aac039800925be00041df83bb078203a46ea803b047a0c5c02481b5157a0ac49c680dd01f1007e00f80218d06008400440378b3600da010d56500864e2a00fc01f0012006e00d817b042a01cc189872905165ec200fc01b048a007c1a4834b00124b7c10a8033000200541b28ced004208da00fc00100124b7c10a8033002a0d945a6401b80e600240bd803a802304dc018400980e60524008800b0012094c2718067008a0c2a008c01105220024155801b042a091400f803f0d061ffca8f804b06ae1b9436f80990081012e0008216808300046a28257018a13cc91e403f80e6088c10a8001007e018c189803101e201b417e815f016d00fe000801d08c60b9486a951d00c1007e004801b048a0c0400882ab0696015c0398223042a5974000803f00c6007c23182e502fa435201fc00106263a3401880f100da5ec423d82fd21d500dea00817119810046008821500e6002401b803f05f201043ff806303c500fe01b801104a609140398215001201b4056834300c61ffc00e8ab103c6435430286d10b4a58bc9864037802201cc10a8037015a0d3c02582f7062636c4012803e80970024000803101e2057c1c44041806e004201fc28701b100de1a180ac8023002400080ad14d65b3410690690ed20044013803702c255843ff8eab062e4ffc2764037a566012c2718072803f00040f182e52d520076048804c8023019c000808c8013002400e80630292091401b93ed038658641b2801f2dc60c2c00881b51d2e03d201bc00902920074129965d0002018c1dd834b05ae015c00a401f82520076004830b002200741b2988d04ed007600d80090362002c000803680370004009c00504b1002600480130d52007400483bb04a61a0c000834b2c6e4d3cb1d801b14ce4b2405e401d8002023400440178002058407280888013002401c8009029201cc1a2805480130024129801700120eec10a92970002091400a8ced06ca2d34a9696db0042055cb2a401780120eec05e400980120a940a48078801351d4000817900124a7402c4009800202e47be400785d64512001c2fd1cd900061288073000601a4054800700f60bbca0e82f3021a091c12a965d014e00040138325015a0a4400486a900e6000c03480a9000e01ec0008027015a09541239795007d00260868bb31b2203f4875918f0182034a000c00300d202a4039800700f60bbc12a824705c20bcc004800101ce0202004c10d00d2021c81f40078006108c001808b000e06c4020800900e6000c03480a905c204341238255002e039c7518223013604b4168801f21b9005e0398a6f0616251402940078006022c0018069015201cc1528009021a005c155801d1d8607d400380ca803b000c03480a900e6005c1e083bf05e20b840868071040202d200bc003048e01a40548073054a002c00482f105c20434084822303ea032c01a908920e2184c115400980061794004979503fe01d4123816900fa0104056839d1f8a508455e801d0a790026001808b00061794bca81ff00e601a405482f305de091c0418009002e0ccc5dc82ce802f02bc03980ad036e10eca1e809504f2044c06780ed0fae1f6c3ee88d3106e232c99c933d061d002600185e503fe01cc03480a905e20b840868071016a33b41b287ab077e046a001c07300d20944001812b01ae000c095824704a20524039806904aa019403d806b00ce00240b983dd0d060bdc03690e103ee592c09f915f00be016c00b847f081e0b52032c003025609440a4807305a607b404f80bf017a048403280ca817f01cc02ac2a50012))) (q (ReplayFast.packedGroup 4 0xc400382e700c60052006c21500e60014007800d285e01b40318460801b0854b2e802f004601cc002801100c6007486a8ab10792013c12d801505ce03ccb3489a72ae64f5c318816302b6031c424813902fe043cbc9808f001900560028015050e0a2480f4015800a0212008c21500e6001400b804f002a0094a458010802b01cc0028077042a00045588605002a0a340e489a6802b001417b8018801f4c74a4a800e80230acc17b82e921f5003e10a8073000a0004bb3801b01850026122825300e600240078011002a018c003401580e6001400a8063285d005610a965d00c600bc039800500ee007c00b40118072003e004824504a60854000800f05ca08540398005002201b4173812c8023000416382152cba007400f90d4801f00241228253002206d40078001042a029407a400f842a094c1228009002206d400796bf01e9003e12982450012000c00881b5042a0004163965d015a02f400a801f02020a7c04e800f00ba4eac01088e901e900865218998803f05f4a124015815a00041638215000a026c1af829f013a003c02e93ab002a028c056829128c601bc07d87fd09be21e4a364015a36e0a2c8224011842a01cc0028001002a0854b2e8073000a007c008812d05d2389a00fc005019a0a2cb054011815a0a4400082c701f6) (q (ReplayFast.packedGroup 1 0x6c40468008801f00140b7800b0069003600180010b7a004a004c0050051001e03682ef05ce44da001c0730002085412982450006002415583bb001a) (ReplayFast.packedGroup 0 0x18073000a003400091e50016001a000c0730006003400781490002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40264 : (runProg 6 (evenMask 217) (s40264,get4 s40264 0) p40264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h42 h44 h78 h82 h84 h86 h88 h90 h102 h104 h106
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s40264 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,Z6933,(R u1 Z3 1)⟩,⟨(R u15 Z765 15),(R (R Z4842 u42 42) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1798,(R (R Z5690 u42 42) u106 106),Z1798,Z1798⟩,⟨(R u113 Z2743 113),Z6248,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z182,Z3725,Z7080,Z182⟩,⟨(R u22 Z1084 22),(R Z4993 u102 102),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u104 Z2013 104),(R Z5786 u36 36),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2946 113),Z6442,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z393 88),Z4002,Z7423,(R u88 Z393 88)⟩,⟨Z1341,Z5441,Z1341,Z1341⟩,⟨Z2329,Z5938,Z2329,Z2329⟩,⟨(R u63 Z3140 63),Z6567,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4566 u36 36),Z7685,(R u15 Z630 15)⟩,⟨Z1501,(R (R Z5547 u36 36) u90 90),Z1501,Z1501⟩,⟨(R u49 Z2544 49),Z6062,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3260 127),Z6727,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,Z6970,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4877,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1856 104),(R Z5722 u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6288,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,Z7117,(R u65 Z227 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z5014 u36 36) u42 42) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5805 u102 102),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z2992,Z6482,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z450 65),(R Z4082 u36 36),Z7451,(R u65 Z450 65)⟩,⟨Z1389,(R Z5473 u102 102),Z1389,Z1389⟩,⟨(R (R Z2370 u14 14) u42 42),Z5980,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3198,Z6600,Z3198,Z3198⟩⟩,⟨⟨(R u78 Z706 78),Z4634,Z7728,(R u78 Z706 78)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5571 u42 42) u90 90) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2595 49),Z6091,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3292 127),Z6807,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,Z6992,(R u65 Z63 65)⟩,⟨(R u84 Z953 84),Z4953,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1912,Z5746,Z1912,Z1912⟩,⟨(R u127 Z2849 127),Z6326,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z300,Z3826,Z7150,Z300⟩,⟨Z1236,Z5034,Z1236,Z1236⟩,⟨(R u44 Z2191 44),Z5825,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3056 127),Z6511,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4426,Z7584,(R u79 Z539 79)⟩,⟨(R Z1419 u20 20),Z5495,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6006,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3218,Z6663,Z3218,Z3218⟩⟩,⟨⟨(R u78 Z722 78),Z4718,Z7768,(R u78 Z722 78)⟩,⟨(R u88 Z1647 88),(R (R (R Z5610 u36 36) u42 42) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2658,Z6122,Z2658,Z2658⟩,⟨Z3327,Z6837,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,Z7025,(R u65 Z128 65)⟩,⟨(R u22 Z1027 22),(R (R (R Z4972 u42 42) u90 90) u106 106),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1944,(R Z5764 u36 36),Z1944,Z1944⟩,⟨(R u88 Z2892 88),Z6407,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z344 79),Z3866,Z7332,(R u79 Z344 79)⟩,⟨(R u18 Z1290 18),Z5052,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u44 Z2261 44),(R (R Z5848 u42 42) u106 106),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3106,Z6536,Z3106,Z3106⟩⟩,⟨⟨(R u44 Z581 44),(R Z4518 u102 102),Z7635,(R u44 Z581 44)⟩,⟨Z1470,(R Z5528 u90 90),Z1470,Z1470⟩,⟨(R u113 Z2526 113),Z6032,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3239 63),Z6702,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4803 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5650,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u84 Z2691 84),Z6148,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3412,Z6890,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3538,Z6937,(R u1 Z9 1)⟩,⟨(R u79 (R u78 Z785 78) 79),Z4857,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1809,(R (R Z5708 u36 36) u102 102),Z1809,Z1809⟩,⟨Z2753,Z6255,Z2753,Z2753⟩⟩,⟨⟨(R u84 Z186 84),Z3732,Z7097,(R u84 Z186 84)⟩,⟨(R u22 (R u18 Z1094 18) 22),Z5001,(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R u104 Z2062 104),(R Z5791 u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2955 113),Z6448,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z4018,Z7428,Z406⟩,⟨Z1364,(R (R Z5457 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2341,Z5955,Z2341,Z2341⟩,⟨(R u127 Z3154 127),Z6572,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4578 u36 36),Z7693,(R u79 (R u78 Z646 78) 79)⟩,⟨Z1507,(R (R Z5553 u90 90) u102 102),Z1507,Z1507⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6067,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3264,Z6733,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z35,Z3591,Z6974,Z35⟩,⟨Z917,(R (R Z4883 u42 42) u106 106),Z917,Z917⟩,⟨(R Z1868 u108 108),Z5726,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2806,Z6300,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3765,Z7122,(R u65 Z238 65)⟩,⟨Z1181,(R Z5018 u36 36),Z1181,Z1181⟩,⟨(R Z2104 u42 42),(R Z5812 u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6488,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4118,Z7483,(R (R Z481 u14 14) u42 42)⟩,⟨Z1394,(R Z5479 u102 102),Z1394,Z1394⟩,⟨Z2377,Z5986,Z2377,Z2377⟩,⟨Z3202,Z6616,Z3202,Z3202⟩⟩,⟨⟨(R u78 Z710 78),(R (R Z4654 u42 42) u106 106),Z7733,(R u78 Z710 78)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5583 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2621 113),Z6096,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3296 127),Z6816,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,Z6998,(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4958,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1920 u102 102),Z5751,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2859,Z6338,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z309 15),Z3830,Z7169,(R u15 Z309 15)⟩,⟨Z1248,(R (R Z5038 u42 42) u106 106),Z1248,Z1248⟩,⟨Z2215,Z5833,Z2215,Z2215⟩,⟨(R u127 Z3063 127),Z6522,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4454,Z7593,(R u79 Z550 79)⟩,⟨(R u84 Z1428 84),(R Z5510 u90 90),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2478 u40 40),Z6016,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3222,Z6670,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z728 15),Z4736,Z7796,(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5619 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6128,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3353,Z6846,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3682,Z7033,Z141⟩,⟨Z1063,(R Z4976 u90 90),Z1063,Z1063⟩,⟨(R Z1950 u40 40),(R (R (R Z5770 u36 36) u42 42) u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u104 Z2899 104),Z6412,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z354,Z3875,Z7351,Z354⟩,⟨(R u18 Z1296 18),Z5056,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u44 (R Z2267 u36 36) 44),(R (R Z5852 u42 42) u106 106),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3115,Z6546,Z3115,Z3115⟩⟩,⟨⟨Z594,(R (R Z4528 u42 42) u106 106),Z7641,Z594⟩,⟨Z1480,(R (R Z5533 u90 90) u102 102),Z1480,Z1480⟩,⟨(R u113 Z2530 113),Z6042,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3248 127),Z6707,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4811,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1761 u102 102),Z5662,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2700,Z6158,Z2700,Z2700⟩,⟨Z3420,Z6899,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3543,Z6944,(R u65 Z20 65)⟩,⟨(R u79 Z789 79),(R Z4863 u36 36),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1815,(R Z5713 u36 36),Z1815,Z1815⟩,⟨(R u22 Z2768 22),Z6264,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3742,Z7106,(R u1 Z200 1)⟩,⟨Z1129,(R (R Z5005 u42 42) u106 106),Z1129,Z1129⟩,⟨(R u104 Z2073 104),(R (R (R Z5796 u42 42) u102 102) u106 106),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2966,Z6455,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z426 1),Z4034,Z7433,(R u1 Z426 1)⟩,⟨Z1371,Z5463,Z1371,Z1371⟩,⟨Z2345,Z5960,Z2345,Z2345⟩,⟨(R u127 Z3165 127),Z6590,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4595 u42 42) u102 102) u106 106),Z7702,(R u79 Z657 79)⟩,⟨(R u22 Z1515 22),(R (R (R Z5559 u42 42) u90 90) u106 106),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2568 113),Z6072,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3268 63),Z6746,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,Z6980,(R u1 Z39 1)⟩,⟨(R (R Z939 u17 17) u20 20),(R (R Z4887 u42 42) u106 106),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z1875,(R (R Z5733 u42 42) u106 106),Z1875,Z1875⟩,⟨(R u63 Z2815 63),Z6310,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u22 Z250 22),Z3774,Z7127,(R u22 Z250 22)⟩,⟨(R u88 Z1217 88),(R Z5023 u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2109,(R (R Z5817 u42 42) u106 106),Z2109,Z2109⟩,⟨Z3018,Z6494,Z3018,Z3018⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),(R Z4374 u90 90),Z7488,(R (R Z485 u14 14) u42 42)⟩,⟨Z1400,Z5486,Z1400,Z1400⟩,⟨(R (R Z2395 u102 102) u106 106),Z5991,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3210,Z6622,Z3210,Z3210⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4664 u42 42) u106 106),Z7745,(R u78 Z714 78)⟩,⟨(R Z1627 u24 24),(R Z5599 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2632 113),Z6106,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3300 127),Z6821,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,Z7006,(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4962,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1930,(R (R Z5756 u36 36) u102 102),Z1930,Z1930⟩,⟨(R Z2881 u24 24),Z6343,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),Z3843,Z7295,(R u15 Z320 15)⟩,⟨(R Z1260 u17 17),Z5042,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2236 u108 108),(R (R Z5840 u42 42) u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3085 44),Z6526,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4470,Z7611,(R u79 Z557 79)⟩,⟨(R u84 Z1438 84),(R Z5516 u90 90),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2509 49),Z6022,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3226,Z6691,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z734 15),(R Z4741 u36 36),Z7815,(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5624 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2681,Z6134,Z2681,Z2681⟩,⟨Z3375,Z6872,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3697,Z7055,(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1070 u86 86),(R Z4981 u36 36),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2001 u40 40),(R Z5774 u36 36),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6419,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3880,Z7368,(R (R Z378 u24 24) u40 40)⟩,⟨(R u18 Z1302 18),(R Z5423 u90 90),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2303,Z5859,Z2303,Z2303⟩,⟨(R Z3121 u108 108),Z6556,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z605,Z4542,Z7650,Z605⟩,⟨Z1491,(R Z5539 u90 90),Z1491,Z1491⟩,⟨(R u113 Z2535 113),Z6051,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3252 127),Z6712,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4815 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1783,(R Z5670 u36 36),Z1783,Z1783⟩,⟨(R u49 Z2717 49),Z6163,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3488,Z6920,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,Z6961,(R u65 Z24 65)⟩,⟨(R u79 Z793 79),(R Z4868 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1848,(R Z5717 u102 102),Z1848,Z1848⟩,⟨Z2781,Z6282,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z213 1),Z3756,Z7110,(R u1 Z213 1)⟩,⟨(R Z1154 u24 24),Z5010,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R (R Z5800 u42 42) u102 102) u106 106),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R Z2988 u42 42),Z6463,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z441 65),Z4063,Z7441,(R u65 Z441 65)⟩,⟨Z1382,(R Z5467 u36 36),Z1382,Z1382⟩,⟨Z2351,Z5970,Z2351,Z2351⟩,⟨Z3193,Z6595,Z3193,Z3193⟩⟩,⟨⟨(R u78 Z702 78),(R Z4610 u102 102),Z7710,(R u78 Z702 78)⟩,⟨(R u78 Z1536 78),(R (R (R Z5567 u42 42) u90 90) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u113 Z2573 113),Z6086,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3272 63),Z6781,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3618,Z6988,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u84 Z949 84),Z4894,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1894,(R (R Z5737 u42 42) u106 106),Z1894,Z1894⟩,⟨(R u127 Z2840 127),Z6316,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z269 u14 14),Z3799,Z7136,(R Z269 u14 14)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5028 u102 102),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2133 u106 106),(R (R Z5821 u42 42) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3045 127),Z6499,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z512,(R Z4406 u90 90),Z7576,Z512⟩,⟨Z1407,(R (R Z5490 u42 42) u106 106),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5996,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3214,Z6628,Z3214,Z3214⟩⟩,⟨⟨(R u78 Z718 78),Z4678,Z7763,(R u78 Z718 78)⟩,⟨(R Z1631 u24 24),Z5605,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2636 113),Z6112,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3319,Z6829,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3663,Z7013,(R u65 Z117 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4967 u90 90),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1934,(R (R Z5760 u36 36) u102 102),Z1934,Z1934⟩,⟨(R (R Z2885 u24 24) u40 40),Z6348,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3854,Z7320,(R u79 Z335 79)⟩,⟨(R Z1283 u90 90),Z5047,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2241,(R (R Z5844 u42 42) u106 106),Z2241,Z2241⟩,⟨(R u44 Z3091 44),Z6531,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u44 Z569 44),Z4502,Z7631,(R u44 Z569 44)⟩,⟨Z1447,(R Z5520 u90 90),Z1447,Z1447⟩,⟨(R u49 Z2516 49),Z6027,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3232 63),Z6696,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4747,Z7849,(R u15 Z739 15)⟩,⟨Z1712,(R (R Z5634 u42 42) u106 106),Z1712,Z1712⟩,⟨Z2687,Z6139,Z2687,Z2687⟩,⟨Z3394,Z6885,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3704,Z7067,(R u84 Z175 84)⟩,⟨Z1075,Z4987,Z1075,Z1075⟩,⟨(R u104 Z2006 104),(R Z5779 u36 36),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2921 49),Z6436,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3886,Z7411,(R u104 Z386 104)⟩,⟨(R u18 Z1306 18),(R Z5430 u90 90),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2319,Z5869,Z2319,Z2319⟩,⟨(R u63 Z3125 63),Z6562,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4555 u36 36) u102 102),Z7665,(R Z615 u108 108)⟩,⟨Z1496,(R (R Z5543 u36 36) u90 90),Z1496,Z1496⟩,⟨(R u113 Z2540 113),Z6056,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3256 127),Z6719,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4823 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1789 u36 36),(R Z5679 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2732 113),Z6236,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3496,Z6926,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,Z6934,(R u1 Z4 1)⟩,⟨(R u15 Z766 15),(R Z4849 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1799,(R (R Z5691 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u113 Z2744 113),Z6250,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3726,Z7081,(R u84 Z183 84)⟩,⟨(R u22 Z1085 22),(R (R Z4995 u42 42) u106 106),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2015,(R Z5788 u36 36),Z2015,Z2015⟩,⟨(R u113 Z2947 113),Z6443,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4006,Z7424,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1343,Z5446,Z1343,Z1343⟩,⟨Z2330,Z5942,Z2330,Z2330⟩,⟨(R u127 Z3151 127),Z6568,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4568 u36 36),Z7686,(R u15 Z631 15)⟩,⟨(R u22 Z1502 22),(R (R Z5548 u36 36) u90 90),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6063,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3261 127),Z6728,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,Z6971,(R u65 Z30 65)⟩,⟨(R u22 (R u18 Z881 18) 22),Z4879,(R u22 (R u18 Z881 18) 22),(R u22 (R u18 Z881 18) 22)⟩,⟨(R u104 Z1857 104),(R Z5723 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6290,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,Z7118,(R u65 Z232 65)⟩,⟨(R u88 Z1162 88),(R Z5015 u36 36),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2083,(R Z5806 u102 102),Z2083,Z2083⟩,⟨Z3002,Z6484,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4096 u42 42) u106 106),Z7459,(R u65 Z452 65)⟩,⟨Z1390,(R (R (R Z5474 u42 42) u102 102) u106 106),Z1390,Z1390⟩,⟨(R (R Z2371 u14 14) u42 42),Z5982,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨Z3199,Z6608,Z3199,Z3199⟩⟩,⟨⟨(R u78 Z707 78),Z4638,Z7730,(R u78 Z707 78)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5573 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),Z6092,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3293 127),Z6808,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,Z6993,(R u65 Z65 65)⟩,⟨Z969,Z4955,Z969,Z969⟩,⟨Z1913,Z5748,Z1913,Z1913⟩,⟨(R u127 Z2850 127),Z6328,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3827,Z7151,(R u15 Z302 15)⟩,⟨Z1238,Z5035,Z1238,Z1238⟩,⟨(R u44 Z2192 44),Z5828,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3057 127),Z6512,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4442 u42 42) u106 106),Z7585,(R u79 Z543 79)⟩,⟨(R u84 Z1425 84),Z5497,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6007,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3219,Z6664,Z3219,Z3219⟩⟩,⟨⟨(R u78 Z723 78),Z4722,Z7773,(R u78 Z723 78)⟩,⟨(R u88 Z1649 88),(R Z5613 u36 36),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2668 u36 36),Z6123,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3328,Z6838,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3675,Z7026,(R u65 Z129 65)⟩,⟨Z1037,(R Z4973 u90 90),Z1037,Z1037⟩,⟨(R Z1945 u40 40),(R Z5766 u36 36),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6408,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z346 79),Z3868,Z7341,(R u79 Z346 79)⟩,⟨Z1291,Z5053,Z1291,Z1291⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),(R (R Z5849 u42 42) u106 106),(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨Z3108,Z6538,Z3108,Z3108⟩⟩,⟨⟨(R u44 Z583 44),(R Z4520 u102 102),Z7637,(R u44 Z583 44)⟩,⟨Z1471,(R Z5529 u90 90),Z1471,Z1471⟩,⟨(R u113 Z2527 113),Z6038,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3241 63),Z6703,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4804 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1737 u42 42),(R Z5654 u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u84 Z2692 84),Z6154,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3413,Z6891,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3539,Z6938,(R u1 Z12 1)⟩,⟨(R u79 (R u78 Z786 78) 79),(R (R Z4859 u36 36) u102 102),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1812,(R (R (R Z5710 u36 36) u42 42) u106 106),Z1812,Z1812⟩,⟨(R u22 Z2757 22),Z6256,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u84 Z187 84),Z3733,Z7098,(R u84 Z187 84)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z5002 u36 36),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R u104 Z2063 104),(R Z5792 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2956 113),Z6450,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4022 u42 42) u106 106),Z7430,(R u1 Z414 1)⟩,⟨Z1366,Z5459,Z1366,Z1366⟩,⟨Z2342,Z5956,Z2342,Z2342⟩,⟨(R u127 Z3162 127),Z6579,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4583 u36 36),Z7694,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u22 Z1509 22),(R (R Z5555 u90 90) u102 102),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2549 49),Z6068,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3265 63),Z6735,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,Z6976,(R u1 Z36 1)⟩,⟨Z934,(R (R Z4884 u42 42) u106 106),Z934,Z934⟩,⟨Z1871,Z5730,Z1871,Z1871⟩,⟨(R u63 Z2808 63),Z6302,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3767,Z7124,(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5019 u36 36),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2105 u42 42),(R Z5813 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6490,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z482 u14 14) u42 42),(R (R Z4342 u42 42) u106 106),Z7484,(R (R Z482 u14 14) u42 42)⟩,⟨Z1395,(R (R Z5481 u42 42) u106 106),Z1395,Z1395⟩,⟨(R u78 Z2378 78),Z5987,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3203,Z6618,Z3203,Z3203⟩⟩,⟨⟨(R u78 Z711 78),(R (R Z4656 u42 42) u106 106),Z7739,(R u78 Z711 78)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5585 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2622 113),Z6098,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3297 127),Z6817,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3642,Z6999,(R Z87 u82 82)⟩,⟨(R u84 Z1004 84),(R (R Z4959 u42 42) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1922 u102 102),(R (R Z5753 u36 36) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2860,Z6339,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z315 15),Z3831,Z7170,(R u15 Z315 15)⟩,⟨Z1254,(R (R Z5039 u42 42) u106 106),Z1254,Z1254⟩,⟨Z2229,Z5834,Z2229,Z2229⟩,⟨Z3068,Z6523,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z551 79),Z4458,Z7595,(R u79 Z551 79)⟩,⟨(R u84 Z1429 84),(R (R Z5511 u36 36) u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u104 Z2494 104),Z6018,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3223,Z6671,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z730 15),(R Z4737 u90 90),Z7806,(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5621 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6130,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3355,Z6854,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3684,Z7034,(R Z163 u36 36)⟩,⟨Z1064,(R Z4977 u90 90),Z1064,Z1064⟩,⟨Z1977,(R (R (R Z5771 u36 36) u42 42) u106 106),Z1977,Z1977⟩,⟨(R u88 Z2900 88),Z6414,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z374 u24 24),Z3877,Z7352,(R Z374 u24 24)⟩,⟨(R u18 Z1297 18),(R Z5420 u90 90),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2295,Z5853,Z2295,Z2295⟩,⟨(R Z3118 u108 108),Z6547,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z599,Z4530,Z7642,Z599⟩,⟨Z1481,(R (R (R Z5535 u42 42) u90 90) u106 106),Z1481,Z1481⟩,⟨(R u113 Z2531 113),Z6043,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3249 127),Z6708,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4812,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1762 u106 106),(R (R Z5663 u36 36) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2706 49),Z6159,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3460,Z6900,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,Z6945,(R u65 Z21 65)⟩,⟨(R u79 Z790 79),(R Z4864 u36 36),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1817,(R Z5714 u36 36),Z1817,Z1817⟩,⟨(R u22 Z2769 22),Z6270,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3745,Z7107,(R u1 Z201 1)⟩,⟨(R Z1150 u24 24),Z5006,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2074 104),(R (R (R Z5797 u42 42) u102 102) u106 106),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2972,Z6456,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z434 65),Z4038,Z7434,(R u65 Z434 65)⟩,⟨Z1376,(R (R Z5464 u36 36) u102 102),Z1376,Z1376⟩,⟨Z2347,Z5966,Z2347,Z2347⟩,⟨(R u127 Z3166 127),Z6591,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4596 u42 42) u102 102) u106 106),Z7703,(R u79 Z658 79)⟩,⟨(R u22 Z1518 22),(R Z5562 u90 90),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2569 113),Z6078,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3269 63),Z6747,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,Z6981,(R u1 Z40 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z4888 u42 42) u106 106),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1885,(R (R Z5734 u42 42) u106 106),Z1885,Z1885⟩,⟨(R u63 Z2826 63),Z6311,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z251,Z3793,Z7129,Z251⟩,⟨(R u88 Z1218 88),(R Z5025 u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2121,(R (R Z5818 u42 42) u106 106),Z2121,Z2121⟩,⟨(R u63 Z3025 63),Z6495,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4378 u90 90),Z7567,(R u78 Z486 78)⟩,⟨Z1401,Z5487,Z1401,Z1401⟩,⟨Z2401,Z5992,Z2401,Z2401⟩,⟨Z3211,Z6623,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4668 u42 42) u106 106),Z7746,(R u78 Z715 78)⟩,⟨(R Z1628 u24 24),Z5600,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2633 113),Z6107,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3316,Z6825,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,Z7007,(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4964,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1931,(R (R Z5757 u36 36) u102 102),Z1931,Z1931⟩,⟨(R (R Z2882 u24 24) u40 40),Z6344,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z328 79),Z3847,Z7296,(R u79 Z328 79)⟩,⟨Z1273,Z5043,Z1273,Z1273⟩,⟨(R Z2237 u108 108),(R (R Z5841 u42 42) u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3086,Z6527,Z3086,Z3086⟩⟩,⟨⟨Z562,(R Z4478 u102 102),Z7628,Z562⟩,⟨Z1439,(R Z5517 u90 90),Z1439,Z1439⟩,⟨(R u49 Z2511 49),Z6023,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3227,Z6692,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z735 15),Z4743,Z7816,(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5630,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2682 84),Z6135,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3380,Z6879,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3699,Z7056,(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1071 u86 86),(R Z4982 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2002 u40 40),(R Z5775 u36 36),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6420,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3881,Z7375,(R (R Z379 u24 24) u40 40)⟩,⟨(R u18 Z1303 18),(R (R (R Z5424 u42 42) u90 90) u106 106),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2304,Z5860,Z2304,Z2304⟩,⟨(R Z3122 u108 108),Z6558,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z612,Z4546,Z7658,Z612⟩,⟨Z1492,(R Z5540 u90 90),Z1492,Z1492⟩,⟨(R u113 Z2536 113),Z6052,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3253 127),Z6713,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4819 u42 42) u90 90) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z5673 u42 42) u102 102) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),Z6164,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3489,Z6921,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,Z6967,(R u65 Z25 65)⟩,⟨(R u79 Z794 79),(R (R (R Z4869 u42 42) u102 102) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z1850 104),(R (R (R Z5718 u42 42) u102 102) u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2790,Z6283,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z221 65),Z3758,Z7114,(R u65 Z221 65)⟩,⟨(R u88 Z1156 88),Z5011,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R (R Z5801 u42 42) u102 102) u106 106),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R Z2989 u42 42),Z6472,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4066 u90 90),Z7442,(R u65 Z446 65)⟩,⟨Z1383,(R Z5469 u36 36),Z1383,Z1383⟩,⟨Z2356,Z5971,Z2356,Z2356⟩,⟨Z3194,Z6596,Z3194,Z3194⟩⟩,⟨⟨(R u78 Z703 78),(R Z4618 u102 102),Z7711,(R u78 Z703 78)⟩,⟨(R u78 Z1542 78),(R (R (R Z5568 u42 42) u90 90) u106 106),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u113 Z2575 113),Z6087,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3273 63),Z6782,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,Z6989,(R u1 Z44 1)⟩,⟨(R u84 Z950 84),Z4899,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1896,Z5739,Z1896,Z1896⟩,⟨(R u127 Z2841 127),Z6318,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u78 Z275 78),Z3800,Z7144,(R u78 Z275 78)⟩,⟨(R u88 Z1228 88),(R (R Z5029 u42 42) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2134 u106 106),(R (R Z5822 u42 42) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3049 127),Z6500,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4410 u90 90),Z7577,(R u15 Z518 15)⟩,⟨Z1410,(R (R Z5491 u42 42) u106 106),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5998,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3215,Z6659,Z3215,Z3215⟩⟩,⟨⟨(R u78 Z719 78),Z4694,Z7764,(R u78 Z719 78)⟩,⟨(R u88 Z1643 88),Z5606,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2645,Z6118,Z2645,Z2645⟩,⟨Z3320,Z6830,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3665,Z7014,(R u65 Z118 65)⟩,⟨Z1023,(R Z4968 u90 90),Z1023,Z1023⟩,⟨Z1941,(R (R (R Z5761 u36 36) u42 42) u106 106),Z1941,Z1941⟩,⟨Z2886,Z6402,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z340 79),Z3858,Z7321,(R u79 Z340 79)⟩,⟨(R Z1285 u90 90),Z5049,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2248 44),(R (R Z5845 u42 42) u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3093,Z6532,Z3093,Z3093⟩⟩,⟨⟨(R u44 Z574 44),Z4506,Z7632,(R u44 Z574 44)⟩,⟨Z1452,(R Z5521 u90 90),Z1452,Z1452⟩,⟨(R u49 Z2518 49),Z6028,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3234 63),Z6698,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4749,Z7852,(R u15 Z741 15)⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R Z5635 u42 42) u106 106),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u84 Z2688 84),Z6140,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3395,Z6886,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z176,Z3716,Z7069,Z176⟩,⟨(R u22 (R u18 Z1081 18) 22),Z4988,(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨(R u104 Z2007 104),(R Z5780 u36 36),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2932 49),Z6438,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3974,Z7412,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1307,Z5432,Z1307,Z1307⟩,⟨Z2326,Z5870,Z2326,Z2326⟩,⟨(R u63 Z3127 63),Z6563,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4558 u36 36),Z7676,(R Z616 u108 108)⟩,⟨Z1497,(R (R (R (R Z5544 u36 36) u42 42) u90 90) u106 106),Z1497,Z1497⟩,⟨Z2541,Z6058,Z2541,Z2541⟩,⟨(R u127 Z3257 127),Z6720,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z758,(R Z4825 u90 90),Z758,Z758⟩,⟨Z1791,Z5683,Z1791,Z1791⟩,⟨(R u113 Z2733 113),Z6242,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3498,Z6929,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,Z6935,(R u1 Z5 1)⟩,⟨(R u15 Z767 15),(R (R Z4852 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1800,(R (R Z5692 u42 42) u106 106),Z1800,Z1800⟩,⟨(R u113 Z2745 113),Z6252,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3729,Z7095,(R u84 Z184 84)⟩,⟨(R u22 Z1086 22),Z4998,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2029,(R (R (R Z5789 u42 42) u102 102) u106 106),Z2029,Z2029⟩,⟨(R u113 Z2952 113),Z6444,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4010 u36 36),Z7425,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1361,(R (R Z5447 u42 42) u106 106),Z1361,Z1361⟩,⟨Z2338,Z5950,Z2338,Z2338⟩,⟨(R u127 Z3152 127),Z6570,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4570 u36 36),Z7687,(R u15 Z634 15)⟩,⟨Z1504,(R (R Z5550 u36 36) u90 90),Z1504,Z1504⟩,⟨(R u49 Z2546 49),Z6064,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3262 127),Z6729,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3587,Z6972,(R u65 Z31 65)⟩,⟨(R u22 (R u18 Z882 18) 22),Z4881,(R u22 (R u18 Z882 18) 22),(R u22 (R u18 Z882 18) 22)⟩,⟨Z1860,(R Z5724 u102 102),Z1860,Z1860⟩,⟨(R (R Z2804 u86 86) u102 102),Z6292,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,Z7119,(R u65 Z233 65)⟩,⟨Z1167,(R Z5016 u36 36),Z1167,Z1167⟩,⟨Z2096,(R Z5807 u102 102),Z2096,Z2096⟩,⟨(R Z3012 u106 106),Z6486,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z459,Z4107,Z7466,Z459⟩,⟨Z1392,(R Z5475 u102 102),Z1392,Z1392⟩,⟨(R (R Z2373 u14 14) u42 42),Z5983,(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨Z3200,Z6614,Z3200,Z3200⟩⟩,⟨⟨(R u78 Z708 78),Z4646,Z7731,(R u78 Z708 78)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5578 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z6094,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3294 127),Z6812,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,Z6995,(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4956 u36 36),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1918 u102 102),Z5749,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),Z6335,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3828,Z7162,(R u15 Z305 15)⟩,⟨Z1239,(R (R Z5036 u42 42) u106 106),Z1239,Z1239⟩,⟨(R u44 Z2197 44),Z5829,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3061 127),Z6519,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4446,Z7586,(R u79 Z544 79)⟩,⟨Z1426,Z5504,Z1426,Z1426⟩,⟨Z2454,Z6008,Z2454,Z2454⟩,⟨Z3220,Z6667,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z726 15),Z4726,Z7774,(R u15 Z726 15)⟩,⟨(R u88 Z1650 88),(R Z5615 u36 36),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2669 u20 20),Z6124,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3351,Z6840,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3677,Z7031,(R u65 Z130 65)⟩,⟨Z1038,(R Z4974 u90 90),Z1038,Z1038⟩,⟨(R Z1947 u40 40),(R (R (R Z5768 u36 36) u42 42) u106 106),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u104 Z2897 104),Z6410,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z349,Z3873,Z7343,Z349⟩,⟨Z1292,Z5054,Z1292,Z1292⟩,⟨(R u44 (R (R Z2264 u36 36) u42 42) 44),(R (R Z5850 u42 42) u106 106),(R u44 (R (R Z2264 u36 36) u42 42) 44),(R u44 (R (R Z2264 u36 36) u42 42) 44)⟩,⟨Z3110,Z6539,Z3110,Z3110⟩⟩,⟨⟨(R u44 Z585 44),Z4522,Z7639,(R u44 Z585 44)⟩,⟨Z1478,(R Z5531 u90 90),Z1478,Z1478⟩,⟨(R u113 Z2528 113),Z6039,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3244 63),Z6704,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4806 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5656 u42 42) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u84 Z2693 84),Z6155,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3417,Z6893,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3540,Z6942,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 (R u78 Z787 78) 79),(R (R (R Z4861 u36 36) u42 42) u106 106),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1813,(R Z5711 u36 36),Z1813,Z1813⟩,⟨(R u22 Z2763 22),Z6258,(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨Z189,Z3735,Z7104,Z189⟩,⟨(R u22 Z1096 22),(R Z5003 u102 102),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u104 Z2064 104),(R Z5794 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2958 113),Z6452,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4024 u42 42) u106 106),Z7431,(R u1 Z415 1)⟩,⟨Z1369,Z5460,Z1369,Z1369⟩,⟨Z2343,Z5958,Z2343,Z2343⟩,⟨(R u127 Z3163 127),Z6580,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4590 u102 102),Z7695,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u22 Z1511 22),(R (R Z5556 u90 90) u102 102),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6070,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u63 Z3266 63),Z6736,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,Z6978,(R u1 Z37 1)⟩,⟨Z935,(R (R Z4885 u42 42) u106 106),Z935,Z935⟩,⟨Z1873,Z5731,Z1873,Z1873⟩,⟨(R u63 Z2811 63),Z6304,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z244,Z3769,Z7125,Z244⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5021 u102 102),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2107 u42 42),(R Z5814 u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6491,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4344 u42 42) u106 106),Z7485,(R Z483 u42 42)⟩,⟨Z1397,Z5482,Z1397,Z1397⟩,⟨(R u78 Z2384 78),Z5988,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3208,Z6619,Z3208,Z3208⟩⟩,⟨⟨(R u78 Z712 78),(R (R Z4660 u42 42) u106 106),Z7742,(R u78 Z712 78)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5591 u42 42) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2623 113),Z6099,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3298 127),Z6818,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z7000,Z88⟩,⟨(R u84 Z1005 84),Z4960,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1923,(R (R (R (R Z5754 u36 36) u42 42) u102 102) u106 106),Z1923,Z1923⟩,⟨Z2870,Z6340,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z317 15),Z3832,Z7171,(R u15 Z317 15)⟩,⟨(R Z1257 u17 17),(R (R Z5040 u42 42) u106 106),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2230,(R (R Z5838 u42 42) u106 106),Z2230,Z2230⟩,⟨Z3071,Z6524,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),Z4462,Z7596,(R u79 Z555 79)⟩,⟨Z1430,(R (R Z5512 u90 90) u102 102),Z1430,Z1430⟩,⟨(R u104 Z2495 104),Z6019,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3224,Z6672,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z731 15),Z4738,Z7812,(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5622 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6131,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3357,Z6860,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3686,Z7035,(R (R Z164 u20 20) u36 36)⟩,⟨Z1065,(R Z4978 u90 90),Z1065,Z1065⟩,⟨(R Z1998 u40 40),(R (R (R Z5772 u36 36) u42 42) u106 106),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6416,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3878,Z7354,(R (R Z376 u24 24) u40 40)⟩,⟨Z1298,(R (R Z5421 u36 36) u90 90),Z1298,Z1298⟩,⟨Z2300,Z5854,Z2300,Z2300⟩,⟨Z3119,Z6548,Z3119,Z3119⟩⟩,⟨⟨Z602,Z4534,Z7644,Z602⟩,⟨Z1482,(R Z5537 u90 90),Z1482,Z1482⟩,⟨(R u113 Z2533 113),Z6044,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3250 127),Z6710,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4813 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5665 u36 36) u42 42) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2707 49),Z6160,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3464,Z6917,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3560,Z6959,(R u65 Z22 65)⟩,⟨(R u79 Z791 79),(R Z4866 u36 36),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z1845 104),(R Z5715 u36 36),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u22 Z2773 22),Z6272,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u1 Z207 1),Z3746,Z7108,(R u1 Z207 1)⟩,⟨(R Z1151 u24 24),Z5008,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 Z2075 104),(R (R (R Z5798 u42 42) u102 102) u106 106),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2978,Z6459,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z437 65),Z4042,Z7435,(R u65 Z437 65)⟩,⟨Z1377,(R Z5465 u36 36),Z1377,Z1377⟩,⟨Z2348,Z5967,Z2348,Z2348⟩,⟨Z3175,Z6592,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),(R Z4602 u102 102),Z7708,(R u79 Z659 79)⟩,⟨(R u78 Z1529 78),(R Z5565 u90 90),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u113 Z2570 113),Z6079,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3270 63),Z6768,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3616,Z6982,(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z941 u17 17) u20 20),Z4889,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1892,(R (R Z5735 u42 42) u106 106),Z1892,Z1892⟩,⟨(R u127 Z2834 127),Z6314,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u22 Z259 22),Z3794,Z7133,(R u22 Z259 22)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5026 u102 102),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2130 u106 106),(R (R Z5819 u42 42) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3031 63),Z6496,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4386 u90 90) u102 102),Z7569,(R u78 Z496 78)⟩,⟨Z1404,(R (R Z5488 u42 42) u106 106),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5994,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3212,Z6624,Z3212,Z3212⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4670 u42 42) u106 106),Z7747,(R u78 Z716 78)⟩,⟨Z1629,(R (R Z5601 u42 42) u106 106),Z1629,Z1629⟩,⟨(R u113 Z2634 113),Z6108,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3317,Z6827,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,Z7010,(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4965,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1932,(R (R Z5758 u36 36) u102 102),Z1932,Z1932⟩,⟨(R (R Z2883 u24 24) u40 40),Z6346,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z3848,Z7301,(R u79 Z331 79)⟩,⟨Z1274,Z5044,Z1274,Z1274⟩,⟨(R Z2238 u108 108),(R (R Z5842 u42 42) u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3087 44),Z6528,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z565,(R (R Z4486 u42 42) u106 106),Z7629,Z565⟩,⟨(R u84 Z1440 84),(R Z5518 u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2514 49),Z6024,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3228,Z6694,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4744 u42 42) u106 106),Z7817,(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5632 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2683 84),Z6136,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3392,Z6881,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z172,Z3701,Z7057,Z172⟩,⟨(R Z1072 u86 86),Z4983,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2003,(R Z5776 u36 36),Z2003,Z2003⟩,⟨Z2912,Z6426,Z2912,Z2912⟩⟩,⟨⟨(R u88 Z382 88),Z3884,Z7395,(R u88 Z382 88)⟩,⟨Z1304,(R Z5426 u90 90),Z1304,Z1304⟩,⟨Z2317,Z5862,Z2317,Z2317⟩,⟨(R Z3123 u108 108),Z6559,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z613 u108 108),Z4550,Z7659,(R Z613 u108 108)⟩,⟨Z1494,(R Z5541 u90 90),Z1494,Z1494⟩,⟨(R u113 Z2537 113),Z6054,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3254 127),Z6716,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4820 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1787 u36 36),(R Z5674 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2727 113),Z6166,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3493,Z6922,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,Z6968,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4872 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1851 104),(R Z5720 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2800 u102 102),Z6284,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3759,Z7115,(R u65 Z225 65)⟩,⟨(R u88 Z1158 88),(R (R Z5012 u36 36) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5803 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z2990 u42 42),Z6479,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z447 65),Z4074,Z7443,(R u65 Z447 65)⟩,⟨Z1387,(R Z5471 u36 36),Z1387,Z1387⟩,⟨Z2362,Z5978,Z2362,Z2362⟩,⟨Z3195,Z6598,Z3195,Z3195⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4622 u42 42) u106 106),Z7720,(R u78 Z704 78)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R (R Z5569 u42 42) u90 90) u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R Z2593 u82 82),Z6088,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3274 63),Z6791,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3620,Z6990,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u84 Z951 84),Z4903,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1897,Z5742,Z1897,Z1897⟩,⟨(R u127 Z2846 127),Z6319,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u78 Z284 78),Z3813,Z7148,(R u78 Z284 78)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5030,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2135,Z5823,Z2135,Z2135⟩,⟨(R u127 Z3050 127),Z6503,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4418 u90 90),Z7578,(R u15 Z524 15)⟩,⟨Z1413,(R (R Z5492 u42 42) u106 106),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5999,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3216,Z6660,Z3216,Z3216⟩⟩,⟨⟨(R u78 Z720 78),Z4706,Z7766,(R u78 Z720 78)⟩,⟨Z1645,Z5607,Z1645,Z1645⟩,⟨Z2647,Z6119,Z2647,Z2647⟩,⟨Z3324,Z6835,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,Z7015,(R u65 Z126 65)⟩,⟨(R u22 Z1025 22),(R (R Z4969 u36 36) u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1942,(R Z5762 u36 36),Z1942,Z1942⟩,⟨(R u104 Z2888 104),Z6404,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z341 79),Z3861,Z7330,(R u79 Z341 79)⟩,⟨(R Z1286 u90 90),Z5050,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2249 44),(R (R Z5846 u42 42) u106 106),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3099,Z6534,Z3099,Z3099⟩⟩,⟨⟨Z579,Z4510,Z7633,Z579⟩,⟨Z1464,(R (R Z5522 u36 36) u90 90),Z1464,Z1464⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6030,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3235 63),Z6699,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4799 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R Z5636 u42 42) u106 106),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u84 Z2689 84),Z6146,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3397,Z6888,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3718,Z7070,(R u84 Z177 84)⟩,⟨(R u22 (R u18 Z1082 18) 22),Z4989,(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R u104 Z2009 104),(R Z5784 u36 36),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2940 113),Z6439,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z391 88),(R Z3994 u90 90),Z7419,(R u88 Z391 88)⟩,⟨(R u18 Z1308 18),Z5435,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2327,Z5871,Z2327,Z2327⟩,⟨(R u63 Z3128 63),Z6564,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z617 u108 108),(R (R (R Z4562 u36 36) u42 42) u106 106),Z7677,(R Z617 u108 108)⟩,⟨Z1499,(R (R Z5545 u36 36) u90 90),Z1499,Z1499⟩,⟨(R u49 Z2542 49),Z6059,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3258 127),Z6721,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4827,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1796,(R (R Z5687 u42 42) u106 106),Z1796,Z1796⟩,⟨(R u113 Z2738 113),Z6244,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3505,Z6930,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3536,Z6936,(R u1 Z8 1)⟩,⟨(R u15 Z768 15),Z4855,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1808,Z5703,Z1808,Z1808⟩,⟨Z2750,Z6254,Z2750,Z2750⟩⟩,⟨⟨Z185,Z3730,Z7096,Z185⟩,⟨(R u22 (R u18 Z1093 18) 22),Z5000,(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨(R u104 Z2061 104),(R Z5790 u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2953 113),Z6446,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4014 u102 102),Z7426,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1363,(R Z5454 u36 36),Z1363,Z1363⟩,⟨Z2339,Z5954,Z2339,Z2339⟩,⟨(R u127 Z3153 127),Z6571,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4574 u36 36),Z7689,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u22 Z1505 22),(R (R (R (R Z5552 u42 42) u90 90) u102 102) u106 106),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2547 49),Z6066,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3263 127),Z6730,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z6973,(R u65 Z34 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),Z4882,(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R u104 Z1863 104),(R (R Z5725 u42 42) u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6298,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3764,Z7120,(R u65 Z237 65)⟩,⟨Z1168,(R Z5017 u36 36),Z1168,Z1168⟩,⟨Z2102,(R Z5811 u102 102),Z2102,Z2102⟩,⟨(R Z3013 u90 90),Z6487,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z480 u14 14),Z4114,Z7478,(R Z480 u14 14)⟩,⟨Z1393,(R Z5477 u102 102),Z1393,Z1393⟩,⟨(R (R Z2374 u14 14) u42 42),Z5984,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3201,Z6615,Z3201,Z3201⟩⟩,⟨⟨(R u78 Z709 78),(R (R Z4652 u42 42) u106 106),Z7732,(R u78 Z709 78)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5581 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),Z6095,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3295 127),Z6814,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,Z6997,(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4957 u102 102),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1919 u102 102),Z5750,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2855,Z6336,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z308 15),Z3829,Z7168,(R u15 Z308 15)⟩,⟨Z1247,(R (R Z5037 u42 42) u106 106),Z1247,Z1247⟩,⟨(R u44 Z2198 44),Z5831,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3062 127),Z6520,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4450,Z7587,(R u79 Z545 79)⟩,⟨Z1427,(R Z5509 u90 90),Z1427,Z1427⟩,⟨(R u44 Z2466 44),Z6015,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3221,Z6668,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z727 15),Z4730,Z7794,(R u15 Z727 15)⟩,⟨Z1655,(R (R (R Z5618 u42 42) u102 102) u106 106),Z1655,Z1655⟩,⟨(R (R Z2670 u20 20) u36 36),Z6126,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3352,Z6844,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3680,Z7032,Z139⟩,⟨(R Z1049 u17 17),(R Z4975 u90 90),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R Z1948 u40 40),(R (R (R Z5769 u36 36) u42 42) u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u88 Z2898 88),Z6411,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z353,Z3874,Z7350,Z353⟩,⟨(R u18 Z1293 18),Z5055,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u44 (R Z2265 u42 42) 44),(R (R Z5851 u42 42) u106 106),(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨Z3112,Z6540,Z3112,Z3112⟩⟩,⟨⟨Z593,(R (R Z4526 u42 42) u106 106),Z7640,Z593⟩,⟨Z1479,(R (R Z5532 u36 36) u90 90),Z1479,Z1479⟩,⟨(R u113 Z2529 113),Z6040,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3247 63),Z6706,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4807,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5659,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2694,Z6156,Z2694,Z2694⟩,⟨Z3418,Z6898,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,Z6943,(R u65 Z19 65)⟩,⟨(R u79 (R u78 Z788 78) 79),(R Z4862 u36 36),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1814,(R Z5712 u36 36),Z1814,Z1814⟩,⟨Z2767,Z6260,Z2767,Z2767⟩⟩,⟨⟨Z194,Z3739,Z7105,Z194⟩,⟨(R (R u22 Z1100 22) u24 24),Z5004,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u104 Z2065 104),(R Z5795 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2965,Z6454,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z423 1),Z4030,Z7432,(R u1 Z423 1)⟩,⟨Z1370,Z5462,Z1370,Z1370⟩,⟨Z2344,Z5959,Z2344,Z2344⟩,⟨(R u127 Z3164 127),Z6588,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4594 u42 42) u102 102) u106 106),Z7696,(R u79 Z656 79)⟩,⟨Z1513,(R (R Z5558 u90 90) u102 102),Z1513,Z1513⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6071,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u63 Z3267 63),Z6737,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3613,Z6979,(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z938 u17 17) u20 20),(R (R Z4886 u42 42) u106 106),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z1874,(R (R Z5732 u42 42) u106 106),Z1874,Z1874⟩,⟨(R u63 Z2814 63),Z6306,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z3773,Z7126,Z247⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5022 u42 42) u102 102) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2108 u42 42),(R Z5816 u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6492,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R Z4370 u90 90),Z7486,(R (R Z484 u14 14) u42 42)⟩,⟨Z1398,Z5484,Z1398,Z1398⟩,⟨(R u78 Z2390 78),Z5990,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3209,Z6620,Z3209,Z3209⟩⟩,⟨⟨(R u78 Z713 78),(R (R Z4662 u42 42) u106 106),Z7744,(R u78 Z713 78)⟩,⟨Z1606,(R Z5598 u36 36),Z1606,Z1606⟩,⟨(R u113 Z2624 113),Z6100,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3299 127),Z6819,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,Z7001,(R u1 Z91 1)⟩,⟨(R u84 Z1006 84),Z4961,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1929,(R (R Z5755 u36 36) u102 102),Z1929,Z1929⟩,⟨(R Z2880 u40 40),Z6342,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z318 15),Z3842,Z7172,(R u15 Z318 15)⟩,⟨(R Z1259 u17 17),(R (R Z5041 u42 42) u106 106),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2235,(R (R Z5839 u42 42) u106 106),Z2235,Z2235⟩,⟨(R u44 Z3079 44),Z6525,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4466,Z7604,(R u79 Z556 79)⟩,⟨(R u84 Z1437 84),(R (R (R Z5514 u42 42) u90 90) u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2503 u108 108),Z6020,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3225,Z6690,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z732 15),Z4740,Z7813,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5623 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2678,Z6132,Z2678,Z2678⟩,⟨Z3359,Z6861,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3688,Z7036,(R (R Z165 u20 20) u36 36)⟩,⟨Z1069,Z4980,Z1069,Z1069⟩,⟨(R Z1999 u40 40),(R (R (R Z5773 u36 36) u42 42) u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u88 Z2903 88),Z6418,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3879,Z7360,(R (R Z377 u24 24) u40 40)⟩,⟨(R u18 Z1299 18),(R (R Z5422 u90 90) u102 102),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2302,Z5857,Z2302,Z2302⟩,⟨(R Z3120 u108 108),Z6555,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z603,Z4538,Z7648,Z603⟩,⟨Z1490,(R Z5538 u90 90),Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z6050,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3251 127),Z6711,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4814 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,(R Z5668 u36 36),Z1765,Z1765⟩,⟨(R u49 Z2712 49),Z6162,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3465,Z6919,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,Z6960,(R u65 Z23 65)⟩,⟨(R u79 Z792 79),(R Z4867 u36 36),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1847,(R Z5716 u36 36),Z1847,Z1847⟩,⟨Z2774,Z6280,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z212 1),Z3747,Z7109,(R u1 Z212 1)⟩,⟨(R Z1153 u24 24),Z5009,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R (R Z5799 u42 42) u102 102) u106 106),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R Z2986 u42 42),Z6460,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z440 65),Z4046,Z7440,(R u65 Z440 65)⟩,⟨Z1381,(R (R (R Z5466 u36 36) u42 42) u106 106),Z1381,Z1381⟩,⟨Z2350,Z5968,Z2350,Z2350⟩,⟨Z3177,Z6594,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),(R Z4606 u102 102),Z7709,(R u79 Z660 79)⟩,⟨Z1530,(R (R (R Z5566 u42 42) u90 90) u106 106),Z1530,Z1530⟩,⟨(R u113 Z2572 113),Z6080,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3271 63),Z6777,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,Z6984,(R u1 Z42 1)⟩,⟨(R u84 Z948 84),Z4890,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1893,(R (R Z5736 u42 42) u106 106),Z1893,Z1893⟩,⟨(R u127 Z2837 127),Z6315,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u22 Z263 22),Z3797,Z7135,(R u22 Z263 22)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5027 u102 102),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2131 u106 106),(R (R Z5820 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3037 63),Z6498,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4402 u90 90),Z7575,(R (R Z509 u90 90) u106 106)⟩,⟨Z1406,(R (R Z5489 u42 42) u106 106),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5995,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3213,Z6627,Z3213,Z3213⟩⟩,⟨⟨(R u78 Z717 78),(R (R Z4672 u42 42) u106 106),Z7757,(R u78 Z717 78)⟩,⟨(R Z1630 u24 24),Z5604,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2635 113),Z6110,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3318,Z6828,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,Z7012,(R u65 Z116 65)⟩,⟨(R u84 Z1016 84),(R Z4966 u90 90),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1933,(R (R Z5759 u36 36) u102 102),Z1933,Z1933⟩,⟨(R (R Z2884 u24 24) u40 40),Z6347,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3849,Z7305,(R u79 Z334 79)⟩,⟨(R Z1282 u90 90),Z5046,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2240 u108 108),(R (R Z5843 u42 42) u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3088 44),Z6530,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z567,Z4498,Z7630,Z567⟩,⟨(R Z1443 u90 90),(R Z5519 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2515 49),Z6026,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3229,Z6695,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z738 15),Z4745,Z7842,(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5633 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2684,Z6138,Z2684,Z2684⟩,⟨Z3393,Z6883,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3703,Z7066,(R u84 Z173 84)⟩,⟨(R Z1074 u86 86),(R (R Z4984 u42 42) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2004 104),(R Z5777 u36 36),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2920 49),Z6428,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 Z383 104),Z3885,Z7397,(R u104 Z383 104)⟩,⟨(R u18 Z1305 18),(R Z5427 u90 90),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2318,Z5863,Z2318,Z2318⟩,⟨Z3124,Z6560,Z3124,Z3124⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4554 u36 36) u102 102),Z7663,(R Z614 u108 108)⟩,⟨Z1495,(R (R (R Z5542 u36 36) u90 90) u102 102),Z1495,Z1495⟩,⟨(R u113 Z2538 113),Z6055,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3255 127),Z6718,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4822 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1788 u36 36),(R Z5676 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2731 113),Z6168,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3495,Z6924,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3577,Z6969,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4874 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1854,(R Z5721 u102 102),Z1854,Z1854⟩,⟨(R Z2801 u86 86),Z6286,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,Z7116,(R u65 Z226 65)⟩,⟨(R u88 Z1159 88),(R Z5013 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2081 104),(R Z5804 u102 102),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z2991 u42 42),Z6480,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z449 65),Z4078,Z7449,(R u65 Z449 65)⟩,⟨Z1388,(R Z5472 u36 36),Z1388,Z1388⟩,⟨(R Z2369 u42 42),Z5979,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3196,Z6599,Z3196,Z3196⟩⟩,⟨⟨(R u78 Z705 78),(R (R Z4624 u42 42) u106 106),Z7727,(R u78 Z705 78)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5570 u42 42) u90 90) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,Z6090,Z2594,Z2594⟩,⟨(R u127 Z3291 127),Z6806,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,Z6991,(R u65 Z62 65)⟩,⟨(R u84 Z952 84),(R Z4952 u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1911,Z5743,Z1911,Z1911⟩,⟨(R u127 Z2847 127),Z6320,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3823,Z7149,(R (R Z296 u86 86) u102 102)⟩,⟨Z1235,Z5032,Z1235,Z1235⟩,⟨Z2189,Z5824,Z2189,Z2189⟩,⟨(R u127 Z3051 127),Z6504,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4422,Z7580,(R u15 Z531 15)⟩,⟨(R Z1418 u20 20),(R (R Z5493 u42 42) u106 106),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6000,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3217,Z6662,Z3217,Z3217⟩⟩,⟨⟨(R u78 Z721 78),Z4714,Z7767,(R u78 Z721 78)⟩,⟨(R u88 Z1646 88),(R (R Z5608 u36 36) u102 102),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2652,Z6120,Z2652,Z2652⟩,⟨Z3325,Z6836,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,Z7024,(R u65 Z127 65)⟩,⟨(R u22 Z1026 22),(R (R Z4970 u90 90) u102 102),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1943,(R Z5763 u36 36),Z1943,Z1943⟩,⟨(R u88 Z2889 88),Z6406,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z343 79),Z3864,Z7331,(R u79 Z343 79)⟩,⟨Z1287,Z5051,Z1287,Z1287⟩,⟨(R u44 Z2252 44),(R (R Z5847 u42 42) u106 106),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3101,Z6535,Z3101,Z3101⟩⟩,⟨⟨(R u44 Z580 44),(R Z4514 u36 36),Z7634,(R u44 Z580 44)⟩,⟨Z1469,(R (R (R Z5525 u42 42) u90 90) u106 106),Z1469,Z1469⟩,⟨(R u113 Z2525 113),Z6031,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3238 63),Z6700,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4802,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1735 u36 36),Z5648,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2690,Z6147,Z2690,Z2690⟩,⟨Z3399,Z6889,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3721,Z7071,(R u84 Z181 84)⟩,⟨(R u22 (R u18 Z1083 18) 22),Z4991,(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R u104 Z2010 104),(R Z5785 u36 36),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2943 113),Z6440,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3998,Z7422,(R u104 Z392 104)⟩,⟨Z1311,(R (R Z5436 u42 42) u106 106),Z1311,Z1311⟩,⟨Z2328,Z5872,Z2328,Z2328⟩,⟨(R u63 Z3137 63),Z6566,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z618,(R (R (R Z4564 u36 36) u42 42) u106 106),Z7683,Z618⟩,⟨Z1500,(R (R Z5546 u36 36) u90 90),Z1500,Z1500⟩,⟨(R u49 Z2543 49),Z6060,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3259 127),Z6723,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4836,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1797,(R (R Z5689 u42 42) u106 106),Z1797,Z1797⟩,⟨(R u113 Z2739 113),Z6246,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3506,Z6931,Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40264 ok40264)
