import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s33626 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 990893079265738772) (lf 57349)) (node (lf 10994736874783047434250) (lf 9297969740255699828752) (lf 8707773038774536716358) (lf 10994736874783047434250)) (node (lf 1728595) (lf 8855365002464456196160) (lf 1728595) (lf 1728595)) (node (lf 66528306159669) (lf 111057050468426) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 9740205152083120300038) (lf 3342709) (lf 127554355167268) (lf 9740205152083120300038)) (node (lf 64324987412501) (lf 100060658843688) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029675210) (lf 9298239990318203011150) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 7748371176069194350600) (lf 2056315) (lf 2056315))) (node (node (lf 3422740499) (lf 810743601377476654) (lf 882798990016872490) (lf 3422740499)) (node (lf 67623924949035) (lf 864786790799114286) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693637) (lf 76972190007308) (lf 7315693637) (lf 7315693637)) (node (lf 8658067577) (lf 828739301008375820) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826971) (lf 117660831105096) (lf 909828285704781880) (lf 1826971)) (node (lf 127008023109831) (lf 9150566944242804670516) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314358860) (lf 990883183862710310) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3227941) (lf 9002893890470824935436) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335431) (lf 3408215) (lf 107758045659156) (lf 1335431)) (node (lf 15906152589) (lf 9298023783451228373008) (lf 1099005865984163914) (lf 15906152589)) (node (lf 14765670596) (lf 117653516157000) (lf 14765670596) (lf 14765670596)) (node (lf 136905641205941) (lf 120952655151192) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13624369291) (lf 3539325) (lf 1044946175230820388) (lf 13624369291)) (node (lf 1098979476296319140) (lf 981890277923356712) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101305051) (lf 630578720997998600) (lf 15101305051) (lf 15101305051)) (node (lf 68727732084845) (lf 7231925392399170682888) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1499287) (lf 1116999921649516590) (lf 828760191998033970) (lf 1499287)) (node (lf 68723570860085) (lf 9298122879135705120814) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449927719) (lf 12818284564) (lf 7449927719) (lf 7449927719)) (node (lf 17249018049) (lf 738667310608580620) (lf 17249018049) (lf 17249018049))) (node (node (lf 15101075617) (lf 963883583041880142) (lf 909834881834975292) (lf 15101075617)) (node (lf 50032947060747) (lf 1116992771199664182) (lf 50032947060747) (lf 50032947060747)) (node (lf 7449731119) (lf 1004418177570586674) (lf 7449731119) (lf 7449731119)) (node (lf 3457327) (lf 1062926485121859596) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630683653) (lf 3277149) (lf 129757942218772) (lf 4630683653)) (node (lf 1433745) (lf 8043744265628499492880) (lf 1433745) (lf 1433745)) (node (lf 999917328870719638) (lf 1117012562409111624) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130803) (lf 630578715964833800) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154239495) (lf 837759150552727568) (lf 7231925408891845099558) (lf 3154239495)) (node (lf 100617327796375) (lf 123151745384488) (lf 100617327796375) (lf 100617327796375)) (node (lf 106390194929471084095537184) (lf 891787499385962504) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139104664527069) (lf 74772696760328) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 745499) (lf 864791194952532022) (lf 7453376416366379712562) (lf 745499)) (node (lf 11806208975238779568160) (lf 7896044232040197341236) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136905372803301) (lf 134153237331988) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457287) (lf 7453286323483111211020) (lf 3457287) (lf 3457287))) (node (node (lf 12148056197) (lf 1080987068958376032) (lf 127557442355260) (lf 12148056197)) (node (lf 51132458688525) (lf 9150449853951027707962) (lf 51132458688525) (lf 51132458688525)) (node (lf 202318730371182) (lf 115455096930364) (lf 202318730371182) (lf 202318730371182)) (node (lf 3178813) (lf 1062939679260966932) (lf 3178813) (lf 3178813)))) (node (node (node (lf 10134560903) (lf 3178861) (lf 8117369123332002562084) (lf 10134560903)) (node (lf 133603213615283) (lf 1080959575597105192) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398212635) (lf 1117010363385823308) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872496543863466033208) (lf 882780298318872584) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1224996691971784712) (lf 98966985670696) (lf 9002893904764476096550) (lf 1224996691971784712)) (node (lf 66524816023593) (lf 1135030259721961512) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990885) (lf 860278797688422412) (lf 1990885) (lf 1990885)) (node (lf 909375) (lf 8707773004689676255240) (lf 909375) (lf 909375))) (node (node (lf 10478164982626674442252) (lf 105564055633984) (lf 127555294920754) (lf 10478164982626674442252)) (node (lf 1613893) (lf 963869282075738164) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 990896932388569124) (lf 15906726059) (lf 15906726059)) (node (lf 3195157) (lf 882782497342455820) (lf 3195157) (lf 3195157))) (node (node (lf 819750800901554310) (lf 1116971880478474256) (lf 909834882774548548) (lf 819750800901554310)) (node (lf 13893197967) (lf 9298276008120105762874) (lf 13893197967) (lf 13893197967)) (node (lf 8255348851) (lf 1062957277017636932) (lf 8255348851) (lf 8255348851)) (node (lf 3162439) (lf 828760191729549332) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548869) (lf 3359055) (lf 107756703416340) (lf 548869)) (node (lf 15772016811) (lf 9297978747454954586128) (lf 1098987168514900038) (lf 15772016811)) (node (lf 12470512451469747699730) (lf 9298122889031309770816) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724918087124272316468) (lf 127556905590858) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 79174032212100) (lf 3449251) (lf 882795692824231972) (lf 79174032212100)) (node (lf 31339638464533) (lf 1135007169977434152) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956382669815962) (lf 8855446079352376918102) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 9002749773083725561864) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013723795) (lf 878307492130979886) (lf 1044942877098541098) (lf 12013723795)) (node (lf 138001260109995) (lf 9150449847353957941294) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 127556167761932) (lf 6778560549) (lf 6778560549)) (node (lf 8658034801) (lf 909804095509004300) (lf 8658034801) (lf 8658034801))) (node (node (lf 8191210140627507527822) (lf 136352529055816) (lf 1044950574619574328) (lf 8191210140627507527822)) (node (lf 1035941177349128326) (lf 9150666023434607001652) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104396091621) (lf 1098969576328912934) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162407) (lf 8707754992490189996044) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3211609) (lf 1098986069003108372) (lf 1597579)) (node (lf 61026049810471) (lf 981863889644355600) (lf 1062977069502005330) (lf 61026049810471)) (node (lf 1761367) (lf 136347495530568) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 134153237332056) (lf 16980549813) (lf 16980549813))) (node (node (lf 1140957195) (lf 3441023) (lf 1062939679261392932) (lf 1140957195)) (node (lf 134152768102564) (lf 1135012667535654952) (lf 134152768102564) (lf 134152768102564)) (node (lf 138553499295962) (lf 122604673466376) (lf 138553499295962) (lf 138553499295962)) (node (lf 68727329366109) (lf 801715506368626696) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429905047) (lf 864790095440904244) (lf 882803388063383602) (lf 14429905047)) (node (lf 8389140541) (lf 9298239972726016966702) (lf 8389140541) (lf 8389140541)) (node (lf 13208400242012120989734) (lf 108864469516308) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 9482761497348356702400) (lf 747674507984289804) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 352291) (lf 1008923975214694486) (lf 127556502716476) (lf 352291)) (node (lf 99740291179273090748661770) (lf 8265123229802647207990) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194287) (lf 1098976173398417458) (lf 16175194287) (lf 16175194287)) (node (lf 3227955) (lf 1062977064804384780) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 7305658340891777351716) (lf 13221568645)) (node (lf 1974417) (lf 9298122862643030704144) (lf 1974417) (lf 1974417)) (node (lf 53332287348809) (lf 1135030259721961544) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880279) (lf 7231754255613330292744) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892722831) (lf 89619861962768) (lf 828753594928267302) (lf 13892722831)) (node (lf 9076653869361651826838) (lf 981897974504865832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304993) (lf 74773166751752) (lf 15101304993) (lf 15101304993)) (node (lf 1153060609606910172) (lf 1098953083654209544) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12550627467) (lf 1008906383028650038) (lf 1044943977147056178) (lf 12550627467)) (node (lf 12953526433) (lf 9297996781644673400884) (lf 12953526433) (lf 12953526433)) (node (lf 136355080093924) (lf 860285396368900132) (lf 136355080093924) (lf 136355080093924)) (node (lf 3178765) (lf 1044932979480477708) (lf 3178765) (lf 3178765))) (node (node (lf 30239724216359) (lf 1117024659922944112) (lf 129749620555836) (lf 30239724216359)) (node (lf 59928551661581) (lf 1080966172667084858) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194345) (lf 15569772604) (lf 16175194345) (lf 16175194345)) (node (lf 3408193) (lf 91263491948564) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 828752495416639524) (lf 13355835527)) (node (lf 8929061900174174208146) (lf 837768490630152232) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825608357357961242) (lf 1117012562409111628) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554745) (lf 74772696432648) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1187983) (lf 13086818344) (lf 1044950573411614758) (lf 1187983)) (node (lf 136901614297269) (lf 6862999539014284247086) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990887) (lf 860285394758287372) (lf 1990887) (lf 1990887)) (node (lf 2105583) (lf 9002956938666584981512) (lf 2105583) (lf 2105583))) (node (node (lf 778273) (lf 963877535526600768) (lf 1062977067354521650) (lf 778273)) (node (lf 11953940559313576148996) (lf 1116991671688036404) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846250155) (lf 1062954526426628132) (lf 16846250155) (lf 16846250155)) (node (lf 3326229) (lf 76971720015884) (lf 3326229) (lf 3326229))) (node (node (lf 8486322024707295297670) (lf 8855220860888101011472) (lf 9002920942854914785348) (lf 8486322024707295297670)) (node (lf 113813078204559) (lf 981890277923422272) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 909835982755938374) (lf 7718199347) (lf 7718199347)) (node (lf 3293511) (lf 909824986230177812) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 5906071572) (lf 77978150488493595035746308)) (node (lf 8633913991695749628042) (lf 9297996761853464100880) (lf 9003074066341757288518) (lf 8633913991695749628042)) (node (lf 16309248211) (lf 9298140903429819285568) (lf 16309248211) (lf 16309248211)) (node (lf 16712114419) (lf 115455096979538) (lf 16712114419) (lf 16712114419))) (node (node (lf 5033517067) (lf 3187075) (lf 9002893903664964468772) (lf 5033517067)) (node (lf 64325524299813) (lf 1008908577555300392) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725718605901) (lf 9298276023513268551766) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980598971) (lf 6567806576947399835656) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161436819) (lf 963865988708352046) (lf 9002920928561263624234) (lf 14161436819)) (node (lf 1126004372998078634) (lf 981880382318772270) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638241445) (lf 1098983321835044876) (lf 15638241445) (lf 15638241445)) (node (lf 8657969217) (lf 1062926485121302540) (lf 8657969217) (lf 8657969217))) (node (node (lf 794657) (lf 117660831105100) (lf 1062950674377670712) (lf 794657)) (node (lf 48933166964745) (lf 864791189114060854) (lf 48933166964745) (lf 48933166964745)) (node (lf 1135039063399416036) (lf 990885382885965866) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506473) (lf 8117477196528920117260) (lf 3506473) (lf 3506473)))) (node (node (node (lf 872488965) (lf 3359067) (lf 1062960569982205972) (lf 872488965)) (node (lf 11745452199) (lf 1134986279256653840) (lf 134155988795480) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 1008919572671742024) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147507) (lf 127558113550428) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731940491) (lf 13086818339) (lf 1062977066414997540) (lf 9731940491)) (node (lf 65424633258007) (lf 119852807815208) (lf 65424633258007) (lf 65424633258007)) (node (lf 778319) (lf 860285394489851912) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419772) (lf 828737102253850632) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10738647176) (lf 963877534721294388) (lf 127555294691378) (lf 10738647176)) (node (lf 516155) (lf 819754093328646196) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 115455096930324) (lf 15638257831) (lf 15638257831)) (node (lf 3219847) (lf 7231889365801174908940) (lf 3219847) (lf 3219847))) (node (node (lf 1400995) (lf 1135024766928781398) (lf 108857557303356) (lf 1400995)) (node (lf 1053962173398212802) (lf 9298276005921082507318) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911023) (lf 882806688410271800) (lf 16040911023) (lf 16040911023)) (node (lf 3424567) (lf 828752495148040212) (lf 3424567) (lf 3424567)))) (node (node (node (lf 882795696314450053) (lf 3514795) (lf 1044928583044513828) (lf 882795696314450053)) (node (lf 32439284424723) (lf 9298167898639304491024) (lf 32439284424723) (lf 32439284424723)) (node (lf 12691900407449987498056) (lf 963883575726948428) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577650871) (lf 1044912088490803208) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706439) (lf 981891930814890000) (lf 891803990382575654) (lf 13892706439)) (node (lf 31339772813353) (lf 1117010363385823272) (lf 31339772813353) (lf 31339772813353)) (node (lf 942181) (lf 127552476405768) (lf 942181) (lf 942181)) (node (lf 1056887) (lf 8707745983091911983112) (lf 1056887) (lf 1056887))) (node (node (lf 1812111373) (lf 107214866546746) (lf 8117477217419641045042) (lf 1812111373)) (node (lf 565315) (lf 7896071253637961613364) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 882795693293994020) (lf 7315742795) (lf 7315742795)) (node (lf 3326221) (lf 7231952416195958210572) (lf 3326221) (lf 3326221))) (node (node (lf 30239724199943) (lf 819734300642836496) (lf 1098999263142838332) (lf 30239724199943)) (node (lf 12249124504285601103884) (lf 1080966172667117626) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 17248952557) (lf 891820484734795844) (lf 17248952557) (lf 17248952557)) (node (lf 3522881) (lf 127554489204756) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 1044936279626022948) (lf 7305658333200028598407)) (node (lf 31339638579237) (lf 927840484519739432) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733439131) (lf 1135030259721961548) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641238713) (lf 1098953083653881864) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1187981) (lf 123156241842216) (lf 1062977066549215270) (lf 1187981)) (node (lf 12953526453) (lf 8043591159733843034158) (lf 12953526453) (lf 12953526453)) (node (lf 1925315) (lf 882810539720867852) (lf 1925315) (lf 1925315)) (node (lf 2056431) (lf 1044956068956569608) (lf 2056431) (lf 2056431))) (node (node (lf 86441664369572614215221262) (lf 1080969474624847936) (lf 990893079265771576) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 1080962874132234292) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 860285396503117862) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490077) (lf 1098955282677465100) (lf 3490077) (lf 3490077))) (node (node (lf 31338833158153) (lf 7084360451406527102992) (lf 1062957271447437380) (lf 31338833158153)) (node (lf 16174932113) (lf 1135012667535720512) (lf 16174932113) (lf 16174932113)) (node (lf 16443662515) (lf 990900776048754758) (lf 16443662515) (lf 16443662515)) (node (lf 3490121) (lf 1062947375842476052) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1335429) (lf 3227987) (lf 134148203708436) (lf 1335429)) (node (lf 11476967565) (lf 8043645186436697161744) (lf 1062960569982320714) (lf 11476967565)) (node (lf 16443482323) (lf 9150666030031676768320) (lf 16443482323) (lf 16443482323)) (node (lf 139104933028069) (lf 1062964968028889170) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624254603) (lf 3416479) (lf 8707755005684329529380) (lf 13624254603)) (node (lf 134702591025331) (lf 105557948629032) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510321741) (lf 9298276025712291807322) (lf 6510321741) (lf 6510321741)) (node (lf 16846250171) (lf 765686709349597192) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838659591) (lf 1008901984982138926) (lf 9003001993354556440618) (lf 5838659591)) (node (lf 35738222026805) (lf 1008901980485681198) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443547813) (lf 105014500835348) (lf 16443547813) (lf 16443547813)) (node (lf 17249050849) (lf 7231862344203410636812) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319057) (lf 131954482479180) (lf 1062977067757174840) (lf 1319057)) (node (lf 1477229061188648968) (lf 9298023804341949300790) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 7584211023) (lf 97862910705714) (lf 7584211023) (lf 7584211023)) (node (lf 3309867) (lf 1044950571666784268) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 15569977364) (lf 1409392645)) (node (lf 16040452263) (lf 1116971880478769168) (lf 1099008067020685420) (lf 16040452263)) (node (lf 118211661586583) (lf 1080981565829988424) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986896983) (lf 129757942218847) (lf 7986896983) (lf 7986896983))) (node (node (lf 1140973579) (lf 878297594512916496) (lf 765703200144965670) (lf 1140973579)) (node (lf 101717107957911) (lf 138546787188776) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 74773166522376) (lf 1827023) (lf 1827023)) (node (lf 139105067245805) (lf 882780298319200264) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12349341832) (lf 1116999922052169780) (lf 882803389405626418) (lf 12349341832)) (node (lf 1564859) (lf 9297978767246163886132) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 15570821140) (lf 16577781927) (lf 16577781927)) (node (lf 3293443) (lf 9002776796880513089548) (lf 3293443) (lf 3293443))) (node (node (lf 10773348927599102173218) (lf 1080983770423492698) (lf 990902974870536252) (lf 10773348927599102173218)) (node (lf 51132458688581) (lf 7896071256936496496698) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723052) (lf 107764957872188) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3391803) (lf 945846087204503572) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764803079) (lf 3260771) (lf 7305712384087305895972) (lf 4764803079)) (node (lf 92487031319405306755432466) (lf 810743593928343592) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1549304248956297288) (lf 1135020364117164108) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 66528305946681) (lf 765686706262409224) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9346855575561) (lf 1080971122617221136) (lf 1098969576328626214) (lf 9346855575561)) (node (lf 66524279136297) (lf 1117012562409111592) (lf 66524279136297) (lf 66524279136297)) (node (lf 942115) (lf 105012755857420) (lf 942115) (lf 942115)) (node (lf 1007727) (lf 8707754990291166740488) (lf 1007727) (lf 1007727))) (node (node (lf 6241296397) (lf 1008913531397734458) (lf 8117513246216660074546) (lf 6241296397)) (node (lf 1614019) (lf 9150449850652492824628) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 909817291058266148) (lf 7181262891) (lf 7181262891)) (node (lf 3457297) (lf 8117396131735627300876) (lf 3457297) (lf 3457297))) (node (node (lf 88859811084653856798556166) (lf 79169937801232) (lf 7453376426261984362564) (lf 88859811084653856798556166)) (node (lf 12322920488879339945998) (lf 8855446063959214129210) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974505) (lf 107758515585092) (lf 1974505) (lf 1974505)) (node (lf 3227973) (lf 882798990016725012) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740061023700435124228) (lf 3178869) (lf 909817289648865316) (lf 9740061023700435124228)) (node (lf 33538661834773) (lf 1116991671687872552) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003407855819) (lf 8043744299713359953998) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315284664) (lf 6789140484234552836104) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1543675923) (lf 131954482479144) (lf 1044932981493743658) (lf 1543675923)) (node (lf 1116998273120780468) (lf 9297969756748374245422) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1597603) (lf 909804096918732812) (lf 1597603) (lf 1597603)) (node (lf 1958111) (lf 9003074032256896827400) (lf 1958111) (lf 1958111))) (node (node (lf 1564833) (lf 1135014321366990912) (lf 882806687940509752) (lf 1564833)) (node (lf 98530627489893313900199942) (lf 8265105214304626065460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788193594314408036) (lf 882796792805621798) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490079) (lf 882782498684698636) (lf 3490079) (lf 3490079))) (node (node (lf 1400875) (lf 8043591143241168617488) (lf 1062977068562481220) (lf 1400875)) (node (lf 16107815056) (lf 1008911876090331200) (lf 16107815056) (lf 16107815056)) (node (lf 16846315699) (lf 1062958370959122502) (lf 16846315699) (lf 16846315699)) (node (lf 3260747) (lf 891813885987192852) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 90117) (lf 3440973) (lf 127555697311764) (lf 90117)) (node (lf 10994736881380117200906) (lf 7084369458605781860368) (lf 1044950575559098438) (lf 10994736881380117200906)) (node (lf 50033618214931) (lf 8265105220901695832128) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867061) (lf 990902975072010314) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9740205152083120300036) (lf 3252619) (lf 1062939679261163556) (lf 9740205152083120300036)) (node (lf 33538930286629) (lf 1008906378532012072) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191345281055680184474) (lf 8265123247394833252438) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 738665111585325064) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422773267) (lf 819750800632234030) (lf 909820588183748650) (lf 3422773267)) (node (lf 94905178124558541550665754) (lf 864786791067549742) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693605) (lf 990896930777956364) (lf 7315693605) (lf 7315693605)) (node (lf 8658067569) (lf 76969840640012) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237135) (lf 119859854393416) (lf 1044946176572997688) (lf 1237135)) (node (lf 118211393151111) (lf 8855446060660679245876) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091627) (lf 127556167974950) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260709) (lf 7453376395475658784780) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597575) (lf 3424599) (lf 990899676335603732) (lf 1597575)) (node (lf 129753781928076) (lf 79169938063376) (lf 9003074068540780544074) (lf 129753781928076)) (node (lf 16376365266) (lf 119852807848008) (lf 16376365266) (lf 16376365266)) (node (lf 16712114357) (lf 15570034776) (lf 16712114357) (lf 16712114357))) (node (node (lf 13624500363) (lf 3359103) (lf 8707773020082839044132) (lf 13624500363)) (node (lf 134152768102578) (lf 1008911876090232872) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103322218715) (lf 74771018711048) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889558125) (lf 7305712368694143107080) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1761431) (lf 1135002774548742190) (lf 7748461271151486107698) (lf 1761431)) (node (lf 8389107771) (lf 8855419035764380090414) (lf 8389107771) (lf 8389107771)) (node (lf 7986798663) (lf 6375833620) (lf 7986798663) (lf 7986798663)) (node (lf 17248952545) (lf 8117306059743079727116) (lf 17248952545) (lf 17248952545))) (node (node (lf 1335331) (lf 1008919579315667022) (lf 945863679390810172) (lf 1335331)) (node (lf 50033081278475) (lf 1135007169977581622) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194347) (lf 105015306551346) (lf 16175194347) (lf 16175194347)) (node (lf 3506479) (lf 1098955282677694476) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630814725) (lf 3342685) (lf 134155988795412) (lf 4630814725)) (node (lf 1974447) (lf 8265105194513416765456) (lf 1974447) (lf 1974447)) (node (lf 1108007568553951382) (lf 1135026961187029064) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130791) (lf 6051162634893771505672) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301985295) (lf 864780748316999696) (lf 7305712385186817523750) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 131948912148520) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695200) (lf 909801897895477256) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513900345131228) (lf 990866690986704904) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107389979) (lf 100066497495094) (lf 7748524321546269409330) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 8264979113515059462196) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117024664621465828) (lf 860278799299035172) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3211529) (lf 7748434228663000907788) (lf 3211529) (lf 3211529))) (node (node (lf 15369412773) (lf 1117015863829921888) (lf 1098993765584617532) (lf 15369412773)) (node (lf 59928551710733) (lf 9298023806540972556346) (lf 59928551710733) (lf 59928551710733)) (node (lf 202318730371180) (lf 12818513980) (lf 202318730371180) (lf 202318730371180)) (node (lf 3277117) (lf 1098968476816801812) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11208302727) (lf 3244397) (lf 1044932981091090468) (lf 11208302727)) (node (lf 6863008549520194945170) (lf 1116988373152940072) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 67626072694859) (lf 1135024762163740748) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259286072) (lf 891787497707831304) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1224996691971768328) (lf 102265520603176) (lf 1044943976341749798) (lf 1224996691971768328)) (node (lf 11511308765289750364200) (lf 1117024657037197352) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1876163) (lf 747674510333100044) (lf 1876163) (lf 1876163)) (node (lf 115457138689183988937637950) (lf 9002920909869565952008) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10478164998020239933460) (lf 105558217089088) (lf 1098976173398622258) (lf 10478164998020239933460)) (node (lf 11953940561512800755778) (lf 981883680853655604) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040943819) (lf 990882084351082532) (lf 16040943819) (lf 16040943819)) (node (lf 3227925) (lf 891789696731414540) (lf 3227925) (lf 3227925))) (node (node (lf 1035927981531652258) (lf 1134986279256391696) (lf 8117477227315245695044) (lf 1035927981531652258)) (node (lf 16040714439) (lf 105558217130048) (lf 16040714439) (lf 16040714439)) (node (lf 7852679251) (lf 1062957271447494724) (lf 7852679251) (lf 7852679251)) (node (lf 3211591) (lf 97860561813524) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 90119) (lf 3408207) (lf 108856349261844) (lf 90119)) (node (lf 12550758539) (lf 7084387473004291375120) (lf 1044956073117319238) (lf 12550758539)) (node (lf 12470512453668770955282) (lf 8265123235300205346880) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936101522781798452) (lf 1062960569982378058) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1138699) (lf 3473785) (lf 8117450188125295378468) (lf 1138699)) (node (lf 64325255864357) (lf 864793387331960872) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810525) (lf 9298167937122211463254) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 747672308961034248) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161207443) (lf 107214061240366) (lf 9002893906963499352106) (lf 14161207443)) (node (lf 138001260109979) (lf 9298023799943902789678) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906709733) (lf 127552744841228) (lf 15906709733) (lf 15906709733)) (node (lf 8658034785) (lf 945832893064839180) (lf 8658034785) (lf 8658034785))) (node (node (lf 1318945) (lf 138551552344136) (lf 9002956965054864048184) (lf 1318945)) (node (lf 1035945575395639430) (lf 9298239976024551850036) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177957) (lf 882810541734133802) (lf 16175177957) (lf 16175177957)) (node (lf 3375401) (lf 9002902897670079692812) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1597587) (lf 3277145) (lf 127556636950548) (lf 1597587)) (node (lf 61026049810447) (lf 1008885487811231760) (lf 1099005866521034834) (lf 61026049810447)) (node (lf 48934106587207) (lf 138546787221576) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443547829) (lf 134148203995224) (lf 16443547829) (lf 16443547829))) (node (node (lf 5167489035) (lf 3473791) (lf 1098968476817227812) (lf 5167489035)) (node (lf 1499191) (lf 5100863528) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 860277697908342792) (lf 794719) (lf 794719)) (node (lf 68727329366077) (lf 8117369107938839773192) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416376969) (lf 107214463893556) (lf 891810587452342322) (lf 12416376969)) (node (lf 8389107765) (lf 9298276001523035996206) (lf 8389107765) (lf 8389107765)) (node (lf 16040927463) (lf 108858027065364) (lf 16040927463) (lf 16040927463)) (node (lf 3162371) (lf 1044926382410612748) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 1008923977362178134) (lf 1062957271447273532) (lf 417827)) (node (lf 99740291233316286277107722) (lf 9150593966940080570422) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 1098983324385181746) (lf 16040943823) (lf 16040943823)) (node (lf 3309875) (lf 1099005861823414284) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 1044926384021225508) (lf 11074117765)) (node (lf 131954281660560) (lf 8265123208911926280208) (lf 131954281660560) (lf 131954281660560)) (node (lf 66526963769431) (lf 1117024657037197384) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880247) (lf 7453115184498247565320) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222795) (lf 107212048007184) (lf 1044936279760240678) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 1117005965339246632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564941984) (lf 990866691188293640) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1139548161054703836) (lf 7453367386077380771848) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14698111115) (lf 1080963977066709046) (lf 9002902918560800620594) (lf 14698111115)) (node (lf 17248559289) (lf 864790089333997620) (lf 17248559289) (lf 17248559289)) (node (lf 136355549880550) (lf 105014366797860) (lf 136355549880550) (lf 136355549880550)) (node (lf 3244301) (lf 8707664920497642422284) (lf 3244301) (lf 3244301))) (node (node (lf 56628003282983) (lf 1117024662070427760) (lf 134148203937852) (lf 56628003282983)) (node (lf 59929625468941) (lf 1116994970222919738) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974511) (lf 15570821180) (lf 1974511) (lf 1974511)) (node (lf 3440961) (lf 882796790993436692) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 3375473) (lf 7453313358275015016484) (lf 11208417415)) (node (lf 8929061901273685835922) (lf 864790088797028392) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 1135026961187029068) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775456441) (lf 990866690986377224) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731940489) (lf 10939367464) (lf 127554489614374) (lf 9731940489)) (node (lf 12953526455) (lf 7084360467899201519662) (lf 12953526455) (lf 12953526455)) (node (lf 1892547) (lf 860288693293219852) (lf 1892547) (lf 1892547)) (node (lf 2105567) (lf 127552476348424) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 981891934036115520) (lf 1099005864373551154) (lf 221199)) (node (lf 11953940561512599404548) (lf 1135006070465953844) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15772246187) (lf 1062939679261450276) (lf 15772246187) (lf 15772246187)) (node (lf 3375389) (lf 990868890009960460) (lf 3375389) (lf 3375389))) (node (node (lf 31338833174565) (lf 9150368766067990708240) (lf 1044950575424880708) (lf 31338833174565)) (node (lf 8781650092016033906830) (lf 1008911876090298432) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 945864779774967878) (lf 16577896691) (lf 16577896691)) (node (lf 3342663) (lf 945853783786012692) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 120952453562388) (lf 1106053)) (node (lf 1400997) (lf 864770298124697616) (lf 1044950575827533898) (lf 1400997)) (node (lf 14698569875) (lf 8855446067257749012544) (lf 14698569875) (lf 14698569875)) (node (lf 16980549875) (lf 990907373118521426) (lf 16980549875) (lf 16980549875))) (node (node (lf 9597722763) (lf 3219847) (lf 7453376408669798318116) (lf 9597722763)) (node (lf 64325524299797) (lf 1080966172666970152) (lf 64325524299797) (lf 64325524299797)) (node (lf 6241869901) (lf 8855446081551400173658) (lf 6241869901) (lf 6241869901)) (node (lf 16846315739) (lf 765686707470549000) (lf 16846315739) (lf 16846315739))) (node (node (lf 3556941843) (lf 963877534318641198) (lf 1044950573680050218) (lf 3556941843)) (node (lf 1126004372998078618) (lf 1008901980485648430) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443613413) (lf 1098955282677751820) (lf 16443613413) (lf 16443613413)) (node (lf 8657838145) (lf 1098955282677137420) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346513) (lf 119859854393420) (lf 1098979471933505592) (lf 4362346513)) (node (lf 48933166948361) (lf 8265006136212335362102) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 127556168007722) (lf 1957999) (lf 1957999)) (node (lf 3522857) (lf 1044946173620207628) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1098989367538040852) (lf 1409359877)) (node (lf 11745452175) (lf 963849490866470928) (lf 1099008059235991640) (lf 11745452175)) (node (lf 103367511432038939215052822) (lf 1117005965339246664) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147495) (lf 1062970465587028060) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940485) (lf 10939367491) (lf 1099005863434027044) (lf 9731940485)) (node (lf 93696104730989123407855638) (lf 123151745351720) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 860288693024784392) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672658288700) (lf 828737104132898824) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12349341846) (lf 1008905283517022260) (lf 1062947375842558002) (lf 12349341846)) (node (lf 516151) (lf 8043600170231632674868) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 12818513940) (lf 16040911047) (lf 16040911047)) (node (lf 3227907) (lf 7453250294686092181516) (lf 3227907) (lf 3227907))) (node (node (lf 1466531) (lf 1008926169741606947) (lf 127556636950588) (lf 1466531)) (node (lf 981897982089117834) (lf 864793387868880954) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040714415) (lf 891813887665029176) (lf 16040714415) (lf 16040714415)) (node (lf 3473719) (lf 90163980304404) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1105927) (lf 3539297) (lf 6789203550022498926628) (lf 1105927)) (node (lf 63225878470707) (lf 9150666003643397701648) (lf 63225878470707) (lf 63225878470707)) (node (lf 1549291054346977352) (lf 981897974504865868) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 9150697582724241866934) (lf 8707493781512778776584) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892968591) (lf 1008895936393117712) (lf 91265371176998) (lf 13892968591)) (node (lf 66524279136309) (lf 1135024762163740712) (lf 66524279136309) (lf 66524279136309)) (node (lf 827459) (lf 1062924286098661384) (lf 827459) (lf 827459)) (node (lf 1056879) (lf 9002893888271801679880) (lf 1056879) (lf 1056879))) (node (node (lf 2214764557) (lf 102265520750650) (lf 1044946176170344498) (lf 2214764557)) (node (lf 581699) (lf 8043645206227906461748) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 891817740586237988) (lf 7315742763) (lf 7315742763)) (node (lf 3375377) (lf 7453313345080875483148) (lf 3375377) (lf 3375377))) (node (node (lf 56628540203047) (lf 837748699420753936) (lf 129757942218812) (lf 56628540203047)) (node (lf 1695823) (lf 1116994970222952506) (lf 1695823) (lf 1695823)) (node (lf 17248952557) (lf 909834883244310596) (lf 17248952557) (lf 17248952557)) (node (lf 3547567) (lf 1098969576328445972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3482023) (lf 8707691955289546227748) (lf 1122313)) (node (lf 31339638579221) (lf 981883680853491752) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139083) (lf 1117024657037197388) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956185273) (lf 6125057697579801018376) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187977) (lf 123151745310760) (lf 1099005863568244774) (lf 1187977)) (node (lf 136902151184565) (lf 8264952088618760306734) (lf 136902151184565) (lf 136902151184565)) (node (lf 1925283) (lf 882782499154460684) (lf 1925283) (lf 1925283)) (node (lf 2056383) (lf 8707854069482969071624) (lf 2056383) (lf 2056383))) (node (node (lf 1319067) (lf 1080971125838446656) (lf 127555697344568) (lf 1319067)) (node (lf 47834058006599) (lf 1116991671688069172) (lf 47834058006599) (lf 47834058006599)) (node (lf 68726792478797) (lf 860288695038050342) (lf 68726792478797) (lf 68726792478797)) (node (lf 3522845) (lf 7305793435686459179020) (lf 3522845) (lf 3522845))) (node (node (lf 1333088032240467976) (lf 810727102596153360) (lf 1098986069003272260) (lf 1333088032240467976)) (node (lf 16175079569) (lf 927847081589702720) (lf 16175079569) (lf 16175079569)) (node (lf 16577880275) (lf 127556636950591) (lf 16577880275) (lf 16577880275)) (node (lf 3162443) (lf 1098976173398310932) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 891820483057057812) (lf 1597573)) (node (lf 1351821) (lf 8265006115321614434320) (lf 1044956073385754698) (lf 1351821)) (node (lf 16443400389) (lf 9298239982621621616704) (lf 16443400389) (lf 16443400389)) (node (lf 16980582645) (lf 1098993770618060882) (lf 16980582645) (lf 16980582645))) (node (node (lf 11476787339) (lf 3441021) (lf 9002902910864219226148) (lf 11476787339)) (node (lf 134702322573477) (lf 105558217064488) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389402717) (lf 9298240000213807661152) (lf 8389402717) (lf 8389402717)) (node (lf 16846119099) (lf 1044928581165465608) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 1008913530592428078) (lf 1062977066817650730) (lf 5838921751)) (node (lf 4362575931) (lf 1116988373153185838) (lf 4362575931) (lf 4362575931)) (node (lf 15369543845) (lf 105014769303572) (lf 15369543845) (lf 15369543845)) (node (lf 17249050817) (lf 7305649320498383061004) (lf 17249050817) (lf 17249050817))) (node (node (lf 1581217) (lf 136350381572172) (lf 1099005864776204344) (lf 1581217)) (node (lf 1663051) (lf 100060658991158) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 882810542271004722) (lf 7584210991) (lf 7584210991)) (node (lf 3326251) (lf 8707809035685718540300) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 129749620555796) (lf 2483134469)) (node (lf 96218744414351) (lf 1134986279256686608) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164759) (lf 1135024762163740744) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986798679) (lf 134155989409908) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140973575) (lf 810737552788455440) (lf 7231889380094826070054) (lf 1140973575)) (node (lf 135802102669491) (lf 113254932774952) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843297) (lf 882810539452432392) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 891787497708158984) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269787) (lf 1135006070465912884) (lf 1044942877635412018) (lf 1269787)) (node (lf 1564855) (lf 7084387492795500675124) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 15570034708) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 801717703512834060) (lf 3318163) (lf 3318163))) (node (node (lf 10773348921001831055364) (lf 1117012567442522202) (lf 127556905418812) (lf 10773348921001831055364)) (node (lf 59928551710789) (lf 8043645209526441345082) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200723052) (lf 107758515421244) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3440955) (lf 90165859352596) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 7453286336677250744356) (lf 4765048839)) (node (lf 102816619602099) (lf 864786790262095912) (lf 102816619602099) (lf 102816619602099)) (node (lf 1794139) (lf 981902372551442508) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515480) (lf 801715503818244104) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 18143082815497) (lf 1116999919636250640) (lf 882796792335859750) (lf 18143082815497)) (node (lf 35737953542185) (lf 1135026961187029032) (lf 35737953542185) (lf 35737953542185)) (node (lf 106994141370981130044981282) (lf 76972189450252) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007711) (lf 909801897425715208) (lf 1007711) (lf 1007711))) (node (node (lf 6241624085) (lf 1080966176089964602) (lf 1044950574216921138) (lf 6241624085)) (node (lf 1630403) (lf 9298023803242437673012) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 945860936114782244) (lf 16040960235) (lf 16040960235)) (node (lf 3490065) (lf 1044936278015410188) (lf 3490065) (lf 3490065))) (node (node (lf 88859811120682653817520134) (lf 963849490866176016) (lf 1044943978355015748) (lf 88859811120682653817520134)) (node (lf 12322920488879339913230) (lf 9150593969139103825978) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2105585) (lf 990899676537126980) (lf 2105585) (lf 2105585)) (node (lf 3260741) (lf 945849385739436052) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740205138888510980100) (lf 3228021) (lf 945846087204700196) (lf 9740205138888510980100)) (node (lf 64325524299827) (lf 1135006070465789992) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410684874907) (lf 8855401038958056620110) (lf 120410684874907) (lf 120410684874907)) (node (lf 1121531563521933496) (lf 738665109706276872) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1812111379) (lf 136350381572136) (lf 9002812842170206535722) (lf 1812111379)) (node (lf 1531963) (lf 9150404811357684154414) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 945860934504169484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958079) (lf 738667307118788620) (lf 1958079) (lf 1958079))) (node (node (lf 1269911) (lf 10939367496) (lf 1044942878038065208) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 8855401024664405458996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429734148749317144652) (lf 891803992060379174) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3522847) (lf 8117450174931155845132) (lf 3522847) (lf 3522847))) (node (node (lf 32438747488267) (lf 8264952072126085890064) (lf 1099005865581510724) (lf 32438747488267)) (node (lf 131956429406352) (lf 1080969471202000960) (lf 131956429406352) (lf 131956429406352)) (node (lf 16309182643) (lf 1098987168514957382) (lf 16309182643) (lf 16309182643)) (node (lf 3293515) (lf 909828284765110292) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 1062950674377408532) (lf 155653)) (node (lf 12550791339) (lf 8264961079325340647440) (lf 127556637098054) (lf 12550791339)) (node (lf 12470512453668972421186) (lf 8855401031261475225664) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250681444) (lf 127556905418815) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731907719) (lf 3408249) (lf 1098968476816998436) (lf 9731907719)) (node (lf 33538930286613) (lf 1080963973643681832) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029675162) (lf 9150566962934502342742) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 1044925282630533128) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570256915) (lf 837765199141748782) (lf 127554757820458) (lf 5570256915)) (node (lf 94905178124558541550600218) (lf 8265006131814288850990) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564549) (lf 990868890211549196) (lf 7852564549) (lf 7852564549)) (node (lf 8658067553) (lf 882782497342128140) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564823) (lf 123158389325896) (lf 8707773031077955321912) (lf 1564823)) (node (lf 1035945575865442498) (lf 9150593965840568942644) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175177963) (lf 1062940778773078054) (lf 16175177963) (lf 16175177963)) (node (lf 3309861) (lf 7748524300655548481548) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3539287) (lf 127556502716436) (lf 1204363)) (node (lf 1433647) (lf 927820693310603280) (lf 127557442404434) (lf 1433647)) (node (lf 16376283332) (lf 123151745384520) (lf 16376283332) (lf 16376283332)) (node (lf 16980549861) (lf 129755190755416) (lf 16980549861) (lf 16980549861))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 1044950573277397028) (lf 7453250302387237781643)) (node (lf 1098979476296319140) (lf 1080969471201902632) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16980353243) (lf 105012487421960) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558077) (lf 7453286321284087955464) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14429642899) (lf 819754099167117364) (lf 8707691962986127622194) (lf 14429642899)) (node (lf 4362575925) (lf 9150593962542034059310) (lf 4362575925) (lf 4362575925)) (node (lf 7986798631) (lf 107764957872148) (lf 7986798631) (lf 7986798631)) (node (lf 17248952513) (lf 1044925282898968588) (lf 17248952513) (lf 17248952513))) (node (node (lf 303139) (lf 1135020368882270286) (lf 107758045659196) (lf 303139)) (node (lf 99740291233317385855918146) (lf 1008906378532192310) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194343) (lf 990896933328093234) (lf 16175194343) (lf 16175194343)) (node (lf 3522863) (lf 1044956069225005068) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 1099008059235991572) (lf 9463472261)) (node (lf 1581201) (lf 8855401004873196158992) (lf 1581201) (lf 1581201)) (node (lf 1108007568553853078) (lf 1080987063388209224) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130775) (lf 6567671468958578475016) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956875) (lf 878307490117713936) (lf 801731999043043366) (lf 9731956875)) (node (lf 9076653869361651925158) (lf 136347495530536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450662432) (lf 945860934235734024) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1153060609606975724) (lf 127552476119048) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550627475) (lf 107214598144054) (lf 891810588660383794) (lf 12550627475)) (node (lf 11806492703664705601568) (lf 8855274923874838855732) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1117024664621465828) (lf 860280998322323492) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293449) (lf 801717705391882252) (lf 3293449) (lf 3293449))) (node (node (lf 1026919682161262724) (lf 1117015865977405536) (lf 120952453791804) (lf 1026919682161262724)) (node (lf 59929625468997) (lf 102259682246714) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507192107241) (lf 6376063036) (lf 132507192107241) (lf 132507192107241)) (node (lf 3350935) (lf 801731996492808212) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3260781) (lf 8707664933691781955620) (lf 13355786375)) (node (lf 8929061901273753084066) (lf 1135002771930857512) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 50033349713947) (lf 1008926169741606988) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872528070710125068344) (lf 909801896485748744) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 9731956877) (lf 105564055535656) (lf 9002902911963730853926) (lf 9731956877)) (node (lf 106115288719541) (lf 1135039055815114792) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876131) (lf 860280996711710732) (lf 1876131) (lf 1876131)) (node (lf 2105595) (lf 945830694444744712) (lf 2105595) (lf 2105595))) (node (node (lf 10478164998020239933452) (lf 107215269232704) (lf 1044956071775141938) (lf 10478164998020239933452)) (node (lf 11953832472922519257092) (lf 1008905279020531764) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040943787) (lf 127556167958564) (lf 16040943787) (lf 16040943787)) (node (lf 3277077) (lf 909804095509331980) (lf 3277077) (lf 3277077))) (node (node (lf 1035923583015338118) (lf 6641611572038928285712) (lf 1044946177378304068) (lf 1035923583015338118)) (node (lf 13893165199) (lf 927847081589669952) (lf 13893165199) (lf 13893165199)) (node (lf 7852679219) (lf 1098986074036666436) (lf 7852679219) (lf 7852679219)) (node (lf 3227975) (lf 882803388063301652) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155655) (lf 3440975) (lf 111055640952852) (lf 155655)) (node (lf 15772115115) (lf 837748700628860944) (lf 1062977068696698950) (lf 15772115115)) (node (lf 14698602707) (lf 8855419045659984740416) (lf 14698602707) (lf 14698602707)) (node (lf 13724936103172250566708) (lf 1098989367538212938) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 2885787659) (lf 3506553) (lf 1044942876695887908) (lf 2885787659)) (node (lf 64325255864341) (lf 102259413696552) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057755) (lf 9150666042126304673878) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599019) (lf 747672310840082440) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013756563) (lf 95668450983982) (lf 1044943976610185258) (lf 12013756563)) (node (lf 138001260044443) (lf 95662612480046) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443580645) (lf 1062954524816015372) (lf 16443580645) (lf 16443580645)) (node (lf 8658034753) (lf 76971719688204) (lf 8658034753) (lf 8658034753))) (node (node (lf 270353) (lf 113262784528460) (lf 990893079266000952) (lf 270353)) (node (lf 48933166964805) (lf 9298276004821570879540) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980517101) (lf 882798991828877354) (lf 16980517101) (lf 16980517101)) (node (lf 3424553) (lf 7748542315054057996300) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7158066364012550996100) (lf 3293529) (lf 1098987168514752532) (lf 7158066364012550996100)) (node (lf 11142328850567594852366) (lf 1080943082922901520) (lf 127558113525848) (lf 11142328850567594852366)) (node (lf 65426915254355) (lf 963883575726948424) (lf 65426915254355) (lf 65426915254355)) (node (lf 9298276040563618513076) (lf 127558113525823) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5167521805) (lf 3506559) (lf 1044956070835617828) (lf 5167521805)) (node (lf 31339772796967) (lf 113254932742184) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 738665112055087112) (lf 778331) (lf 778331)) (node (lf 68726792364093) (lf 8707664918298619166728) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12416458889) (lf 98961147322420) (lf 909824986230259762) (lf 12416458889)) (node (lf 11658900736126696767540) (lf 6863008549512073887796) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16577798375) (lf 111063492804628) (lf 16577798375) (lf 16577798375)) (node (lf 3187075) (lf 6567806579146423091212) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 1080981571400237142) (lf 1098986069003108412) (lf 1351843)) (node (lf 99740291233317385788735498) (lf 9150666024534118629430) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 101161445589048) (lf 16040943791) (lf 16040943791)) (node (lf 3326259) (lf 9003074034455920082956) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 6567806592340562624548) (lf 13221601413)) (node (lf 1466419) (lf 8855419019271705673744) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 1135039055815114824) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781975) (lf 7748263089678137262088) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706443) (lf 927848735286345744) (lf 9002839861568947552294) (lf 13892706443)) (node (lf 1515577) (lf 1135020364117164072) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 127552476143624) (lf 843877) (lf 843877)) (node (lf 1153060609204256988) (lf 882780299661443080) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14698373275) (lf 864793393975787578) (lf 7748542335944778924082) (lf 14698373275)) (node (lf 1153027620231119008) (lf 864790089602433076) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136355549880548) (lf 90166329311268) (lf 136355549880548) (lf 136355549880548)) (node (lf 3260685) (lf 9002812825677532119052) (lf 3260685) (lf 3260685))) (node (node (lf 30239321546759) (lf 1135043458626453624) (lf 127558113525820) (lf 30239321546759)) (node (lf 12249052438445024641036) (lf 1135009369000837178) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175177961) (lf 15570034748) (lf 16175177961) (lf 16175177961)) (node (lf 3473729) (lf 891803990382395412) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355901063) (lf 3408241) (lf 828752497295687716) (lf 13355901063)) (node (lf 1482805) (lf 98960878764072) (lf 1482805) (lf 1482805)) (node (lf 121510733439179) (lf 1080987063388209228) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283625) (lf 127552475791368) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9731940489) (lf 119857706909736) (lf 1098969576328855590) (lf 9731940489)) (node (lf 136902151184567) (lf 810743595270570030) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892515) (lf 105012756185100) (lf 1892515) (lf 1892515)) (node (lf 2105535) (lf 1062924286098604040) (lf 2105535) (lf 2105535))) (node (node (lf 188431) (lf 1008911880586788928) (lf 9003074055346641010738) (lf 188431)) (node (lf 15369543813) (lf 981883680853688372) (lf 15369543813) (lf 15369543813)) (node (lf 9224444023324234301610) (lf 1098983323445657636) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391773) (lf 127552744554508) (lf 3391773) (lf 3391773))) (node (node (lf 22542605918217) (lf 9297942718657935556624) (lf 8707809066472044118084) (lf 22542605918217)) (node (lf 16175079631) (lf 1080969471201968192) (lf 16175079631) (lf 16175079631)) (node (lf 16846332147) (lf 108864469663814) (lf 16846332147) (lf 16846332147)) (node (lf 3424585) (lf 97862440861716) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 15569747988) (lf 1138821)) (node (lf 1400973) (lf 864770298393133072) (lf 8707809069770579001418) (lf 1400973)) (node (lf 8929206034056095482002) (lf 9150593972437638709312) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576181) (lf 127557443248210) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10403029131) (lf 3375485) (lf 7748524313849688014884) (lf 10403029131)) (node (lf 64324987297813) (lf 1116994970222805032) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369947) (lf 9150593986731289870426) (lf 8389369947) (lf 8389369947)) (node (lf 16846315707) (lf 7231889363602151653384) (lf 16846315707) (lf 16846315707))) (node (node (lf 1243022085866012676) (lf 981880387217866798) (lf 127554758049834) (lf 1243022085866012676)) (node (lf 1126004372998013082) (lf 1080959575597318190) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906676933) (lf 105014366601236) (lf 15906676933) (lf 15906676933)) (node (lf 17249050873) (lf 6789140486433576091660) (lf 17249050873) (lf 17249050873))) (node (node (lf 6509830161) (lf 123156241842252) (lf 1044956072177795128) (lf 6509830161)) (node (lf 1477220814650114056) (lf 8855301946572114755638) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7584211051) (lf 97860763222066) (lf 7584211051) (lf 7584211051)) (node (lf 3162411) (lf 8707773006888699510796) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 127557442355220) (lf 2483101701)) (node (lf 16040452267) (lf 981863889644388368) (lf 1062977070173093980) (lf 16040452267)) (node (lf 103367511432038389123694614) (lf 1135020364117164104) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147479) (lf 1098999263142862940) (lf 8121147479) (lf 8121147479))) (node (node (lf 79174300680324) (lf 123156241842243) (lf 9003074047650059616292) (lf 79174300680324)) (node (lf 93696104730989123407757334) (lf 131948912115752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 828737104602660872) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672121417788) (lf 1044936277746974728) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12349259912) (lf 1080962877555081268) (lf 1098976173398392882) (lf 12349259912)) (node (lf 516143) (lf 8855256909476329340980) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 6376062996) (lf 16040911015) (lf 16040911015)) (node (lf 3260675) (lf 1044928581433901068) (lf 3260675) (lf 3260675))) (node (node (lf 1351717) (lf 1008926174237950042) (lf 1062958370958917692) (lf 1351717)) (node (lf 1053955576127045770) (lf 864793388137316410) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8855513644349823500462) (lf 127556168122424) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277113) (lf 882795691481792532) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1543577607) (lf 3162467) (lf 801730897652367396) (lf 1543577607)) (node (lf 92484965266054652776169490) (lf 9298239956233342550032) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1549304248956297302) (lf 1008919572671742028) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2039929) (lf 9002641686692668473352) (lf 2039929) (lf 2039929))) (node (node (lf 7600842263877932630150) (lf 1008913528579162128) (lf 127554489384998) (lf 7600842263877932630150)) (node (lf 35737953558569) (lf 1008926169741606952) (lf 35737953558569) (lf 35737953558569)) (node (lf 942183) (lf 1098983321566609416) (lf 942183) (lf 942183)) (node (lf 1056863) (lf 891787498916200456) (lf 1056863) (lf 1056863))) (node (node (lf 4093911053) (lf 963877535123947578) (lf 9002920932959310135346) (lf 4093911053)) (node (lf 614467) (lf 8265006135112823734324) (lf 614467) (lf 614467)) (node (lf 7449960523) (lf 891802892548751396) (lf 7449960523) (lf 7449960523)) (node (lf 3408145) (lf 7748461250260765179916) (lf 3408145) (lf 3408145))) (node (node (lf 56628003266567) (lf 864770297587630096) (lf 134155988795452) (lf 56628003266567)) (node (lf 61028197556295) (lf 1135009369000869946) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974509) (lf 945863686705791044) (lf 1974509) (lf 1974509)) (node (lf 3178821) (lf 828755793682972692) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541129293831) (lf 3506545) (lf 9002839860469435924516) (lf 22541129293831)) (node (lf 64325255864371) (lf 1008905279020367912) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733373595) (lf 1135039055815114828) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315284712) (lf 6272631650169745866760) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1319057) (lf 123158389325864) (lf 801734196187250730) (lf 1319057)) (node (lf 16711622837) (lf 8855247898978539700270) (lf 16711622837) (lf 16711622837)) (node (lf 1990851) (lf 891789698409218060) (lf 1990851) (lf 1990851)) (node (lf 2023663) (lf 1062977064535949320) (lf 2023663) (lf 2023663))) (node (node (lf 1319063) (lf 1116998271643877440) (lf 1098979471933276216) (lf 1319063)) (node (lf 56630687883271) (lf 1135006070465986612) (lf 56630687883271) (lf 56630687883271)) (node (lf 68727060930661) (lf 105014501015590) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359007) (lf 7453367388276404027404) (lf 3359007) (lf 3359007))) (node (node (lf 1333096278779019272) (lf 810727102864588816) (lf 1044956072983101508) (lf 1333096278779019272)) (node (lf 16107962574) (lf 963875879145537600) (lf 16107962574) (lf 16107962574)) (node (lf 16577880243) (lf 127556637941830) (lf 16577880243) (lf 16577880243)) (node (lf 3195211) (lf 101159096746004) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138823) (lf 3293523) (lf 909834881834975252) (lf 1138823)) (node (lf 1941669) (lf 8855301925681393827856) (lf 8707854105766852788298) (lf 1941669)) (node (lf 16443482309) (lf 9298276011418640646208) (lf 16443482309) (lf 16443482309)) (node (lf 139104933028021) (lf 1098993765584724050) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13624270987) (lf 3473789) (lf 909817290588504100) (lf 13624270987)) (node (lf 134702591025317) (lf 927847081589604392) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389369933) (lf 9298276029010826690656) (lf 8389369933) (lf 8389369933)) (node (lf 9298289549712696230074) (lf 8707628889501600137224) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237139) (lf 1080959579020197934) (lf 1099005863836680234) (lf 1237139)) (node (lf 68723839311931) (lf 1135002771931103278) (lf 68723839311931) (lf 68723839311931)) (node (lf 9003074085041038983332) (lf 105015306240020) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249018097) (lf 7453223273088327909388) (lf 17249018097) (lf 17249018097))) (node (node (lf 1843361) (lf 136352529055820) (lf 9003074058645175894072) (lf 1843361)) (node (lf 50033081294923) (lf 981884780365283382) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449927759) (lf 882803389875388466) (lf 7449927759) (lf 7449927759)) (node (lf 3359023) (lf 990868890010189836) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630618117) (lf 3178845) (lf 134148203937812) (lf 4630618117)) (node (lf 8781505959233624260750) (lf 8265069165716397735952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116066455) (lf 1008926169741606984) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 134155988795487) (lf 7986798647) (lf 7986798647))) (node (node (lf 3154255887) (lf 819744752043212816) (lf 1044928583178731558) (lf 3154255887)) (node (lf 101717107859607) (lf 117653516156968) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450695256) (lf 882780300131205128) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 141304224719085) (lf 909801896486076424) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221203) (lf 1135014320561684532) (lf 8707746006181656166450) (lf 221203)) (node (lf 1564847) (lf 837768491569725492) (lf 1564847) (lf 1564847)) (node (lf 9076870068535266164902) (lf 129755190755348) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326211) (lf 7231925394598193938444) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414891845003001860) (lf 1135026965952036954) (lf 1062960569982206012) (lf 88255274414891845003001860)) (node (lf 42336231399437) (lf 8265006138411358617658) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317723713644) (lf 108858027065404) (lf 202317723713644) (lf 202317723713644)) (node (lf 3473723) (lf 990882084149297172) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79187223900077411688054791) (lf 3342691) (lf 7748434241857140441124) (lf 79187223900077411688054791)) (node (lf 133602945179827) (lf 95662343831592) (lf 133602945179827) (lf 133602945179827)) (node (lf 51133398278219) (lf 1008923970718318668) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515448) (lf 828737101985120264) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1224988445433233416) (lf 1135014318145765392) (lf 1044942876830105638) (lf 1224988445433233416)) (node (lf 66524816023605) (lf 1080987063388209192) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892581) (lf 860277698176778252) (lf 1892581) (lf 1892581)) (node (lf 974959) (lf 8117477194329896861704) (lf 974959) (lf 974959))) (node (node (lf 6241624077) (lf 107215269199936) (lf 9002956961756329164850) (lf 6241624077)) (node (lf 1663171) (lf 98961147363380) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 945846088077295652) (lf 16846266603) (lf 16846266603)) (node (lf 3522833) (lf 8707691942095406694412) (lf 3522833) (lf 3522833))) (node (node (lf 127005338427527) (lf 1008885487810969616) (lf 8707755023276515573828) (lf 127005338427527)) (node (lf 13893198023) (lf 9298167921729048674362) (lf 13893198023) (lf 13893198023)) (node (lf 1990771) (lf 127556502716479) (lf 1990771) (lf 1990771)) (node (lf 3293509) (lf 127554757672980) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79791760605864921497911300) (lf 3277173) (lf 90165859549220) (lf 79791760605864921497911300)) (node (lf 29140480991253) (lf 864791188308672552) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003407855771) (lf 9298122896727891165262) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153058410315186360) (lf 7231862342004387381256) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3422724115) (lf 136352529055784) (lf 828755793951522858) (lf 3422724115)) (node (lf 33539064487979) (lf 7084387489496965791790) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 945832893937762316) (lf 1876069) (lf 1876069)) (node (lf 9445859000902036996286) (lf 765688905285664780) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269903) (lf 13086851144) (lf 8707746009480191049784) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 9150548929844295155764) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429788193594314408012) (lf 945860936248999974) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3178789) (lf 1044942875085275148) (lf 3178789) (lf 3178789))) (node (node (lf 58827831894059) (lf 8855247882485865283600) (lf 9003074065242245660740) (lf 58827831894059)) (node (lf 131956429406352) (lf 1116998268757835840) (lf 131956429406352) (lf 131956429406352)) (node (lf 9224480056519836713138) (lf 945866978798223434) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342667) (lf 945857082320945172) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 286725) (lf 3539277) (lf 1098979471933243412) (lf 286725)) (node (lf 11745452171) (lf 9150404794865009737744) (lf 1062958370959065158) (lf 11745452171)) (node (lf 12470404365078690807826) (lf 9150548936441364922432) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936103172250681396) (lf 127556906377290) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9731907717) (lf 3424633) (lf 7453367401470543560740) (lf 9731907717)) (node (lf 64325524332597) (lf 1116992771199516712) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956933029609626) (lf 9298140915524447191126) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255332411) (lf 8707601867903835865096) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570453523) (lf 864786796906020910) (lf 1098971775351881770) (lf 5570453523)) (node (lf 102816351084699) (lf 8855301942174068244526) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 127552744579084) (lf 7852564517) (lf 7852564517)) (node (lf 8658067521) (lf 891789696731086860) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564815) (lf 131954482479176) (lf 945857082723811384) (lf 1564815)) (node (lf 963883583311200390) (lf 9298167918430513791028) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16980484331) (lf 1098983323579875366) (lf 16980484331) (lf 16980484331)) (node (lf 3326245) (lf 1044943974596919308) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335435) (lf 3178841) (lf 1062957271447273492) (lf 1335435)) (node (lf 25841409253391) (lf 963849490866438160) (lf 1044956073922625618) (lf 25841409253391)) (node (lf 16376365252) (lf 131948912148552) (lf 16376365252) (lf 16376365252)) (node (lf 139104664461493) (lf 129749620613208) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1155085) (lf 3408255) (lf 127554355396644) (lf 1155085)) (node (lf 134152566751396) (lf 1116998268757737512) (lf 134152566751396) (lf 134152566751396)) (node (lf 16980386013) (lf 74773166194696) (lf 16980386013) (lf 16980386013)) (node (lf 70926889492573) (lf 7748434226463977652232) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14429642887) (lf 837768497676632116) (lf 9002839868166017318962) (lf 14429642887)) (node (lf 68723839311925) (lf 9150666020136072118318) (lf 68723839311925) (lf 68723839311925)) (node (lf 6912794663) (lf 107758515421204) (lf 6912794663) (lf 6912794663)) (node (lf 17248821441) (lf 8707601870102859120652) (lf 17248821441) (lf 17248821441))) (node (node (lf 319523) (lf 981902379597906006) (lf 990899676335603772) (lf 319523)) (node (lf 99739700883462732043010058) (lf 1116992771199696950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194319) (lf 127556168073266) (lf 16175194319) (lf 16175194319)) (node (lf 3162419) (lf 8707854071681992327180) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 747687702123823140) (lf 11074084997)) (node (lf 1974465) (lf 9150548910053085855760) (lf 1974465) (lf 1974465)) (node (lf 9076798001593970114710) (lf 1117015860944044104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 630578718649188360) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745239183) (lf 107212047974416) (lf 9002812839971183280166) (lf 11745239183)) (node (lf 9076653869361651925142) (lf 138546787221544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17248821469) (lf 945830694914506760) (lf 17248821469) (lf 17248821469)) (node (lf 1153060609606975708) (lf 1062924286098374664) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111123) (lf 963877534855512118) (lf 8117459203021131530290) (lf 14698111123)) (node (lf 11806492703664705568800) (lf 9150422829054728552500) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 131957033582820) (lf 765702102982148132) (lf 131957033582820) (lf 131957033582820)) (node (lf 3326217) (lf 8117369110137863028748) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 1135030264486920288) (lf 15569977404) (lf 1368103)) (node (lf 51132458639373) (lf 1008908577555415098) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194349) (lf 120952655151164) (lf 16175194349) (lf 16175194349)) (node (lf 3375425) (lf 828753594659684372) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3342701) (lf 9002812838871671652388) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 819754091852234792) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104575551798932480008470554) (lf 1080983764853276748) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905775554793) (lf 945830694041583624) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731956873) (lf 107215269134376) (lf 945847187119161382) (lf 9731956873)) (node (lf 12416639157) (lf 1135043453861691432) (lf 12416639157) (lf 12416639157)) (node (lf 1925351) (lf 765688908842614796) (lf 1925351) (lf 1925351)) (node (lf 2105591) (lf 1044950571398348808) (lf 2105591) (lf 2105591))) (node (node (lf 270351) (lf 927848738507571264) (lf 9003001997752602951730) (lf 270351)) (node (lf 97926681079912863791333380) (lf 1080962874132201524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16846250187) (lf 127554355453988) (lf 16846250187) (lf 16846250187)) (node (lf 3293461) (lf 945832893065166860) (lf 3293461) (lf 3293461))) (node (node (lf 1035927981061849222) (lf 783705504831881232) (lf 8707773037675025088580) (lf 1035927981061849222)) (node (lf 131405532717255) (lf 963875879145504832) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896947) (lf 1098986069003329604) (lf 7986896947) (lf 7986896947)) (node (lf 3260743) (lf 891810587452260372) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3457359) (lf 115454224334868) (lf 155659)) (node (lf 102816082649227) (lf 8264979093723850162192) (lf 1099005865715728454) (lf 102816082649227)) (node (lf 16309215443) (lf 9150566950839874437184) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028083) (lf 115461539430482) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5033271307) (lf 3539321) (lf 8707745998485074772004) (lf 5033271307)) (node (lf 33538661720085) (lf 102259682132008) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510321755) (lf 9298239994716249522262) (lf 6510321755) (lf 6510321755)) (node (lf 16980599003) (lf 1044926382142177288) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161240211) (lf 107214061273134) (lf 1044946175633473578) (lf 14161240211)) (node (lf 855786745484361882) (lf 927837185985019950) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15638241477) (lf 1062926485121916940) (lf 15638241477) (lf 15638241477)) (node (lf 8657969249) (lf 127552744226828) (lf 8657969249) (lf 8657969249))) (node (node (lf 532513) (lf 117658683621452) (lf 127555697573944) (lf 532513)) (node (lf 40136939708425) (lf 864791188845625398) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980484325) (lf 105014769680426) (lf 16980484325) (lf 16980484325)) (node (lf 3457321) (lf 909804096448970764) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1089541) (lf 3342681) (lf 127556905418772) (lf 1089541)) (node (lf 11142328850567594819598) (lf 1116971880478736400) (lf 129757942218840) (lf 11142328850567594819598)) (node (lf 48934106587159) (lf 981897974504865864) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023543) (lf 127558114336860) (lf 2023543) (lf 2023543))) (node (node (lf 9887797105876965343236) (lf 3539327) (lf 9003001990056021557284) (lf 9887797105876965343236)) (node (lf 31339772796951) (lf 117653516124200) (lf 31339772796951) (lf 31339772796951)) (node (lf 778327) (lf 747672311309844488) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419804) (lf 9002812823478508863496) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 101165808402568) (lf 107214463926324) (lf 97862440943666) (lf 101165808402568)) (node (lf 532543) (lf 7084369478396991160372) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 111057050353684) (lf 15638257863) (lf 15638257863)) (node (lf 3195139) (lf 765688906493804556) (lf 3195139) (lf 3195139))) (node (node (lf 1368227) (lf 1117010368419266646) (lf 909835981346619452) (lf 1368227)) (node (lf 129207314800843) (lf 9298239977124063477814) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 882810542673657912) (lf 16040911055) (lf 16040911055)) (node (lf 3359031) (lf 801730896981164052) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 765702100633337892) (lf 13221798021)) (node (lf 32439284441139) (lf 9150593946049359642640) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769417) (lf 1135043453861691464) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781943) (lf 8117197971152999383048) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222791) (lf 963877532305375248) (lf 882796790993616934) (lf 11745222791)) (node (lf 35737953558581) (lf 1008923970718318632) (lf 35737953558581) (lf 35737953558581)) (node (lf 876645) (lf 127556167729160) (lf 876645) (lf 876645)) (node (lf 1056891) (lf 1044942874816839688) (lf 1056891) (lf 1056891))) (node (node (lf 981886983751221386) (lf 878307492936286266) (lf 909824987169898546) (lf 981886983751221386)) (node (lf 1597507) (lf 7600923348458071916596) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 882810541331480612) (lf 1925227) (lf 1925227)) (node (lf 3293453) (lf 828739301277106188) (lf 3293453) (lf 3293453))) (node (node (lf 56628540153895) (lf 810727101253877776) (lf 1062970465587003452) (lf 56628540153895)) (node (lf 12249124504285601153036) (lf 1008908577555447866) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175177961) (lf 134148203995196) (lf 16175177961) (lf 16175177961)) (node (lf 3506497) (lf 91265370996756) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 3441009) (lf 8117396144929766834212) (lf 13356032135)) (node (lf 33538930286643) (lf 98961147199528) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003542139091) (lf 1117015860944044108) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956283577) (lf 1062924286098046984) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10805715085) (lf 123151745089571) (lf 1044956070969835558) (lf 10805715085)) (node (lf 16711622839) (lf 810743595539005486) (lf 16711622839) (lf 16711622839)) (node (lf 1990891) (lf 76972189777932) (lf 1990891) (lf 1990891)) (node (lf 2056439) (lf 1098953083654438920) (lf 2056439) (lf 2056439))) (node (node (lf 778255) (lf 1008913531800387648) (lf 101160975827000) (lf 778255)) (node (lf 125357547602052) (lf 1008905279020564532) (lf 125357547602052) (lf 125357547602052)) (node (lf 1941613) (lf 1098968476817285156) (lf 1941613) (lf 1941613)) (node (lf 3473693) (lf 1062926485121630220) (lf 3473693) (lf 3473693))) (node (node (lf 31338833174537) (lf 6715425569931664982032) (lf 127556502880324) (lf 31338833174537)) (node (lf 15101190289) (lf 1116998268757803072) (lf 15101190289) (lf 15101190289)) (node (lf 16443662547) (lf 108858027212870) (lf 16443662547) (lf 16443662547)) (node (lf 3457353) (lf 127555294609428) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204357) (lf 3195219) (lf 129749620326420) (lf 1204357)) (node (lf 1941675) (lf 7896071233846752313360) (lf 127556905533514) (lf 1941675)) (node (lf 14832787653) (lf 9298167925027583557696) (lf 14832787653) (lf 14832787653)) (node (lf 16443662517) (lf 127557442461778) (lf 16443662517) (lf 16443662517))) (node (node (lf 11476770955) (lf 3391869) (lf 1044943976207532068) (lf 11476770955)) (node (lf 101716973740197) (lf 1135009369000722472) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725987057741) (lf 9298167939321234718810) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846250203) (lf 7305676339897124077576) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 981891932828155950) (lf 1044956071238271018) (lf 1237015)) (node (lf 9224227823600260169882) (lf 1135002771931070510) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547845) (lf 90166329114644) (lf 16443547845) (lf 16443547845)) (node (lf 17249050865) (lf 738667308729532428) (lf 17249050865) (lf 17249050865))) (node (node (lf 6510092321) (lf 123158389325900) (lf 9003002001051137835064) (lf 6510092321)) (node (lf 1477229061188665352) (lf 9150449851752004452406) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 7584211047) (lf 105015306321970) (lf 7584211047) (lf 7584211047)) (node (lf 3244331) (lf 9002920912068589207564) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 120952453791764) (lf 4630585349)) (node (lf 11745419407) (lf 1008885487811264528) (lf 1099005867192123484) (lf 11745419407)) (node (lf 135804116164807) (lf 981902372551442504) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147447) (lf 129757942898796) (lf 8121147447) (lf 8121147447))) (node (node (lf 1171471) (lf 89619861667856) (lf 6567806593440074252326) (lf 1171471)) (node (lf 101717107957927) (lf 136347495497768) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 105012487749640) (lf 1827031) (lf 1827031)) (node (lf 114852675792886373586534460) (lf 9002839845076273135624) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 101165808402568) (lf 1116991674574110772) (lf 7305793456577180106802) (lf 101165808402568)) (node (lf 1581247) (lf 9150404814656219037748) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 120952655151124) (lf 16577781959) (lf 16577781959)) (node (lf 3285391) (lf 8707628891700623392780) (lf 3285391) (lf 3285391))) (node (node (lf 10773132748219717271556) (lf 1008926176385433690) (lf 945866977925742652) (lf 10773132748219717271556)) (node (lf 1053962173196812426) (lf 7600923351756606799930) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974385) (lf 1098983324787834936) (lf 1974385) (lf 1974385)) (node (lf 3359035) (lf 891802890870751252) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 3228003) (lf 7231925407792333471780) (lf 2617319431)) (node (lf 92487031301390908245950482) (lf 9298275985030361579536) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1549304248486510664) (lf 1117005965339246668) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 70926621122649) (lf 738665108095533064) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1187857) (lf 1080953530431176720) (lf 1062940778772791334) (lf 1187857)) (node (lf 66524816023607) (lf 1080983764853276712) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 1098953083654496264) (lf 942187) (lf 942187)) (node (lf 1007735) (lf 1044943974328483848) (lf 1007735) (lf 1007735))) (node (node (lf 4093812749) (lf 1008908582051905594) (lf 945853784188928050) (lf 4093812749)) (node (lf 680003) (lf 8855301945472603127860) (lf 680003) (lf 680003)) (node (lf 8255266891) (lf 909832139095752740) (lf 8255266891) (lf 8255266891)) (node (lf 3440913) (lf 828739303156154380) (lf 3440913) (lf 3440913))) (node (node (lf 56628540137479) (lf 79169669365776) (lf 1099008059235991612) (lf 56628540137479)) (node (lf 12322920488879339946054) (lf 9298086856935755857978) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17248952553) (lf 945863680263340100) (lf 17248952553) (lf 17248952553)) (node (lf 3195205) (lf 93462515236884) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40134926016521) (lf 3539313) (lf 882795691481989156) (lf 40134926016521)) (node (lf 33538661834789) (lf 1080962874132037672) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003542139035) (lf 1135043453861691468) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302812360888) (lf 6567779555349635563528) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1204243) (lf 131952334995496) (lf 7453286339975785627690) (lf 1204243)) (node (lf 16711688377) (lf 9150395804158429397038) (lf 16711688377) (lf 16711688377)) (node (lf 1990819) (lf 909832137485139980) (lf 1990819) (lf 1990819)) (node (lf 2023615) (lf 1099005861554978824) (lf 2023615) (lf 2023615))) (node (node (lf 1319055) (lf 1116999922857476160) (lf 7453367412465659838520) (lf 1319055)) (node (lf 98531217821735768226848834) (lf 9150512901047276126260) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68727060930637) (lf 882810541465698342) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408159) (lf 7748515293456293724172) (lf 3408159) (lf 3408159))) (node (node (lf 1333096278779002888) (lf 7896017190651223769104) (lf 8707854102468317904964) (lf 1333096278779002888)) (node (lf 15034073232) (lf 981890277923455040) (lf 15034073232) (lf 15034073232)) (node (lf 16846315731) (lf 127556637155398) (lf 16846315731) (lf 16846315731)) (node (lf 3244363) (lf 882806686598234132) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 3342675) (lf 945863679390810132) (lf 1204359)) (node (lf 1941645) (lf 9150449830861283524624) (lf 1062977068965134410) (lf 1941645)) (node (lf 134155184259268) (lf 113254932774984) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712114405) (lf 120959097602136) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476885643) (lf 3506557) (lf 8117477209723059650596) (lf 11476885643)) (node (lf 101167217918116) (lf 963875879145439272) (lf 101167217918116) (lf 101167217918116)) (node (lf 12839492374438441861196) (lf 9298276037806919712880) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2072701) (lf 801715504489578504) (lf 2072701) (lf 2072701))) (node (node (lf 1237127) (lf 1116988376039227438) (lf 9003074050948594499626) (lf 1237127)) (node (lf 4094124085) (lf 9150548926545760272430) (lf 4094124085) (lf 4094124085)) (node (lf 1892455) (lf 4228349972) (lf 1892455) (lf 1892455)) (node (lf 17249018081) (lf 7748371178268217606156) (lf 17249018081) (lf 17249018081))) (node (node (lf 15100813457) (lf 138551552344140) (lf 891820483057057852) (lf 15100813457)) (node (lf 58829979623499) (lf 1008906378532159542) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449927727) (lf 945860937054306354) (lf 7449927727) (lf 7449927727)) (node (lf 3440943) (lf 127552744783884) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2483200005) (lf 3244381) (lf 127558113525780) (lf 2483200005)) (node (lf 1581231) (lf 9298086833846011674640) (lf 1581231) (lf 1581231)) (node (lf 1108007568553951430) (lf 1080983764853276744) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986667575) (lf 1099008059235991647) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 878301992559493136) (lf 801731997163995174) (lf 5301739535)) (node (lf 135802102669479) (lf 119852807847976) (lf 135802102669479) (lf 135802102669479)) (node (lf 12986944728738600517664) (lf 891817738707189768) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 141304224653533) (lf 945830694041911304) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 483355) (lf 837769597188259894) (lf 9002893911361545863218) (lf 483355)) (node (lf 1581121) (lf 837768491838160948) (lf 1581121) (lf 1581121)) (node (lf 136905372803303) (lf 129749620613140) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408135) (lf 7305712370893166362636) (lf 3408135) (lf 3408135))) (node (node (lf 10773348927598900822020) (lf 1080987066810892384) (lf 1098989367538040892) (lf 10773348927598900822020)) (node (lf 59929625469003) (lf 8855301948771138011194) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200723052) (lf 111057050353724) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3506491) (lf 127554354970644) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9597689991) (lf 3539303) (lf 801730899531415588) (lf 9597689991)) (node (lf 102816485367955) (lf 95662612267048) (lf 102816485367955) (lf 102816485367955)) (node (lf 67626206978123) (lf 1080981565829988428) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445950812216) (lf 74770817384456) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1224996691971784716) (lf 95668450738216) (lf 8707745999584586399782) (lf 1224996691971784716)) (node (lf 66524279119913) (lf 1117015860944044072) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925349) (lf 738667311078342668) (lf 1925349) (lf 1925349)) (node (lf 909407) (lf 1044946173351772168) (lf 909407) (lf 909407))) (node (node (lf 10478020867438598586380) (lf 105558217064483) (lf 990889780731117618) (lf 10478020867438598586380)) (node (lf 1728707) (lf 927840484519903284) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 105014367027236) (lf 15906726091) (lf 15906726091)) (node (lf 3178773) (lf 9002839847275296391180) (lf 3178773) (lf 3178773))) (node (node (lf 127005875298439) (lf 1080943082922639376) (lf 7748542345840383574084) (lf 127005875298439)) (node (lf 16040714443) (lf 9298239979323086733370) (lf 16040714443) (lf 16040714443)) (node (lf 7986913395) (lf 127556502937668) (lf 7986913395) (lf 7986913395)) (node (lf 3342661) (lf 1098971775351734292) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205152082650513412) (lf 3309941) (lf 990882084149493796) (lf 9740205152082650513412)) (node (lf 64324987412517) (lf 100060390408232) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407790235) (lf 8855419053356566134862) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153058410180968632) (lf 7305649318299359805448) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5570207763) (lf 138549404860456) (lf 1044936280028676138) (lf 5570207763)) (node (lf 32439015923739) (lf 837765193303277614) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852630117) (lf 105012756414476) (lf 7852630117) (lf 7852630117)) (node (lf 2105473) (lf 801717702841499660) (lf 2105473) (lf 2105473))) (node (node (lf 1564827) (lf 113262784528456) (lf 1044943977549709368) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 8265123228703135580212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788191944845590604) (lf 91265841168422) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3195173) (lf 8707745985290935238668) (lf 3195173) (lf 3195173))) (node (node (lf 10994736881380318601250) (lf 9150395787665754980368) (lf 1044946177512521798) (lf 10994736881380318601250)) (node (lf 16107962512) (lf 1135012667535753280) (lf 16107962512) (lf 16107962512)) (node (lf 2007157) (lf 111063492919370) (lf 2007157) (lf 2007157)) (node (lf 3375437) (lf 101160975794196) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p33626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48416153619096221e44488869cd73b1472881571cd9393e9b08e4f02b605747204e4f9cd6055c72753638a6215129b0ce5f1c8e0564761535f87760f247cb531f86a2010408a931f06d14d761af835908494d6e38b858d0d894d6625b917d269a19342225357833a04ca9aac4eb0046079a9a9c4b3033a1c64265431386720c4a9a8c19d09951e6e3e2879aa69f4d2c9a6420f84d600b4107814906294d3603181e6a69714e429a86fca693081418842578356095a9a3c69106252f4e5fe831b17a54ab638b92ac869b1c6c1a64745908a1d129a2c33703360d329a1c0bd0666166c38792cb24db17043ced26d0f394d0605e822e862b0ce418a533f86721a4418a533d8e02180c359533b8b6216b427d5339835202341014fa7a3de0e3c9024f919f224ce47bd83bb1f4d4ce67c8933907723dfa99cc3bf1f233e547c883c51ee94cde37786e50cf94cd60918442a3ef0f041de91f6a66700f41b5533182e605ec098532f83520244101532d8bde10821b5c50106d51cb61e485010aa60d440d4808d007a1cb23eec8450fb94cae0b9817b026d4ca628d804f03894c9e07f803f052a4a1c992d28102291d9e4228766a647175c2e486fca64306cc08f810903ce13a4133531f8fbe1da63e28768a63b139c274869ca2fb14ec8be531b866e1c9c0d0834ca6331c6c36453178e1e166c98ac84d262721cc43885c0a623166c19a80bd04594c3e38186830aee124435a930d8b7e225c44c886ca6171c1c1a1530989561c3c261530789fe00d4952530584363d82957c4ff255d4c0e2818553035202349548201260349a43be52ff8bca03f408a825725fb1e9c3af52fba5b21c5437e52f98cd619cc37e52f7847a027406983b4a5eb024410047a791221e9a979d2f30a0e140c8fe52f3a11e13fc848413989f6183c2c84135826a05d409c52f182221052159c33305654bbe01b836700f64bb63a187d6a5830cbc96052eb806e0d9a974c2b722f94b9e04c83b2a5cb1f1c971c8a50f394b8625584c302c24b7e42492dd91321db296dc123026d4afe31b92bea5b31a3434584fa83cb06bc0f252d781320ed28bec1af22f94b5619b834ca5a7143430d8544a5a305ac06f52cf828211aa966c59b0b814b2e2cd81c9045d4b2604c83b6a58f1a4c2088484a58b12ac0cb92c109864b0e3e7884f90a2213a960c197068d4afe19981c90b3608bc0b682b4a57b1a240a18302a5670ce434c92ad8b461bf28c9c4b506721a6c37e51918c361b1a8c6c5fb0222099a8c3c4db255a15fa8c0c52700b60df28b7c1ed037641b603e8f578efe1d0e44987428e7703b4044473789fa463c288850f0a1a41b48bc919300864acc8b787850e761f743c1873710fa463c287917906a21444836804309fa0dac8c7850d2326143c8bc850b2322144483684fd09c6137c1dd8f57078a46048c683b7253211b42f19186a577011495cc0ed016919fe34886fc8cf719fc373867aa56f218c3c052b58d520f2c2bf52b3a54a45ba958c7e10fa90d8e1a88362a55f1aac2bf52ad90c2224442a52ab8d52182a0dcc1a503714aa60d2803b037d4a9e2a8857aa54b0694951c291037d4a861a8836aa53f154c2bd529d86ce15fc94dc7d910c7220c431529985224a46355860a8f2b4a443ca4f5787760f248c080991ead4a5e39b887d0c151cb610187950e5a1f541b552958ca204a4163529381e602223f9c7f3252322443ea528f8b6e0fe2946c0ff02294a2e3f988910ef94a26282804106d54a1e2838295037d4a16328812908854a0e1ab85e301fe102a940c7830ecb21a43b247498fe622443a4527f8cce19b437e436f809a0dba93ec68f090949e61ae92788b0314c415e806b03cd15f62c084cf0af949ee2a883bf0afd49e62b580a30769497610d925ca4ef1a6418852758a1e1454858527386b20f741b784df07691b3625c85b307d51b2e36586e50d9949c609082e7025d1fa642287e8a4bf497c3ca526f8dc61704451926d914a21aa935c8910fe51f8639687e0a153087c854526991221e52933c6ad0afd001e00380030aa60802926c1230311206e39b881a8fc71f8c926802f24ae00d4019850f1f7d49363f18037006a00cc7da47e384361f8c0178031006a00dc92692568fc700c401b80331e091cc639887e29dfb084c77e47fb8ff61e62932c035006200cc77d52638afe49863f9925f9122218292ec21d1efd496e38185c0a4b3143c92bc35906dd49562ec92538ce2152a928c5d90a8d1fee39d87faa49b493478c850f1e491e264488788a49f1ea43cbc8830f2d4936288851b1ef9492e0719249909a1d664398758a48b047c08e802ca30b02f4070517d80de079a5cbc7b7114a22521a2c32f06892a1e5cb82dd059e0b6c5434b97a2fa2e5c1688aa6a2fb0b4c16f8a7c8dd71bac374835b06ba0faa8bbd17d230a0f248bb517d87860ef48be524387924682837d197052241ba7b5cf6b1ede0f1c8e74f6b87920f147b541bb834a06ea920d243248a490278bcf3b1e2e09fc7b85245a48a42141389134a48f1bb4372820b0629490e921828704de0a0c833524584ea0a2c82a5241a482490e921827b0522414a921d07504ee449a920d069224209fc8ba523f80ce01ac0c4436586a20d9291ed23d247e00c401a8efaa47f48f472b803b1c8148f60198039007e390a91dc1970685) (ReplayFast.packedGroup 6 0x140c95492b70afd170e0a6869b090d16f62e186d30b794f4e0c884c2a7a3063c9e7c71106894f3635a93cb8db216fa9e4c75b0f9d4f1e3898344a78b011c0e252dfa5be05929e1c75f02294e36389938ca783048417c53bf8a1a15229dec16525be130a9ddc68f090d4ee62cc837307b54ede3e88876a76b011c9b5419f833e22b29d9d3a909890e5e1b98396a7634d6404453af81c602b45b953ad87e60fbc5c48b77275716642e053a9909e21d241dc75d10754e9e0d084caa74b20243a953a3a59a2bda9d0c24315ed4e7e2d0822ea73b14c49a647938f2621da9cdc0e1268217029ccc16501c64e5e3ac876ea72b206c3ed53938d6a4e4643e8848a71f21f435a537fa6fe0d0a9c6c34526ff1f3c42784c2a6f71e6c3bc536b8a2207129acc05f00c206223bac7390ee94d3e2858544a497492c9b7534981be16fc9a0c75d10ed4cce11f8af6a64f14149bd53218d06220a985c0bf01c14bfe0948651250a103c165811104d14bde43885bea5eb07e418252ef822217ec13452eb8d6613fc35a420f8366083a09cc51302714a761a8929ca5c306bc9ac52cf835e4d3a962c1ab25fd4ad60c892e0a55b0d4497752ab86ba4bda952c2d9257d45be01a916ea53300cc08a528789fe4aaa91dc507253147de27f92b4a3230cbc96248af86724dfa456c4b326d5031625a80c491570f0c8fb48a987924cca453c68d2559229619a934091470cf49a4489982424c8244bc32f2615224e0d2932686d70d441b5489186a24baa444c55925e9220e25692ce90e700fc94348518a0e4a9239dc0450e75211638a919084ab06ac12a41b7834a06da1a3c32f068d08b619a822c83ff06a40ff42038352080a100c1a904010eb61aa83ac9073064c8c244c38956130a1bbc35306ed0df61a9837c856b0ccc15a41db834e076a0ecc1a703b108be19a822e87530d541d441bd834a06f20dfc1a5037d09660d582588fa70cbc91d4343865e0d0a1a0c32f06810d9e1a8836688130d5c204437986a60de21bdc35306f50dfe1a9837e880b0d5c202440786ae101a233c4ad08cd11ae256846a87b312c41ec47418fa61d023e8c7d30fa11e963e987a48f271f4c3c9475d8fa61d720b8c85102e11dc64288770900b2144402481190a220423f8c85110711d6e428875a8f8b21443f840118f8a00423c3c7c50f0d1d463e287508e8f1f143a347ad8f8a1eb239cc8450e7120b6422882c8e9f21143a7481d908a207239ec8730e7921c64398870901f21cc40747ef90e61fba3d0c8730f411e3e439878e9047222441147ed91121fb243ec899112d20ce44c88329003226440047b991321ee242bc8a510ad1cfe452873e906322944184809914a20223dbc8a50f6d1ebe45287ae90d321a443e484190d22102415c86910551f0e43487c28f6b21a43da483f910620fa3fbc8830fed1d2e441874a9053224c414477b91221dea395c8910e55205644888148dc722ac371485f915e1b8a42ec8a70dc5216e45686e290b322a4371485791461b8a294c85f0a51136e42c84da90ab215c26d477b90aa136a3bcc85d09b51dd642d84da82e31de40b847418ef605c239fc77502e1017639f805c8e7b1d0402e40118e7a004239cc73900211cd639a80108e671ccc008472f8e5e0042395c72b00211db60c884ab0986212444c876d027e058c44b86850d66211c45287b705020c0a951c1a509fe4a8a181c33106050c16198830488d312b42344431895e10c221ac4af086910ce257843287af12c41eb43db89620f6a1d3c355074d0eae1aa83aa874b0d541d2440b86ae102a260c4ab098112f625584bc897f12ac25f536d832e4db29b3c33926cd49f625a927c869b0cdc1a6535189664d429a6c1af26994cd625b9334a68f0ce49a3538b85e24d12974c53b25d14dbe0ca9308a5831c4c960532f8ab24cba973c35d25cd4bc62fd92f0a5930d74964528986a24a22954c50325514af619892bca5af0d7496b518186a646021b7c35906dd4b1e25a92c6a4ef0ce493b52758a3649d211ec33d047907160d681c487d712e41f54481896a12021d9c35d07650ec61ae83b0858b0cec16242c986760b22165c33b05950c5e19c831686230ce4188430f86720c3a0f3c1af03cd078e0d781e283d306bc0f442638366098a133c1b304cd10561af841483c306bc0f0438b86b60e2a223c4b7088d111625b8444888712dc22142c386760b0a163c33b058d09ae0d9826a84cb06cc1324269836609a2108c1b104210e261ad8388870b0d6c1c2438786b60e1a1dac35d07690ede1ae83b6887f12dc21f4441896e1102265c4b30995122625a8488890b12d42424483896a120a243c4b5090d4d56177936e89f313e49aa5329835a4ca2942c4b7250946360d9918ca52b0cec94a5389809a49622c0c1af0b014e1e09081308eef1ddc0b8538580820da29c1c0ff263d4e06274862c8f1b22243c6535982464d6409847b191121ec29bfc205061d4df60ab8e52a6f718249bcc36926ef1f7443f537581fa4c7a9b9c76710fd033e2c1858909f5032e06780cb00590da61a88368a6e313ac01181e4a6df0cec3238121058d4db6255871309814dae25384caa48f0524923414b831e0c6c09f8162818b052c0628188a6d3142c2a447738fa61dca9b3c6910621131625584c48b4b14c42a445a38b4a168c27d53658676)) (q (ReplayFast.packedGroup 6 0x1c440c993faa8f7010c1b1903ba81a06ea2fac5f90be92eee34286b4976f00fc0db4afd8a2e0dba357c19d0246132c37384448cbf17fc245947f1782197c5de84a709422f0c5da8bbb0e021a0c57e8a0b07e62efc2bb86af113e1fc4441839d07de2eda57ec4a7178612845dd8683176a122c81d8bbf28f6220c57e8836a8f70e741f68bb695fb1d64056818d15f940ee2538bc309422eec3418701176a122c2bb86af16ef2ddc44e465f976a51fc5e0870b0322122c2ff947d1416197c59d86291786130c424884d10fa21c41248bbf0aee4f2c3574bb98ac216425c0c0c31701197e1958bc30d8251fc5e0841d0cbe055ca3d903b0792408232fc19128fe2f04385848b0986212c443832b178612945dd8141083217fc95a82851772197aa40c123026151f6a3f8bc1015a51f2a3fc61b0c462f0c1958b3aa8fb064420c848b0bfe1c2c261884b109a221c3ac947d059a04d403980e2a8fb2ee4385865f8cbe51ee2278bb2977318bc31a933517712bf606f80bd04862bf2a3cc03503e2141c145807f28ef3d5c0de5475829a1a6c24254738e2a186c33c40878e3e19e2042c087010a00b2a38d3c9068d51be09f946d8d0a0c0aa35c195098951a631f811b05691eee3d887baa8cf12749f954658f0e1de29c8c50906d11ade9c886b6a7e70c8c9f954638b3216fa96fc8710edd13060c88141091e4b7c2605461a332196491c4f0d82b60574786545fa8be51842258c41091a313aa30c49b1875517e2278449190a1234648521d8252111a8f1c6350cbd043e7c888ab23c60f2490e410b821e042c0c45219a4323e841de91f0a8bb103421f480d82362032a2dc3050f721f229e3c197278d1d560c68703015a1d52a17c857285d152e2a584dd0a99507ea0f876ea5a306343ad877125a15086056818d2842516692480dea8af081418a5455881a110aa25d44b028e098aa29c5130c59512e8c6944b04c951460c89420a89f1a0c35a544d89361274637544b8bf21212a24c24f2579511e0948444a88b048c22253938e0a4e4a406c63f056510ce219880ca8871d044095441828e0622a1fc77302c94fce09f868527e605929fad3f502c51db624d876ca87b1034942543b815e50e63a887de827b044c09e54378d32083418a4b4786722d1aa1ac53707154eb62ff840108492e263f881410d0605c4217846896fb1c640cf4b7790e216f25b9c83310912da6175931a96b30d1459bc16515ef1dc43e74a79817e037a43bd40d06d11d562bb934883e71d5412481f2865f14442a441f3a86e2e24a1a8b590e220cbc3aa8b7307de2ddc2cc824115ee29e406193ad10de21d443588770f1a204497187d116d208bc965834716fa07bc0f58b370ca207caa1bd435031e2d62a0dc205267d2e1609f941a96e72e143aa8b73032e09145ac53a38b364b2c3ce85be96e72dcc5c48b850e1e1d5424c84c3109a21c412093a2a86b09143aa541b8646506aa19c0770b7a4d0407154319066202aa17c86b0b7d50b639384caa85701dc9cd54258dce1bbc36453a78ea2219a9d0c21104454e3e38c86910d914cce32486fc971b0e745c0c5a107b12d1e34a83130beb17d437e49ff8f9e213c26249398d320c523aac9ff16e64ccc3aa85db0baa0fb45bb93a1031a02b405f80df0eb21f343a988090b420f641ce8b81048e2d649f18b8d126f1a3c25186c88eab4ccc4ff8b73015a06345c48755091612742498b8d17021c6434786c90d8e15bc2898613271e2bdc19e856f0e3212cc49c8937042e161c27d8b47269616c405b823ca71f4d2438893a716b11d565c4933313fe1d5411f8b590e22063453c938f0eb21f341a382cd05aa2cdc9f7c19d275f0484099538f831a4fbc9d74b4781be1d6c43a85bc8eab4ccc9c78b8d0e322e244ff8b73015a063457b80bd01be1d5496e942b16b21c44a129349168e15bc34884a70d9150ae9c78b8d266650a60d094278e3222b29c7cb8913fe2dcc056818d0e0615dc9a48af7047e2d64194938f27c54d2605e859b2691509609f831b02c94f8e19493e2a66727fc5b980ad031a2e1424c93331712091c5ac8713098621341219424a6671264056818d0e1e4dbc9258849109a01cc96e875925a2037c05e8af726662d64a0e919106362e341668b47040a4cac99f5333831a02b424c936f109a1d6406f80bd2665509657b8759284702f406f542189361c14261541f90e24b32a0ec32927d9506e3428304a49b12dc92654198e0e505e1a294158d6a504e43e87c88867208c2194b6987de2da49dc8b76a71b065c9c653b3a76616faa08c40d26694fde38893f6a81f05ac9fd540d8f0e1f7aa05d249098950269718752a80f030c1ed5405a682037a9f6c18f27d9500e34d8488827b04f40b154018b1613ea059c0b3016200b29ffc11b08654ff609082c6a7f70d149e480dea7f3166c9fb538fa7ee1f2436c938ea7ef4f449db85bea7af15dc381849d02821a0c1ce86b527ae11aa9fad2dd0eed4fce35a87738ee622829cbc165272e037a9f8c6130d854fbe03b8b68a7db126c9c64143828611aa9e0d3c102614fae0bb8183026107ce0f981f7038e0b3416a8b3727d3048416453e780c607929c9d39309854b469688164a7cb14c40f253e38e0e0d129f0c59907b14f7e03b80e0a7bb14ec1c553db828212549ecc68308d54f5e3f8889ea7ab) (ReplayFast.packedGroup 6 0x32cc2698cbb1a9e337466a826d10fe35b42f88d1504d6386c00b801f1a2a010408a87650fb60da40788d61011232aa6b0c3931abd197e0208339066e4a843ec88630afe056c19483230cbe358243fccb3197633746db8cb3298232ec6ad84d319ba33541368d4f1baa345419c833b04d603dc00f887f2522352a43fc5e306a221e443f8869102a10242148de51b5e36da6f2cce1034e153c27384db0716149c6a94dd59b6e3754a7f8d149bab345427794c11ab6178c1368daf10fe37543054daf8bc636ba6eac6ab1a95335619c833b04ca17c466a4daf903a1f74205928908b60eec9648d5699ab35b468a8d4b1b5e33546dbc21f1ad136be37986ed043e1b1265dccbb291d335619c833705261aac5a4831b16b532ee66a8daf09a6530465d8db7043633626dbc26d1b6e086c07f804119da52c49484db7843633ea66accd51b6b0ce419d85f1053609926d7c21d04363432675c78903b1134e65984d30a0a353c65dc21b19e1134e65994c106720cec65d8ceb0be209ac132829b01ee356c2698d1499d735b466ac21b1a21134e020850109a2134c67081a706720cec2f8826b04ca007c136829b1aca33746b485611a8a04543af88150812102c214845b24f6355c048872b00b652246a94cbb849a353ca77829b1bc932ce1268ce11966142428394ef1bca09b414c8daf1a4a07ac01f8e1b264a2eda659ccbb1966010ca608ce1034e33aca5a8e151baa530470a80ff0086338471d8cd51b6a36dc0f592809b6f0ce419d826d051209942f88db6aa0f4a8494d857a99d752d469c4cc58f0a1f749504cb3996603c466c4cb399c232cc0f580d71976010c14481bd0f0a1d9c3a29511198a33aa70dc0f71c353316a6080eb251a3312675cce1008607ac14481bd0f0a1d9ca609506996732ec02194c1196603c467d8cd919d6543466a8d10aa1b0a54a8981bc996733840f68cb319b203ac6524cb399c2010ca6081a7196633ec6758cd51a22375614a951310e5335619c833b19a932ce67081ed19660a546ea4cb381d632ca66ac5f105320992659c33b066e32cc66a8ccf0ce20a6417c4dd599c207b402194c1037e03aca898cc4997753041268ce119e23754692803f2a1e5434a8981bd03da32eaa89c0ff264932ee0758cbaaa23015c03c550f84da0a54a77550d843e37846dc803f2982375419c833b037e1e0c43492911bca17c4135950b802e009405a52918bc64a42a76c339067a53b2a84d28d1c1d541e9468cfaaa0b005c012950381e202d22b0c339067a1584a7651f78aa647da703c51f03c5364e2a985511b26538c703524f85fa493a67bcce529c633da68cc6a91a31540627782109c3703fc19c833b298209ac2f88e1aa9ff03f407f8d492982356aa7ed2ed06d153ee3f087d506d14dee2ac937b265d02ae055872aa9bf00dca6f54f989ce16426bbc0431aed53de277862c8ae715cc3bd54f5808653d2a79c33906760cf4a7981e0a9eb21dc0de54f3803e09ac27481e2a9e3016403f54ef86720cec6f294af1b3553b604b8210a9d7023405754e9808621dc0dd54dfa9be0d9aa73c3c529cb10646b054dd80b25372a71c339067a53862b580a30421537e3ef874700fd53763c2874500fd536e0099256a9b315641d454d789ce0ed2670cce1290e522aa6ad3732531534e07f85e3081153461be84d50811533e40d87e6a99b12c40618170a99701fc3bfc7430efe06ea947c3d301ae4a3a95bc5071c7549ee2af92c89a33140c0df92b724f533866708d18a993007405a54c7a54252743ef54c587ba49e26bbc877037d35ce23692c89ae301941c54d43812215641d54ce19ae235dc6b9826d19c2350ca61c03f264935de6708d43007e35cc13681bf09fa14246bb94bb291535f628b94ba9ae303fc07e8d7d1ae2530619c833b297f04442fd826aa97b157c2c854bb8092495aa5cc8630af152dea5480aea49f000c0028203249e0962a5ac33d066e526a670c21b19c152ce16b8d74a9634dcc08a4d75822a4dcc3044ce19a3233840ab8d74a95f17c413254ad86362d22a55c553267152a63a58780a94f0e4c1b454a380b20df2a4cc03f2503045494081bca92b010c9c854898a5e0e2a6c3c5e9020e10226b9c339067652246a18d731ae209948c685f11afa34644498d86a92721a43c14d73a912350ca4a8d731aea524619d8337165e0ce418d8b2ca913524ca478d71265235dc6b98d871a32528c02094890bca095c3d5c7ab0ece0452a47c3390676099413184e1002e0712a44d489050235c26c1c04924b135ce6b994911a865264a4785071b05523e68c94a32922350c01f948f022a1d943c181bea94b179430454a386720cec07b80fd04c635c2a50c5070bca527e3048881910252763c381bea93717641255499830a05e4099546ba49251aaa48d4931ae61bb437b8675030a05e428894909ae7523c19d833703e60be46b982d705b229aaa4bc6ed0dee19d2a4ac27d1a31524e0c281790a3252460e280470261523ea448d712916346413e82811a86361ca46c0470a320712a44c33906765222a45c18502f204c26c1cd830ce2361aa44c26504c613842f880171a3207146c382951a85521e19d833d290b018c0f054838b3616faa3fc327112d0c76a3f8b4b063a2cf2a3fc321064e2ecaa3ec31d023618fc12782cf0566225c3d787c6a7f7))) (q (q (ReplayFast.packedGroup 6 0x1404a83439f80de4f720ecc71d0cf9055638b867e820b03f42f28281022a4bf412c405d80ba013c02481051cad01766a9889300b9046602d81d880bb1ce46a985070bc60124027802f002601746c58155037d01766a985070bc60124017805d1cba0a2c0df878310d21ee4304405d802a012402e87391aa60db40178019002e0d6408c41558efa205420484291cd210ac731838b0a5e39b208ccca9194a046427d85f90c6504666518ca70a0e06942f183570a3e1eb41db8e65011e153413681bf1cbe1df43c28783102a1cac3bd874f10d2102c20485550aae182c304839f08ca04643528635015e216c0aa80bb02e1153628f84e9195232940d2826904ce0bec15d937b1cb20c24736852b25f21bf42eb854c8f5b141c2f1845b0816207c3c387ac8e7b14c468e47398092017407f8d530e7a012407f85070bc60db401781bf0a0e1e0c43487390c151ee632c8e688e731a7c39c8e6f0b22173c7364739a476397a02ecd530bc60db4024804f005e139c02e80ff1cae141c39c878310d21cf430486550a9239b239cc5070f5918ce73685490a8e172497c405d9aa601742f18049009e00bc00986331cae39940d28507011e1ce43be87ad837e1cf61488e5e8e73139c2a78357102a1dec395840908520dd46a446339aa6224c319463b84620792319c04f009204160ab8e7a80bb153c2f1836d0092013c017801700260d5c2af856b1ad21cf412681051cae3a1c73a80ff09fe06a404681570e724ce4100863300ba1dea319c04f0092395c01793c280bb0d5c40a872b0816102408c80c103aa0dd495e87b900b9041639e824d0026005c017804f00920db46b4856b0abe153c2f18357034a141c31d81bf01fe04143be8783194e328c7378e5924d21dec434923b26064ce430586090b3e1a14380863310ba1ee4181473d80921eb431d810701fe396a31dc5070026005c017804f00920db46b485e30abe15ac0df878310d218243058701034a153c1ab877d0ef62054273840b081212b421486830716207431d8e9708563a6231dc63b034a0234981872b066a167c08c80c103aa0dd439e86e2903b3a7476c808d06ea1caa3d6c013002e00bc027804906da35a42b5855f09ce153c2f183571cae3a1c73a8e7701fe13fc0d4808d0e7208041128e83103a102440f881b0f5a004426d825703aa0aac0f48e72903b10a42158d6c8e73139c2a783570f321e5c40e873910aa102421483751ad935a66b48d8b9b1609fc1408e569b17396c14a8e769ad309b42b5855f09de139c2f1835704d2099c17d83391ad2395c7438e7501fe0a340d4808d295639e43cc82b7103a1ce4739840900b610a46b6c38b1cfd35a62b3856309ce0a541458ca91cba35847364d538092354c7384d61a5f215226adc5cd0b22139c2ae855b25f24da26abc8631a59354e0ab8ec89a9f14bc1c4474d8eca1d326a4c38b1cc5351634784809a7b15ac1db4d2d8aa20f0c1d48d29251e15ea694c08f078602ba1d4c08f0aa20ea268ec2b703cd0ea61e183a89a370adc1334d15903e34463b481149a1b4c949544d03871a33ee1e4836699db1bbc37386270d8933a605080a306293396328921c99b3137c26e83dd071200741da4ae9811e15441e192630751197e01d80351c9115861058149061d0b8e083827704b233940df42558cbe134c12a80430a1215845748ce919b233b413e80fd037e1df43c087870f4e218c0ad82e31a06096420c85e919f52ba65748d0d04ee09f46904d0d808614240df87850fba0da43b38ae9196634cc1c9838d194a34a466ac0650e7532ce07e811495d314240218d1d1b2e0a3c0df87850ece056c6d28419251a367a2b0c50900860a9c2b08d0d15d2365c6d581bf0f0a1e0c3ee886906d252446598d971a3a0cdc0ad8323063636943068b5b094e368c2278b549967338419c8d5a95d3338419c833b067a33546908cb315d2346a686c5610a12010c6748cd919da344407e81bf0bca1df43c187a710d20964191860a99ef142402181be99ab142402181bf0f5303f4992456199aa347414a8daa84ab197c2698cf11b363384692825501fa09f401f8db919ee06fc26784d10a0637842b08d8b05fa2edc12c81c90f521e5c0ff4cf79b36349407e827d2985095607e827d007e087c6f082150a0636e46c581bf05fa1df43d3825499cb1e9c3be4cdd831e2d6266ac27f04fa35025ccc1070bd2102a171c2fd19ee339407e835106760cf419b815b06460c6c68181d31a1a1b045cc8b0b04a607420e9c3bb0aa215fa0e8cce1034e0ce419e81d303a21de4395854f01160842156c2ad05c5331600782589967142402194e30ac234b469e81bf07763312596c7d1111d197e2698d491a9e337432f8d151a9609e46a78ce106720cec19e8cb31a8a2ba617e8ae91aa62cb2659cd4b04f20d44a71856129da32cc6ab8d690a9e35b41dd85010bca33526adc33d15d2354e0e48a6899ab33840d386f30dda0cec19e85ff0d561b1457c918703a62ce232fcd151a92197c1534cbb84b21eb43bc4cab8e1a0d1a32fccab09ae13442f48d5b1b6e352ca73865e9957352c13680fd1966351417e804104b21eb46558d5b02b65392659d4e30ac253b46ab8d690a9e0eec280865e99571f7c40f84090816116c6db836b0776355c97383dd1abe10ac6a9487f878a0daa269c3390676) (ReplayFast.packedGroup 6 0x54f6a93953c8bfb1c2c0c885fcaaff1bd4a2285332afd5666a229599191a11246255599889e112c61c5589ab121092acbc49517ed565631486c4a8d30724a34553b8a6654eaac9c52b0a8d56460c783250685561e17395868ee71dcc99e558f8a56150aa49c5af292517f626285fd109556361308312ab17562c27d5223a37a488c8d545fd910e17f42ff91e2ab170d7c1ad843eab1306cc1af85fb09f50b1e12e82c68bfb18fc08d86f10dea208c3d885fcab0f09749fe5585852642aaac1c28120bd1b4684b838f2119199628181ba886702fc21945fd88622034200824d0bf9103e20793348cc319943688660ab0318d4331557faa4e52041c2537f832e0c949bf5431a8622e32abec0c30867046c1b9863f086555ee3ad87beaaf31c2c262557784b64a52094c1290595551e37486f50ce9532e3858ae2a98f531ca6595752165362e6c59546aaeb0a0414a9062aae705cc242443388660f6a3e9c49b06521f4aab8c4a7084d1cbe3a1872ea767065c9d9537f89324dfaab7c71326fd221643e8884aadb1c3c26244bd8e1e12f2a65d4c71f7d426ea65909aaad7128c24355698f620ad27d3cfa71dd551dea3b8078a767113c7a9517780864a827a9c70f27651fbe086818887331fbc1cc4f51a2ee3d747a883bb1ea5559e77a8edf07863942ab2c52706fd558e1dd836aaac304a4164555f808606f2675cceb0ef9557677a91f9071e4832a5cd4b90f0104662938118aab7487c7d483bd23f155660c78329112d555e9178f9f079247baa54c8330f91481e01d94eb295206ea8f8c141287e513a76cd1f11dda3b641c68ed0a3e3481c8ee839123e1481e1c78393240d362e0da8d8b1ce209f47575555807e06eaaa9c29528fd1db6382876caaa300041b3554f85b22e52542caa505ae2a12aa6c06b03cd428e17b854aa137426c7db828120b13c9e8478f27077a428a6f0c70b1bc1552e0a68316aa9301bc0f2553f80d654faaa3cd8b1d1155161a19543965a198aa9acadd2a6a2a92aa0c3bb112154fe15e81e6aa7b04ac222553b87c601bc1c455398ea234a22dcc7090b7154de0198e7c8fdf1fbc445536da4d222223e9d36d25861f4aa9ac71313fe1f4aa99c10b082937862278de10989353e0328d4ea6c34d842624e639cc6198a2dcc6370b72198ca98c88710dd54be7b283bb1ec154b6a96908707863c62a96c3c907763c72911c3bd1edd47f68fe9223077a3eb2a95c10904cd54a61ef92d6aa4f01941c455258bca03f412c5523821a099aa90c0fd2825547e27084dd056e347400f826a8eff00d43bf42e38bd20b8a686c03b1a194a76280929ca9c7064ca714d03807a340a948c293252115561dd8554a90f0b9c9d753f98e224fe23b6c3210ed94b3ea4392cea58b0a0496252ab867a4aaa1b1c50106c553be29594eea9230654a48551d807606ea992c03f264936be01e8dae82ab0ce40aa4d97807a365a0e9c50103a5533619a94cc971b030c5c654238326508a965c3352595546e284951a8cbf010c32f546f864651ba9f1c18f27c54b6e0ce92da91530d44454488983522222439c1a510e51f4e38987d2a7171c6c9c5551b80860d9aa3fc50928fd546604695178aa60802a8ac505294d544623683b6a88f1944a23550f8a5614b437e42ad83d609c4156463b8a6218eaa86c2050cfd1ade38785770d6e51421b1c3bb06c5541e27584e30a8553fe0368386a9df156c28584faa9db14cc1c454e780d20622a72d4e51fda09dc7dd54e5851e09e482f54e386824b9445242e985d2078aa65d4cb04fe09f481654cb9fce0a548a554c7a98e45ac14a8feea98f09fc13e90428eff07b43bf8078a9874d2c91f81e6a96b17d413454b1835e0d6c29d92d8a82f112ca0b51b9a9620f141dd91b8a963469c1df91a0a92716ac27d5491817a51649b751918e264642a16c1a12859523e0508475076d51fe02194c6a8831ba437886c2896b1c5433a40c58332031404284b52881510e311867aa82f1c2c8f154138bca095aa07c8150811502e14c8266a7bb0bac099537b8bde105299cc5f10c594c9614481bca603146414e804b0389130638584c0a5fb106433a52f180020da295ec1a510e64c0444447e98fd21e1295cc2b705f14a3e022809725714a363b3928ca5030a74a46527b882a1092931c2b704ce007c68e524b853a4ca290ed493037945be01f81148537146414d93c4a077015ca654e99832a492a74bc05722dd3a1e14581f29cff065c389834725864db273cc48f18dd39d6a2183d89ce702fc0ca8e6fa8160382732d3a90b7d398e44388589c371f8440a8409080e13541ce83769bcb016c293837a9bc34d84331445d8aa20efc22e83a49bab4a5c3ed4b6d96de123c5b64db78fb60d926d7c3bd254136ae27784149a2334443ef4da58be209a2027c04f0a36495a6cdc04320764a826cbc3c7254135b631486c69ad304549b9860a9aa706446a4d3150985329622987d790521f5a259cca5049212cc25c83f69953123c2614ca5896612e41fa4ca38e2216640c9874b96b20d1a399c0af0e961cca5acd3130f9912360cb87130d061234193947f10bb504c3594855889a113c567481d86be4bc23dcc29503791eb62af83b08e7301941c346a5893a02b40c687030652503c5ac467f8d36053418a4633899a0da2304c7070d06505a2aac5510a9b)) (q (ReplayFast.packedGroup 6 0x580e31486caa583186c25a49ff8e1a065c960844f13fd57ce2a0853f25b1575e2978546ab7f142c273855d25f215126a9c70f1aa556ee28a8590ab4f2aa41918a8a97bb2f74adf559b98920ca45f555998066529a681c5011a054a4627f9290ab2b1424b13558f8ade580aab5c68f2ad5561e2e295a6915b067445654078b42501aa8ac0372a2955863259586881f192420755498ca25582a94c53b2a9152ce2b19528a7470b3ca594b89895a2e2273ac4b11ce932ee0d58cba9ab7142c6ad4ba1866a4e8a295c6f10dd214ac73c8ba10d8953b6b20958f29da2ff2ac7c2d505c22e9aa76c2d917212e86313961691f323e45d082d905c22e3a557c855155d2e865d082d517dd4de61f194ec9cf31714b0a4e6ba14e07ac8754c699cf231a2732c52b0a1e151a609c1f50f1a1f2a5e8cbfb06362f425d5ca8f06362a6a5c9c425103a0a9a082c2fd020916d629585b4858f03cc16343e78a660f9ca9348fd80c6588a47acf7d02ae409237cc50500824de430642c78492575c16345fdac3239acb1981571f7e07b47e842c78de21ba416395948b732e4c16a82e117550b1e2fe858f048216e4b0a821d07ea3a3c9b882c68bfb163c2b785b9048a1bd416682f505ce563cb06821d042e5864b1d94452be6122c2fe86f911ea2fac601844d182923d6378859326620c5447e46f98b261bd4acc81912a6917f612285b90ade163c17a82e72b1e583410e963b07ea1bd4a2295f309165864166859311ea3e9c92b86f9003256ec2fe8c1311fb063c47e48f5ab3612f447a8bea9827304c60a45fd8b2639fc25e897318322e5460285fd29251be60cc86f10d824cc40988183042e087437c48f5831e23d225ec70f1cca12f2b06c2410a6957e618d8bcea7673bc47a9d0ad03da43ba163c5b30dea06bcb118535292601ac16345358a6a078a5ecd0d31d8207b483e48fd91ea2f622dcc6f10dd2565410e85b891f32a6455b82d714fd16e631485b891eb58dcaff45b985521bc437495950dea5854b0683f52c76085c2c782cd048a0b9c2c9856f11ea16e49b395bb2bf116e637886e90b72122c6b648f591d223f447c88e7276623d22dcc5930dea590c2dc944510a916e67a981910b7154d63878e6509853d4ea9a960f1ea639fc55256478a5659162888546ac872a648c88ab2ac832b1454d82d7150158fe54d9191158158f687890b103da3bd2b1dc3e307e958d6ad991c69727305416c8b9295072a8c54182d715bd54d6b1a9534ac730e3c9075637a76e16eaa6cc09129b141e683b83bd20f158d67a993f7154558ce79281ed1e551dd602d8774ac6333dc43bc509008621dab17c8931dcd58b6282931eac571414859562999ee5034a8d50cb85520adc1534f57806a01ec7ab81be9d1f432c7428eb503d63a3a865d0cb03de07c482550cba0e207b486556278a0242c2b12c5030a1247e2b11c53503c958862f185e51d4d587e2f2860aac3b003498f561b8bc6182ab0ccec5210207b486a56178c3a1522b0ac52b2c27142c2a3477f80ae1dfab08c2e117c5580618d9600ac1f2a8c18d8a909a931c3c6a4559b97da46446224aaf956e2acc2258aae90ab2154acd46f9854e0c5437c45b995062b7c2dc8adcac1b187425a50bda0a207b485e560b8a0247bab04c503214d4c9e0209326ac0f00fc73056058a0606f2b01c50125e52d663888b5927a1580609f8cdcabcb1c34af28346a62b4c54ab655ff8e220d1a5ecc31b17b151ee284947aa7534ea42de55fd93fe4b02afdc38f1f0d57e60d994929827304c2dc8b92a587065c38984c525864f1a2ddc7110b7557de30e8676abeb187433c53cf8e2216ec9db93ceabe71bc43748d6c97bb0ca418d8bdcabe3044421255ef8d06050424a84688df31be413555b7a8aa12a20a3c1472b6d57b6194831b17c1573637a95ccaa470c54a918310ab17103cac555eb8e16112c9b09416abd3578451040a582f6060c0529244abcf158c1ef83b0a77b12943614f9189c209aa455c1952779043e7c8810f11560f2c1e391e6a77b02b424c93bcabcb2cb433055e394420cac4f855e186520c8c50555df894250b2aeec5771775576e25386c6ab771bc437486150d8e0984add55d9808a02d2acbd59717fd4fce38093f2a3c72cb48f155d78de21ba42538d6cabab156c2c851219fea448413e9068aba7163c27d537f8e264dfaae8c4a30d85559602d9564ab9f0ca41928a00a4130e3c90447738ee60592ae6c3e32889572e00c80270169532600994c8a7e31bc437493f08ccb00ec33255c987720f1c7c955c7863e2f023f7c31f17651ef643887bc84bb185412e82a08df31bec37c81090fdd571681f90ad04fa4592ae1d1991eb60f248bd55c18e1a0d0aadfcbbd0646305aadec7d306362f525ebc31b17ad56ee36082a6ab730ef481355b788261222adac5f104cd55163869544a0db00d483681b6ab6746a41c98ec4ab630cac60e55af8a660e12893c279224d2efe60d8323177d56b68ba8ff505024482ac4c5f12b1126264c48985930a56b42258980931326244e255ad889e2612ad5c70d0e22312a4c4c9af089226224c2c9ab089a2612ad4c44f08962f9aad3c50b2b1d569624e849518c92bde312944082bf063c192959115ee057aad1c32915f15686905838f23e9567e04a809303115676009801501a9566e56f844915a1) (q (ReplayFast.packedGroup 6 0x50c6788d3303a2056c20e8e1e83a334cc0ea833906760cf471482930442357c01f8507104206fc3be87830f0e21a44408e250d564a445a4893b16722be470794c11b4603f42f282fd03a1220610f8cfe904308846af8d331c520a4c0a18cf10de61bb434f86c71102105c7074221843633fa0e8c1d11b1d075669981d51c3e056c6e141d59b86208471481d51b465304707826d030a05e41108e250d5634cc5cc88818bc62202110c82119fe07546d194c11c1e38a41368d330442357c01f951310a133fe67f81571a652e666af829702652206283803f1102182a0eacb991abe086c69981d51b852e6612681b51732387c6e1815b1a652e66153882182861074678425781ae092a0a1c1431c4a087412b44d38a1617342c8425786c234cc12a81571b85050e1b083390676050c71482571b4636d426985f11abe0f24132826d28fd095e12b933304ae029c1b081b504a9149604c950284af33fc12b8d8f1b860bf439642579b860d8469981d5014e086412a41d582ae33fa0a1c50106a20ce419e81431b1e53846ff83bb03aa33fc01e88a9011e1f543ef87691a66095c1498dc284af154467081d71b465304a8441d78f4e069c2f280fd0ef61cac0eb941283ab08646e196ad1abd050e699814311525c2c0ea8da2828734cc2a9850106c20d446708cff09a6368c2f280fd05025c2c94483bb078a37b4707814310f24a446e14143834e1e9c40a877b04ae09645cc8d870a4e1494180814310424ffab85c28101fa5c260208d109bdb0a0407e85e50aa614041a88ce107760f146ff8e1f013211b41d983dd1bda149c65d82fd1b854cce10d8d5e83ab154c280836106a233840d394c109a634cc707803d011a22a407f85e30faa1cac934877b03aa546225bc4b726655c1e2fa826aae0b13842c84d75884e544421240e38bc603fc6ba40dd81ba059c07156598e121f2c3e6888710e25964331570382f60c4a66ec7070282125466e545b86364f4409f945aab1b1a54ac655dd8e0657729d4d3a926dd5c060e480bd0b362294a0480e0adff0bb4b7ec6470cf95bee4b2896100595be6383870d18ed23f637a88fd05915bde2af83b6888f1bbc22356f5836206b411156f3836a59d489f827d20515bc628585912ddf139c26f8544addb13b42728544add713cc2728590add313c42718590ac9f13741c54db98362593a692d4472a525522678cd2519e209540ab8db899e336e4692821b02ae33c2b73c3dd1a9d5b961918bb4adc70f741da557d8b4255f2b70c5530afd5b7e0d4808d0e551d363a681148eeb069c3ba543ba876224290ec507243a586ab6ec5e308155b6e28a94bcadb3013405a4ceb99d606ea9e5d3cb0d6120864198820adaf187c30884faadab0cf42d886fcada714bc1c2527d894649f2b4ec0452d395b4604e83b4ad9f1f841bb543fa87e1acab66c2150cfd5b2e2898590976f5ae427d83af090d1ea65db803f0f515b260a6869b06254d1617b9344ad8f22843e88344ad8b14bc6b856c3965a1972b59c35d0a265acab60c2f704955afe17a8134ad7b169cac95415a82a0d0ab5dc17d0911500e0a69402ad731a4c34b84faad6f10346324c89991209245214d978a0a365aa67d4cf06f14e562829394800712c42568002ad6b1e1c41756b38abe13eab58c40d18a55abe10e821f19bd5ab6148947ead5700ec42856a9896212b40488559075920f6b49883d093d5a9e38f965cad4b0124b11569bad361df2001c7e50fc21fdc3ea83a700060d9ab47c4b1095a5a3a9cac369272a5a8e2f184ad095e101224fc4ad0956127ab50d68d2d3f207c3c38872ad37178c25684af2d355a7604c802cad3720542025699895a12bc2f1969906d5127e354849ead334e542025697895e12ac229968d102a209ab4ac21b1add5a4e25884ad0aa20e92b48c82b08a55a3e04783a6ad1b12b425780ff080d20f6935883cad17087c689568982ea1102b43c64526695a1610d8d12ad07145492b42578bd2095ab40c551075501f6018807cacff1c7c9a8567d8d5613fc2bc556f832e55baa00c04700c6022291fc33b0c8e1bf269ec585280115060518d3c80df01bcb3e453f8a8214fc27d41e9a47e07a2b3ad675052a09fc7f246d18da23a12b3ec53b071159ee1dc947eacf3193422256779b160e4484d56759f6a0a0482b567389ce137c2a456718bea0992740ce4300ba3a02a4fc507293d3a8e7548ea3071a3a82b37c5f70be61bf2b36c3c528fd221629881e68bdb221499e45eb8bda17ac37e51e383261c348f18346a7bf064c9ef539f81864e7aafec713032e57f2b35c6430c8213eaae9c5872ba559a638e80cf0c82183c33b5471832651c2a98d5312c81599e090819d05de04cab32c193017e1c44b31c5992735598617a854aacbf0bbc9f4565d8c8a19d23a4cd290e920ea2a38d47101c11e7638480bd259a1e74965565b824604cab2cc6dd0b81595e30784b48107191422240818106000404056558b3602f4a1556538a6e1bf2b24d50f0a85482626e81c4a3e70c74b244eefa3e6482477756518e3e132ab27c1af04794dee213937b084159360348386ac97166cb20564997e20c645e656418e121702b1dd47101bd57960c995e4ac6f53fc09856278be209aab11c0650111550eaa18346ac2f159c1d856158dca1bbc33c53158e124c52b06c19b0699) (ReplayFast.packedGroup 6 0x2594240890906ba0d7c7ba8323129e500c986896707da25cc3aa83ef11894c364b58965093a1204484839d28624c827bac965261a25cc1f6896712ca00a41ac801b06ba0fcc46280b5015a043c7ba839d094225aa986c48112121d54462930d07de259a986c481121215dc2cd8703093a0d741af93d712d6500c4a7930d2bb912061208480a95b0d641ae810f12c9357e6af8d32a8f31c2405f9662a8c70afc0f3495186ba0d7c4a894031305504e2b785bea7ff58f49d986ad2c31120611f8480a7c30bcc98d4d4586ba0d7c6a24f7586b20d6c1ae8f831eea25741c68f8e92ef02b44404481848612024b4c35f089e11244bb968712d14f464bb9315889e4c529a2c35b06be239e09184408903239c9998967118a4ebc240934512e625e4381835906ba5ba44b285771da23b84a3183bd10ea1d6c06e5345a7a223125ddc32317751206999835d06be4d144b5868f0902128c1fd5345918a4d149e8c07712b922b638c88aca68b25cc9998967017e4d129d7c023003602229a2c965031a0e7407093a527c13a660568e98a66716cc1ad835d01a60faa366c0d30d994cb617793aea4e715dca9a47d38fa62b02793d52d1e4d497e19294aca3e3305c5c28bbca2cf405c841829523ad457e8af82911a65457e8af8fc304f63eba8afc2790526419a8aec6bf0d761bf28acd15705911f4e3e98ac6a2af14dc3288d70a2a70bac9b251518a6e19146b84dedacea37b28a7c5130ce945362ad855d0df9452628494e89fdb40f47dd827f1fd9448e3239472977f2efc5efc31b06522f7a830c4df29ed39de0928e76a0bf1bd4374867c8c335894aca908c8c1f183c30c84fa8e431c84b7f4bc386562f0a82ec4a908da10920a3c1470951416e04780aea09b3efc13c906293a3275416b89d09fd303e48b74cc585fa331410147fba9b21fec4444fc58a1253d2753c6c12d9512d638a86c50dde12d273bc645088538a6102823c83ab05040ea4ca9832232a2712c4992a69387e16c8b2e9c1f0654abc4dff82425532094c651025137b6b7990909b6b083434c83168f770c8412794490f7620326d0c0571b41368e1a4824a9b4307bc03f4d9f803a00540444d8f87ba53fa1fbc3f704920fd26b0c56708e60eda2b9c3dd00dd00461e480110ae63f9266cd6910fcd15ce0ab9128813b02741f083b2835311ccb0b40ab8bb2152a008c0110ae6013c0558fef1f5e143c7f68391035207b47e287eb8a6249422b9cfef1b06396a0d4c03b29ba1992055c01107863fa47f3805d99b20f7492b8013002a535c1c440118786017400a801124ae143c8a48cd922a50046055804f0352105c82e905f002239dc6c1906281571fac0d4841706a6017400a81a5052a21cc3be8783102a21a46b080ff0bc602ac2b983750811358692c915a8ae713fc2f185732c351fae0d48417083a01748b1915d00223abc26cc01d002a4a4a0d4c05d002a0f2c0d491670827145c92b41a9879606a46d1850f22c906a61e58059009e41848af839109b101761e183cb0826139c02e81a9082e106c8a8916722be1fac8a3805907221364027906089b313fc6ff41a98826139c1e181a9229a13648a187eb9bda49ca26cc05d03520f2c8ac9157083a457420983c3229a159c2b18d9f1b42137c27380590722013c82e947922b6358489141a980ba06a426c8059009e0f2c8af905f083a02ac8b144d98352451420983cb078606a426c88931c1d136626f84e71b6a495c009838907ba453a0d4c05d0826137c27383c3079606a492b8013002236d41c483dd22a210748aa401181fe0d5c01c8059072210ac6c784d909aa0df43f58747002202a403d4db5a28e10748a541a980ba03fc20980390786178c6868e0f009e06a26c7c0ff0072016421584091b1e207a0d4d05b20b215ac82681a9011a36d2707c4df09ce013c92b905b1bdb004c6e1c3dd071136d61ab80590856004440f840880bb0f2c20984df1b46105c20e94bb1d4e017492b4da3a9763aaa209c3cb0826370ca5d8da31d56105c7534da3809e370c6da841722ae0f2c1e1914d076a0f748a1839100b20edc250841d22ba13fc6d1915b052a3d5c06b85d907fd36d61e583c31b86104c8a89159076e0ed420d8db508220f4c1ee84ff22be451c1c880591bda41846ffc295015a3d5a6f6c059072200e41ac81ad09f6147c1bd8d8f0fd5370e20983c3079603fc6f69151076e0ed4a5d845b07a60f74755914722be01641c8842b1b8537b620e804f0826495c02e8ded078637fc44991552dc6452a6ffd05b2dc641626f6c0ff078601646ff80ab20b637b482f4dff80b245548b18ded876e0ed4215839108b60f4c6e1d4cf080d104e28b850f22d6143c1e584131b86105c8b24dc38a1e456a6d1cda320b9104e1ac836d09ca104c01680530a1e146c83180ab81fe0d5c01c81a510e602ac3be44138a1e145c28d83c30796104c8a980f7076e116c831916b10e61df440a96dd22b5104e20b8413076e4542686c2951a1936d68aa951122cd368e830951120b5363e3a380ad00f5357e13f8291052a3f8a699cd3304fa0a3c89a4d33a03209dc7f94cff8c8e597a5ccd3c901b92dce31a844d0cc52d260c680ad26912ce618d93d0927715fc92f932e910304fc1918164904312548f842218e424d120eac191091e4c245b9846883a34cb431641439b86))))) (q (q (q (ReplayFast.packedGroup 6 0x17fc31686b304da227c08a87f101fe11a22abc02b268a155c4c24605894a269c0a0848b06b20d7445580ad256a4d7431486c112620a3c79345578aae129c4d845578caa0d641ae869f1322155c46783f3135a5ba42bb95072ab5155e2ab89ad0eaa1a9424089128aaf155c20589908aaf0ca4458440b815a0d641ad8f631ec20e344c0402ba68a0d74015840b135e129c25089911362269c2ab860513420e749eb8f65135a02b41f988ce8c0b4ccc1f783ed1226233c3aa89ac8aaf0cac194893127c212f2205c40b0056129c3bb8481097a155c110899d1242091c12289cb0eaa236a2abc2211399102e01584671dca202c1de84a7094226744cf899326ba17fc311892f0442067425e932d128a0b3c74643f186b60d7c805842b201d00ae9a2848b06ba0d7c1f8802b1356269ca0184a512aa26c4342946f0e0a0c8c3db889526ba17fc359402b87e20d6c1af88d5089200ac772840b0aae10ac78d828f1e0d155e78f828f1e15102e1ac835f081610ac78f96311eed102e1ac835b1ee658c478d402b8056102a267d1df08564762015c157089213d4015835906b60d741af85570856366c7db901b0a1235dc13683250506099c13484bd099e3fe22abc44902ae13d4015835906ba0d7c6cd901f1f7258c413683250506099c13484bd1ffa133ea0182ed1375102e224819109160d6c1af8467011e202c01e83bd06ca1f543ed926b102a21a41d59681099e135c2ab840b272618148e1899d0c36267a205c42b081603fc805480b86b20d6c1af880a91ab0d641ad835d06be26dca0184a512b2265c4e3832308ce3b941de880ba34610ac8cf43f1a68a202c49e89c51356268c11084bd1db63b941f8891b13810fc61f888d5015a265a48dcee508ce4ccc48d93f90786265a76dc35906be0ca476d89c6927b4d1449e848b13124e341ac835f1db61dda772c35b06be3d8c2158f66927b12f41108988906702b4a48477786520c944e6893d0c460bd4154442d895a05c43bb885b106610b2405c45b268a122c25483d7138a186c9ae446786b60d741af91af085646da1ebc35906be0f5c76d899c87af06440a083d7097a119c110880b135d0f5e1ce819102821c4c261884710623b9440483d69dcb0d641af89af1db7186c2124467890212f4110892087af11ac23386d908560f5a405c39d066a2e342d080c3101639d4419842f08cd3b561ce93209d9b0d741af814b1d522554a0189a69d53063c0a081629d1b122c74188a10fa25562741c6830e0e1aca734c08f0ab2080a6cdc35b06be3fac2158fe69a8b21e4002940e9a2307c47e24979871a58c20c0c1810df925ce284955e92df49ac3ea8dae92a319542a4494f834a140c2a89465037d23a62848d9a8047008c07993af00452316148828f207922c612384bc89f30ca492f43a3a4320e8c8f083c31ef113ae1ac835f0841100e688836487470eec1e48f8e869f15441dd857a8047138c1ac84eb06b6008c9288fa6858b096c16282c30dde5c0a011c34f09c613ac01184f90746494447490eb03de07b420190a68047008c1d1ceeb09c613ac928402380460d3c1d182e71162138c2759251231d22c647484e309d607c492890a6874723a410e821311620e8c201c35906be463c14e842487470d641ae81ef222a485c91790eb2c1655049b887d5044a4db2011c34f00460d642758ecd11d20e8c8bc81ef23de436c45881e68747138c1ac84eb05ea15248f7434f86b225ac1a7908907460d6445891ee87470d6449584f50056099c89c827d20410d3e1a7896b118a25f21a7c96b069e24ac1d1894f080609dc45891c6929f25ac1a783a3229207c40f688b1231e0adc87548b189c613ac2a385490486253a201c4e309d645240f69161218a151c1219370874713d40158267074623a40f684f921890e8e495827704fa40421a7c92b09ea00ac741834f04ce0e8a1a7ce8312e63acc284896f12560d3c1d1cea904fa39a21a7c35b06be33944c0835d1db63b9476a88b109ea00ac1a782b704d23a3417d805b12a2100c1b487d50fc21cac1d18de492e724ac1448e6892df00dc0218e8292d7138c00d81c492d30a2c7e249678a1206ea4aec59b0b32243c999898c92131c54afa48c586b20d74844909d077a0eec8548f2091030b3409a46eb8dde1b1225ec02b004600a400d96fb1eea25bc0c8895d12d212044848499097e211c4048d4512d62e344b384bd06b62314064835d07d6164c1f889731eea25bc0c893d112b912f64408979118a0d6c7ba896f12ba25a40c88499097e211c4048481121235144b58b8d12ce03241ae83eb07e225cc37885930dd6186c362856f097935164408979094a35127bac8c511022df44bc48c58902092c011801b005600a4b7d84811212231405e8f75091649cc4b7819512ba25a425f884d0eb202b406f52739eea220425389789eeb3dd42ea94ac9eeb00a400d80b492ef065406f442d885a11a24b2c19528b2130a4a7c64726e2597a440c69f11021754b7448819eea25dc440927307e225ca440c96f03221c144b2849d090224241ae835f12ce130c423884910124b7443e8b8d170225aca01894f11020f0c5dd49779eea25bc0c8870512ca127434f802906b2006c1ae835f118a02d408784c309522124a0192dd12ee253a939cf7512de06444b2849d090224242cd92729eeb) (ReplayFast.packedGroup 6 0xf5e1eb8905049e232c0d985b72dda44c2465c3d7120a06cc0d688cb11a22404123822105d65bb4481824f20c60a3c7f748d185e2232e0d981ad11960a7c48048cb87ae0c7c48243d7836606c4465830f02e60c4437283d6919706cc0d884f709ca24049b3830f0622248c0b986e506564b5446588cf05ee18b2467c1b3035a34cc84248cda1b242140f68ec89197240430182f7123d0c5e0a68316918f06cc0d89366917f16b411e48b98e1a51c2458c71f25fa59fa42ec5990e9521666248495187920e61cf915727d116a62d488fc904b190c29e481396ca46445a5477580920222064c18301920f9404144b98e2651c2066c0b5008a5202064c77507da03342d380d1019212e49f58089002e01243eb81550cd213c23ebc4a926f51dd606685a70e3a03440648187030605dc25c87750dfa19a432081310112005c024927a8eeb176437792c10972061c38e85a70bb2033406880c9030605dc2ea87750bd61a742b481312502022402282228eeb1bbc33a4693ac423abc2f48ee8828f149c3ba40cd80361f5c06686ef0d2e1a4c29f82ef01a6169c38e80d103c219d40a396d690170c8c5ad414787ca14f2066c01b07c21f5c40585a70e3a034c17780d105ee0bd416680c9019a061c0c1817702fa02dc25c848709124be437e848b231a19a41f68147005a105c0988073008e175400d851d2cd615b46da81f9101e204c07087530eb24b8c3db884d0f9a20948f884c328a21b4c1168b0a904b13e41a04813901e204c8c88a4313f62944502947d141d204e50d8a2114161db44f8480f8322063c0c68a1a901705f434784a5090d0c5e0d981b10d360c5a3ebc0c92b9606b40d887778baa088a3a5c7110e951dae28585908e8346a41c78ec48e5f14141b4419f8e2a067a302c7152bed155e41c9409114913d602c807a89e31a449ad44eba3ea3df41e091e489c747f49af91e907863e02267c31b068912f68dc91bd23560ee48e744818e5e01fa233c59b24dd10d642e93e28047096c14f401b8036008a216c2d128d1006e00d84ea80570e3490640298652337200dc02b0052006ca81416785de448a015d34502ce12ec0158988881705ec099402b8eee00aa1f9c329271900ae4b5802a87e30fd41ff80c907d50d7e22c87d706c9059e1af9345135600ac4cb821d02cd0d7e01584a709420d7c9a283f3136226444d384bd065213d420588ce86bf1284253802b09160d7c40584671dca267c4c9803d02820fcc25e870712d61ddc1f8899d0eca11346db43f3833a138c00d872725aa0bc40e2435f833a0d7c4cf832b065224bc25e872707af0bc496a435f89c613c40b3859107da23341238605097a0ca44d2435d8e0e51c2015c02b07ae059c27184f106ba1644360935c86bb0f5c01585d502cd0d6e1b9940686b31c442e0402b80560f5c4cb844912f9059e1ac835b06be059c458835d0786133c7bb416786b60d7c45f8557077a3e6c2158f8880570f5c01588b9094e09344be844d095e122c250899d1326267c9aa81410d062514199811b0c7e10b446583f307de26644c6895d0e060dcc42b88590dc61dac3e388951046203c21a93b9280e041c2f481670902243a216c11b06661a0c0a0818d0e82263499983ed121e26642cd80bd0e0610b23a0c18d0c7e046c1998683028212bc05f837317121d0439f87cf113e2094409876b086a501c1ed81070bd2243c369848189020ca4aac8e831d524bac0b28039274522e61eb890b119a00ac25384a12dd222e41f788c71306262c4c3891712fd231e1ac835b118e22c41ae83c31242133e2158f7286bb0d641ad835d06be133a458c3c9077622c2463c35b0aae22fc1de838d1f1122fe1ac835b06be47b421591dc917312bc12688c711b20fe446e88d1089a4ccc2bb87030d06236c45c9355066a166c45f863f285d2336278835906b60d741f683f3118e23341b984a7094223441ce88b123b20f242ab84d323fd242e48d83d709e20d641ad80ad1162129c485892108563dcc1dd8f8909a63e1a490c35906b60d7c7c2838d1eed242e4bf898b26660fb44858755130d246e25083d70c0b0d641ad80ad11620e744c184a706e618147b983bb1f1217347c34917873a15dc2ab48b186b60d741af8f8308563e32302c9bd0c0a26e21ebd34507ad18163aa86a50902245a27ac99113620fcc4d693d707de26821ebc3d70c0a26c21ebc8b1097a0f5c015824d1322244c34f89af09ea138c1ac835d126218b419586031e2e46b41de91be92270bc414f48b193220f5c4d7860513620ca4015848b1162269c250938d135522c6386824d1162556416682dd053e24c2458c68302820ca40c7835906ba1f3c3e4877110fa3b340b2944f0d6603f468690788c0b0f5c253898887af00ac245835b06ba195411084bd116226c425384a51356269c4c883d70e262684302938d119e0c940648931058e0faa458c24d0eee24c44589355128d22c6383832906ba0d7c12782cf12aa5564a0187cf0f92269c3b8887d0d063aa414086b28eef188c9ae455786b60d741af921508564802015c02b0aae11343bb84a71162262c1958329125612f446ac2f1263522c601585571dca202c01e8467089a0d943ef87690eee195424584a70942267c4c9870102820fc23bbc02b268a2612233c4671dca0ef440543f18d0613d4271935d07e2)) (q (ReplayFast.packedGroup 6 0x1b8a0d1c129032213cc01080bd034615bc2c681fb04a2389446b4251848a23b20fdc961048a23220d1c1ad036223ea060c1b3035e07f485f8251029600840fd8129035a009c0d8801904a602f406088fd035e06b482381a3043e3ca401d88cb11661cca129d3c725ca08ba0fec12904a607f401081c91235094e01081c9048a091c47b88b7027e1c3c45588ea83fb00840e488e4832f1c4c385870f12e2272417989348253045c4a4814b004206cc0d884f326ce255c0fd8129032e07f445a869f035a06bc10f88f1039242fc82390d704a6094412785291d1603acae545298a0600840e481a3006a06fc3be87810e561dec43180c100b2167c31e857925961e942944197804206bc79481c911e104a62798021035a06c405382230ade16344ca89bf015a166c469824527ee25b208bc14b036606c42799367004206b448a819712da255c0c785bb11a609244df859b0e222ce43e787d1022e029c111856f279d045e4ca81b3035e04a44d484af031e06c4279936712ae04fc01083352c02122c24989b50d1e21144e1863510be0c0485f8f3b044e087c08b45bb832e24544b68995036606c4279936712ae052c01081ad035e035c05695cb1e52088c114858d137e16ec59c411789e6008419a81b3035e1dc40b88165022e16fa0cbc915032e06cc0d884f326ce215c09f895290af04fc0d981b109e64d9c465894c832f245401081ad004e06c400c8197017a215c4618249122623b242bc197278e1f1c38984ab119606bc0a58021044e06cc85f822b036213cc9b3833512a60c0442b862f0a8923fe4658952917712644b04197922a13cc0108225035a06c445d8197121e092a2a2c1210595065e2558915036606bc09484f300420cd412485450ade23b40cb93c70f961f3c4438171022e0b0c16582cd0dce1bbc323938d09161b1c2ff8499131e505c4cd48ed804225c44b081911231151612481ad09ca06bc27681b1044603acb0c8cff0a8922ee48d88e48b7f0b2c2459424860b13cc0d981ad11fd052e1828247060a13cc010814b11e223dc122859b0e1e22dc98887a325c6213c435936f195216fc24588ed0ade1a3c98c414b860a06cc0d884f326ce22ec4ab814b119f0c7c9c58932829706bc0d8814b217122ee18281b3036213cc9b38021048a22ec4ad88c10b361c3c98892e310d6504c46748bb89e600840d981af036208849c589152dda22ec49081c9049e42da490c1b1220a247e18f8924919f0c1418cc24506310c1601081ad004e06c400c830512da0644488897112c2166c24c89132a690c16467831b0609244e2b788fc860b233c01081ad035e06c485c904f122623c409f818f03d60d043e387cd0f6e21c44888305137e1b3c9664913836206b482781b321ea06bc85c8021044a139427689110496246c48981eb1d2643f488280eb0a8a494c7978655220e00ec48ec27f2941246e46588ea9233166c71248cf836606c4279936712ae24640108225119d243e2c6890e923306cc0d884f326ce0084124895b12a6245e2cd84991aa523fe31482a091c31f3c1a045bb8f9a21c43e7875b004206b40d885bb11c2508a467c911049513ce0d680270362006447f88cf004208940d684e509e606c4125859101e2088a488c1ad004e06c400c88ff8baa23f6a81822291f7088c01380192a050b8e2f4924f05c5233e12288ce91c315bc0538222919f091c27b84e5044223f448a96ed0c5a244447f88fb11c2180c19588ce9223139427b862d036606b4a6388bb9176008449a891103e524560d981af22a5244e0d681af036242e40f6904e92231e74492490fab96088a0a5c8f1004206cc0d781c922a62522010c0210482052a486ce6b231d23f60d981ad12250bce0d981ad05e623f2485c2e7036606bc9b249078246020a482c2f512e9240e30d867a86873f04139906482970d0c010814b07f6090c0104901827e22aa47ec6230541237e05f947091bb0c6c4ab48db91860c6c46048d9882a108a468c0bf117122860c995fe912f4fac11e43d785c21d2a1a1c02104860f5c1a14435ac6639421ebc4e509e622b42c8434384820c66ae596f48297034c2d98db880430f5c483834312460ca40a58021035a06bc00c824911be0c64b7a85cf0112586218cc31902950d0e0a581ad03620c9e2c6822306330924ae5414b863206cc0d682a702960f5c483818f123a1c44480832511420d0c3e7884f115a2464984814b115a246424c890c862f1a3c363414b86320f5c4838923031e0ca421a8901064e1f3c3e387710f6e225c48a8317120a51bc0a58281119d225e1eb8907031e0c9c3e4887d0f9e1fc43b887cb0f62228419481af028212543418897267a058c234891f0502100467f968712062034488414b87ae241c46c814a91430f5c4688906886b0c640d981ad054d0c661eb89070632248c1948319124617fc1eb8907086a24544508896886b0f5c483891d0632248c2ff8711062e241434288d90869228645087d127c5236624e890c912f1254741432787ae241c19381b3035e225c16682cf26ca240a468c2db11bd232e24c938c86330c641eb824a86330c640d681af09da237c07992d32c310c661eb8907036606c49b38905063218a448043d7836606bc1eb915312050f5e11083d711be247c46582d9048e5bb48b943d785e224041eb82471239) (q (ReplayFast.packedGroup 6 0x121a5bcc30d042125d604789748e9b00e43a68d2892e325c4227844d16f12dce7f6829504fa458a5b0c14500592d1e2248b50967310f4a1a4b199d820e3c8d848e3867604840c440c78332031c0c446979abe238c7d943af875e1a5cb5d83ea96171734542c50b2bad299e25094550dce132a528ca8505c2553a507c19d2cb528162849176939b1e844e5c0cb047901ae03580670311272612081e08c77018c31d8222938f04442fd8d1a938b14149c249c3850254824b6c33d067625b467049c1817e1664a1549bf852a58c24dec3b50766159c24249bb8c8a19f20a4c149031123de5438a6703e60b5c53544b3896623da299c4b30a65236e25988da8c7b12cc31e49b9896659c24dbc4b3229926d6259915c936312ccb8349af89665b524d6c4b3296926ae2599648935312ccacf49a7896659ba2f5c4b30bd507a625981e8934b12cc9d849a3896656fa4d0c4b3247d267e25994c2933b12cca87499b89664c8a0aac4b302a926662598d5a8beb12cc2fa410b8966042a4cbc4b3168d264e2599358914f12cc453499189664d2a4c7c4b3259d263625992f88e6712cc399498b896649fa4c4c4b325651bf625986fc831312cc0c449879dba3b2c1e38e4a930b12ccb3795329307217c33c4981896623dc1c440af801e001405749238932248a4bfc03b00723ec24bec5d92cc125d6954803b296d25ce27484e10a8d25c65b2844b16c125b65cf81c9162525ae293877a8bd317a412c49678462088a4a4c50512912586282838f1291257640e842492b72d441b98b4e92b307b40dd4957806a07b481d494d806a4e44976894c92ab0f24a3d4953872645224a6c03500ae07b403f494b807a0da24a4c28126e9251e145947e928b03f449744038082100a171c2fd05c5250e33880aa928308f4125493f8856460249ec03b293d24de283827f2c3d24d6a4e88669267195405549318c16135c957492fae124a22495c9730a1250348bb49298c6a1c24937492784862c62491c48f093631aa3ffc05912450b2e16482cb05ce09a21ecc141073a0f343ff880910620f6436c846a924b125c8c84923885603fc22988270fc22054a6849218bca13fc35585530c1621e493487a71989038e14680e2923f14141e286a91baa0daa324c67f04d5049632481250881246e3839600923318d42269544922b125c9c649138e0615dca4149118c8a19e2487c073026920ce24c88329217103422041978b6e065a482c19d026123fe1c68f8691fb166c3a548fb8d6e04c247bc06d29cd23c638793d291db02b496848eba3760efc8e648e58e3635b2471d0850502415246ec8c3041a33b427d48dba8e64b0430d92f90f465102324c43f288e192413340018002003408a48d784865382469c5030fbe1f643c3886319ee5b84136869f20c1233e3818577289d232625084cb02ea5152307c5310a8d14ce29996528037006c30748c38036574a460c01b2dad22f600d969c9177006c5db48b780365ae245ac01b2be522ce00d966890bf006cb35453f803614fa42bc01b1a79029600d80a48f4b006ca4940c5803603123d1c01b29dd021600d80848f43006c99d40b3803602ca067c01b019d168e00d85a2841f006c107473380364bea09cc01b02711b8e00d92d88d6f006c922402d803600b227dc01b09f517de2fb846f082918f600d927f0ad25b5a2dfc03f123916ee2d094e28b3f16dc94f452981e604c2279c1ed1d9d0d6628092ac866b03f42f28cba864f42f474d41818c8a07620bfc17f030107f627081fc8633064c1a3430589223b52180c59b06b10bce3848b7285631a3c9de42af817e4f7a0fdc19d03f5095e021896684a71424b15425181325b62115c6412cad032e00d82250042032a0fec4e92b1107eeae6957e8347125c35b40c1a846064c3a9875925c61f3445286d3068d009e0108225004e2444060824a804f13cc5be8026832f0894125414b8e3224da060c4f32852009e0d981b109e64d9c06080270296233c4ab414b8296009c48880c1036606c4279936712b60c7c0cb414b82960c64013414b8e1e00842cd8191004e0cfc060856f2a6a052c0fd815d2691052e0c880210b3615bc7124027804e25b44888971035a06c40c888fb0042166c2b788bb2a69009e0d981b109e64d9c06088dd004e0c6c0d981b109e64d9c4a988e309320b548c841178f9e1d6ca114027818206cc0d884f326ce045c0a58027048e25044a6831f121624a20a5c117018206cc0d884f326ce255c4a4896d063e24cc1728304804f045c06081b3036213cc9b381ad004e00640a581a311b6244c12841a38042089412b414b818206cc0d884f326ce245449f938b123d04a62459602822f06c427980c103664d9c18d8325127e242c49340c1822e04a4060814b1282232c4a1414b836606c42799367127e04fc1228247117a252c38788ab1285030609481b3036213cc9b380210182052c4a68245048e23044ad934311c5052e0d981b109e64d9c47f40c182520644255814b09e6008419a81b3035a06bc0d881fd217e0bfc12780c10b3608ac0d193c70f9e05c415790c9064e06bc49a82f52dda43520d1c4f3122225c40cbd38b126903060d981af03fa42fc127814b06020bfc0108129032212ac19a80c1034608bc3d1825302e21c2c0cb82af048e4324482892884a71e8c3d081710562) (ReplayFast.packedGroup 6 0x4d2e38f96fca2ff191c33a501d93224f9a785d17f231d3c267848f0b07860f2480e49b7936e3ba29a4c56307614d1653595fd14e936ae21284271aea11b46d54a87ab6a17c4086c10d02122a1c132534388e2105299dc563076d4cce75386c120c11466023936b278a146433d525fa4be546a774c61b2d95158e2b18ee8a6474184b65532193423d92988c4dd29f1490e3379242a61b12840a7517fa2f60e348bf46778b1e19da957c043255d4bf6959876aa5f71b64a0c52f987ba535ca9352ed8e3e19d2975c7150d8d45860bb83ea9eeb0cec7ba50378b1e45827cecf9d02ae40da972c2c72ba94b662c385b125a70b1c4da52cf8e122d22965d50104d54ace27384df0a8d4ac62df9168a19300f486452af807600fc78252ad8dde1b9433a527f87ea0fac939c5412d92538292fd2b11bc9494e810898c97670ca45d951618e2a4582927cc7706522ff2922cc7506522fea84fc4ef2e09422e213842509421052843d087051e09dc7f75087a26209f480a4e1b9c361d7a275cf1d09d658c4ae495c49e3b3c74843908b07823c62843c3b9077a3c8a78ecf1d210e0f1c84f52438cd226dc460523f884a0a9c0888649082925161408944a4330e44a7842cb82420b2a490c27b12413e360c28f8c919f140cb7044918922233a0fec4ef03f9326e3848c9a875f16ac1d752158be2502a885c5f9221516262c485832403009c27d4991838e26428fec037287547c62af8d7493471c249d5455b8ab6268a8f6cb03153607245c851e9851e0a4480351e18bca493c08251df8cfe20725c3d4bf08492df65be8329170d1db65ae876d1849305e60b91df05ba453c56251df95360b7c5fe4c1794de453c5a64b8786562d525becc17064a2e1a244c489082e2df28eed29b0af1473e0868188a22b4454559956f15312ef65de8bdca38734a49d392a6828f17940a340e5828a03928dfcab906522a628d7ca6d15664dfc54c4bbdab7a46ba5a1cb4316aa0c7c5de4b4386360c945a14a97ab4e0ca418d8a96a37b097c18751b9831e1c1ca0a51b7a9ca404483e827d225d46c638086030cb925b64b68ab29677571c0f9480b90162cea5e1c31f1785407e5a68b5b060a2d4a5e6c31b179925d61e18974971f2a6458081c9171d22d645a901e8edb30ac3b68bc4a35f2ed41918bfe82171084085937aa043408421351a396960ca45b544b7896e1bf28bcc8b51319454e3489152818f37fc0cc806b018e0792364c7170d9145de368864b051e1d028b0c85f1f361ae437e515d81420eca8abc18f068d454e314901ea29f0b6c17081f2819f08ac30d92c10dde190c067901e9dab1bc436446058c0a3b52823ceeb21d607b48534e8b9d1607c40f790469d1739ec0f58e8aa29b45cc84081f11d8944f6840917303d6435265bce5f1f9207b47d948b399c232dc0f68d4a8c0b22cc321860495ef19440aa45a395ee168a892c1c703c6264667089908b474fc42d1494f86aa253a891d1a9202a475488cc9492261216642c849b091e310a88acab909362aca885c30b021a09aa87ec315028a331418850db83924e7a7b3c25b1ecd4366249848f184943462498ad4a1532aac8548b0ca173308485c8c28a193010477d50c58c9a14f285fc1eb21e542e62258c248fa71f4c54d4a878672062247bca8711ed42de01a9476a157042c212435980b20d62071c03301c542a60e48b9aa13b2aac5f182d519fe2e6a844c05900ae4342842cc292c222aaa83ccb6f1cfe2d320a3c353028d41968e9905ba0b654ba7c7c339060e3e3a827d04f23ad416e1e19242a09f46ac80b89492265387e0f181e109ba536a47bc8f703e60b8470f4a8995122aa416b8ae6a0773094615849b206330949c68be2a04317dc212501f8e2e1b1280dc5eb0bea0a9a807d15107d53ff65b98ded0726362a7f6c18302ee04ca7f5c7090cc5326e385870119353f9e28285092b1e42d27e2c09907d5269e2f589a708493ee637a86e90cf1262629796788d2b0ce437e89890d293e6e42f86749f1f06247c6c10919893e2634d954a9f0b17aca294f8385620eda7bcc4b307153dde03581e083d326440f44f758b621bf27b9cf7d2bf6394259cd073167240127b3c2e727f93d964c881e6824b463409243d989260f62797c6ef229e157434ac69509f512de25b864d09f53ca689e827d204d2dce7f68b732b0642aa47fc8ff1ef93c86846838d212d3c7e1de90a09e2351849174f0bab7240c2784cf051e220eec7844f078a660e22325d0251cda0e3c81545b18c9e192c27d45ad844a00842d885ad1182551a774c5670df93b9620e867a967309f489240d58cd219bc37e406d80da2ce204dc09b01a93b768b991d50cb2471a76dd1a9071a46ca33bc85f0ced1d063a091b29dab3a4c37786049d9b14e4a314ecba21644441dc91189d271874746c7150d89389637786e50ced36e68ba82951fe936de28a94ba9b6b1af42f54d9b825a04ac4d44d77825a04ac0c44d6d851a4212077c1d90cf6144c42f40e581de03940c44d5b82821a0ca1f4d53acfe0ff23dcc507007e1ee269ecffd082e4002699c5030a0e4112686c03b20b525c64b881f2930723044c14ced860e088a66ec295239533162fa826699774fa467f852d0a91304e37686f70cf117262e49592976f18a45cfc24705f124ee2a9893a9713304c1a34b7d916e)))) (q (q (ReplayFast.packedGroup 6 0x2141ff901b848a03d407482f92662238a163d571084e02141ff86bf004e085c10e80f5058e4b64a459481203648fa8efd1df25dd434624c90d0a9f30c945f154f78dd214f2052c0a5026153d60ab8fbe8a8b151417c54f3a2fa4eca862c381218953c64c888c29d4752b43688ea30cbe247265fc0270b1e161c35f8f9b10be17242a389b50a5e32fa0a1ccf102860e4c6675483ac3243848594b8fa91e520a4b6cce112da46445c754efa2aa0ef47a653f3815a27f2967d2cf1555430614782912051415e75090c103da415a967c9d7156a2adc9678a5ca76f14b44da4cbf99e2050c1c9838d197d352e67891491a954b6619d858f25b14e9e0f68e94a7272f6c18d8c14a6670fac1fc4ceb844a33aa95fc99d269d09fe83b912904fe46b2185c189061609a28f8c1571f49442e129850723f5438613b829122d54246188830f0dca05cc2654f7b87de3b4e9fc824a979b272c12549cd939a4e9a5d0cbcd17e12d26a6d824a968b4edcaff4b33ad0e4a1417c49cda3ea3e941de921a81cf53cc073476b84be27320e8d0911da607b4870413b84ce047409840e783c63ddc8858990810b085c0a480850a2622b407394bd02764ccc17388d501e62ccc125413b85de088417a876b01e6092a073c149115a021428982172cfe0744a1682e701e6092ca5e8b32810b052410b821d025604b4456931102760b9c46a8b4501ce02125a2d34d04964fe41fc40cb81964e4a09dc149042e087409d80f3084e22b497e931109421094039856f059a367c12591f1044a2ccc5a286971ef60fe49fc81c716922e840fa8a7714d6273c3528a7a97431e443c6875b10de2bc42de89fc96934dc4a3f9080968b0bbc95c82bb103a4fe4a9e4b33a9b60fe209dc149084e22b497e84a1091610942008073042e087410f856f059a091411f82eb044252148c694e103e6539c09d8b330b7a21bc43a886b0f621d6c971870915e22bd657a8b48966727f45c58b45031a4fca57ac9ef257e2792578c0ad01b904ee188830f0d0204ec5788a770e122d22578caf113fa2cd457a80ad03923caa578c7090b7a21d43f8846915e227e45d08b32a9d327cc5b58b6715db1d5457654e793ea2dd45378b7115de2cc43818ba1817a2e825a4c9cf169229629dbd3b70b793ef67df82932165252e129894a9e47184c35c85331185052607983fe810b009c15384252be207f4a60826b02920212782c55f291d23d6b1888f48ed70cf411f82f90cde53922adc55b0ed53bee78296291e463bec0ae8fbca9cb19a44db54e1884a463434b54dd8dde1bd437b84b6821b043413354dba7f245f43664f2382ae056c791503ba75640eaa6bc0a306120842a68c3bd0792487aa67c0ad149d530e12d8f670dde0c42a5cd5f917f1469e8d3857aa96f07c485654b594d20c6c53554ad9dee58e48fd51f3815a275288ad1bf222918368f9801d003e1832a50c6591f55440e2a9855122054d86637844d18b9265e22793b88cb71c2c9b0870b0cb509d64cb828d04ea3f8a4cbc997203150fe00f9488932f09cc89a4939932e50fc49c46e38dc61b12038c6b700e152762d893e8a0f3122c83c4939932e24e29f9c0ad27e5524e7cf8e5107263df2a48c0ad2c01520e1f08188a8330c24a0c4fc581263f12a3ed5cf2bc5468e9d891a2a8ef275419489e2a34f4a6c1b34f6b9ed63d848d583cb234d3f8613d82931fc151a6377853ca8cb125464a40ef8b9e16140775463848654a2a30c6130c4a13ea9f8c42508724fc208bc117063151668d78aaaa8ab2b0454d8abf091e4642a27c9a9016951065588a9900522ae2a1fc20d09f52c6658c91a4a3bb14048ee8368a81f503c54c8a6d05ba2adaa1dcadf15460b7453a543584360aa2a18d4b903754ee6af693b8a7c3007c9f0542f881a10dc9a44e878cb23a1aa14c41d285950662b4869ca82f2ae49eb8ab0a81301bca045415894e1b2a162c39f058929fe7bc83ea8e4b066c39292d48c7b048ca23967903cd06c60d8863c85a72adc53f82d314d927464e889e0a82714bc7bc540fa29e2fbc16f8b4aa81b41c4b14917aa817267427d5409aa920e14a7f853705914fe62d980d3047924e649c84faa7e3109421384372b6d4f9e37e85330ca54f8600e814f00d54f7e01b807aa7a703f420145658aca15a44c553d19d261bbc48453cfa39e09aa306c14f0965181e30684d10c0d4f1e7e381ed1cb914e68be954d010510fe1cf928522fa10fc22085392a9941a632381d8824f34940f0952903c6049cb3c4db99b7241a2134d1cf04d14b2633f92c89cef099c8c68e7697c30c7c1958be091eb23d48d453bd88f6108a9dccbc1064630729d8c32506562fc29d7c27d22514e1633785eb27094eae615832917c54e9e8fa947f21594d9e5ea831b17fd47ce9b3838a972b33b41534b07972a2a940e48b06863b0c748f98b6aa747474c8dd8f6d12ea42027bdcf7b21194e4e378823c9fd707d43c7888b1fd54e46273934d117d2f5e1948bd6a6e34dc45a6832916e94e1634e80d4a70308140fe826aa06f161c81b4697a2be1a5a9b8c32506562ffa811d08721013dee8fd91e522124af48124d87a0c6361c8524f05a0463dec0ad8f04a04705740ab9022a6db4abc0df5367a63a14ca9afc8d704454d0e213934308494d761478cf6a6b313749c051cf8212473a790cf21214d) (ReplayFast.packedGroup 6 0x31da00dc01b10be26ba7e7c6e729ed2d867e78b548477127411d4561861e15845b04c9da89a126464e453d8dfa14f445b50af969a55bc5b7423b89322b8204dc23b01353e6e2ea8a7e9b733e6c6dc8287050642ba837c6130d721af4a7846778b0e1afc33b4af5a0de562a45ed4c91179248e4918af484f706bc13d50ab84924b92765c0671d9542462d790c49ab715aca6b42c789760b1a4ddc71f1375043e245810e83af0a040eb4929895e24a264cc18d272d122645b848891bb12546ad48c7918e237219ac28106690b8e13b82e2950736dca4040cf804e033a2dcc5b9150518160138604936f2b642478ade8ed73d3c0ae815b1e010986130876a893726dc24d848f19313d3e7fa917102b23d3a21ec43d031141fe38c95da862f1c6425183169f773eec8ca4db9a0fe0a2c8e84d6d9b723dec8488d6d1f65424614382851f8536e66dc91e920ea0a4c7d8506f8dce53727e7c19513e13eee8bd83c71eb532562498c949d33126474c4f9ba0de45c27bdc28905060a2c80c427584ea56b2797cedd03e50b6617082d9140533768e78262918b337446295851f752bd6ad28af4942357a4af0831b142129fe03c851529760ffc79796db2baa4c440ce94812662522c9f58a7f07f12dce5b981f29e5f22b41ff4f2387f63c7e366824a9e3b12645b64f1791da1f3a66ed01119ba41f25bfc49316fd3c160c680ad02824e5a3bac0630ee9327e8be86cd193d3bee249849d18213b6e7e790ed1126439a5a0cb4106362d42765c23b03c13a8e9eb8a7281eb03d417c4e699db6471a68dc017151f346c2748d1c84a7442c129908c8f772b1c55f8abd15022a3c3dd8a6e992f402414a91ac97870ce41314bb380ca4de25d0c0bd117122f6013950b11792e4e35e8f2281cb0ce40724b69a2720e3c8a2496d864a25b2037c06f0e812bd66388493192d26ae13185f9062901c635c86bd135500b6038802c936f519464e49878322131248ecae709362b7a459c01503891eb636093528da302b44f045b1861e13aa279c71f1f350bb601b80411cad09fe84f93110a265accaea83ea84f71ae435e861529e1050e59e831b169503d62d8854481d3463421240858cfe15841db407980f20bc407480f500f250b498884a106960d2410b808525fa09ec0a18027043a087c13f865524860bb4b2e92ad2a8e43f44dc860d0da23e9ca568ea30cbe24741c98391226d09fe04280e901ea4bf413d8079048a427c11f821f292608742b79453059a2da4a7081f329ce4fcc2de886f10d61ec49718709015a2bd203cc0e9213e4c4410b808501ea009c10e821f00f25acc028819d014901e603c808501ea087413f842680f3085c04280e901ea4bf413d96350286009c27c8079098e4c445e192431e5e4bb4aa3864721f9107e15c82bb061605fc0c44079810a03a497e827b0286009c988909f00f2490ca294079842e03a404280f525fa09ecb1a84f92122107c8c6867f103a511c4e3821f292608749b8931109f20bec7bd83f90f5a0e2406b8f1d00a6442c03c815d139901e632f82911d9626dc0dd877d0f0a49a43a28e6900f2261a275cba106462eca13fc4a1033a52045c9427b84fe03d4074827b0e3e13ac31194e5066e0ce427c44eb81ea09ec13f80e9042e0bd438f86750c8e551c956949721fa088427c427b843a087c042827b042e03a407a827f2646014414c8513004e52f427584c9014913ae13684eb1df509ee13d82f101ea085c04280e904fe09ec10f8427094209b410e93ab237e22cc7bd84f3086922ce07480f504f6087410b8427262254fc45983f904820b9c0f14cbf97da0ca462648b3838e338426483ef049608dc0c48f0521962d2213dc08501d203d413d842709922d749e08245047e53a2279c7ad116658c427990dc96e70c94ad8427b81d24c4413f80f5010a085c10e821f0ade109c250827b16e632fc78b855f2bce1eb495583ef259d3c5e78b88b31e493c5e148914923f5352e8a49028997f0cac5634b73899254fc098427b81ea03a413f8427213e4c44042827a936f0a444a5cef703da43ca13dc4c9043a09ec9e048b39e3e423213dc23f16d242ac09d948321c209ec831427f843a021445980e90ab609fa459c8b31a9509fe07a9387010a087413f86690e3e252c6a589b6929719a438f88b3136d09fe07a93870e3e085c10e92ad2a8e19d4b2e89a10c8248fc9c392ad01ea1c7caa389a1292e085c87e89b90caa087410f8cbf097609fc5b98f1712961f6c4158458a70f03a4b78821d270e09b465f538781ea03a4042821d1786091411f93110ade42acb0c92cea1572da40f14cbfa10258c48d44bc381ea0214405c2f9033a4e1a27cc80b09f22f0a64fd52903c214d403383ea993744548d19618950b4644535480b89f2202a4b6c32b155103d60748085042e087410f9311213e0ffc07a896d00a2009c05296b320b925b6074896d07fd192e0ab864a92db427c98880f5010a009c10b821d043e109cb598051004e0292163cc9b0e0a1c3c64f40e9915a03a4163861b010a32fc21340e9858e0fd41ff8241048a03d407485870b1e009c38a861b1f365af4542897312da1bcc35d868f2156107c483841492db1c541668845131a2684245896caa072d3418f8bb4aa03433c0f68eb8a0374cbc79c42c7915a0b1c04283ff0c52406a163c8ad058e)) (q (ReplayFast.packedGroup 6 0x3dcc7be8f0f1f5625247a445fd8a0a3752294c741224512266628359079212220d1c741034513dea7581571fb9122679a8fab12423d221acd11b1f52410491c916900720412105c20b1efa3ea41e28fa48417082c8fc83c72469082e1e583c923e9068e7b691d323523b148d983c906b103160cc80b300a2009c47d824900f2088c10580a32902031429482f502620484a45933104823ddc122966109122a5c27593b9208e13dc22794ff07de2f72062c19902620484a45933104823ddc1228249016601e408e948100a20be4013822311f6028c105855b09f20be416684890ce225cc21394e12116122c062830903451226b0c96351556416c244455b8c36408474645298c520a9c862842689ef192ca49449b826204840fe813a891b19c49294489a10646ac763894d21ad11662279046881f465480181591eb502ce07980b287eb1ce4a93864d266902ce059813487333c745bf8b6c86134644184436d931a152a184cb471695068e06295fd169a2bac48b8b56818b2bcc5aa896d170502ce16680c503320924079948b27d65204998813111c6047408f8027016609140d1932905f21954184850f0cd619cc959959312e6504c37e836d0446156c4da868f11b10db6120836d0422005492b436d833204c408e8027023e02cc10b80c527d64ca499888e31f1a1a5c91e824103c20914a40948b0492035c1059193268e1adc20a933b24fe0fac24d84bb06da0e648d183f512b62bac59784f7039241221fac18f06522e2c47e8af887334ca422c8bd886db29ac53d832909190c2607993eb03324cc44718131023a009c08f80b3048a068c12081e1018a09249f5933111c60be495695472652009c098811d2902522c16683090ade145410b90370a7a0c5498896db0d2e13e4244961914e61eec5348a6b14f61a2424991b886134fac99888e305f24ab4994948b044607e4746830919ba13e434b9619296a29a45358a7714de232ca2d8a750d0a509c53d4309a7d64cc447182f9255a551c9948131023e520416683131f1e04ec8c687150e3e13a41c583092c3214a48234309a652445420788c52689068e124966105ea03cc166804f018a0a9c0cc8131023a4fac99888e3291609240d18515042e42ac18494bf04d626c421186bf213d0c26013958d267e50dc98884fa83470664098811d004e047c0598223018a0a9c9f5933111c6068c00a820b1f22495a0d1c19902620474013811f0166088c06282a727d64cc4471824103c21adc96585fd06da0664098811d004e047c0598223018a0a9c9f5933111c609040f082452902522c124958d286e0c2427d83990c220fd455787a50cc24f9c3949603082e068a330c02704923f3c91792310dc62b8435587d3093239fc5544611833204c408f9481018a509c1f791bf070e3f3c2658417081e068a1ccc19901ae0e6455791c920fa3b0486996090efd0e66124942707de0e1c7e791c70996031c25083988a7b26ac09d4529881e468a27acab50aee2ae20a3c0fd028d120e77b8e6d052a3a1222cd23d0492035c2418459105e1d1c27a8b5f16d62d8c5b393d716b913d66c584f52135120e91e824901ae59dc246849b072213dc84a905921263c6c7db8483213113de0f690c31f9a16fc872449b8d263a04a4f8ee31caa25d477c448d94e229bc53d8ea314ed103e20783911dee39b4b178e848907041c3a6440fa41e480c8158893212d0e665568ab5282e2aaa0d1d225246240e444990a681eb2b142268abc818b03140798134818b03cc062924b083a59fc17786110c4619a4337867105ee14a4166841b0a2e17fc0cc824929164cc4098811f24ae005400c83f50f4a068c491933b239a327c5be9371276603d20d1c48300ba0e6207ac1a30919031e762839123650316294841d0836145c0cc8249018a09b414c82f105ce0a74b3080f509960fbc1b794bb24ae1b943769331002a0c4c4de8249081e4c44063849b2c32420489887a92029103e009824103c2103c24dc5fd152d103e06b93a281eb03cc2948249018a0bc43949661053a0b9c14c841d0836145c0cc948b29024cc4098811f01ea2abc207849b276637fc4cf81e1263a08c4187440f84921ca40138483090a363c37786f10733272429e40f584920314b30841d245a031457e9331049259841788529059a107420d80f528ea120cb6d91c7245e2ef41e58f9e81eb14a449140c58a52145c316840f083a0664062942929764f02062d24b0492145c9ac85430c5a13dc8309339059a17fc1b08199048a0be407a833b0242031c098817d00e603141cc89712b8a126e42c849b28be1134645849519050e6633088590732126a4b6c59b16b119862a5922c8a53186c0cc8629048a0be40908528891f25b42474399873219824b6c44f089625b2247c48f18821124642496d891e30da246cad714ee2a942468ae48347064498488530fa2068c535955914f5068e9bf8aa912da068a8b8c4bb093231a2570cadd158215dc57051458576055289cc09d22ba4932885c5cb178543b623d83b2a1cf4ecc21a83cb2c791b8e36294690dc515662ac91e0a1c30eec8504cc5998a46a2720c03d1c813a564908e949d573ab41e28eaa998b47ec89d9109124247e2092d44702492f0e5e18cc4a19727c473f89faa18b109425281fd2be2105264ec35106a647624d7d44d193a) (q (ReplayFast.packedGroup 6 0x2d3430e94151e824d9c5da831f169a1874013858f0b0e13cc7a093670b1a3d049b38bb5063e2d3430e852b05ea4f446098bd89f3b2ed418f8dd516993da67b48f4c9cdf1c2c7374f69a9721c2c5d58249142a06441218b03017a2f8c737c44f00ee39ba7a6c06d07fd3d0619496e4944f4cdc82f9320889728bc513844b14553abe29881e5002614449b582e926c539d613993d29b5315744c54da1859a243a2cfc28d125d06de0799622823307ac992407d9f9a431c7b9906700fa07b4757916b22c6360c89f81191ed23eda08ccf7320ce3f34863807d22d607b47578d83227e3d048b696e722aa0eec34b947e80fb046489f8f7320ce3d048b68503036e1e143a787450b3e035c07980f11d5e3d3403e801122963f7490394c521f5167e7b99067023244fc7a0916d1b423d344aa859f22960e348b1459f836e1df49358da11e9a3dcc8338119227e010c3c2874f0f02218c7a0916d0a0634b48aa8011298a0f7487d859f07f136867b99067023244fc0218f4122da06dc3c287dd1b42004c0228eaf1b52558c8aa4da99ee6419c08c913f00863d048b68503036e1e143ee8369071e45ac5bc914a9b43046489f8f7320ce3d048b68503036e1e04431877d24d6085487d822922aa0eec1a794d90b6e0f4c1fc4229813202d2113c3c524cd046608c8f4d271245aa08cc1191d5e360c8b541199ee6419c01d8f4122da140c0db878110c61e143a7877d24d61e247e690c71a5a455402e914b023208947ce8da91ee6419c0db877d24d600ec3c2874f0f02218c7a0916d0a0634b48aa805d22963fcc3c48fcd218e04641a98057002249a4a5592072dbe089c1148da1027e063407c8e749b433f3486387e11bca0e448b14257872636820dbcf7320ce095c7a6803b0d2e06da12bd16b1ee6419c9c48257227d01f602c838f00f93f767a68f7320ce4554a778d0c9f9f018c39d4fcd9ee6419c7e6916b0a62090cb09916d0a063f7475780351f9e3ab489f94a722c53f3e8b585311f9a090cb09916d1fba3abc7b99067006a140c3ef87871f9d3f767e6916b04864e749aa854a9f9b3f348b54fcf8d2e06fa7e6c53103c64d540554fb78d2e58c27ced27321f51e5e1b387970fb13e4602392929f1f14bc9284f7f8a3652ea7b9d13504363d340ab8ff29ed3452c1c6916b1b0644fa7a0cff3043e3d340ab91348f2f1e5c43194ab06465b8279ac5530aa24442799cef71e4f47ec1c992309e3b0cac1948a6a9e3701ac4424e4186ce22447204f0d808200f47894b999732228277dcfe1224e401a3e0d2690f81250610a89408dd71b9c3754bcd84262f32771c70d0cb925d686089749dab140ca184ec181661b32756c50f0c1d316e25784ad18b53a8e02280ed134936d67568e9f0d563aba29fc53f255931a68388659216523f647e8c688ddb1bb437986c6883f107c08645c589c2137493145838e2e143435c85830b8a36d4a054e9b81e63a1e02396229d034634a3a944a9bab0bd431196149b87132c39183f887eb0fd44734d8fada6353ca404d8b85d6349268ac5770b79325eb2c88a08f271e4c0fa4c85990a1c3ca654c8595ba1c2456f4c418aa6080a61bd2af21912f7631482b08d6b1c1c35a4bd98a96163c2a3852d0e2a1bf435c8678977b1ba476a4b839e8224847994b7fa49203725bcc52f1b852326250840d1192132c377957285030a04a924089802e007c0444b6d8b1a01e24d3c9a7211520be417920494e70e042224447872629ca0f4c6cd07d605f40bb8183088e07a25b1d091116d2d1e77d9596956b4cc40ce84b315692cbe1c08af4956b0fb40ce9481070d29ce1c68ed6857f0afc0f14a718baa01e20b0c18d015a058248bc9171d0929a690783911ded27262068922937b26f47868f9c937b40447b48159238926d62a8852893571b746f0499fac9e495a4bacc9720ed25b628a807892773a6c7428edf1cda4af477b49178722425a47ed171192923662fa94190df921660ab8f7e905f149c87546539c8a004475645f3886e14dc2f9865289cb152c95984e50a1639e497e885f13691fbe9c68b4c8fa72dac5b3857716b91b1637486f10d891eee08e81328daf1b5c32e47a98e321b123b6d1a3268e050a299c533071519de1c98e848287050c23fc3250fdd0f7e0f88ece82ff0f7c050847f02fd198636086768ad3198452f409f813e05fc2b48b788e530e1c1c2801324111b8ea7c8b5c8d7f154c29444eda44e3e641e5922889cb13b427285468d273f9c97946899a2a4a0a330cabb150255f455e447f88fe0eda325c28123a9184614794988ab70eec49d452989fe15fc94d928880db03c403644f7a75e41da24dd3df006e53f2246c85f28e501b6079806d02690e8e1d18f5109c63a1c793448983d64372036c0f300d90d66843904d2045070623a915c835b53441e191e4834740c486c8c22833313e4b0c40c5a7665152059c39f047a4fe4ad740a5a0b6488a036c24500da0314059824901ae01e410980a5053a0a5cb30852906b21842052c0c5033204c4998948b0242084c12480b300f201b408e948101ae126c17c830f0ab613e40d19647091901b6062819902624cc4a45948101660924036941329fe363c1f782450262048499881ad00f2084c05281c109360be418792c109f258d4832876c86b333141ac8489007a22a4a1c84f68c23) (ReplayFast.packedGroup 6 0x4294a5d80ff0bc613744cf8d71212e10ac204881510f24a44840499f81da105cb5288e681cb06b41e1820101ca086c7df40e58786080420e8e0509c2146c85989a9212e105c85280ff01ca55d494c875f133e20542148d8681cb10748598417214a178c07f899f08524a14204881f0ed24a64136826704ca54ac072950a933f01344cf8e1b81e253224d4c41d1c0a146c4d48417214926a68538391216603fc2f189a904da531c146907106e201cc85389170856102440b8731127e17148254e0587860dbc10049a981fe00cc2158e1b022908060278f24835b08047c9856f035a013c81782011f260f2c90d856f035a4284720841d11264882100c2010436479490b806d13520e341c991ff0bae3b7a4d4d0a1205e4794b18828f2375033609189a901991a1e2e583fe840340bc100804f214118c607682039b3e5762100c0f115fa488414a8503009a381470480b50116025c4398893221e1df43c187812426154c934886910c6105c10182012436127494385790c0e1a1c318870908cd39c6b4f92829c83105c9094d338f0a00fc14a928c869f14041a74257806e095a61bc0d31d8106be0d7906e86171bcc18547ff87221ffa539c7191a65181637a86048c9b1934539496d86c230da0a2c1452379028605090ec8137019c04d458b8b1625b264ec3551939098613694e0836706cc130427fadd609fa49cc501234d17e6013893886730ce487e40cd80da0332042d27701090c2e2fc830a9b2752dc8ca4d4b851a58b224dc5012c3a126a6a0c4a12ca134ce34795d0987705ac4554c39833a1284265497b9e3a2aa41928a7a8ed71dac7a78f5902ae400200dcc3b1a962aac6998c3917c6163410e801b1852152c17083252819006e10e8c3b1a9630e400d82a90dc5006e38a8c3912f616342c785870d72006c3f74c3b98722f8c166858d184e1c4403c804f18762d746a095909a9730e45f1858d184e1c440c783451a831f34438856f0b7934ce61c804f0dc630ee2c68629055201b453f4c39848e09145da82451f35110622184410a6e0e223dac7b50e161c345f547b5988e1c4c5f74489891242323cbc7970e221c1c63a479797f61c0c5ff46fba8d625da156c24729d9020e82186fb1f860ab4738808305d240a481e83930df63f0c1748d4a8df70ba4814903d0f6a39c41c986fb208a14041098fdf04363c4c3cb9018810707b40f88fd30106401a609c5110c1d22ee96388ba85d3304c0278fc320864e2478986fb1a66143c1568e7105d2183c7e981ed1d2e02b455546fba0860ab473886fb2079304e821850f05d2304caeb902c9827410c1568e71072240f25eacc39184215dc61d4b3d81e60fe23ccc3c32385175e022962285d3176482140838106090c2eb40838a62078c15b807d27ca007480c85d905d2183c04182fd09be08447ef45d79a8208e41188fdf05d20bec2eb807d05fa4062174c2e908fa4112174c531055a39c43cc952903c63abc81682b70106183c2879029071e152c17486971679020e29881e3056e4f9400f95290b02151c270850f0a96020cb64927a8f3315bc1568e71044a08c47ef85530f323c4c10d8fc3006a34cc0ff92690efa06fc136860f0b8a1a5a3ccc0a7055a39c4a5587990bb21f7481e8ead205214041e483931c81175e15b873d2a3e007c4d886730bae4d8a5e9c06325252ece02492928f6b0ab482147979e1a14e61e4879688fb173c285860e855b0ab46c19028855b17642a5897301e602241b082ad120e422c1ff42ad81e63a6c58596231f8641140228f1301e606d4b528bb32052410c6a796c52dce14bc1e983e520660ea43fe82ad0f0e04b46b68cf6855b02acb4385d91a824cb429c924d1fa611f4156900688fb03cc055932d0bb202246cf836d2146092ca6d847d040a053a156cfc303d619943c187b5059a071c079808912e6152c32a8cff055a01f415482668df7142c2e68d41121e0b3403c860f1332013c7e98fc30df6015c0f68bd301ae0914836854b155609b40cf91ae97a7173453f46fb8722410c585902c830f061c37d83ea97a3127424c8c4896c72d8c25b4bc58a16561c2a193b7262102ce1cf93f92c9a02ca5dad31b07fd24561e28bd48fdf01b412545839b2638da18ec31d16d62d2c5b2891516b901c6289858300e116d69b994a48acb01b4b6042358fde2dba0d8c5d90aca06c41f182350b6910f621e86fc97574e9c85d48598a0a182a2fac859204d107e2fa841e967f0aa457fcd6d03e528366d28d6c90bf079c27493ce8017002c0298201044a079230ecd8302690afe37786e713220afa302c6e705762f0a295cf4126ce22b4302831b0a55181659f8f4126ce18145e9885f0c3a3754746485f9e824d9c59f860517a60bd4013885e8c0b2f145da806d141a18145e8818f1756304c17085950e9522d638682e12a8518165da8f4126ce2cfc2c6860517a601b4506824317562bfc17080bd117201dc5e2460585ea22d4302490982b639fa42fc58f0b0e217c48448b5804e187445a4c13967e09b47a08bab05c222843e587cd0f1a21c403b85bd17324f540fb4b3faa060c6c1928b3e97b3090c581452b8a563da45e9452b976a0c7c5a68f4126ce009c30e852b29723e74749935b25d62f442b7848b0b1e161c42f8bd9275228525ecd2d925a60cf48f68ce08a573d049b38bb5063e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14a41d48d2902a61cb4985957b28dd0e7682791b5071a47221bec0f30677588c73443318bfa1cba057c0af043a25f482042ff8a223e3a057c29d010609b405786ab05fe0cc419d837589fe182c9bb88a88677086c14e8083015e0a5c77f89211df90cc6198804f015e0a74041821312423f62198c297009e3f9217fc21b053a020c05786ab09fe0a5c13684d70bca3bfc008857f10ca21a4303865501563fba057c21b053a020c14b8fe30bca06ac27f826d1e0602bc02382ff201200f448f90132526017c032806320163f2469090111aee340c3ea81010a9e1544a47900c85ff3dfc057c0af0207013c804410186a625aa057cf0304263f5c72f8031053a020c14b8fe30bca09b448f80af05fe023427f83c901b247f406d84ff0792154c0188891253a24e43ea86a302c649a4a0f951881b30e4c80840af9e06397c018829d01060a5c7f185e51a3e348c13683c9123e22a43ea87df0f4e1d4412c8101015e040c06c80db27e90af615e8f76865b55a43cf42e390d6080697187af2549061e19d8651114d05c636786d682a3152c01385870a1612342c3815102e2496400b80150a162c2c2a5866b0e2a17242a3897309ca1bf4211868f082a5bdc4c481750306132c1f583f682e3496400a80130dee1bcc0c286ed20fe105c25284432dee52240c383f682a33ba42a540f980922f4a02ac08d0a020d442a9815302a200c494e8939112247f438187d501b249a4a8c859b0b8221d40b880f900aa5b7a0dec2b7242906b60608095035a055c04a805d236506b602e902a81830804787809500ba3e1c281856f01823eac14a88730efa1e0c3c087e110d2218c6998f99082e3e947cf86a9250e181c26b84d50bc2177c32c86570af23d6c02e8f871a12341c685926f0b32039472894bb01e62ecc6cf84df00be0edc23d8d7681cb01641c8837a8183107428b841b1f4a13b4a5d8f9f1ca212643ff4095835a0eec1e1801d1efa03040728f0f012a10747d5409590e634cc20b8f98803b024c01780e5035a0eec00e902501f602548fd91a923de140c0df878110c61544b3e86ab0f0621a46ef8ddd2476181c2f085df0cae08549378331221102560d683bb01ca030400e8093005e409407d85030129024e0d683bb003a0394049902501f70a3c8d44093835a0eec072801d012647ec0608503204a00fc04ac1bf0f0a1d9c8b780ff083247aa049c0f1035a0eec00e80e5018206f48128ecf10e61df493480b50116025c8848c4105f64af41128093012a1e0443187850ece49ac14a85ff19e2140c0da8551084a3fa494c80fb01fa44ec0fe92ef297e0b8c196818903160dd41d6845b09521a7c2bc82a90b6e368a1bac3d3299a0fec3df85b728de15e2196c2b928690b8e212950b0992422ca278439288d06f607690250bfe06f42f185e523d644ec94795d92212022c439877d24d2310417d94bf25de0b9ca1a41bd90e61e0c434923b2351007606080e50a0606b42a8801d083a105c041922b083a06f477b80ff065a466c171836e865b0a240f8949885c703c426e80ff037a1074171861123a90b8e20e8ef703da0854879911d23aa532468e82e300f906f620e8e3b009a03b420b82e9245603fc19681bd23350cb6144949903d61dd4879401d8c6203c40d680e501820dd41ce801d074221cc3c088630f0621a4026841d0aa21024355923b2cfa13542f085df052a21cc3c188690c0e195c32c87c30f0a1d143b3877d0fc200fc0da8001016a025c1be832d19a23334233893a86fb37dc6f98e7f22190cc62cd92bc865b0e4403d837d06f60f54651892906620cb2204c41723810e8644980e4803b0e740728295009a0304281836f09ba105c1d0839f0716014c00e88931dce43a40f680b501ae42da1d0c0c1082e0dbc270839d009a03940d6928511263b9c078829510e61df43c292690ece4a6407b80fd22b602d4135809705f64cbc889439d81ca03041ce8417206a0e847368409260e4052204c5e30f0621a491d901487430dbc26e899f1ae10e76072850301820dd40d281ad0aa20d54815839d1cda03b420b90350bc610ac1d0877d0ef6149c3ba8fd08743178c80a92a31a8a48ea1cec0e501820dd481581ad006a01641c88417206a178c215839d0efa4a8c80a4375a072030420e923106ea105c912437581ca06b473883a10bc603fc14a803f034a0d54439894f0efa147c40a872b0812014c214837507164812060c1ad077e48b40d683bf07863e941dd91f501822bf491b40c18bfe108c0d683bf207e0f0c7d28631018106f6095812d289d03060d683bf01ca00fc7028503052a35a48b281b51de20304006805700b25264877920b25d2364a060c1ad077e039428183c31f4a0a54778803f1c0a35a48b281110bf60eec8fa804d036a06f46c994b7276607b415b92e904d6482c10a88eb05f60e4488b87c11eae030495e41bd8a060a54078803f1c5a38c42a881bd0f0621a430586070bc2177c32b80b5012e445c76a8e7f88ce4af2702c1ad077e1aac8e640e581ca06b41df8e05215935a607e85e51ad138161df83c304363e921cec7e1102a0de41ce840481cb06b41e183bb01ca381484647c1a65e1f041964e41835a0eec1e18e0584363df22acc2930ab1361e14b92ee935303fc14994d5252103960d683c3040203940278417083a3efc74290b3214e) (ReplayFast.packedGroup 6 0x44191828081ef09b40578011001613fc058803301021aac6b440e58f2a11ea005c0af0016020414e804f0436119a005c081015e02c4019801101fa087414e826d06c2002c9198393263e100c08a84d1099a1d7c3f087a704b20bf488f821909c649e4a6283d301ca4842005c3610162002c14e80f707263c9c17f8eee81ef02bc008826d0a024dd2040c21d053a02048eb804f235a02bc14b826d01ee086c7b883c9032d03de14e8081009e46b405883932395020605880af002209b41ba804f06f603dc04081ab233e0e448d241ab810209b4057800b002202c4027821d06aa00ccb1a852f08560cba040c04f04da02bc00880b106ea08741aa837b01ee00cc07e81ab235210ac9e187a713864a6428880330ec21d943a180810152176419793630a5e467c84483530e690206155808100f607340298885219d0dee02780b1043a0a5c14e91c923560e4c8274375843a0dd410d8f6e86eb08a427f8011015e02c401980fd04da4f0c215837b0f4e270c155804f006603f40d583fb07420dd2215c0fd0caa16d408a43fb9ec225847b1437580960dd21d0c2490a950dd605a94c9011602644428c9d21121caa114c21b1ed9089e1ee92d681ef03f41e4892e8163002c02780b11d720a7476480af04da004407e892f045202c4005804f1d720f2424640b180160a740578011045203dc11380b0866314042ad4227809e09b427f86ab08563a5207bc00b01ee086472740f7815e002c14e8227043203da113c229002209b42f284ff0d56089c43c860a844f08a40278011001602bc13688150432089c35585e510b20dd443d886303a6392c2a0857908b64a0c7264229801608740578ec7066208a474e4331853a08740058ef9015e004476381571ca6012c2ac85251dc108a610c937c844f055c72440f782ae3952058c157099500460058297002232c414e821d1b6a3a7c1fd822900fa02bc136804f1d4215fc10c8e910d7e14a41dd85c91d4a092405894b30a9635844c64011802208a414b804f0a2203dc113852f16d1089e17a854881ef0e4c1c88f8f226d00460088297015e013c894821b074100460578033052e0a7403e83fb09fe08a4288826d059a0da43ed882b01ee0044113852f225e254422b42279b2a366401984ff06d21f6c41587d50fc244ac02c83792946167426a8523123e4c9c19886a30d42398c42d8453109e126c0c684c2802302bc14b829d00fa00cc1fd84ff06d21f5440a80f729a61f6443187db10d21f84114826d0d561be4198865509ae135422194a32286004479f91dd03a6089c2db9141228e5bbc6b9401187920042221c26d015e0a5c14e807d07f61aac37c865504520dee288852f0a9103de11482ff052e0a7403e80af00660fec27f83690fbe1da413692992706000407b837b09da0a5c057803304da0a7403e83fb09fe4e0c1b487df0ed2000494c80f706f6365425783c900aa110a1bdc429052e0a7403e80af07f613fc1b487d50fc209b4355815b02ae0cc426a85dd04363d0c7a38f3f082a0dec25083d307ed15e6236854087f702bc10e829707f508a614b821d22d2013c14b829d00fa15e435580af04da44ec03682291e920f241ea4229a27601f4355804b043243e435f82291c8117260258ea100fa1aac10c8e910d7e0eec1148ea48aff1aac722865307a915e614b91308a533aac75043fb84360fea276c21b1e75132e10d8e54891b086c723447b85fa024462043fb87f644ca221c21321e910e621c815b02b23db221cd1f123990e7607f868886ab13fc28291aa832f01f49e991ac820b063c65540118d5613fc498400b9efe086c1098355020a002c98282971e76011c05782f5129202ac1be400b843a04141aa800b008e01cc0578297053a00440cb91ab12920e74b73837c832f02bc14b821d00e60d540828011007209b40cb910111521f7c3b48cb2832f02bc07e8039043a01b414b829d04da065c1e482f1022a1d7c9349519044a526c662419789fe01b4057803904da0bc408a875f0ec649a44319519032e4a7a008c039225244cc87a801111521cb435f87d50fbe054ca3792690ea21efca8c94eb0eb64612082c355008e02bc14b826d020a1aac21c892102ae154c79e8f45008203cc22191dd0b6e59847a44443871a588c79f44398d56055c79884391e590f561ba84d70a51041610e80af08860d5410e80af052e055c92e8f4b008204121aac00b052e0874057829d04da3dcc0d580fd08f60d541ea81571e710f5607e82fd02ae3e047d18041022a14043af876524d21f6c620836901160e3497c8f8a801708740578297053a09b410d821300163dcc0d580fd07aa11ee7b891ad23ae441c01c88a9011a0d443ea87df0e561da400043d589c60d541ea846782ae3e021eacf35008214041b587d50fb249a4431857f02ae0c8c80d8f9686ab055c7d6400b8426086c10e80af052e09b4005835507aa10e435584430ab2055c7ca444382ae3cda21cc505085701046b443d587f61aac1ea8f2d21ee0f244da43fb82ae3d2a1eac6ab0d7e0f241dd8b8286ab0d541d0c1571e790d560eb81571e61075e490855923cd002e05283a11ec246ac8949101234200e427f9103035603f42f2808d06aa04543af926903ae5b7c3bd90cf0a3e002a1d0c07300824a243ea87df24d61da43a88cb322663cec89690f52206)) (q (ReplayFast.packedGroup 6 0x1ff43c387c3a6ba020a1d2c04501da12c425684af0aa20eec1d287f50e62588c39d8dfb00a6018c1bf85271b1107a667281e88f83202441883db0db211a23dfc4ad17ee12bc5fa84ab17f21ebe0ce812314cd0cb619688a48f57064cb1d479f9f4e111e22391db07223b3a37bc6f709111e560c688dc85030a044f8476faac2530c4638f668ecb064c45a47638e06519a3b0c06b0afd01c601380708ebf1a349d0474d9eea2f0a39ec5030e791d0e09f83028e7b13fc83a472d8baa0fe410b872d1da51cd637e8f5a891312248bd4733a16207ac878472d848e2ed237ecf2503d63caa37bc6fd0dee3c941e490b08dfb466437cc3c91eb51bde0f58f2b079243c207bcf2529ea4202066c0f701990af607b82bc816303dc05846f381ee35da376c0f7279d1b5e07b885e836303dc0d846bf81ee2d8a21ec0f7087901c607b80708d6b03dc5e246b181ee3a8a351c0f7144d1a2607b8f1a8d0b03dc55a453381ee14ca20fc0f7083d195e07b89a683d303dc0f444e581ee1392329c0f711b118ee07b8cdc8c7303dc89c462781ee4afa30ac0f71725184607b8b8e8c1b03dc306460581ee50ba2fec0f7270909a607b82688beb03dc9f045eb81ee4cea2f2c0f7239d158e07b85628bc303dc9a445df81ee4c822e4c0f722f1042e07b810a896f03dc25b45b581ee3de22cec0f71f09160e07b8f068aff03dc7b240d581ee0352035c0f700d5156e07b89848ab303dc4c044b381ee12ca298c0f711b514a607b89b88a4703dc4d8450b81ee26b2276c0f70bd5138e07b89a489ab03dc92644cb81ee267224dc0f71325123607b88a688f703dc4c6446781ee1cca22bc0f71315110e07b86fc831303dc0c4442b8eaa1a9452d440381ee366caec43fb93564c521f4c18d031e0f9e0368a148743185431384fa86f72f3c5c28c7086eb1324213436d833a49c21aac72318710d4e07b80492976367c4d284df0a2e0edca4793bc866f568c575432f801617140e242a781ee14342e78ea70d820cba151c2a700160a8a12cc00b2789040e58c810307220e3475c4103a33e0e4c75d40d981b2402480a9389202a03648048f030206360c72f4103a02a040c7d980d92012016c80b807304b20cdc332425980e6405408180d92012096419bccb706171764756425981b240243c088630f0a1d3c3be926b00b6405c0818fb30076140c12c900b00ba34b480642598f0a1d140818fb30076486480841cb80da5a92081c10301b3405406c8e5f039601b402d94011f9e18ea0e5c0d91cbe016c80b85011f920964185901504363a6c781900b007a072c1a983668397036472f82591d36072c805430b84b2016c80b83c9066d096680a8fc90616402c12c8fb3292a0d4e3ea87e11bca0f4c03685d907f10c2e12c8fb30086036472f805b202e14041b08065202a0c2cb73873b1e120d9a185c7df0f0e1f5493582591f663f2406c8e5f00da016c80b96c50a5e353c044962302460f4c0228f0312aa0ea495481eb201a09b47fa83e707d204b4185925506a50c2e07b830b0c0a266c1b64259a02a072c80580d91cbe01b4b1180451e06353c1e9805b202e5b9c80683a924d608e63ea88a883970e3480840d981b2016c80b850106aa3c0c1e488910fb2218c3ef87510faa49ac01b81cb201a154404783a91a520d3c0e983ab0b32036c38184950282058c989876e8397016c80b850106aa3c0c1e488910fb2218c3ef87510faa49a411c8fb3006e072c1098fd72a324a7ca7596e1017a166c381926d045d072e02d90170a020d5478183c911221f6443187d50fc249a411c8fb306a2347c69181a7202a09640f78ff512fa084c9b58fd70026154ca8c929f29565b845bc81cb0b361a14381900b0ef649bc31c918084b3015c02d90170a020d5412c8f0286ab08e410d8fb2847340540da807320220e4c4a981f1196e3fd429892550a620d4cb1882b70e7a09b40f1801f0b8a090c11c8bc30ce64d8a1a9c1b51f6d0cde10d8f0284af143caeb41bb81ee1734272405ba02a142c2e78151201201e410f821d1fea25b47d98509037603cc585860f0a96584c110900b1f92147c125805b03d633aa0ddc151201208747d98509043e25b42e780791fea142c72f81f103761e143a2860f1cbe40247e4825720210cbeb7895d51b5105466c1813501ee173c0a8899884df0a0c13782851f5d0a7624a86830282063c3e787c90ee21fc443e8ea902ca4f6423486b5267a03fc3a6429782e21ac212acc69214d061607b804d289d05e6964822281ef095402782552916012412a841302f203dc71d4179866e0a740bc80f706a60a5c6678035065e38dc0dd878310d203dc0c28e2f0d5224dc6d394c10845061612a80f7082e061469c435381ee095467081a71a7206dc44988731bea36dc70a877d06a6149c2c194c10ef617946d3433d852a346219bc0f71ac90cbeb418254853b03dc95b429781ee33840f68cce830b34cc70a417984aa06140bc804902610a0618f8a0a84b30f24a6f425581ee095410d82591a11095607b825504b3372c0ab8d3883571aac9ea41978a12010c0dd87850fba22a207bc337067a17643f740b1933a19f2057c71122ad020609291de80234ca4005c04f001603dc040821d043617d2005c00b015e02c4019801104da14146b4826d015e0044058803301fa1eac040800b015e) (q (ReplayFast.packedGroup 6 0x127e02d8a73070a08e425884af093e314463e857706aa31ea24fc04f095e0fb41f78bd5093e28cc52485771489127e36f816902de1b5425780ad18c6317c35484a12856384c6b1969b0cc910ee25884ad095e12ac21d8c5b190631e41f78475815a290221dc05d11cd02362bd8239070a13fc25684af0956374c0468dd706ae178cb51881f102e206c3cd873108760fdc1ee8dd10e5e35e423a85411366320c6c68ce50aa6546426d82251c0d11d62bd8dd3087608e41c2808d1bae0fdc1ee96a3103220fc4288ddb08ea129425784ab093e31742f0cc8b0aee02b4644449f9ba2375cb5188170e623394b44872f1af201ac4428dde887708e41c2808d1bae5a8c40c883f10a2376c2508385047202346eb96a30af6374c40c883f10a2376c21d84c9096212b425784a7093e321c63c857707da23aa24fc8e707ba18e221dc4b1095a12846298c5b028f0f74473408d8af6374c1c2805b047212bc0468ddb0d520f2c24f884110ca47dc6c680a18d7e1504539840d18c50236302857b1ba612b425784ab08da02341fb8c3d19060f746ec8dd1288e0e445d48ddf197a1444079825907fe36c41238ad505aa302a046c57b1ba615e46c6808d070a154c23695e7013a181411c84ff098e13242ad8d27007202841ee83ed1ba2377c21d8c131b3a051c6bc443b824a002c488854a814302842f0843b031118162bd8dd3070a08e46a888c70796376c46c8dd70af211b46c688db0efa49a4a5582fb123e3674a5f881d288e0f741fb84c70c09247e11c8d51070a15ec6e988c711b2375c1e58ddb11b61e0c434846d096212b425589370aee23746498c7f11d70fbc0568a4c91bb17646ef48db90e6349a46cc4ad1ce2349a463c8d91bae5a8c463881e91b322d46ed849f1086231e3c396ab1b7522d636f84ad02d205bc36a84ab08da149c6328c2307de0fb451a8c6728562afa2bdc239070a15ec453cd2702ae36ea35fc4ad095e12acb5b8c5c8af712c41d487f910365a8c935886110561ff43c387510786154427f86df02d205bc36a84af0956229c35f88731a1a4aa43328ae90af634d4301942b08a11afe02786be914f0f0c25883a90ff2210424f8d3702ae371a397c4b1095e55921d3c3c30792374a1c2c05b1c4e016c1c28de3074e334c71c850f0e5d0e9e02d83a71bf221de25884af09560e4402c8cd906f10e9e02d83851bc6017470583a70396334a397c05b070a52ec6f143a7811e016c1c28de3047212c42568877074e1fe440d96a31c321cbc69f487780b600c411c84ad0782013c7198d6b1a7e105c14a839d1c311cbe0ac84171c650e1602d82390a0a00f471382e91c72382c3978df92dce0e146698e1907264e52397c239095e12ac1c68ca50e5d0e1625884ad2dce14bc1ee8cd3070a0e4c42cc40d185d21461e5849e8f87358c35fc4171ab9149e25884ad095e5ac462844e59b1a12deb548dd288df4bc41bc431782b2332a174c3bd12de5a3a0f4c4b70d7e11cc45b846f0a7607a202dc21d00da087c11c821705d2016c18b8ce719e65abc67785d5052221641fc8d010efa49acb1896a9071a33e41ee8cf4862f08e410f806d05d2016c18b84e51b76175403c8dc51b5a0a2cb18947f07260e341de8cb91b9a36f4b738dbe89cb08e4036821f05d2016c18b803b0a0e085cb5587850fba13942ea83f90f86149c6d781571a5d1f0e14883dd02ae349c4bc8d2a89cb055c69a43179a9a055c68b405b895a145492b8417005e0c5c02d8d4d1a2e3574149839c80b7139402d88931b811396b55877d102a5a8c0ab8d30862f5abc6778cdb19fa34cc42842e9842e087c11c831709ca145492b802f0f86339cb578cef05d233e23e1c7c31a9a05746b147c384721f0c43b83c1112121de11c8877112305746df4877896212b404783a70ffa1e1c0ae887300b5139610b84e51aa233cc01d852689cb085c2ea807909ca21dc0ae96af19f20a44b3d44e59a0a358c70183bd09c90c5e10f8239062e17541fc807907ba22446b18db91bb637c4b18838d1c4122462ea807910ee057467996af19ea0a44b18838d1a0121de6dd8cef1a9a36b41e3894690b30a44b558cf719e51f9e3c38842862f145492b80152dee17541ff83172db5139601d852709ca1f0e7018d9105d2371a293cd8d1ba636ec174c2e910a113966cb87d528fe49ac148968f1b7d0dfe38f8910847308e471f837f2d150e961fb81a9098e160a1bfc08302ae373a17fc5cd07fe02ac272967e85d34a2cb54423984720ba46b782ff1c790d3e1d49261069d08e671e82e91ade5a146fd83a50472216466b42399bf60ba46b784b1095e011c6c180f32526379ca0080531b12149c1bf87e104710e961748d6f0f86335c43b87e10faa38f46c18de70fce344c01e83a490ef011c25884af06f2014c94947e785d25a523e1c4b1095e01641bc87e7105612ac2298e2a874b140467d42e985d2379c1d287c3072638aa3e1c2e91bce21dc3e1487b896212bc02c838f06f1217e1dd96928f870ba46f387c31b9d21661c88e2a84af176412b47ff851251fa1d2ccd7074a344c42f8de70792373c3ff968f1c1a38f4b7380ab095e37ec48388591841217e6c18e3c8fd31fa41bf43a5874a379c174c2e91b9e00fc281828f037e1df440a968d1c3a105c0ad8e34874b03b41d288bd1c1921661c68e2a8fff) (ReplayFast.packedGroup 6 0xefe02d86df02ae2d621d6c05b1a7e056471943a78bb6110a1d2ce0b07ba37e41c68e2686c702d402d83bd078e380a174c5130d7a17442c84239816a016c1e483c71c65051e0ac8d62816b016c05a81470096107471881591a75086625684ab18ca02b40368a4a83af145ca5d8134828f012c05a8d83015619c409a40b580b602d40a38dda82bb1764025850d0a8619c433686670ac6260a0a3c15d1b7504e6286855f043252f433681390d72132a05ac04b016a378c1538dde816b237405a40d787ba01941d240b5816a016c06b8147167a32f20a3c1471aa2377c0eb8dd3074e08e20a3cddf028e374c0ebc1c103520fdc6ec84c9098e0e4426585591ba1051e6098d7909620ea43fa87312c8a1cbc2978dd081af02d402d84b1028e035c0eb8dd301e632f4018874883af0f746e88dd9072203cc65e414780b6012c25883ff0942106469381d71bae5a3440c87f70752051c6e9423989620ea493588610ffa1e1c3a886df02d205bc36a85030cca3434a1592a683af12b4257847518b502d602d80b5114d06be25884ad094230bc61183ef015a28a205ac05b0096107420d80b51a6e057406c40b582b23884b4b8e1280b7016c66d409d871a11bc22984cd2d9e209a02dcd0b013a34043ed882b095e12ac02d409d895e12ac04e882b1a02342c02dc05b08a5027605a8cf9013a33cc02081d71a0a21fc687855f0096144c3c196af036a14242ea94bd1dd201e40d782190e6a555210cc55f00e2134a02dc09d19e601041c9838d1942016c67a41d7813a33cc020804b083233f4680968d10361f6c68582a71a1e1404acc836905d2328205ac09d19e6010402583851a1e02d468282a71a1502d604e8cf300820e1468783b9042e339cb54926b0faa2814b57409d809612c425784ab083a106c28b8d0519fa340407f968d103e205c40c876910521fdc04e8cf908ba343ca5d8ca10066045422a826d0caa342c038935926d102760258d010a2e0174a5d8ca110ee33d202dd6e719f20e145858d0e80b3157422b404b80b202d402d8d0f009608e40eb8cfd082e3404682809d19f2017467a88771a16360c65041d780b202d466d823903ae5a8466f41d7809e012a05ac04b016a105c025938900b608e471c8e231c620274704805d1bee21dc0468cd0816b012c9c4805b047202d471c8d3b1c2e26a46e640b580964e2470b804b271208e4b51881510f202d47bf8d3b1126359a05ac23900b6334c65392911971012e0258426813b0efc41e404b80da08e41b18dd91a4e0f5402d8de3013a0eb46a8804b043202d46c68dbb0116026421d81d70d560a4c3fe87f91b3a1e6c4348c410c0e0bec32c8d871b610eb604e94c904720d8c6ec8d2700b6378c25884ad095e12ac14a88730efa1e149358767105a10ecaec8cbd2532114c00783911bbe37445bc8dd30aa20eb221dc099012e13921eac3631a4e08e41b18dd72d46205443c805b1bc64a446dd4363813a08e41b1843b199200dc69a83d50af64e544e28e110faa11b43f092e710f60f746f7457b871e37bc2bd8e2289ff00dc0208ca689b70e4c1c68cd119820f7429781c10ab110ee1b1809d09b610ec6618ca719a213fc1c68cc10af70f745bc81c107ee132425944ff8472010466884af095627149ca87d50fb6331c3f0882b08da35cc22892e709be19541ee8cc10e5e1694657443b887608e226dc2390876016c66983850086127e10d8cac88df12c425784ab071a114c413882b0fc21f6c2374363813a01141b1808d07aa0e3424f81b71bd1127e02d849f1a7e34ac1c28e9b0086345a24fc04500b601041c281b71bf10f5602d8e271a6a3804020838486c7016c1b18e27013a03b469a8041070a22f4700436387aa016c69f849f1a5e217c3f98362893f023404e43d5847212bc2558ca51389027602c805b0472343c6798cdb00820e1467c8d011a16109423685792bce027421d8ca12dce0f5467a8cdf071a26fa21dc4af095654541c98ca487ab144402c84ad1d3603cc12c8cf5280232ec1c68ce3047a2e7455881c916210e1642f87f32ac50ba61c696e719e9023607588bc80b308e41c284ff00b200f41e4969925420ba43ed884110a202346fe8e130956384470b85d907aa128461283ff072603cc66343d5896212b46118c53071a0f746f5408d80b208e41c284ff07920ba404683d51a5e12b4236852718460f74695838d1a690f5601e84ff07924a843ed884110a234da046c239070a016401e84ff07924a843ed884110a220ac3ef87870faa1f8443983d504720e1402c808d0d5613fc1e482e9116a36fa046c03d09fe0f2495087df0f0e21cc3ed884110a220ac3ea87e1095a12ac04683d508da31ac2538c6487ab12bc2558d631c420284665839308a5028674d80f3280237c43978d80811b13fc1e482e907aa0a4c6df4059887602341c28239009e105c02c8d171a6e214442187872d56036202cc239070a15ec046804f0876105c24f840101421f0c439877d0fc2388402e8df1096212bc7188d83199601641c8837881430e1402d8239095e1aa41e58851108621043c3886510e647dc0508d46893f35647018d2f10a21f9c439443b811a15ec11c843b1bfa5a8c40f8787009e34bc4398d58887702341c284af0956017421d849f11ce317421184af095612942f0449f80ba127ca2e86e71191)))) (q (q (ReplayFast.packedGroup 6 0xe24b0c963507da516202dc4f92c3258d4a2c84a109d6016a1d2c21b19350e1e2e58442870b07648a8813486f7158c1134379a3f20e4c77a43778cee42321b2c6ef0c8a14ca1b1cf8707223942191c5890d85049e0938e8e862f017c1f542e9a1724d84224844f18c10a9e22188b70bd5093e3c184d7252d08e601a960683d300fc3dc877d102a0a5490e8495250506c6a5a8325063e2a2a0d7d29b119d05be60195a9180d05764c881e4822f27ec08b8af28043089401087a080ab191423340038006015209cc00324dd0466001873e816b000c42d40a180d6079a04ece2525d5016e25e96191555016622083868097143427684fa8007000c02c852f009614342a385d900b30164711400380b2000c6f74059816a016402080a1072612bc255845310561f6c1b48501013a016c10d821f1ad5028604e815d093e016a04ec15d0272016405a804b095e12ac284809d19a214340b78cb50bb2183c0508caf0caa0464b5a845482df05bc04ec0b5072602720b7c15d0096250c668416981324be20aec13919aa016a09cc00302ba36cc09c8cc100b637dc7e78d7b095e12ac10d873b0156355408f890703d604cc0ce8ace82bb000c6fb8943009504e600180b500b60e4c04e821b1aa902d6001805b009602d457e8dd0816b02d402d813919aa32f209cc0b500b2016c02580331bbe14bc0d78d51027219c46d8828903e2087c0d880271bc63634b02877d24d6057425b413980961764050405980b6012c02c8afd1a4d016602d80f10272329c1c980031a56016420084b1095e05a461683dd1a5e05bc61041698272329c1c98059096212b442c8139194e0e4c0018d2b00b2100425683dd1a5e05a4611816f877207a20b4c40d00b104e60018d2b0bae016a02cc0591a76000c695852f1d365b9cb628d171a5e5a1c021838526d234fa02ccd31095e12ac27f8ca7072634ec02c893308a10286286852f0a85027625784ab194a525202cc4ad095e209c41588150fb6101426883688007000c7118059096212bc255809c80e300fc0df4059816a000c6ef400580e21ae422b4003809600142f78003001b173c01387a3001a139c296931105d21ae4221400d8f4614349a7805909f5000e0018e27016a378c1c6805b095e12ac0068cd31f9e361466c872e801b000c43b8e26800b000c002800c800702d4002805b014204e46eb8e11071a000c0468dfc8273028402d8fcf01e6001402584190472140409c83c503d238846c08041071a53ec39741398096106407983710dbe05a40b786d5095e04e435f85270d5e0fb45198c5f28562af211cc05b016a35e439787e50fee10ecaec40a1816a02846ec887719790286050850104720f1409c42398142001402584ff06d21f543f0887b198e106466541e9809634c420c8d36835f086c02d4147806a256209cc05b014e1b7c258816902de1b542558c25183e0fb41f78c27144650142e040a1816a02846ec8391197902861c7838d1991000e25884af0a020eec42f800324d60de43ea9550801b016c10f8e18800b016c0258afd001a00146ec400d800a12bc255800d102e1cc4414872f016a35e40508452816b016c57e804a8143016c1c88fcf19790036002968d00b6349c9c48d3a800b12c425684af01420e3405a8407080a001400640b5896212bc40b881b0e621f6c1bb8379099a4bc2050c0a12d1a34d2050c8170e6221ec397805b19923f3c6bf405b80b602d40508147027206bc69a968d102e206c71187310fb61cbc4548d7f08fa389a0d7c1390142051c02d80b5007a12c425684af071a06bc2038405001b003426894fb06f106be05a80a1028e0e3402d803d096212bc40b881b0e621f6c3198376827302840a3804b0272106405a8e11071a06ba050c0a1027207a426484c707ba07040d482198966160a0a3cdef028e06be0f48139035e016a0a3c13903d2128405a80a1027207a426484db01ae37dc02d804b04720f241538df88273051c69a80a1016a012c69d81391a7e140410c846f1a5508660a3805b016a34dc1e380a107ba093a0a3c05b016a051c1e481e9049e0fb41f78218849f02d41b08527084108660f480a107f20f74357805b016a051c1e481e9285a1efc25783bf18bd051e0a38e3102b2016a0a3c0a100960eb409cc5cf004e04e2050c05b04320d8c191968f24d61f543fa8731049e02d401e8365140a0e341c980a11a2e34ac74d8ca6814305640a380a1062d0c8e10c805b1122380a127c21900b638840ac8d34843307a4250805b016a086411c83bd0792382c02582a71c1108e60f480b500b61b7c25884ad02d205bc36a8c5307da0fbc0d78c67146a0e4c9cd421980b602d401e804b1c020e1471382a71c4507a60f4821900b507a625884ab03d231542578c5d132a08e4245804b0bfe1b7c36d86d507aa0e941f183810832500c9428bcf174a129463883230d66225444e87b710e20dec3a181f9049e2dbc31586170c4613ec45b8c6f0ada590442b8c6c874b08e4025841903d20e921eac4ab03d212c462a823908da0f741d2c4ab095e239c62e41e9847202d402d804b095e12ac1de83c9015a3d34124802707aa290c0f483a5145507a62d385130ba217342c281e884733d3422e805b049202d42558a37078e08e42e68e3088bb016c05686bf016a0d8421043d5896212ac62a80ad1479) (ReplayFast.packedGroup 6 0xe4792403b807e00ec787446d93f6432c22489f688cf4abc78c80391f6911462ea83f888831c1cb638e8284b313d455540a581e6110418b8d9f04b2175c97c8e9b2c463db405291bb235218648e9802f25421f543ef87d924d61d446ab425981b204ac09680f308820c5c734825923521864101804106d21f6443187df0ea21f5493591d304463db40ac8d2d239a46ec93c856b0c210966095812d01e6367c0448317008e4a0412c8f910016138c26f84e100be35d42129343120e511c22282f90816091c1fc4441862e0874538913c862f01b418b83f708a204b418b84411b8511766be867a88a3360c024804f24ae145c21d4317a976145c6c1804f08761144024831708af04b4229c06d06a51106a5d85171b06013c20b844088a352ec1f186e90dea012427085170a36143c94980f3003e1a1ca228c39082a110606c90812382224c8ea443b85523b7433d8afe881f01b4a00440d8baa1bda139c0d922420a24139905488171bd42f983ea880f4c6c3928f4c862f4a4c032c065062d1016202806d026a0c742714405808e04d2185c3931a2107c60da8e8b059a453418581f087e30a2406c430b8bb2143430741f183e206d474582cd229a0c2c764828b1d923ae402180d908fa3b1c2ec80ab25661954aa9949f2cda0f241dd85e31d86391c75e8d731d7d0fbe0cd80d11fda2a1a1c7c5bd26822bc20f1c06d071e1aec36081e2871f1aec360935a850f227c2484285850e0a14041409d8c36027218cc90f1d6603cc8c785d90e6e243c75983f907fe463cb5e819d2bae151c2a58d9f2ca214b438f84431ac20bfe7f683ea85db1c7c35142b18e1a198c44787d10631095e8af82a303e5007600e90408483010c1764211808200fca9b4151833a520200cc0190c39015638a82b0803302ac12b86730cd619c400c81510a1e495c00a804f2712176473292b30a8e11ec1118055263a067e102856480ab464c1088241047e0ffc02a84a108f2108a02acf1f07f1006628792570032004c0cf852f26f2522402a8548833f250c0a8850f24ae006400a82ff01561c5423d819f05621a341db42ff82a21b120cfc5c907e2067ca13916107f101661f2805885b318d43b242c7812a48d20f4c495092630aa0f3c28f0522020a0ddc2c7098903c64e882d901e106ae2fa81e6828f02f407093a5170103c64f08a1f05aa281a049c1bb012603c40278f1481e3024c6c18f7f15fa19ec12a8b3e8127360c0768093083a105ca5d80f109fa051a049c09303562bf421141ab812603b40da81bb01e61dd46c187351eb23d540f48d7d01e1024e07681bb083603c46c181ab10e603cc6c180490f02218c8ca8f5b0d52085487f88cf04a2024a0ddc1bb082e029c6c1840e837735f40788d8301da4624027889320e106ae6db9198828f00fc14a81bf1a664622078c0f1232e03b40ad917481e3466c0768417231603c40dd919c81e303fc1ab8d831d6e4e247af850f009e41d401f81a50e7a176430790cd00ae051c3bf877d01521caa076d00301e203b47fb848b2712013c2878d83083a1764780860f1f6225fc72e8d3d01063ffc2028fc70bc6141ca8e877d0f0a1e043f0926b0e9e218c0d590051a5a3fec02e8ff9072224fa0d5c6b50caa35b449e40ed81da401417f83ee81db04d40d58f0101da400c0468fcf0bb2085405583f9044233fc5a441ab87923fd41c78fb1121e397480185d90a9608840d58ff91ffe0e34b148d6d0c364ec20d5d6e72bae3fec28685511f62020c6b681aa871f0e3c72e900307ab03cc02385110bb2183cac9854b011208845e6438f807a400c28885d90a8e14bc7fc838f07a91016287860f1b064f1a1f7c90f1cb903c63b5821f2006086c7d880f11ffe0fbc7fb840507260e3472e85d71ff110168008ff7200a0f1450287d50fc210142868426880b17642a5860f0a8e3f1c2978ff91bca0f4c6a943efa712400a17fd00301e60bfa1eac21d0436084c8028ff51e023f542808538828f140c0a343bf8392229436e82b4806f00f401b80431c850a5e38183bf110e0a5c32e889d0dba4bda1dfc70310de226c9e543ad8f1607d21d2c0ad0f550ce605f87aa863b05cc20542a78cb239aa0f1d07f07fd03460cd812127b9019e5bf8e0e80b7016c38e865504920efc2ec82430b96085410d824707aa019c068917f255a449419c852903c60fb406483eb04a20a9c34b831c854f22f43cf41e38a520fdc10183ef09f2031c918907d225e16fc06c40d180ce087c2ec84b480cf176402d83d50b96019c4128243049253241d6406795fa0f542ec861b059a091c2e58243077e016c38e840507da019c068873b0f3e0e92068cfc50cd2009c06883eb0c3e0a9a033cfc50cd2009c0f281e30c3e019a202c24304921014a6481e4880b176402d8afd0492080c3cf83f70e3a186c123821b077e0fbe05391a32c3230e4a2043d58492080c09a43bf8bb20ee631182f50cf50eb617781e083bf090c0f0406780ce077c15383ea87131c343d543858e161bea067d0e12119016e38e82490bb2016c57e80cf0ce90e0629182a280b71c74124805b019f53241b2405b8b961764067824919aa1c7401386750c3e016c34a91932a160e0434283f687030fb41c087d680b7176438e86750c46172c221837b048e086c10f80cf28c60e1466a82cd00b64c7412494c909f2)) (q (ReplayFast.packedGroup 6 0xd1c3e7880500f215dc1e884ad014e0bfc12545e980da2e2c5008b5b015e02b43e78b9925a201dc8d145e180da14242eb89cf14d629bc35287a914f5175e5428a74840f009400a82068ba3187477245cf891631dc9dd88fc8ac719a433795e70ac617f22e6c4f901b10ae615c8a8687630ec41d984df116517260d4879e85c70b8cb2545bf8f2617022dad63f0a1215dc5709191155116be04a955a8b57245c8534107820e17a22d2c503037d0c261848b7c81cf0adc1a4834b01cd0cbe04a832f20824ac493a459189f239a21a1c34320e509c614482711fe1162e1028f888b1302242718d9f029d161602181be8a4717e4291457b8ca6088a149c57b0526020c1488e5685270a3c1498e888af7036446682951cf5125e2bb84972751081e10389ca806f00dc27c456d8172590a2b5c06d07f115864a1855d864604d22acc4a12cfd152639193508a8f23b447045459dc62cb4655421184223ed22a1d17d2a7626821c0c38105f114e69778544819b0674066453189322592296c0ad09c914a636786d90b81027627c831680f30d9445685d500f25b6c2c58365033a01b498895d524ae36dc54193eb00260e2c99940058e2a0274b098e790c86001433c409d804e198404e4527840a4fe2025c04b0cda4efa28dc23711c602821c2ca75139e0e1452c45119ae24cac2da450f8532271a1d3c3ff0d0e0e9a286c205298514267a6850901722b0a284c8ad15ca1424287850d15ad143e03689df158602b4552802915c914360368ac30a122a944ef850d15265434125450d815a246a284c50911aa29da284c06d13be08fc53080bd0e4e4d4445695df09162b945618ad706563c1225bc32917dd120611f8b168823113c1c2c0bd07090f5e9ce86a2865f48e4191c5d9096d09d62819238818303047d4425b8cf607ca11dc00b065e004c68d4239893a23b20afc23904e9056e4a590b282270634056847481770b841eb83470dba5b0a05cc06d017212742498adb08b602e411d848b093a278c284818d022629eca168aa912f659fc1aa812f15ca0b7405d95c0822702e411d95df0172127411d845b0a12122c554967f033a0d54097948715ca2a2405780bb8f96221c1798ab8817322b424c83231546122c868806d13ba02b434788f311de2114097870d02b6096c36496030d96509456e8a75287617fca0893fb17322b3c0b580b901761f8c8f1815f10aa044c240425b8b1a0ffa0adc68f09162114551815b2c1e0c94b648a7504b618a4b0185b901da4d6c53f4323893222b424590d10d1e1c6c19193192c1a1b1c20d8b6c864701b44ee80ad096629d4347947515220c8c18f871b048e4c6410f86271ed90c8e30d8423082201b4013868f0e2a186c02a85310c860c8cb098a7f0cf5142656d87af15a513fe9f194a927b513ee3828c3b284113d6a248b970921139624e955906522cda26dc95d0545135e20b88e689a702dc0b592f5047913463ce823f15dd01f62689131052601f2268c2790c9512de079854a8807065473742bd896e3d9a142c00b288503ae075840282f705ec15e40b18c8602c2080c1a7020108e61428efa806f1a6401b40558c360152021c04304711336399919889970d8c7cf417f8ac605fa25eca69246112c6013856086ef0ddc85342c384b60b0a255c1570e690d6e1ad919a87e701b453589cf14f629bc0c9870712f60d1424e8f1686b742fc859430d843e474a097c35b15ce04bc56f830d048e2b8c46a81f306561c0c0978adf00da27840c6830d0e4e30e45628ad90aee1b44410430d825e2b7c456830c86b704bc4568ade861b12c45628aa7061a2b2c12489e10da204bc56f8723156e090c53194230ea620241ad8b8d15a2232456c430d825e0fb456f412f897604bc48e8ae7061a0fcc553430d8956298c25d812f123a09144f0830d048e2b8a255c12f047e090c258412f897612f464284ab00da27842658aa7099a506ca86817302f62b644db8ca9232221341668759158a2bc4039812e899b132c25e87ee899701b44f084bd15c608fc5318833158912ae54a8ac5097a2b8c2658aa7048a278441984aa899704fc18d84cb00da2782265c4bb097a321426544bd849227841238aa70e2612f454a831b027e132e4558ac4897b091c55387130b1a09244f084f10d2218a436481f3094a0c9456c8ac5028222aa25bc64f0edd12ce34784a511c912c65718ae7154e0ca40c78ac5095f12742bb84ada5f64fda255c23f14c5127e5d9806126ad075e12381d7026a024c7bf94bb182e145c154447da9762ecc1fb8d9f09be145c7c1806483af00640eb867a88f336dc09a43658baa3d3210cc3650ce906a61ee83f7038206a426484c7043111d62bb8762851b0a341458fc0862323fc7cf430da62e4dba167ca6f15360b3c540425d84ba230a162d5770589052645d937a81e7176407981490e3e0ffa17fc4f9041b0814111414981e605242ec92b31b3e30e41fc83b7041a187c33895932bae0bfa106c14901e630e42ec92b31b3e0edc1fc820d1f7219e47f6900e841b03cc04485d912e60524b3f84a72cce30e49598d9f076e0fe46c182f72116241c0fd83e508f61bcc106869c829317640a4420d861a2d2201bc20d062100c601b865f1cfa00c478c446f880e092a233d5470b5616bc460403bacfe0ffa01cd23d12da119c6c1803b1f7e) (q (ReplayFast.packedGroup 6 0x46a406c91d3043a1ffc84040d788720362054c317110101f62b9874080f704b4379830704d1015e06c8317235201ec02b917301b20c5c8d480470066002c8e081b7059e084c040911880af036403e8057239a0564114405780ae01f606c8317235201eeaa9908080af036410e91d3062e46a494487d910c61f6c41587d524d625148988033238208a401e82cd0bfe015c8dd8551011e15540e983ab0d42116c0ea881d238e3b74214845480af00cc8e0831723524a243ec88630faa49a4114803d09160b3402b85ff01ae15e48829519253e471c76e8e6902a6166c6a4835e8067015c0198ec5062e4eb202bc505009e46a2019c22901c600cc8d4807301fe0f1c1e483bd239a474c8dd807922e607ac6a5403381fe46a42cf917300164a243ea881529a610a43ef8747006601cc1ab85ff125e01f411d90d5034e015c39580a900f61d043948229011e0f748dd40a9815208a2071c5ff002245cc76e80e286a751ec840432f8426441212dc2a11dba096a167c31706f9080e96f925a83d706a43a041d9845226fc84041af835e0daa0cfc06d04a10606506805482932fbc0cf8c4680cf113c03341478bb211740a3809b0e3a4cdc058867b030209241fb8027063a022430f8148828f026c1fb81d90cf6454420c93370e3a02c433d8027028e0ebc4604147920612a204dc49f033a1014124820301361dda063c249021e031c078409b849206741f6814700c6026c11881e1063a238a0a3c24907da49e40ce8353040617640a38247065e0e749a586230716427479082cf091207ac871838d12190e762ea839d0b5e305a1cec38b290e53b21c5c5d50b5d0cbe12483ed24f2080c0a382470baa0cbc15483a3182d051e0ce8405093e0d4c2ec8f0b048609242a48d9f07da080c12387230baa01cc1c5839d074a30a40a38a22874b3d4437b83b308e640720a3c18d074a2f8c5f28b011ea20e6c0a343a58e1a22e446f80bd161d0e760978aad153223444eb438b893e0d4c785824907da080c12385d500e64d2cae183839446307c5f18b0d215216842ab4353833a0fb4b2d8738865f176433d431391ee3c2a184c67f09510af64ea938d13b909ce19f8273188a232c24c8325063632fc8c88b6717920af447c42738a1201b451695ab18960b84184816b04e50c260368a2d015a063c27282a5915a3132148c0ad14f109ce1d28c26846b577c0d08235284e313211acc3f18960914516823511aa2d9a11ac7010656180c3ca80ad184d08ae0bd809f031107be98d81410d0612741228a2d031a235417b8b6718960cac3b94199831e133a0b0c06d021e07bc1ff410f82c223e4a0782cd033255dc11a8651049208ac09085d5288a4d5ca0483dd070604d43da8bb30e7642140879490833309240b0822b03de2204039819905c22acc5578067015a42120ccd40f11f2048416688810b5207bc0b085d5188e067c62787170c52580c252819909b508d654682e1179507be47c8121059a4d5a0b0c8f902420b349ab88f9059a08d40b08839026905861248a1317d606543da8bef046a56a4262884d0eb2212440092dd1096208c5f388f9153207bc84285a702c109be05e826e82c318d40ca80ad0932037c05b816b02da196c1f5816108620e6c07f8d4b079908d647c82cd046907be166940917ca07bca2395a883df09245098195098a39cc42381ef25c64e7c137c243160109961cf838b0a6e4fa211ad54928c6511a115c9d705c228ba0cfc4b727d905de1aa8be8821b11cc25440efab423bc2063d4ed015a0c4201bc5d500f203bcadd806d018e0a9400c83ff0992131c96a803681df01b403c80c7003256ec1ff942d054a00de01b843a818f031c0138079053e171c2e9858d01de1672063c0c70c261ae420d806d004e107428a968307fe0fe400a94270f4a05cc0bb84852dee18541f540c780da145403c96db042e56ec1ff83f909de50a414f862d2cce2d2202ac27304de03b4147827920a500ee03c84788073099c73b943e804b01b401d8017802e05dc2714017802e174417a803900320bbc0138025021a2a1c27784e109e63d32012c025083a174400b817300324ab40cf8314804b005c2e882f50072006400882ef05ee01e4166848b04c60994a57863b003e13a4115812d033a347427c96190bae16d48b340178626005c38e801f17660474012805b120a107400c92ad0072174417a95470bbe2ecc9f582ef231a5a1c00882f700f20b34245806d07ee14cc92b83eb09be0edc02a80c710260fcc23684cb208e0c240568234818f0b344628c9b097a031c148891686271c7401c85d105de0bd4885419980da22b423e40398ba2107400c8079096a00e204ec2431c3d00e603685d105ea10741e8871d00324ab403c8039033a004417782f70d2e0fcc04e933106261d840cc409d8caa52ec1a98317065e4dc201cc06d0ba20bd420e83d10032016c00880390e3a597420b82f7059a122c34b83f3102611b403b84a908b65b2427c85cd013a3b241ce8ebe84eb141c13a43d18ba200447a6869707a1138e036817d27d6012427143d18e3e067424585d1059a01e417a82f700324ab42f082ef00220d8474683d126e20c5c99887612c310f4616680790bc201b42f483d116ae27c40c68577015a50cc5a543d1859a063c38383470f9e0f444fe832911d90f46166818f0e0e) (ReplayFast.packedGroup 6 0x1b2c31485d5177a1b2c2ec8249048e542c10d805b059a1b2434785ff0d221c5c2769425173e142c1659463115a511c1ac839903e647345a18b41032257aa061c5d50d221b22048c06d012202a41f6824714262f8c5f2818d015a29e43a98831115a091c5f8830502ed02a6123809117d602a43ac884d01b61ed406140db812251440b38bf081872fbc4c38ca92b5250f45f440a9812201b45f58a1317c602b41378976812302a4166806d05de030c1f680911446289451781050f9e1fc44568a31060a0d545144091818622b4061833f01520b9c8d182cd03260d043e7806d07da0bbc3ad80910e1a023c06d860303261c8c9a883550916110411c8c2281b708e45ae40c381520b9c17782cd01b601b45158c4716ca041419287cf0186312411c8c24818702a417780db188e0b3408287cf05ce2d9419280c3187a01b45158c2521b223b2061c5d5094a1a3c36440a9867e030c32a810f0e1a04e406d806d27d24ff409d81c7049a064c65587c725c61edc071810118624e7c05441018326169c61280ad0f5605ac2728c490e2e05542218bc70d020c6c3a140e387da0402061c13901b6030c09080e28273036c0368647024204ec09c80e381c6311a09dc12101c628aa09cc33f0c8e043c06d8193020232ac1f687cf184a1d6c09bc90f15e1040609083f701c7067404d813681b7038c08091910916036c19f85d5004e04e417385a30e2e12ec0aa844302861a3c24c81a2827304048c8848b01b61754a1240e3820257f48c8848b01b61754a1280e309161c5c2ea93e9177a110c3478499091e511ca58862503ae109a080c33f059a043c071c5d920d1036e0368713283a023a06bc06d0e26023c25d833f124a40ea047c08f1461030e38e867d01e604d2054c2431625028e45683f6812330a41488c32811f024455c808f059a0b6c0a396bf16d5023e6158193011d02460c98c2b067e043c047c3470f9e1d6c056942304862c5a040c561137501f62f8824505d656d4044813a80af3d34152807d17da015c61f849500ea309a03ec23500ae30fcb3f848b094e309c626807517da09140f780ad145901d60c7802909fe0ca41e1860880af309c02b84a12cfe577c1398bec80af311403a8c4d00fa015c27d8c2680eb01d45f6868f094a4c6403c960c80fb01d45f6807d189a129434784b326322d9c03c831f069a2f240b98217062901f603a8bed00ae311411f8b15017a50846134075867e01d465f84a50d1e21141398c2680eb31144658c2680af01b4516404180da01042ea807908dd010611f804100ad01be2ea827e80af01b422840418baa01e402086cd00ae52f413d82a880af01e402b404180f2009c29d917d058a097402040578a260aa2020ca97000500f603c806d0e5900d60e38b8880670064001c07d0102015c76280032102069401a80a7015245cc03c91d30082473401991a9079200f41a8806d00de01d4454947f01b61f543ec926b10c602448dd808f0aaa0ea40e9872b0b32080c09e409180f2088c05182310a82358415f84a1074d01f602b8035015245cc03c91d3000600cc8d483c900f9020602b8035015245cc03c91d3000600cc8d483c92c3201f6b1a835280df00d4054917300f2474c01991a9007a01f403791bb2a721ff2037c0571d8a00d4054917300f2474c01991a90792140403e91bb011e0ea48fe83d300dd01f602b80a922e601e48e98035006646a41e4806d00fa288a02bc0a922e601e48e98035006646a41e4805723aa000c840947f06b2065c0368089037a0292001c0a922e601e48e98035006646a41e4800325020202001c0332c6a00d47628033235202a48b9807923a6372406c832f0792000a040c05723a9010606c848b008100ce04080d9006610748ea408181b2010601a80a7087100ce20b91c10066224c840403580da3db401a8251238e3db4020806d015245cc06c807923a646a428083c504364734840808123aa10648e080911d8a56cc4a6938321aa09b484394c92a162a3a048c06d1eda22f401a40819eda46a403680d90102011419d81d8810303648d491c72b660762020c035013201046b080a922e6086c84080d9007e52cc03c91d3010246a410a910506d606bcaa9947f0d3e4754136908701aa234c99c92d7044e17141e991b31cd2497c86a408180da094401a404180da00d412880a922e600d4020821b210246a4210821528fe23a413690870a1e02040b49618808300d40368251084d00d606c80412352086c8408035083a47544498408806b01048d48317015245cc03c91d31d8a086c840803523764734048833d23a902460208afd2351010610a821b210202a48b9807923a6025406c80c3008246ec88280912aa647541b5947f035e15543ea841904fa1c0c934926b238231044448d4308ca118c18187bd2599030e8e69105015245cc03c91d3012a46ec6e4804106d61f543ec926b10c653646a1846108be49a404885010aa215540e98c411112166435380c324b604e443a886b10224b8c3db9407045e51b42f381008153038c06b80a923520364166813500ae3a6c8ea8e69053639d489840e381b2420414480d7015251fc8d440d781b202a48d480d707923db404a80990436420414491c706164aec76240d7815246a416691d30baa038c1868f6d01ae0ef48dd855f1d4e087421d40e38152))))) (q (q (q (ReplayFast.packedGroup 6 0x94e2ea8ea6849f1754988421d84da003210bc3290539078e35c875e80d30d948a9405980d20162084c5032552093c9ea40a1867a0fea043c5db070d010602d838480770874020401b854200361b2801b001a175403c803b010e190cb09403b803617542a5401b80f2101c084800d014201e400d80472482085c00680790cf6006c1b283a90baa00ec02b8b4b281e0a140c980732bfe1f2c3e7878d0eb64c2c5af93f9038e07d4536403b80f20d9401d81e31e16283c05941e3801a01e433d836507524fbc47b401b843a003401d825300f219ec050823f042e087c018924104b607cc12a81bf0f0a1f7413191a3281e078c7dd801a84c719ec799879f01664a5447b831922f6545475a400d80f2101c00687ad06c900362ea93230a26175403c8365213e52f45dc800d1376042461b856a821317543f740a186ca098c160810904ce13a403c819d0141098e160810904c60d942ea83a90fde149c2b540a1a69a4cac05043a983420ea2084c10900f24d5c1b242c186ca067416043a980f21c9c96a42c1807a0b0403c81328083010401e43a79eb652847cf43a5a32a48dc32c922c87474ad40b58964874300cc83b439dab1a50dc900417182e24cf2172c4ab227909062bb8b7709210846172823f03c1010e120804304210e6613b8fe4870b02445cf4383812a48ba093ca9b07b22a82036c06d024d038e03680e2811f01b4047438180da0e0a15ec06d05790dfe0368588809701b4b6c4027804e012a1bec027074100b6013802c86f7009c233436b80da3c8a1abc0270e990616036818486a701b44a0435180da370a1a6c06d08950d2e013853e811301b40444343804e2cba19ec06d16c10cee03694ce865f01b45a4431f80da47ca078c06d01e10c4e0139460861b009ca4e430b80da51da183c06d28f90c0e0368a1085bb009c47d42cb80da203a164c02715e90b16036959c854b009c3d2429b804e1ada149c06d14010a2e03689f0850b01b44f9428180da27ba13fc06d13ed09f603689da84f701b44ec427380da273a138c06d13a909be0368a0a84d301b44e9425d80da2792128c06d13d909360368a3e849701b4527424980da284a122c06d146108ee03689d6846b01b4511422f80da279a115c06d148d08a60368a44844f01b450e421b80da28da101c06d147107c603689fc83df01b44ee41eb80da28ca0ecc06d13d5075603689f483a701b44f141c580da28220e1c06d14ad06f60368a02835f01b450341a780da294a0d2c06d14a9068e03689e8832f01b450b419180da287a0bbc06d149105ce0368a2082df01b451d416980da27e20b3c06d1431057e794908e82a724d4467402995922b340148a9c82875b34275408181020dfa09ecb3904e20d0a09dd039204a0e348154117862e39a2023c047081e01b474392931b3e0224030805f027a523499481c50426138408b86f302a604ec67f814282774ca409d4153808e4a4c02f81170de604f40e284e104264ca4a46806100da02246cf8e8705d6050e2128427268611c4222814f0dde548a09dc2f9288e4d0a08bc047027a07142709329291a4ed4949806100da0224743821d081e14642028407033a050c0a9813b022e1bac1644153880e0c74048826702be1db47974143881e01b40a1413d80da103c0058405080e067409e8143824e0ff209ec00b080a067418e8407027a103c0a1829b26ca084c187821b02a60f54005806d1d0e18a40b280c71e150596275800282a7002c18b8093083a043c2dc8629132e26f20a1c00b080a067418e8f7f0b96176c15180472526018403680891d0e070c0a194472cf2148a0a1c047252601b40448d9f1b5601941fb413d87aa0a1209dd3b500da3a1c9948312822f19ec036833b1e1625ec5b98b7d229e0b7c788844f16b61aac91841018006045c0808e470ac23b241b080ab0bb204ec73d806d02a63ac40f8828b027a24ac1de814282a7391c2b0813b1cf60884036807929363b1c0cb83c9044651fc118829282031584764813b1cf602ac2ec821f1d8e054c75886730cd604041b0947f2c620eec081837b1d79054e1b0806d03e20a2c09e892b0776050e1fc83dd1d7904f675c810312d104ee2ec854b044201b460983f9024f084c769411780323ae2080c29501b1001e2a981a50ef61de43be879b000e1692071c231057e092c172834906963b2c29a822a81b7176406d84a7049253240718629286a18a427882490e2e091c02d86872a160b9c1c040e38e76036c2528249048e086c02d80e30486036c24580a70202045c09c880f02760b7c551812713a904ee60a8127143d04e616d82dd025d045e0f9813905c229d4227838482030924123821b00b6038c12180db0916029c08081f30272464438681168273203c5aa812713e10406124824700b61a1c07180db0916029c080880f0272286450d8a1f089e13046f082810c5e055209cc249014e038c02d824701b6122c1218101101e086c3438127160a2a8c60580bd00ee050464c8eb51d0a2d0c5cf9145210d049e093812f0822296a093c07701ba1d4c3ac8831109a12fc261844f08921b3c607816f028211a40938401166504068c8880f064a0d043e7877125a205940a08a4a81c70924a64873b0baa1c5c124809100b6542c3438247026a2e7c8a986290701036e12494c901b61cec09a40db8baa) (ReplayFast.packedGroup 6 0x36c03f85850f02218c1cb801d00b24eac194955d158e45f4b1e401d826a091c0208003001601fc13685d50c3216143c2878110c60e5c3ee801d23f2566491743978b6e0cc604a80ef80b20ca42be407f826a386c001804105ce002c12385d503be033c03f963c819f04d400180410016091c06d8377237d01fe06790a1211a085402c90bd06520c6c1984001800201fa02dd4f301dd010602d8135048e036c4058041000613e4b6684a8808304d4123880b2662010406d84270066067c994897b09f2170c49193b3042a4ae4187404180b604d4123880b01b604d4980804115fa1e7cb1a946312f62df422c8b7285f305342a042bb833a0544b1b405d8baa0e4402e920c83f73bc41c8922c811b570c8cc808d01290496aab808d070501ee34b8d6d043a09b4092842509b22ecc02f92bb0092088c03d84e124ad049634b8d6d05f20aec10e826d25de0e5c092943d0752072cab881fb19aa0eac10687ee87570874391857a872f4bbc40e869b010e0e5a1d4c697022209b497785fb1ada0be415b821d024a0c8c0e5851d07521fbc1028021044601144e543a984da1a5c09281cb25de13c49f842f99ada09b48c682f907560ea4af843ab9ada09b417c918d04ce07f41d4c01708450e5ea8687ee872b17542db839520e6155483543958baa16dc47484cd0aaa460a1c3c1350646024c8bd4373941e0d92049c09302690dc614a80ec86a3176460941718e0205c436e86d90bda19720b8c7010b8221bc436888710fa05c21a5c09501820b1c1e0921e867b2ae43528a9883130674372856726a2523c30896d103110cce3cf856b22fa0462189cb7103aa0bac53784d1166106ae6148b9b183e2aac08287c725c6090c86d8b0c829702ac3cf41198a4e1fba05ac5110a5e14dc33e405981c20c4c25080e10296599c5f183e7000a1c7c189848b016a0fa40ce8a9b00b22fdc306811917e60fb45fd87972caa2c0c366854127f217d40d5931d0afd052e189848b01c212845fb814b07da04645f9414b816a14ac0a5431381c202d4295967f0a92052e2a58002816b0ccc18980e1033a052ca438b91168e2fdc1f38a9b17c601dc1f4811917e60fb45fd80b52e020b34a768b03063a3754a2b433381c222b41998bfb17c60fa454d83e70f2e5954a868b0286670d54070414b82960c865fd80e10a920fb42458bf302320d545fb411997c601645fa837307ce02fc54d807707d24c2c3a9880907b61b843ab87ed02821f0408c842f072d052e0a58321016a2fda0a5c0a11536038460b82d12cce2e4205acbe3153616dc1f3807701c20fa402c8bf502960014b338bff0f2e2e442b5965502362c0c2938205038e02d41d6414b97c62a6c2db83e700ee0fa402c8bf517fa18d422694791fd62fcc0a587ee86430384456814d17c62a6c2db80e107d206741f38797138259545f98b0301a6149c0c488990b150c4e45680e080b30164070819d288e596c173831307da22b49b88d8f00050c4e02c865101c20674b2d82e701422f8c54d966717fa0b34a238371266a0f9c03b83e912be258c5fd870928f259545f98b030626071c0fa85bf0f221e3c3c686dd0b2a165c3e2888b10de19748d883950b7a141430091868627149c29c428b884a0064b5341cd8eae1d4c3d892e3077d02d60a08b9106660f9c418811927b602fc1cd94db17e50166070819d2cb60384066828b0f5e22b45a3819d17220b3403c82f904da002c0a892e100b215241a886af2cc20f740e589cc80b32a6c07080cd05162ff40a8807317c6022426c88ad17fe1c0431b83e90f5e06745fb842907ce131c05a933511ce0fd437786f500b20fb421e8bfb029e59542938b02816b1a0c19984010832105caf78693106a20dc3f887ed0f1a1d6405a81f703ea4c2c290947f26da07343f4839485175a1c32288b101e605420a5c1c70a4d03867a68be307ce052c0028bff17f20654a28884d0eb22a6c03b828b01c1052e5fc83e717c62ff454d814b08050a2e05e8bd8829702f458182431e990286050800506420c4a050c0a1059a0d2c5a88b4b03e60a2c5aa844f02950a2e1908b5705164b6c19e8073071e2d321a5cb4b03e611340a5c32116ae052c43a85bd1e9a0cf61a58b4c82970a2c0c6832116ae213cab68b5502962d341a580ad001a3e82050c28b031a2d340f98b4b01420c845ab828b015a0cf41a5c32116ae15dc4568b5a81430c845ab80a116a90c86190834b07da2d3a1a5c28b06420d2c5a6817b0ea620c41aa901e86432d541a58b5b16962d34a28884d0eb20c821a5c8ad16962d54145800503e6113c707884d0eb22d34190c28b06422bc2189cb4d05162d5c5ad8577031a02b41a5414b86263d341898b57051606345a680a702962d6c2bb834b96960cf6a198a6a82972d3418980a705160cf406e87530eb620c443a814a867b0a2c1908b4a82972d5c00285bd0a5215bc0a58b530926220c1cd854b01290c4e145818d169a029c06d831307da2d3c53c8753101220c480f824315d6501c5a587af12b50c4e06d8b5b05162d541899420864301dc5354313817a090c57542c1891a0c4a14ec5d91e990a4636e874a800b186c0028e8d0d161a34148834b1e990a4630d9415000b01e42ea800484c70c8427a4075892601d20bdc18d052101660c1805882eb05d40bd425b8baa1b2212ac2472145)) (q (ReplayFast.packedGroup 6 0x8c139406583e604bc04d801d00ca008c12185d9290a1032032c12f003a019438b829d081a090c15481e302b90196af689af271900be03181470136011c01785b9027201941708a750046583a032c1f300464e4a017c0630136051c2dc81390596009c0238073005e07cc1258af10eb21f341a286ff067617540118bdb027e4e6464a8bdd135d00be16582e10e1a02e415e8f170689009e03181470136011c01382e900ca0ab42038059182e021c961802e810f008c2954065804e018c0a3809b01da0194123805880cb0ba401a8c6f1582086c16c8c5c806b2424961402780c6026c0a38073003a048c01380ed026615747ad819b00fe05648c88058804f009c0318147288e0ab2017cc6f05c22b02013c06301360fdc0a380530092011c2ea8027005e00d418c82e90686157428e4035805e009c02980631fda026c1fb81470092004c02384d9011210946ba803504ca40842058086806b3fb418e84d503360aa460b402f804e014c0318fed063a051c04d8049005e011c2a784e71ae213540cd803529da061c9f840358baa16dc1c380ed0a9a41ccaa9919c804f014c0318fed063a026c0a3802f00e600742ea85b7004e153c2738d7109aa066c02c8035070e03b403f91910a9a05647ae403580c63fb418e802709ce35c426a819b0246051c023801d0baa53b48ac89671a49009e031814701360fdc2d38027006a137429d9091061a0ba41568318806b018c0a3809b1fda0c746b884d50336016401a8aab158204bca0e89ff158e0df460b403580c635c426c814701360fdc2d3802725f2014c0318fed063a13540cd80590316051c04d802f008e01cc164862b182e0e1c03f83950e2600d2013c52f2ce6009a031c4d9011e4be404484d900a6012403183f700ca023c04c824700b20b34039807f232257f424582e90842109ca238bb71391026638e80c90de64be40bf89070cd236aa047c06500c60fdc12380530026011c044808f01321c742ec82ef05ea086464f92150c364dc4052902307e50266047824700ca016403182cd00e601fc04c919080ff016410d807f017a249a04cc48b048e019402c806307ee04ac1668053009257f417484210c9a10dc4e482c1084d023e123806500b2018c1fb85a7059a01cc1f580b702fa032403f9191097250742e789ff046901fe63788b90435019600e80530092175403280718bb216ba032c06307ee02641f080bf0de5018e12180630bb2014c02485d50e464d441f6801d058a1bcc0e085ae80c7090c1f6824700e6018c048838080c701cc166824700c6014c1f682c50de617642e587230092004c023801d0baa088c04f86ef1d9a160c03f80a480c7016413d8a5f017a22e41ae812f000a2b1a029c5d9048e033c0a3929300e20fdc03285a7036e014c00e809911ae150403180c7011e043a063c5db01123c2c0488bc32d91018e949805300e20fdc0db80650132235c0678147008e018c26c829b003a0b0c0638f0b01da3d6c0ac82e52c8502660238098819f01c41fb929300be019402386f3013202fe17c88d6813300743bb40718136090c949805f0de60fb43919351038200740298247036e01c4047c2cf00ff0c440ab813a80e300742ea8073012216bc1c04053848652ec26f929300c6136414d81b7008e0074038807f07ee01941db805308ae242c4868735028e075c056834c80ff104c949805f008e00742ea872301364d440ce8c390de6005c1bf8b95070901c6209929300be011c00e85d500e201941fb87230136091c9a8819d115a30e416686f3002e0dfc676807f008e531c03982cf05460cdc1838ba1014101fe12b831680cb169c0324071a976137c209929300c6136414d81b7008e00741da83b707da242c22b81470126075c02986fd06b62434153833b0892016e056822a80a752ec26f84d9076a06dc949845703ae011c049814705360edc48583ed09fa104c0318053003a04bc55790a701720e9c1d2882f2a3a105c3be82471db61e2418f82d703b5007631885d90039012e5f88c490e26023a020d4632765007609a82cd01b6029c2ea8247008209b400582f505ce000c70d9505003a0d84026841324ae067c02582150546137427e84e101163474324826b05f601c402d83ed0952248c163945480e316dc03f83270aa63104934879b10ce1df4b3e90b300e2020a02dc12f061600a405f8389024d00760018247003a016c2e480db09d608540a1830907da4b9a02dc01d00b604d4001804105ce002c12382cd1c36036c10a824303c2026433f8143152e01dc181409981b64b9c1f683dd124656847a9911480b73b3c06d8135048e010400582e70006386c00e80cf01320cc402d93ab09d60f140778d61042a4cc418a40ef83be4eca02dc01d026a010400585d50c32000c173826d048e16dc1cb85850f02218c07783c50b92016a1cbc1350082002c1bb43318006036c09a82470082002c1738e1b003a033c16682f507521ab48df85c91de1033e2ea807f237e0de4776401d8baa04d4020800b0c32000c136824701b600741988a97019e0bec2c2877d0f0249a443183971dc24cbc10a8e9c8663007409a80410016175430c8e1b00060b9c13682470b6e01fc74285850f02218c19843a9825e0c2c5548ac715e24f24082407f8baa077cb1e401d8baa04d4020800b0c32000c173826d048e) (q (ReplayFast.packedGroup 6 0xbd409780350026007c226844f00462b040a88abc8047009c12385d9059a00b400e85d50b5e00c41f680228063005400e85d9006a004c00f802705ea04bc22683f7057605441b180ad04f9007e013801505ea04bc12382cd155600bc11d8a9907da1c3405683391559005e01380150016176401685d5012a58f200ac051003a005c00f82430062104c20e801504b6030c0f14031803e005c12385d9005a00742ea841d00060d2c9b8401f805a00742ea80710026090c123801f0bb2014402980310dc65862029c051003e00c4013824700b200d4166802d038e0afc0ba9529088a08d43718b0d29c6168460f83ed193e0bbc17440318bb2175430c8035005a00742db80130062111ca49837900a63b3c76f834f07a60aec1fb4053872601dc3cc91e4803f091c01a85d900ba0164537801315560c94ad940178bb200b400e85d5003e16bc009801f0bb200b400e85d52ace014c0138017173e0aac00f801300a21764016801d0baa025493292392c7a0adc8b492c52081014e013824700a6007c2ec82cd003a1754011c0230181005e00f85d9005a00742ea805d002e0d2a02ec5d9005a00741c54053803e004c01382470bb200b400e85d50e464d4440580170b5d007e0098027048e014401a85d9003a007c25d872307da4d4415d819d0b9648f49f5880b002e1e7c20f865516ba0d7c6f6401f803e0fda020c3250005007e2e58013004e091c0288035005a4fac99883eb003e014c5cf82e91666105c32885cb008227240aa946325fd010602885d9004e0b34020963e80a7009c2ed82470bb20b3401685d5002e4ab42a186c3090e014a00fc02d0b96004c9f583eb004e176c12380510bb20b3402e82ef009619d410c8641003e099c213848b20623ff4857405d804e172c12380350bb20e1402e95b280a7248c06240518026091c0298027059a016402883ed00c60e14612800501ad018e02985d900a2172c01380112c6a0176013805d00962e7a02ec3ed006a009c17793710a562bdc1744051804e004401a85d907ee014415d844680a3014c02c8027059a08d40488c1f0486014458690a90b75014e00e8027002200b42ea807080a3009c1c28005234500d601a85d9005a17541c140358bb2009c166824700b200d417782f500a20fb40ce967f0026012ca40801705760fa41a0879f0f962aac5cd8b5d18421ec4121842d16190146013803505ea091c02880631582004c612804b00ee0402028c027048e016416695fd043500d60298027048e01642ec82cd002600d403f815100a208d46148c210c6a0ac2028c01300a6009c16685d9048e016401a805107d25be41a387cb110e01fc0a8805d040656040f5405d8026014c01382cd0bb2091c02c803500a20fa4b7c834700fe0fb43e7875b00ca019c02e86032bc901fe10d8ac1184a01dc775405180a6009c1238059059a00d405183ed00a2309202ec027048e01641f482cd00260fdc02e83470f9e1d6c0a8806700fe2aec16c8c5080ff009c123805907d20b341a387cf0eb6004c1fb8151055e29bc1b682430ad1019e09782af18ad01760a886d30e1a080c6148c5718c207cc219836d174d014e123805900a61c4c38696f9115a31ba029c05d115a009c1238059059a01741f483470f9e1d6c1f680d90652014c9d5406598b20abc563405d804e091c02c82cd00ba0b9cafe824700b2086c5608c6f174a18dc3b24063804e091c02c82cd2bf9017606c8027048e0164166852b26e20c9483c80c280a72b1c0b782af18b1012e0029370805f15b4555402d804e00b417a802d05de012c121801d0baa00bc00882230a823a04939402f805e1764123804b005a00141ee83ed002600742ea879f2076468c7b5404b805a001401785a707da005c08680d520b900b601785d9048e00b403183ed059a004c2ea83dd00ce2e7c02e80650ada01fc043804b0486387c823404b809605242b680130006090cacd8e1f2322014c26b95a8810f018c01783ed003a1754034935e80ff122cb018bd080cb40ec61280590252464202ec02f07ba1764123802d07da0b34009805d00a20ba4091844511ce1bbc20d841726b627240fd920a80bb00bc01683dd00c61764009801d0baa017426585ab1dae3bd473683cb03f6107420b962f0979017601685d900ba0192033c02f01220b9c1ee85d9005a018c1f68013003a1754265944700ca25c4174805d00ce0f2c77a40679dae07ec20e848280bb00741c881ad00b90196031802f07ba004c2ec85ab003a132c123802d07da0b342ea922f00a20f2c916841d082e12f491288932071014602c95fd1582086c03b807e805b00bc1f683dd07c2018c009801d0baa090c2ed814b01520e14028822324e6235c6ad825f224a33a40164063801600bc02785d900260f743cf838480a700742ea90e680930e8483d938301b1008e05c80ad004500be00e92790eee0fdc013800b06aa0ec2013c0130269008e138919103dd004e2ea80530092018c01380130aba0232009c247004e018c04d814700a60124009804709b2043c01180651546090c2ed85d9005d019603982430bb61764017831f04e2019c097402f803a1754206815d0b5e00742ea8d610415008e03980630136051c013810f005e136402380530026012409c806505c2113c38982cb098a214c3e8884d0eb22bc4078819904d2) (ReplayFast.packedGroup 6 0x22b40328495016e0c840568af127321d4c1958831009657bc3118401051502fe05b8065017e027c18288370eb205ea05ac0b5003e2aa205aca99016a19540558123029201e40b1813509b24aec54d831f1f3d05a603c837282c702d42268a0f153d0526091813f153202d432a80ab153615dc917844d153e033418f8fa882472a8c09f80b50caa2a642278271032a1a7c091884d10e216f42bb8058816b051c05a8a9f025e2a8cb338a7d0c7e046cb3f848b115a2aa4138818d027e01c454d80ad0aee10ac23a8a8b040a149c08681c707360f3c40188070f621d7415a8da115e102d609789072d0e051c55188ad033a599cb3f965b05ea012c8c68a9902a2011c05a8d4f0832531a0a1c967018904ee311804a824f0de491740c1854249040254017802e41cc1b8919c81530a7c02a804a814b0a8c02540a1844202aa047cd6d0552012a03ac23910ea227c9e640678c0605c2025c075011e015c0258077027d012e047802300ea015c02580a10e4e019c0569351001a0294191931b01d63ea4060809503520c42052c023011e015c02580a1022607cc0d0813529020954052844d1dd5023e0548a6f0152023c02580a100ea08fc3aa8a588153023c02580a100ea02a45ae823f15d902a603a80770046012c050931b011e01d405480c38aee0e3a054c02300960284089814303e5023e03a818d0046012c050811303e622b4047823f15f202f4b2588750eb6037c0568b748097008c025833f115a0fca025c04b00ae019c06180750326008cb3f81490152122c16a8546818701d403b8023115a023c0c981f3229e22e40b5852c809701d401188ad001a064c19f804b03e602ac8a78cab168a1f2c093878d00ee2e640fb80a7036a031417f8002809701d406188a10f9e1f1c3e6887106021f2443e87b70ee21f2c3d8878d0e22064c19f8023115a59fcb33806d00e2122c68a8aef125a012c5ae8b310b6612b403b85750ae251c40fa874b0a5205ac0b681c7039e1b74359816309a604ea061c075004622b416a966700da1a9459840a98046599c06140758152008c08988ad033a02841498d4100e902a605480d102d102a613981f301520a040ba82e304b905d611f8169814207cc0ba8023015222b414995590f96085c44381690f5e09fc179828482eb453c139414fa66e1584b0a414d815a14c20a4c0050652023a09dc335056504ae1e49628823354c4179407583aa01d40b4411385ee4c6a088c095216103ce0c182b881c3044460e819101460384584875500b103860888c1d0322028c07980e1022654345e0411181e630540c880a301c204444198b0902320534a0d411981461c3c0c88bc116762402088c0f306ca1294b0140f381e62f04051819117fa044c4568c1c81e7028c0798c1d17fa053434d81912a1a2c242cd80bd122621ac971822d03f20c52079c14d0d3649f438c84a32ad64e3c9a3933f0b0e163c2fd811124f21b1c152862906ad007632a800509f2088400e4081841222fa036c137010201b403880b582560bd417b80250e3e599c19180b50b22009c29386cd0312263a05ac4d901120bdcb3f871f2cce0f8c8be915107ca110c37984770232053a036c08105ea0bdc03c819d004a59fcb33813702a201c409893eb023e009c2d980b5073e5224087806d05fe58d205ac5b30f3e1b34442847b040e3582040c1350e3e067404080b5008e05240129667026e04cc18e811f0d620f5c0798f0b1e420c4409d8289052629ec056947f0911052609a80f3288504de0a38c4902aa2fc409b81752cce05245d1417582aa2fc409b8c4f05c22ae209bc15517e2091402b88a10f9e1d6c0ba8137185505d6122815517e2015c1668ca3186a05f40558175162e22843e688710f9e1fc4294818705ce000c27585272a1a327c621839b028207a4235418782aa05fe8d1800282fb05545f88245059a051c624818d2cfe0bd424591a30a8e30aa0bac15502bb0894062415580ae2ae420382f7189e0bac5d182450f3a12020a4c2d51571051e25d80228027004c199414380260c4a08cc0130231038e00980e280af004c02b406d802601b2012c013004904fe00985088273004c12c412980260daa093c0130fa5048e00981ba821f004c1a9410d80260cba078c013160d03be009897281b7004c97e40d78026491206ac01317bd033e00996468193004c5df40c780262942062c0130fdd030e0098b34817f004c60040b9802608a205bc013044d02a600981f0814b004c5bd40a38026306204fc013181902760098b268137004c0d3409980260692048c0130345023e0098b8a811b004c646408780262eb203fc013180901c6009856a80d3004c639406780262dc2032c0131835018e0098c8e80bb004c63a405380263202028c013175d00d60098b288063004c591402d8d56000a013c0130ac9008e0098f4c803f004c4568f4c803b2f840f94015802a58f200bcf7b051a42d200ac6ab02b5004e0138013003e005417385d9005a00742ea80230b5e027400b4023806200d4011801302a217641f68027002a0b9c17a8247059a01640d58003249e0ca42268c62806322b4011c0270026007c00a82e7048e002c2ec802d07ee327cb0c802300d2005c2954023805a009c00a82e707ee327c009801f05ea091c01a801700b2493c9d58329089e31c200fc027002a)))) (q (q (ReplayFast.packedGroup 6 0x8f200ac0152c31014e011805302a2016c03f805300a2008c45680ab01462dca02dc02300a603340238051115a2354062800f00fe57b410281690445014e029800f018a014401188ad00b601e403f95ed16e60814005822301d6014c02d8023115a014403f8b73001601e4062800f2bda081411180b30a1a052c0cf810d00e1016e029800f018a01440978023033a02ac9ab8135063a3fb4202811f0e762ecc02d913d073e045a02dc8ad2bda023ca868205286e042c129822280a7008c068805300b32354025405380a204bc01188ad00a62e9c0348c6100b208fc58d405380a204bc01188ad00a608fc02d805d015a026a02ec06300b20172029c051025e008c456805300c6019402c823f00bb076402e8b2a80cb08ac648818d0aee50ca031c1af1762017603b80c280b3166c168811b085a072431f87b3065a21c492d81c280a70144097809b011a021c02c823f05a2046c0e6809c80a3008c45680ab00a6019409f88d5047e012c16f80a301a2020401a805100ba026403180ad0236073402c406580ca1c240298023115a02ac04f8077031a595446a823f0096019c16f80a316420bcc446875b15e22c72051ca0f00da0542033c04b05be1c9c195806709164d4204fc0650e12014c01188ad11aa08fc0408251013e05dc966886b0402362c0e2409f8b36012c16f81188103014c01188d5009602ac03a406580a6008c45680ab00ca027c0e940658046014c0c688ad0156027c032964b017a21d43ad808101bd027e46a804b00eb0cac00140538156008c062807500a6003c38688ad031e01fc1948325013e0b845c480af038e1f2c3e787cd0f1a1d6c43881f7134602a457880a281530c0c293824c81471c342de80bb0212016204fc00f064a012c19488ad03a62a5c2868a89173202060568ac680ff02ac0014053801e1c34456813f031e0b841a38b890f9e071c3ad8081055e027c03f8052813f003c29380d500050206456809900ff0ca40014075801e008c456807300ea04fc0c7807705c202641948151123202e203ac00f0046243c166807500e622b40a8807f2cb2041203fc44d02ee07ac194818f095d01d6039800f033a22b403b8c97089a520456986a501e901be148854480db000c023819b05e2012c1ac807d03ce3ef2032c23f14c9004e009808e80c30f7c8bd405980ee0372027c7030aee127403a402b840a0312007c00f0045004eb1380a8801f22b4009800f005604da007c013001e22b405a807702e600ae24e805880270674007807300ca22b405a801300ee05cc01596672d7e00946a081bd00960034183816700b2098c987857727d64cc41378593024e1a2402f402b915a003c05a801300ee05cc032819d00e602ac0c88059026a15dc03c9481245e11340cb4013801e01cc03288ad026e004c055802b00e604d403c80590aee131c91a402b80ca003c0398013115a04dc124819d18722fa402c813500e209043aa807910164cc4a4384eb1602002ca1b820502f2536a009c8ad026e09240ce96bf1a82468c5f4805904720a1a007c06500b222b40078249018604da007c06500b2003c4568013018601b2009c00f00c201640328361115a05cc3818577093a16f4436887d177609bc02780130c6200aa009c127002601e49a5404f915a05cc02c849d00ca15dc381800f0b7a21b443e8bbb04de21d43f8806106c20c8c06d8ef31db201c425080c502ce149caf78401087d00ae03783b90019003e03288ad001e30740158190801f0194456800f049204dc015c0c300b1003e027800f015600ac50780cd00f201be1b08059024a082c2d7838d035248341e48f86805702ac05a805906c201c4318808909b2011c45680c50b66034c0158d71073e093c37b805f04164c34379402b81a616cc1b0831107d60f246d5806f00560492027c0ab1dd6019409a80791016002c77a826d1d0a013c040844d2c61013e03080ab001e3b3c03f804f083a3bdc7428e6d082e58ba03fc05900c202ac00788ad1de201fc24e817280ff0194007806101560164778807f1dd622b45a380e1089a0e3c040c059115a15dc0a88c0880ff22b424e813680c300940078ecf00c215841ba4061801e1584062871f00ca22b4b28848b1a8201c421280d30b66016406d84010ab63b443228577088605cc608868115e2050441d846880bf38a4062400f80ca02240079667115a01b4012871f008e01c402c83230aee0ee41bd804b001a2f0c0af400f89b202ac0078bb3039603e402f80c50102018425083b70d9a01c2030cbb300c236dc0ce8453030a0d2c02c400f80fe02ac023908d204a00fc03c91f9033a02240628225013e012c2d294870efa1e149348767022a003c07e951722764e04884409f8156409402380fb211901fe0558047211a067404480b5070e12247e78f7d018a08c411b8a0f026640940908dff05124e44274807f02b2422c8fc825323e901fe0628231044a4c0c8844065864202dc04f8057115a019425087af00fe02fc05180ab089a127491640bf816e156404f40b78246028c0ce845b016e02d402b8077115a0c8405f80b7015a05040328495031a02d457893990eae1d4c064832b0f1a20c402593db290e0e6c0638c9f03ea149c0784123828222b40328495016e063422d80b500ae01dc0128321024602b49cc832b0096188c26d41238282) (ReplayFast.packedGroup 6 0x250c00ac001054500361b288ad000206d401b40098002421a003c0010026040414782771cb5000601a80010096005c00383490026002401a804d00020bac99893eb05ba179404b853c800f00d4000804b002e00d40008009000e03142f8851700420854006801325d20adca958905033e04a2006c013112d00260008009000e0fbc00980010012001c1a480f302610026000804b006a00640da800d018a088c4b38205010e06c40014007800200d400c807d009500060308035002a087c026826d0032004c062800f044a085402c829904ea0b9c99893eb033e0434000800301020fdc0ce81510bca0b7428d806b011613a428f86d7041e0bec92393510bee00a404190410d5600e498381bf1cb2399c00485e3000d00e604182750efa1e0c93488690072586c7ed402984ea00fc0df877d0f0a49a43b3803922de03fc8894001802a085402c82e7006a004c0cf810d27d64cc4166800f018a029c09f800107ee22b40ce85e50a3613a43248029031e2172000c26d006a005410f801900b20a6413a81b90f0a1d143b382f500a6004c9f59331042a043c37886c5062a010401f80008103004c0da815b00fe58f419388730aa61df4934831b03fd005600a806185e2016200ac26d006a006400981b5018a016403c82990286088c13a923d046608140df87850f061d9c3a2886905ea0b9c0298023115a067402086ed0bba00040ad80150c15000654b80010201010606c807f152d00e6620932f243d00d601a8061008200e40408041036a1584047403980c201040258561002606d40f380d9052a233201ac061008200e42b08053006902062e287ea80730014020822100c202044bd82ef0ac2004c0778039020600d2040c04b0ac206d46b64061808215840308013036a016403c82f105ce4cc49f58b872a1a0814a2b82230dde1bc408792e90b02111426d40418102012c030823f0082003a043c013036a5864147807f802601fa040c06100b201e40da82990a3a004c036c2e727d64cc411f95f1084a07f4a5f80212a1a0e7402f84150a76077431e406380c607b486e406380263b3a030c059018a039c036804b002606d40308561004e079c031805301b245244df88cc80c3016406280e700da012c03c8013036a18640438061051e02340409148811b004c7e589571cc1018600981b5020258648a48060810f01b40258059018a01f41a48013036a014c8bb872100e20f94543407d83ce000a036c05900d30bc4062406780263b440f690de80cb004ca80406192ae433a02ec26d0c46017202cc0130269013e0098060807b06d4027403580964524031401380b2004a00bc0650125004e3188013009600d400b812d00d20c8c01e805300ce00bc03e9086805f08ec09f82cd005e22b419e4067806a014c8a4806680d300d401e80531555019e009804b00c706d44ba403d802e02240da8013001a012c177802705ee00f42b092150c36015617f9022807b005c1918013009606d403694c6802f06d4009800d009600d418e8fed0646015401e8023115a06743dd88e3002e56d409e80530271005e009804b036a3dec00b86f9070d00f601e80558646004c02581b50cf6417c011819d0e3e4d2c3dd84ed04ce015201ec013006a014ca3d838705a601a4a07401380260bc417a800f006a04bc166807300a608ec08287cf0eb62bc4555401380464c6c4568323006a06d4009813f001e014c09b8aab0d4a08ea009c19d05521c7cb338621063a1eec0a7905f002602c42fc40358646018c06280670c6206d401188ad006a003417f8086806b09b40338035070e008c0ce80590c620c74a3f96310936014cae182ed0079021e4b3913c806b018c00782db00960ee401a406780f218c40da822300ce0bd4029826d0c62016404382a30ac223d2043c063018a081403382e700b20a645c340678096018c0da807b00c6019c04480c50c6206d403c820d1b4901b604482ef2b6a03a2033c04b00ce1584843406780c606d403d4063836a066c031826d00ce0954036807780fa0d62036c06705d6018c02c81b504c1019e031806701da0a3c050800280cf018c032c28307e1018e02582f1080d0176029963080b3016400c806d080d016618b8db70c6206d40628223040a0094029805080af003c18180c92cca2f5a028c023115a13aa027c04f051e13da027c39901b100d602981608063018c0188067006a013c02e809d092e0762027c0c5044200d40338031018a02740ec8b25009e0cac02c40358062014401a805d165622b459240518062031411081d8806b00c406280352716583402582cd05ee0bac57d8031013a1c3c03380c50336126474c814d015a23c4039816b0746212c45587b104f22034a408b1e806b00c40628221165500c60a386550062014c117403180ce00d40188077018a0144032804f11aa015a032c8ad026d015e02588ad006201dc1958b1680a300c403b8b12806b00c4048807700ad00c601880670caa014402b822f1d322c4a018c0870096019430188ad006a0314033808d01220cac05687952bbe00c2046c08700ce012c032860305be15dc195829680cb22b40328136810f235406240358e121c0401a40819f7e01fe7e881ed1cd901a6090819b0265019e062822100a62c32032c0c50226014a031c05d00a6297202ec2210189016e067821306a2)) (q (ReplayFast.packedGroup 5 0x3c8466a807b000a56d402a4007803e0024005812d008e000c136815500ee002402380068013003400482f700a500360118009000622b403a8154801300341098009000609b401193eb266203144568151033a202c09888e30b5a01c438f8d41023a3e340868657115e158a006c00100120ddc005c01f000609b40bf40098002000c136801100664cc49f5800900a616ac01382ef0b5a00748be805e801300cc00193b108fe00ac99f400380960bc40014007800242c401690b28007000c02582f5005d000e02582f10096000c00382f500a6002c0628009001a085400080f6801b012c00582e700e6088c022801f27f2012c0058619001e0a64006805711460514065400f80024fe430c804b054614740d98057297e0122004c0c505ea014c0198009040a0142004c00b01d6088a003c2e70016521407589668007000c02582150002002c07b40038002000c025800b044618a40048299000e18641bb800d0086386c108908d2c7a0c9c83182fd001e004c04a90a101ca0d9a009d63d010a10649ff89152765003e000908d00860ddc1b487d50f4e041c85240098096000c14c80070c520022006c001074203649ba905480130004005837726620c3c0b2400780960bc4001804b00160a64000803304464cc40cf830f022214aa001c00305e2012a001c04b00060314005851d00da0a8a001c04b000608940344003806208fc0058223009a0b341738525021a0fdc018823f04460134292800f006622b400090b12166414408890a10d56035c3fd8ca302dd00060018079000206d400480070ac2006a004c21d0005001e025800300f2003400081b50076013c02e80c080070164010804b05ea005c10a80090042001c0298003002a250c0008013036a58c4032905700ce07444908baa802b58c40314003802e00840258e1b0422000c1738884800700840258017000600543148053042a000400993310b61005e00480210096001c17a804b036a088c0718053002e004c0da963d086a04ac03140098042012c00382f50012085401481b50032004c193819f002606d400c963d0a06012c00082a300fe107401f93ff012a054a014c009009a085402980190006000470d84b106de137400f81e5047e13aa004c1b50446012c0718013036a006421a80190006055c03f40078002001c4a180290149001e004800700960bd4178802f80a600ba003c1b5000200f40038953236d00be0178aaa8013000400993310012012c17880c5006a22bc02582f1006e22b454b8032806f012c2ff82f1001e0bd4097813f059a0b2c03740358012005600a804a805300046af40218002357c4a19086802f) (q (ReplayFast.packedGroup 2 0x4ec000c003080e000c047856100a60584000400380f2000c2b08255000e002c023807a801701e4001825502ba00349f5800a801b01e400180ab0ac2001c00c82ef04c1002e02d8030801309b40c0400792fa012a002d45700610006000907080070004001826d0012011c044800700a6009417782f7004e) (ReplayFast.packedGroup 1 0x2011c00540018016001c000822102ba0224001814f063a0014004400b800604d2003c003011e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33626 : (runProg 6 (evenMask 217) (s33626,get4 s33626 0) p33626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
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
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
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
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h14 h52 h74 h76 h84 h86 h88 h94 h100 h102 h104 h106 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33626 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R Z7114 u74 74),(R u1 Z3 1)⟩,⟨(R Z1046 u22 22),Z4825,Z7774,(R Z1046 u22 22)⟩,⟨Z2083,Z5729,Z2083,Z2083⟩,⟨Z2969,(R Z6611 u108 108),Z2969,Z2969⟩⟩,⟨⟨(R Z166 u12 12),Z3849,(R (R Z7245 u52 52) u94 94),(R Z166 u12 12)⟩,⟨Z1298,(R (R Z5238 u84 84) u102 102),Z1298,Z1298⟩,⟨Z2342,Z5836,Z2342,Z2342⟩,⟨Z3124,Z6758,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z420 1),Z4314,(R Z7434 u94 94),(R u1 Z420 1)⟩,⟨Z1465,(R Z5454 u100 100),Z1465,Z1465⟩,⟨(R u49 Z2547 49),(R Z6083 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3265 63),(R Z6889 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4568 u100 100),(R Z7662 u108 108),(R u79 Z750 79)⟩,⟨Z1808,Z5579,Z1808,Z1808⟩,⟨(R Z2779 u22 22),Z6279,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3491,Z7000,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3718,(R (R Z7132 u74 74) u108 108),(R u65 Z26 65)⟩,⟨(R u86 Z1121 86),Z4858,(R Z7816 u52 52),(R u86 Z1121 86)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R Z5755 u100 100) u102 102),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨Z3006,(R Z6675 u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z238 65),Z3879,(R Z7269 u52 52),(R u65 Z238 65)⟩,⟨(R Z1336 u94 94),(R Z5263 u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u106 Z2375 106),Z5955,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3182,Z6808,Z3182,Z3182⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4364,(R Z7567 u94 94),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1507,Z5498,Z1507,Z1507⟩,⟨(R u49 Z2607 49),(R (R Z6126 u74 74) u94 94),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3297 127),(R Z6912 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4628,(R Z7689 u94 94),(R u79 Z794 79)⟩,⟨Z1880,(R Z5615 u100 100),Z1880,Z1880⟩,⟨(R u63 Z2826 63),Z6428,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3540,(R Z7029 u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3746,(R (R Z7170 u52 52) u74 74),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4889,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2237 u108 108),(R Z5781 u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3045 127),(R Z6713 u74 74),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4002,Z7322,(R u15 Z317 15)⟩,⟨Z1381,(R (R Z5281 u84 84) u102 102),Z1381,Z1381⟩,⟨Z2477,Z5995,Z2477,Z2477⟩,⟨Z3220,(R (R Z6834 u94 94) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u15 (R u14 Z622 14) 15),Z4426,Z7597,(R u15 (R u14 Z622 14) 15)⟩,⟨(R Z1627 u24 24),Z5526,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2684,(R Z6166 u74 74),Z2684,Z2684⟩,⟨Z3345,Z6963,Z3345,Z3345⟩⟩,⟨⟨(R u86 Z907 86),Z4712,(R (R Z7720 u52 52) u94 94),(R u86 Z907 86)⟩,⟨Z1933,Z5661,Z1933,Z1933⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z6511 u94 94),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,⟨Z3598,(R Z7051 u74 74),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,Z7223,(R u65 Z116 65)⟩,⟨Z1268,(R Z5219 u84 84),Z1268,Z1268⟩,⟨Z2304,(R Z5805 u102 102),Z2304,Z2304⟩,⟨(R Z3095 u52 52),(R Z6738 u74 74),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4198 u84 84),Z7361,(R (R Z378 u24 24) u40 40)⟩,⟨Z1412,(R Z5309 u84 84),Z1412,Z1412⟩,⟨(R u113 Z2527 113),Z6038,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3245 63),Z6861,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u14 Z693 14),(R Z4518 u102 102),(R (R Z7624 u52 52) u108 108),(R u14 Z693 14)⟩,⟨Z1712,(R Z5545 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2733 113),Z6218,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3413,(R Z6982 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R Z964 u84 84),(R Z4782 u84 84),(R Z7743 u108 108),(R Z964 u84 84)⟩,⟨(R u104 Z2007 104),Z5707,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2917 49),Z6562,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3642,(R Z7095 u74 74),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3680,(R (R Z7118 u74 74) u94 94),(R u1 Z7 1)⟩,⟨(R u86 Z1053 86),Z4837,(R Z7790 u108 108),(R u86 Z1053 86)⟩,⟨(R Z2107 u42 42),Z5742,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2989 u42 42),(R Z6619 u52 52),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3861,(R Z7252 u108 108),(R (R Z190 u84 84) u100 100)⟩,⟨Z1302,(R Z5246 u84 84),Z1302,Z1302⟩,⟨Z2347,Z5857,Z2347,Z2347⟩,⟨(R u63 Z3140 63),Z6763,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4328,(R Z7450 u52 52),(R u65 Z446 65)⟩,⟨Z1491,Z5462,Z1491,Z1491⟩,⟨(R u49 Z2551 49),(R Z6090 u52 52),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3269 63),(R Z6893 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4584 u100 100),(R Z7675 u52 52),(R u79 Z757 79)⟩,⟨(R Z1814 u100 100),Z5584,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2790,Z6291,Z2790,Z2790⟩,⟨Z3498,Z7007,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3726,(R Z7136 u74 74),(R u65 Z30 65)⟩,⟨Z1142,(R Z4863 u100 100),(R Z7840 u52 52),Z1142⟩,⟨Z2189,(R (R Z5759 u100 100) u102 102),Z2189,Z2189⟩,⟨(R u106 Z3010 106),(R Z6686 u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u14 Z249 14),Z3883,(R Z7285 u108 108),(R u14 Z249 14)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5267 u84 84),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z5960 u74 74),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3194,(R Z6813 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z557 79),Z4378,(R Z7578 u94 94),(R u79 Z557 79)⟩,⟨(R u14 Z1516 14),Z5507,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨(R Z2619 u52 52),(R Z6134 u74 74),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3316,(R Z6921 u94 94),Z3316,Z3316⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4678,(R (R Z7694 u52 52) u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1894,Z5643,Z1894,Z1894⟩,⟨(R u127 Z2841 127),Z6445,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3557,(R Z7034 u52 52),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,Z7179,(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4893,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2247,(R Z5785 u100 100),Z2247,Z2247⟩,⟨(R u127 Z3056 127),Z6721,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4014 u102 102),(R Z7332 u94 94),(R u79 Z335 79)⟩,⟨Z1392,(R Z5287 u84 84),Z1392,Z1392⟩,⟨(R u104 Z2495 104),(R Z6011 u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R Z3227 u94 94),(R Z6838 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z658 79),Z4454,(R Z7602 u52 52),(R u79 Z658 79)⟩,⟨(R u88 Z1649 88),Z5531,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6182,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3372,(R Z6968 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z922,Z4722,(R (R Z7725 u94 94) u108 108),Z922⟩,⟨Z1943,(R Z5669 u100 100),Z1943,Z1943⟩,⟨(R u88 Z2892 88),(R (R Z6521 u52 52) u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3615,(R (R Z7057 u74 74) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R Z7227 u94 94),(R u65 Z127 65)⟩,⟨Z1286,(R Z5223 u84 84),Z1286,Z1286⟩,⟨Z2318,(R Z5809 u102 102),Z2318,Z2318⟩,⟨Z3101,(R (R Z6743 u74 74) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4216 u84 84) u100 100),(R Z7385 u52 52),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1424,Z5419,Z1424,Z1424⟩,⟨(R u113 Z2531 113),Z6050,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3250 127),Z6873,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4532,(R Z7630 u52 52),(R u15 Z730 15)⟩,⟨(R Z1736 u42 42),(R Z5549 u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2744 113),Z6226,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3420,(R (R Z6987 u94 94) u108 108),Z3420,Z3420⟩⟩,⟨⟨Z969,Z4810,Z7747,Z969⟩,⟨Z2016,(R Z5712 u100 100),Z2016,Z2016⟩,⟨(R u49 Z2932 49),Z6571,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3649,(R Z7099 u74 74),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R (R (R Z7123 u74 74) u94 94) u108 108),(R u1 Z18 1)⟩,⟨Z1075,Z4848,Z7796,Z1075⟩,⟨(R u106 Z2115 106),Z5746,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2994 106),(R Z6655 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z213 1),Z3866,Z7256,(R u1 Z213 1)⟩,⟨Z1306,(R Z5254 u84 84),Z1306,Z1306⟩,⟨Z2356,Z5862,Z2356,Z2356⟩,⟨(R u127 Z3154 127),Z6780,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4346,Z7467,(R u65 Z452 65)⟩,⟨(R Z1495 u94 94),(R Z5468 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2571 113),Z6098,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3273 63),(R Z6899 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z4600 u102 102),(R Z7680 u108 108),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1827,(R Z5599 u102 102),Z1827,Z1827⟩,⟨(R Z2800 u102 102),Z6335,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3514,Z7012,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R Z7150 u74 74),(R u1 Z36 1)⟩,⟨(R u88 Z1156 88),(R Z4867 u100 100),(R (R Z7847 u52 52) u108 108),(R u88 Z1156 88)⟩,⟨Z2212,(R Z5764 u100 100),Z2212,Z2212⟩,⟨(R u63 Z3019 63),(R Z6691 u52 52),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u86 Z276 86),(R Z3934 u100 100),(R Z7290 u52 52),(R u86 Z276 86)⟩,⟨Z1357,(R (R Z5272 u84 84) u100 100),Z1357,Z1357⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5978,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3199,(R Z6818 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4400,(R (R Z7585 u52 52) u94 94),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5512 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),(R Z6147 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3320,Z6936,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4692,(R (R Z7700 u94 94) u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1918 u102 102),Z5652,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2850 127),Z6455,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3575,(R Z7041 u74 74),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3763,(R Z7199 u52 52),(R Z87 u74 74)⟩,⟨Z1247,Z4900,Z1247,Z1247⟩,⟨(R Z2263 u42 42),(R Z5790 u102 102),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3063 127),(R Z6728 u52 52),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4032,(R Z7344 u94 94),(R u79 Z344 79)⟩,⟨Z1396,(R Z5301 u84 84),Z1396,Z1396⟩,⟨(R u49 Z2511 49),(R Z6019 u52 52),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3233 63),Z6846,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u14 Z676 14),(R Z4476 u100 100),Z7608,(R u14 Z676 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5536,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),Z6195,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3380,Z6972,Z3380,Z3380⟩⟩,⟨⟨Z934,(R Z4771 u84 84),(R Z7729 u94 94),Z934⟩,⟨(R Z1950 u40 40),(R Z5677 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u104 Z2899 104),Z6535,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3619,(R (R Z7065 u52 52) u74 74),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z139,Z3829,(R Z7235 u52 52),Z139⟩,⟨Z1290,(R Z5227 u84 84),Z1290,Z1290⟩,⟨Z2328,(R Z5813 u102 102),Z2328,Z2328⟩,⟨Z3112,(R Z6747 u74 74),Z3112,Z3112⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4238 u84 84),(R Z7395 u52 52),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u76 Z1432 76),Z5426,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2535 113),Z6062,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3254 127),(R Z6878 u52 52),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4542,(R Z7639 u94 94),(R u15 Z741 15)⟩,⟨Z1765,(R Z5556 u102 102),Z1765,Z1765⟩,⟨Z2755,Z6242,Z2755,Z2755⟩,⟨Z3456,(R Z6991 u94 94),Z3456,Z3456⟩⟩,⟨⟨Z984,Z4815,(R Z7761 u108 108),Z984⟩,⟨(R u104 Z2066 104),(R Z5716 u100 100),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2947 113),Z6587,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3658,(R Z7105 u74 74),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3701,(R (R Z7127 u74 74) u94 94),(R u65 Z22 65)⟩,⟨(R u86 Z1108 86),Z4854,(R Z7810 u108 108),(R u86 Z1108 86)⟩,⟨(R u106 Z2168 106),Z5750,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3002,Z6667,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z227 65),Z3875,Z7263,(R u65 Z227 65)⟩,⟨Z1318,(R (R Z5258 u84 84) u100 100),Z1318,Z1318⟩,⟨(R u14 Z2363 14),Z5868,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u127 Z3165 127),(R Z6788 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4354,Z7485,(R u15 Z530 15)⟩,⟨Z1501,(R Z5477 u102 102),Z1501,Z1501⟩,⟨(R u113 Z2576 113),(R Z6106 u74 74),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3293 127),Z6907,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4612 u102 102),(R Z7685 u52 52),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5607,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u63 Z2814 63),(R Z6407 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3524,(R Z7024 u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R (R (R Z7164 u52 52) u74 74) u108 108),(R u1 Z40 1)⟩,⟨(R u88 Z1162 88),(R Z4874 u102 102),(R Z7852 u52 52),(R u88 Z1162 88)⟩,⟨Z2230,(R Z5776 u100 100),Z2230,Z2230⟩,⟨(R u63 Z3030 63),(R Z6703 u52 52),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3992,(R Z7296 u94 94),(R u15 Z302 15)⟩,⟨Z1370,(R (R Z5276 u84 84) u100 100),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5987 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3208,(R Z6829 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4416,(R Z7592 u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5520,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),(R (R Z6158 u52 52) u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3325,Z6945,Z3325,Z3325⟩⟩,⟨⟨(R Z886 u22 22),Z4700,(R Z7708 u94 94),(R Z886 u22 22)⟩,⟨Z1929,Z5657,Z1929,Z1929⟩,⟨(R (R Z2880 u40 40) u52 52),(R Z6494 u94 94),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,⟨Z3591,(R Z7047 u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3771,Z7218,(R u1 Z92 1)⟩,⟨Z1260,(R Z5208 u84 84),Z1260,Z1260⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z5795 u102 102),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3087,(R Z6733 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z354,Z4040,(R Z7352 u94 94),Z354⟩,⟨Z1403,(R Z5305 u84 84),Z1403,Z1403⟩,⟨(R u49 Z2522 49),(R Z6030 u74 74),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3238 63),Z6854,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u14 Z689 14),Z4500,Z7619,(R u14 Z689 14)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5540,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),Z6203,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3395,Z6978,Z3395,Z3395⟩⟩,⟨⟨Z940,(R (R Z4775 u84 84) u102 102),Z7733,Z940⟩,⟨(R Z2001 u40 40),Z5702,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6551 u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3635,(R Z7072 u74 74),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3842,(R Z7240 u94 94),(R Z162 u12 12)⟩,⟨Z1294,(R Z5233 u84 84),Z1294,Z1294⟩,⟨Z2338,Z5823,Z2338,Z2338⟩,⟨(R Z3120 u108 108),Z6752,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4244 u84 84),(R Z7420 u52 52),(R u1 Z408 1)⟩,⟨(R Z1442 u84 84),Z5430,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2539 113),Z6071,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3260 127),Z6883,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4552,(R Z7647 u108 108),(R u79 Z745 79)⟩,⟨Z1787,Z5573,Z1787,Z1787⟩,⟨(R Z2775 u22 22),Z6255,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3465,(R Z6996 u108 108),Z3465,Z3465⟩⟩,⟨⟨Z1023,Z4821,(R Z7766 u52 52),Z1023⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z5721 u102 102),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u113 Z2956 113),Z6595,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3666,(R Z7109 u74 74),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3674,(R (R Z7115 u52 52) u74 74),(R u1 Z4 1)⟩,⟨(R Z1048 u22 22),Z4827,(R Z7784 u52 52),(R Z1048 u22 22)⟩,⟨Z2096,Z5739,Z2096,Z2096⟩,⟨Z2978,Z6615,Z2978,Z2978⟩⟩,⟨⟨(R Z167 u12 12),Z3854,(R Z7246 u94 94),(R Z167 u12 12)⟩,⟨Z1299,(R Z5243 u84 84),Z1299,Z1299⟩,⟨Z2343,Z5853,Z2343,Z2343⟩,⟨(R u63 Z3127 63),(R Z6759 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4318,(R Z7436 u94 94),(R u1 Z423 1)⟩,⟨Z1470,(R Z5455 u102 102),Z1470,Z1470⟩,⟨(R u49 Z2548 49),Z6086,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3266 63),(R (R Z6890 u74 74) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4572 u100 100),(R Z7664 u52 52),(R u79 Z751 79)⟩,⟨Z1809,Z5581,Z1809,Z1809⟩,⟨Z2781,(R Z6282 u52 52),Z2781,Z2781⟩,⟨Z3493,Z7001,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3719,(R Z7133 u74 74),(R u65 Z27 65)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R Z4859 u100 100) u102 102),Z7817,(R (R u86 Z1127 86) u94 94)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R Z5756 u100 100) u102 102),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u106 Z3007 106),(R (R Z6679 u52 52) u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,Z7270,(R u65 Z239 65)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5264 u84 84),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2377,(R Z5957 u74 74),Z2377,Z2377⟩,⟨Z3188,Z6809,Z3188,Z3188⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4366,Z7572,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u14 Z1510 14),Z5500,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u49 Z2608 49),(R (R Z6127 u74 74) u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3298 127),Z6913,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z811,Z4636,(R Z7691 u94 94),Z811⟩,⟨Z1886,(R Z5616 u100 100),Z1886,Z1886⟩,⟨(R u127 Z2834 127),(R Z6430 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3542,(R Z7030 u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3749,(R (R Z7171 u52 52) u74 74),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4890,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2238 u108 108),(R Z5782 u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3049 127),Z6714,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4006,Z7323,(R u15 Z320 15)⟩,⟨Z1388,(R (R Z5282 u84 84) u102 102),Z1388,Z1388⟩,⟨(R Z2478 u40 40),Z5999,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3224,(R Z6835 u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z634 15),(R Z4434 u102 102),Z7599,(R u15 Z634 15)⟩,⟨Z1629,Z5528,Z1629,Z1629⟩,⟨(R Z2694 u100 100),Z6170,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3352,Z6965,Z3352,Z3352⟩⟩,⟨⟨(R u86 Z908 86),Z4714,(R Z7722 u94 94),(R u86 Z908 86)⟩,⟨Z1934,Z5662,Z1934,Z1934⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R Z6514 u94 94) u108 108),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,⟨Z3602,(R Z7052 u74 74),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R Z7224 u52 52),(R u65 Z117 65)⟩,⟨Z1282,(R Z5220 u84 84),Z1282,Z1282⟩,⟨Z2312,(R Z5806 u102 102),Z2312,Z2312⟩,⟨(R Z3096 u52 52),(R Z6739 u74 74),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4206 u84 84),(R Z7367 u52 52),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1418 u12 12),(R Z5310 u84 84),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u113 Z2528 113),Z6039,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3247 63),Z6862,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u14 Z694 14),(R Z4519 u102 102),(R Z7626 u108 108),(R u14 Z694 14)⟩,⟨(R Z1733 u42 42),(R Z5546 u100 100),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2738 113),Z6219,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3415,(R Z6983 u94 94),Z3415,Z3415⟩⟩,⟨⟨(R Z965 u84 84),(R Z4783 u84 84),Z7744,(R Z965 u84 84)⟩,⟨(R u104 Z2009 104),(R (R Z5708 u100 100) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2920 49),Z6563,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3644,(R (R Z7096 u74 74) u94 94),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3682,(R (R Z7119 u74 74) u94 94),(R u1 Z8 1)⟩,⟨(R u86 Z1057 86),Z4838,(R Z7791 u52 52),(R u86 Z1057 86)⟩,⟨(R Z2108 u42 42),Z5743,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2990 u42 42),Z6623,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z194,Z3862,Z7253,Z194⟩,⟨Z1303,(R Z5247 u84 84),Z1303,Z1303⟩,⟨Z2348,Z5859,Z2348,Z2348⟩,⟨(R u127 Z3151 127),(R Z6768 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4332 u100 100),Z7452,(R u65 Z447 65)⟩,⟨Z1492,Z5463,Z1492,Z1492⟩,⟨(R u113 Z2568 113),(R Z6091 u52 52),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3270 63),(R Z6895 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z758,(R Z4588 u100 100),Z7677,Z758⟩,⟨(R Z1815 u100 100),Z5585,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u86 Z2792 86),Z6310,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3508,Z7008,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,(R (R Z7142 u52 52) u74 74),(R u65 Z32 65)⟩,⟨Z1145,(R Z4864 u100 100),(R Z7841 u52 52),Z1145⟩,⟨Z2191,(R (R Z5760 u100 100) u102 102),Z2191,Z2191⟩,⟨(R u106 Z3011 106),(R Z6687 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u14 Z256 14),Z3884,(R Z7286 u108 108),(R u14 Z256 14)⟩,⟨Z1341,(R (R (R Z5268 u84 84) u100 100) u102 102),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5962,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3195,Z6814,Z3195,Z3195⟩⟩,⟨⟨(R u76 Z599 76),(R Z4384 u100 100),(R Z7579 u94 94),(R u76 Z599 76)⟩,⟨(R u14 Z1519 14),Z5508,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u113 Z2621 113),(R Z6135 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3317,(R Z6929 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4680,(R Z7695 u94 94),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1896,Z5648,Z1896,Z1896⟩,⟨(R u127 Z2846 127),Z6446,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3560,(R Z7035 u52 52),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R Z7185 u52 52),(R u65 Z67 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4894,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2248,(R Z5786 u100 100),Z2248,Z2248⟩,⟨(R u127 Z3057 127),Z6723,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4016 u102 102),(R Z7340 u52 52),(R u79 Z340 79)⟩,⟨Z1393,(R Z5290 u84 84),Z1393,Z1393⟩,⟨(R Z2503 u108 108),Z6015,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R Z3228 u94 94),Z6840,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z659 79),Z4458,Z7604,(R u79 Z659 79)⟩,⟨(R u88 Z1650 88),(R Z5532 u100 100),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6190 u94 94),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3375,Z6969,Z3375,Z3375⟩⟩,⟨⟨Z924,Z4724,(R (R Z7726 u94 94) u108 108),Z924⟩,⟨Z1944,(R Z5670 u100 100),Z1944,Z1944⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6522 u52 52) u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3616,(R Z7058 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,Z7230,(R u65 Z128 65)⟩,⟨Z1287,(R Z5224 u84 84),Z1287,Z1287⟩,⟨Z2319,(R Z5810 u102 102),Z2319,Z2319⟩,⟨Z3106,(R Z6744 u74 74),Z3106,Z3106⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4218 u84 84) u102 102),(R (R Z7389 u52 52) u108 108),(R u88 Z391 88)⟩,⟨(R u76 Z1426 76),Z5420,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2532 113),Z6054,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3251 127),(R (R Z6875 u52 52) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4536,(R Z7631 u52 52),(R u15 Z732 15)⟩,⟨(R Z1737 u42 42),(R Z5550 u100 100),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2745 113),Z6227,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3451,(R Z6988 u94 94),Z3451,Z3451⟩⟩,⟨⟨Z972,Z4811,(R Z7756 u52 52),Z972⟩,⟨Z2029,(R Z5713 u100 100),Z2029,Z2029⟩,⟨(R u113 Z2940 113),Z6579,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3651,(R Z7101 u74 74),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R (R Z7124 u74 74) u94 94),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4849 u100 100),(R Z7805 u52 52),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u106 Z2116 106),Z5747,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z2997 106),Z6659,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,Z7257,(R u65 Z221 65)⟩,⟨Z1307,(R Z5255 u84 84),Z1307,Z1307⟩,⟨(R u14 Z2357 14),Z5863,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u127 Z3162 127),(R Z6782 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u14 Z465 14),Z4348,(R Z7476 u52 52),(R u14 Z465 14)⟩,⟨(R Z1496 u94 94),(R Z5469 u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2572 113),Z6099,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3274 63),(R Z6900 u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4604 u102 102),(R Z7681 u108 108),(R u15 Z766 15)⟩,⟨Z1833,Z5604,Z1833,Z1833⟩,⟨Z2806,(R Z6338 u52 52),Z2806,Z2806⟩,⟨Z3515,(R Z7013 u52 52),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R Z7151 u74 74),(R u1 Z37 1)⟩,⟨(R u88 Z1158 88),(R Z4870 u102 102),(R Z7848 u108 108),(R u88 Z1158 88)⟩,⟨Z2214,(R Z5766 u100 100),Z2214,Z2214⟩,⟨(R u63 Z3023 63),Z6695,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u86 Z285 86),(R Z3939 u102 102),(R Z7291 u52 52),(R u86 Z285 86)⟩,⟨Z1364,(R (R Z5273 u84 84) u100 100),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5982,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3200,(R Z6824 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4406,(R Z7586 u94 94),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5516,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z6150 u74 74) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3321,Z6938,Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4693,(R (R Z7702 u52 52) u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1919 u102 102),(R Z5653 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2852 127),Z6459,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3577,(R (R Z7042 u74 74) u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z88,Z3764,Z7215,Z88⟩,⟨Z1248,Z4901,Z1248,Z1248⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z5791 u102 102),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3068,Z6729,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z346 79),Z4034,(R (R Z7348 u94 94) u108 108),(R u79 Z346 79)⟩,⟨Z1398,(R Z5302 u84 84),Z1398,Z1398⟩,⟨(R u49 Z2512 49),Z6023,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3234 63),Z6847,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u14 Z682 14),(R Z4478 u102 102),(R Z7609 u52 52),(R u14 Z682 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5537,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),Z6198,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3392,Z6974,Z3392,Z3392⟩⟩,⟨⟨Z935,(R Z4772 u84 84),(R (R Z7730 u52 52) u94 94),Z935⟩,⟨Z1977,(R Z5678 u102 102),Z1977,Z1977⟩,⟨(R u88 Z2900 88),Z6539,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3620,(R Z7067 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z7236,Z141⟩,⟨Z1291,(R Z5230 u84 84),Z1291,Z1291⟩,⟨Z2329,(R Z5814 u102 102),Z2329,Z2329⟩,⟨Z3115,Z6748,Z3115,Z3115⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4239 u84 84),(R Z7396 u52 52),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1433,Z5427,Z1433,Z1433⟩,⟨(R u113 Z2536 113),Z6063,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3256 127),Z6879,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4544,(R (R Z7640 u52 52) u94 94),(R u79 Z742 79)⟩,⟨Z1770,(R Z5557 u102 102),Z1770,Z1770⟩,⟨Z2761,Z6246,Z2761,Z2761⟩,⟨Z3458,Z6992,Z3458,Z3458⟩⟩,⟨⟨(R (R Z993 u24 24) u52 52),(R Z4816 u100 100),(R Z7762 u108 108),(R (R Z993 u24 24) u52 52)⟩,⟨(R u104 Z2076 104),(R Z5717 u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2952 113),(R Z6589 u52 52),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3661,(R Z7106 u74 74),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R Z7128 u74 74),(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z4855,(R Z7812 u52 52),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u106 Z2170 106),Z5751,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3003 106),Z6670,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z232 65),Z3876,Z7264,(R u65 Z232 65)⟩,⟨Z1323,(R (R Z5259 u84 84) u102 102),Z1323,Z1323⟩,⟨(R u14 Z2364 14),Z5870,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R u127 Z3166 127),(R Z6790 u52 52),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4356,(R Z7486 u52 52),(R u15 Z531 15)⟩,⟨(R u14 Z1503 14),(R Z5479 u102 102),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R u113 Z2577 113),(R Z6110 u74 74),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3294 127),Z6908,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4614 u102 102),(R Z7686 u52 52),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1871,(R (R Z5608 u100 100) u102 102),Z1871,Z1871⟩,⟨(R u63 Z2815 63),Z6410,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3525,Z7025,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R (R Z7165 u74 74) u108 108),(R u1 Z41 1)⟩,⟨Z1167,(R Z4875 u102 102),Z1167,Z1167⟩,⟨Z2231,(R Z5778 u100 100),Z2231,Z2231⟩,⟨(R u63 Z3035 63),(R Z6706 u52 52),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3994,Z7297,(R u15 Z305 15)⟩,⟨Z1371,(R (R Z5277 u84 84) u102 102),Z1371,Z1371⟩,⟨Z2454,Z5990,Z2454,Z2454⟩,⟨Z3211,(R Z6830 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z618,Z4419,(R Z7594 u52 52),Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5521,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z6159 u52 52) u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3326,(R Z6960 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R Z887 u22 22),Z4704,(R (R Z7709 u52 52) u94 94),(R Z887 u22 22)⟩,⟨Z1930,Z5658,Z1930,Z1930⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6495 u94 94),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3593,(R (R Z7048 u74 74) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,Z7219,(R u1 Z104 1)⟩,⟨Z1262,(R Z5211 u84 84),Z1262,Z1262⟩,⟨Z2295,(R Z5802 u102 102),Z2295,Z2295⟩,⟨(R Z3092 u52 52),(R Z6735 u74 74),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z364,Z4044,(R Z7357 u108 108),Z364⟩,⟨Z1405,(R Z5306 u84 84),Z1405,Z1405⟩,⟨(R u49 Z2524 49),(R Z6031 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3239 63),(R Z6858 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u14 Z690 14),Z4502,(R Z7620 u52 52),(R u14 Z690 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5541,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),Z6210,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3397,(R Z6979 u52 52),Z3397,Z3397⟩⟩,⟨⟨Z941,(R Z4778 u84 84),(R Z7738 u52 52),Z941⟩,⟨(R Z2002 u40 40),Z5703,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6555,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3637,(R Z7076 u74 74),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3845,(R Z7242 u94 94),(R Z163 u12 12)⟩,⟨Z1295,(R Z5234 u84 84),Z1295,Z1295⟩,⟨Z2339,Z5825,Z2339,Z2339⟩,⟨(R Z3121 u108 108),(R Z6753 u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4246 u84 84),Z7422,(R u1 Z411 1)⟩,⟨Z1447,Z5441,Z1447,Z1447⟩,⟨(R u113 Z2540 113),Z6078,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3261 127),(R Z6884 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4554 u100 100) u102 102),(R Z7649 u52 52),(R u79 Z747 79)⟩,⟨Z1788,Z5574,Z1788,Z1788⟩,⟨(R Z2776 u22 22),Z6259,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3467,Z6997,Z3467,Z3467⟩⟩,⟨⟨Z1037,Z4822,(R Z7767 u52 52),Z1037⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5722 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2958 113),Z6599,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3668,(R Z7110 u74 74),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R Z7116 u74 74),(R u1 Z5 1)⟩,⟨(R u86 Z1051 86),Z4834,(R (R Z7788 u52 52) u108 108),(R u86 Z1051 86)⟩,⟨(R Z2104 u42 42),Z5740,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2986 u42 42),(R Z6617 u52 52),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u76 Z172 76),Z3859,(R Z7247 u94 94),(R u76 Z172 76)⟩,⟨Z1300,(R Z5244 u84 84),Z1300,Z1300⟩,⟨Z2344,Z5855,Z2344,Z2344⟩,⟨(R u63 Z3128 63),(R Z6761 u52 52),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4322,(R (R Z7441 u52 52) u94 94),(R u1 Z424 1)⟩,⟨Z1471,Z5460,Z1471,Z1471⟩,⟨(R u49 Z2549 49),Z6087,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3267 63),(R Z6891 u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4576 u100 100),Z7665,(R u79 Z752 79)⟩,⟨(R Z1812 u100 100),Z5582,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u86 Z2783 86),Z6287,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3495,Z7003,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3724,(R (R Z7134 u52 52) u74 74),(R u65 Z28 65)⟩,⟨Z1129,(R Z4860 u100 100),(R (R Z7834 u52 52) u108 108),Z1129⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R Z5757 u100 100) u102 102),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u106 Z3008 106),(R Z6682 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z244,Z3881,(R Z7280 u52 52),Z244⟩,⟨(R Z1338 u74 74),(R Z5265 u84 84),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u106 Z2380 106),(R Z5958 u74 74),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3190,Z6810,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z551 79),Z4370,Z7576,(R u79 Z551 79)⟩,⟨(R u14 Z1512 14),Z5504,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u49 Z2609 49),(R Z6130 u74 74),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3299 127),(R Z6914 u52 52),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4648,(R (R Z7692 u94 94) u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1892,(R Z5621 u102 102),Z1892,Z1892⟩,⟨(R u127 Z2837 127),Z6434,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3543,(R Z7031 u52 52),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R Z7172 u74 74),(R u65 Z62 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4891,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2240 u108 108),(R Z5783 u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3050 127),Z6718,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4008,(R Z7327 u108 108),(R u79 Z328 79)⟩,⟨Z1389,(R (R Z5283 u84 84) u102 102),Z1389,Z1389⟩,⟨(R Z2479 u40 40),Z6006,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R Z3225 u94 94),(R (R Z6836 u52 52) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4436 u102 102),(R Z7600 u108 108),(R u79 Z656 79)⟩,⟨(R Z1630 u24 24),Z5529,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2695 u84 84),Z6174,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3357,(R Z6966 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z914 u84 84),Z4716,(R (R Z7723 u94 94) u108 108),(R Z914 u84 84)⟩,⟨Z1941,(R (R Z5663 u100 100) u102 102),Z1941,Z1941⟩,⟨Z2886,(R (R Z6515 u94 94) u108 108),Z2886,Z2886⟩,⟨Z3613,(R Z7055 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3814,Z7225,(R u65 Z118 65)⟩,⟨Z1283,(R Z5221 u84 84),Z1283,Z1283⟩,⟨Z2313,(R Z5807 u102 102),Z2313,Z2313⟩,⟨(R Z3097 u52 52),(R Z6740 u74 74),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4210 u84 84),Z7369,(R u88 Z382 88)⟩,⟨Z1421,(R Z5311 u84 84),Z1421,Z1421⟩,⟨(R u113 Z2529 113),Z6042,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3248 127),(R Z6869 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u14 Z695 14),(R Z4520 u102 102),(R Z7627 u52 52),(R u14 Z695 14)⟩,⟨(R Z1734 u42 42),(R Z5547 u100 100),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2739 113),(R Z6222 u52 52),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3417,(R Z6984 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R Z966 u84 84),Z4799,(R Z7745 u52 52),(R Z966 u84 84)⟩,⟨(R u104 Z2010 104),(R Z5709 u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2921 49),Z6566,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3645,(R Z7097 u74 74),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3683,(R (R Z7120 u74 74) u94 94),(R u1 Z9 1)⟩,⟨(R u86 Z1058 86),(R Z4840 u102 102),(R Z7794 u52 52),(R u86 Z1058 86)⟩,⟨(R u106 Z2110 106),Z5744,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2991 u42 42),Z6627,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z200 1),Z3863,(R Z7254 u52 52),(R u1 Z200 1)⟩,⟨Z1304,(R (R Z5248 u84 84) u100 100),Z1304,Z1304⟩,⟨Z2351,Z5860,Z2351,Z2351⟩,⟨(R u127 Z3152 127),(R Z6774 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4334 u102 102),(R Z7458 u52 52),(R u65 Z449 65)⟩,⟨Z1493,(R (R Z5464 u100 100) u102 102),Z1493,Z1493⟩,⟨(R u113 Z2569 113),Z6094,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3271 63),(R (R Z6896 u74 74) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z4592 u102 102),(R Z7678 u108 108),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1820,Z5586,Z1820,Z1820⟩,⟨(R u86 Z2794 86),Z6311,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3510,Z7010,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3730,(R Z7144 u74 74),(R u65 Z34 65)⟩,⟨(R Z1153 u24 24),(R Z4865 u100 100),(R (R Z7843 u52 52) u108 108),(R Z1153 u24 24)⟩,⟨Z2192,(R Z5762 u100 100),Z2192,Z2192⟩,⟨Z3013,(R Z6689 u52 52),Z3013,Z3013⟩⟩,⟨⟨(R u14 Z262 14),Z3885,(R Z7287 u52 52),(R u14 Z262 14)⟩,⟨Z1343,(R (R Z5269 u84 84) u100 100),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5963,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3197,Z6816,Z3197,Z3197⟩⟩,⟨⟨(R u76 Z608 76),(R Z4387 u102 102),(R Z7580 u94 94),(R u76 Z608 76)⟩,⟨(R Z1522 u22 22),Z5509,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2622 113),(R Z6138 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3318,Z6933,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4684,(R Z7696 u94 94),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1897,Z5650,Z1897,Z1897⟩,⟨(R u127 Z2847 127),(R Z6451 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3561,Z7036,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,Z7189,(R u65 Z68 65)⟩,⟨Z1235,Z4895,Z1235,Z1235⟩,⟨Z2250,(R Z5787 u100 100),Z2250,Z2250⟩,⟨(R u127 Z3061 127),Z6725,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4020,Z7342,(R u79 Z341 79)⟩,⟨Z1394,(R Z5291 u84 84),Z1394,Z1394⟩,⟨(R u49 Z2509 49),(R Z6017 u52 52),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3229 u94 94),(R Z6843 u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4470,Z7606,(R u79 Z660 79)⟩,⟨(R Z1655 u94 94),(R Z5533 u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6191 u94 94),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3376,Z6970,Z3376,Z3376⟩⟩,⟨⟨Z925,Z4732,(R (R Z7727 u52 52) u94 94),Z925⟩,⟨(R Z1946 u40 40),(R Z5671 u100 100),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u104 Z2897 104),(R (R Z6523 u52 52) u94 94),(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3617,(R Z7059 u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3827,(R Z7233 u108 108),(R u65 Z129 65)⟩,⟨Z1288,(R (R Z5225 u84 84) u100 100),Z1288,Z1288⟩,⟨Z2326,(R Z5811 u102 102),Z2326,Z2326⟩,⟨Z3108,(R (R Z6745 u52 52) u74 74),Z3108,Z3108⟩⟩,⟨⟨(R u104 Z392 104),(R Z4234 u84 84),(R Z7391 u108 108),(R u104 Z392 104)⟩,⟨Z1427,(R Z5421 u100 100),Z1427,Z1427⟩,⟨(R u113 Z2533 113),(R Z6058 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3252 127),(R Z6876 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4538,Z7632,(R u15 Z735 15)⟩,⟨(R u106 Z1758 106),(R Z5554 u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2750,Z6230,Z2750,Z2750⟩,⟨Z3452,(R (R Z6989 u52 52) u94 94),Z3452,Z3452⟩⟩,⟨⟨Z973,Z4812,Z7757,Z973⟩,⟨(R u104 Z2064 104),(R Z5714 u100 100),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2943 113),(R Z6582 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3654,(R (R Z7102 u74 74) u108 108),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R (R (R Z7125 u52 52) u74 74) u94 94),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4850 u102 102),Z7806,(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2135,Z5748,Z2135,Z2135⟩,⟨Z2998,(R Z6662 u52 52),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z225 65),Z3873,Z7259,(R u65 Z225 65)⟩,⟨Z1308,(R Z5256 u84 84),Z1308,Z1308⟩,⟨(R u14 Z2358 14),Z5864,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨(R u127 Z3163 127),Z6783,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4350,(R (R Z7480 u52 52) u108 108),(R (R Z483 u12 12) u42 42)⟩,⟨(R Z1497 u94 94),(R Z5470 u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2573 113),(R Z6102 u74 74),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3291 127),Z6905,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4606 u102 102),(R Z7682 u52 52),(R u15 Z767 15)⟩,⟨(R (R Z1841 u40 40) u52 52),Z5605,(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R u63 Z2808 63),(R Z6405 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3517,Z7014,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R (R Z7160 u52 52) u74 74),(R u1 Z38 1)⟩,⟨(R u88 Z1159 88),(R Z4871 u102 102),(R Z7849 u52 52),(R u88 Z1159 88)⟩,⟨Z2215,(R Z5767 u100 100),Z2215,Z2215⟩,⟨(R u63 Z3024 63),Z6699,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3959,Z7292,(R (R Z295 u78 78) u102 102)⟩,⟨Z1366,(R (R Z5274 u84 84) u100 100),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5983,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3201,(R Z6826 u52 52),Z3201,Z3201⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4410,(R Z7587 u94 94),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5518,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z6151 u74 74) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3323,(R Z6943 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z864,Z4694,(R Z7703 u94 94),Z864⟩,⟨(R Z1920 u102 102),(R Z5654 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2855,(R Z6482 u52 52),Z2855,Z2855⟩,⟨Z3585,(R Z7043 u74 74),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,(R Z7216 u94 94),(R u1 Z90 1)⟩,⟨Z1256,Z4902,Z1256,Z1256⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z5792 u102 102),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3071,Z6730,Z3071,Z3071⟩⟩,⟨⟨Z349,Z4036,(R (R Z7350 u52 52) u94 94),Z349⟩,⟨Z1399,(R Z5303 u84 84),Z1399,Z1399⟩,⟨(R u49 Z2515 49),Z6026,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3235 63),(R Z6851 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u14 Z685 14),Z4492,Z7611,(R u14 Z685 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5538,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2712 49),Z6199,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3393,Z6976,Z3393,Z3393⟩⟩,⟨⟨Z936,(R Z4773 u84 84),(R (R Z7731 u52 52) u94 94),Z936⟩,⟨Z1989,(R Z5679 u102 102),Z1989,Z1989⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6546,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3632,(R Z7070 u74 74),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z147,Z3831,Z7237,Z147⟩,⟨Z1292,(R Z5231 u84 84),Z1292,Z1292⟩,⟨Z2330,(R Z5815 u102 102),Z2330,Z2330⟩,⟨(R Z3118 u108 108),Z6749,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4240 u84 84),(R Z7412 u94 94),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u76 Z1436 76),Z5428,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2537 113),Z6067,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3257 127),(R Z6881 u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4546,(R Z7642 u94 94),(R u79 Z743 79)⟩,⟨Z1785,(R Z5558 u102 102),Z1785,Z1785⟩,⟨Z2764,(R Z6250 u94 94),Z2764,Z2764⟩,⟨Z3460,Z6993,Z3460,Z3460⟩⟩,⟨⟨(R (R Z995 u24 24) u52 52),(R Z4817 u102 102),(R Z7763 u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z5719 u102 102),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u113 Z2953 113),(R Z6590 u52 52),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3663,(R (R Z7107 u74 74) u94 94),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3704,(R Z7129 u74 74),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z4856,Z7813,(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u106 Z2179 106),Z5752,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3004,Z6671,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z233 65),Z3877,(R Z7267 u108 108),(R u65 Z233 65)⟩,⟨Z1329,(R Z5260 u84 84),Z1329,Z1329⟩,⟨(R u14 Z2368 14),Z5871,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3175,Z6791,Z3175,Z3175⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4358,(R Z7487 u52 52),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1504,(R Z5480 u102 102),Z1504,Z1504⟩,⟨Z2593,(R Z6118 u74 74),Z2593,Z2593⟩,⟨(R u127 Z3295 127),Z6909,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4616 u102 102),Z7687,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1873,(R Z5612 u100 100),Z1873,Z1873⟩,⟨(R u63 Z2823 63),Z6411,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3536,(R Z7027 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3742,(R (R Z7166 u74 74) u108 108),(R u1 Z42 1)⟩,⟨Z1181,Z4879,Z1181,Z1181⟩,⟨Z2235,(R Z5779 u100 100),Z2235,Z2235⟩,⟨(R u63 Z3036 63),(R Z6707 u52 52),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3998,(R Z7304 u52 52),(R u15 Z308 15)⟩,⟨Z1375,(R (R Z5279 u84 84) u102 102),Z1375,Z1375⟩,⟨(R Z2475 u40 40),Z5991,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3214,(R Z6831 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u15 (R u14 Z619 14) 15),Z4420,Z7595,(R u15 (R u14 Z619 14) 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5522 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2645,(R Z6162 u74 74),Z2645,Z2645⟩,⟨Z3327,Z6961,Z3327,Z3327⟩⟩,⟨⟨Z888,Z4708,(R Z7710 u94 94),Z888⟩,⟨Z1931,Z5659,Z1931,Z1931⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R Z6499 u94 94),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,⟨Z3594,(R Z7049 u74 74),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z113,Z3774,Z7221,Z113⟩,⟨Z1265,(R (R Z5212 u84 84) u100 100),Z1265,Z1265⟩,⟨Z2300,(R Z5803 u102 102),Z2300,Z2300⟩,⟨(R Z3093 u52 52),(R Z6736 u74 74),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4048,(R Z7359 u52 52),(R (R Z376 u24 24) u40 40)⟩,⟨Z1407,(R Z5307 u84 84),Z1407,Z1407⟩,⟨(R u113 Z2525 113),Z6034,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3241 63),Z6859,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u14 Z691 14),(R Z4516 u100 100),Z7622,(R u14 Z691 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5542 u100 100) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),Z6211,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3399,Z6980,Z3399,Z3399⟩⟩,⟨⟨Z962,(R Z4780 u84 84),Z7739,Z962⟩,⟨(R u104 Z2004 104),Z5704,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2912,(R Z6557 u52 52),Z2912,Z2912⟩,⟨Z3639,(R (R Z7079 u52 52) u74 74),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z164,Z3847,(R (R Z7243 u94 94) u108 108),Z164⟩,⟨Z1296,(R Z5236 u84 84),Z1296,Z1296⟩,⟨Z2340,Z5827,Z2340,Z2340⟩,⟨(R Z3122 u108 108),Z6754,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4248 u84 84),(R Z7423 u94 94),(R u1 Z414 1)⟩,⟨Z1452,Z5443,Z1452,Z1452⟩,⟨Z2541,Z6079,Z2541,Z2541⟩,⟨(R u127 Z3263 127),(R Z6886 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4556 u100 100) u102 102),Z7650,(R u79 Z748 79)⟩,⟨Z1789,Z5575,Z1789,Z1789⟩,⟨(R Z2777 u22 22),Z6270,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3488,(R Z6998 u52 52),Z3488,Z3488⟩⟩,⟨⟨Z1038,Z4823,Z7768,Z1038⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5723 u102 102),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2961,Z6607,Z2961,Z2961⟩,⟨Z3670,(R Z7112 u74 74),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3679,(R Z7117 u74 74),(R u1 Z6 1)⟩,⟨(R u86 Z1052 86),Z4836,(R Z7789 u108 108),(R u86 Z1052 86)⟩,⟨(R Z2105 u42 42),Z5741,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2988 u42 42),(R Z6618 u52 52),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u76 Z178 76),Z3860,Z7249,(R u76 Z178 76)⟩,⟨Z1301,(R Z5245 u84 84),Z1301,Z1301⟩,⟨Z2345,Z5856,Z2345,Z2345⟩,⟨(R u63 Z3137 63),Z6762,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4326,(R Z7443 u94 94),(R u1 Z426 1)⟩,⟨Z1490,Z5461,Z1490,Z1490⟩,⟨(R u49 Z2550 49),(R Z6089 u52 52),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3268 63),(R Z6892 u74 74),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4580 u100 100),(R Z7673 u108 108),(R u79 Z754 79)⟩,⟨(R Z1813 u100 100),Z5583,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u86 Z2788 86),Z6290,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3496,(R Z7006 u52 52),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3725,(R Z7135 u74 74),(R u65 Z29 65)⟩,⟨Z1141,(R Z4862 u100 100),(R Z7837 u52 52),Z1141⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R Z5758 u100 100) u102 102),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨Z3009,(R Z6683 u108 108),Z3009,Z3009⟩⟩,⟨⟨Z247,Z3882,(R (R Z7284 u52 52) u108 108),Z247⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5266 u84 84),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u106 Z2386 106),(R Z5959 u74 74),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3191,Z6812,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z556 79),Z4374,Z7577,(R u79 Z556 79)⟩,⟨Z1513,Z5506,Z1513,Z1513⟩,⟨(R u49 Z2610 49),(R Z6131 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3300 127),Z6915,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4676,(R Z7693 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1893,(R Z5623 u102 102),Z1893,Z1893⟩,⟨(R u127 Z2840 127),(R Z6438 u52 52),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3553,Z7032,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R Z7177 u94 94),(R u65 Z64 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4892,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2241,(R Z5784 u100 100),Z2241,Z2241⟩,⟨(R u127 Z3051 127),(R Z6720 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4012 u100 100),Z7331,(R u79 Z334 79)⟩,⟨Z1390,(R (R Z5284 u84 84) u102 102),Z1390,Z1390⟩,⟨(R u104 Z2494 104),Z6007,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R Z3226 u94 94),(R Z6837 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z657 79),Z4448,Z7601,(R u79 Z657 79)⟩,⟨(R Z1631 u24 24),Z5530,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6175,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3359,Z6967,Z3359,Z3359⟩⟩,⟨⟨Z917,Z4720,(R (R (R Z7724 u52 52) u94 94) u108 108),Z917⟩,⟨Z1942,(R Z5668 u100 100),Z1942,Z1942⟩,⟨(R u88 Z2889 88),(R Z6519 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3614,(R Z7056 u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,Z7226,(R u65 Z126 65)⟩,⟨Z1285,(R Z5222 u84 84),Z1285,Z1285⟩,⟨Z2317,(R Z5808 u102 102),Z2317,Z2317⟩,⟨Z3099,(R Z6742 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R u88 Z385 88),(R Z4212 u84 84),(R Z7383 u108 108),(R u88 Z385 88)⟩,⟨(R u76 Z1423 76),(R Z5312 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2530 113),Z6043,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3249 127),(R Z6871 u52 52),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4524,Z7629,(R u15 Z728 15)⟩,⟨Z1735,(R Z5548 u100 100),Z1735,Z1735⟩,⟨(R u113 Z2743 113),(R Z6223 u52 52),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3418,(R Z6986 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R Z967 u84 84),(R Z4803 u100 100),Z7746,(R Z967 u84 84)⟩,⟨Z2015,(R Z5711 u100 100),Z2015,Z2015⟩,⟨(R u49 Z2927 49),Z6567,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3647,(R Z7098 u74 74),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R (R Z7122 u74 74) u94 94),(R u1 Z12 1)⟩,⟨Z1063,Z4845,(R Z7795 u52 52),Z1063⟩,⟨(R u106 Z2112 106),Z5745,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2992,(R Z6654 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z201 1),Z3864,Z7255,(R u1 Z201 1)⟩,⟨Z1305,(R (R Z5249 u84 84) u102 102),Z1305,Z1305⟩,⟨(R u14 Z2352 14),Z5861,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u127 Z3153 127),(R Z6776 u52 52),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4336 u102 102),(R Z7465 u52 52),(R u65 Z450 65)⟩,⟨(R Z1494 u94 94),(R Z5465 u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2570 113),Z6095,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3272 63),(R (R Z6898 u52 52) u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 (R u14 Z761 14) 15),(R Z4598 u102 102),(R (R Z7679 u52 52) u108 108),(R u15 (R u14 Z761 14) 15)⟩,⟨Z1822,(R Z5598 u100 100),Z1822,Z1822⟩,⟨(R u86 Z2797 86),(R Z6330 u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3512,(R Z7011 u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z35,Z3732,(R (R Z7149 u52 52) u74 74),Z35⟩,⟨(R Z1154 u24 24),(R Z4866 u100 100),(R (R Z7846 u52 52) u108 108),(R Z1154 u24 24)⟩,⟨Z2193,(R Z5763 u100 100),Z2193,Z2193⟩,⟨Z3018,(R Z6690 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R Z270 u22 22),Z3886,Z7289,(R Z270 u22 22)⟩,⟨Z1344,(R (R Z5271 u84 84) u100 100),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5967,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3198,Z6817,Z3198,Z3198⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z4388 u102 102),(R (R Z7583 u94 94) u108 108),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5510,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6139 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3319,(R Z6935 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4688,(R Z7697 u94 94),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,Z5651,Z1911,Z1911⟩,⟨(R u127 Z2849 127),Z6454,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3572,(R Z7040 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R Z7191 u94 94),(R u65 Z71 65)⟩,⟨Z1236,Z4899,Z1236,Z1236⟩,⟨Z2259,(R Z5788 u100 100),Z2259,Z2259⟩,⟨(R u127 Z3062 127),Z6727,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4028,(R Z7343 u94 94),(R u79 Z343 79)⟩,⟨Z1395,(R Z5299 u84 84),Z1395,Z1395⟩,⟨(R u49 Z2510 49),(R Z6018 u52 52),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3232 63),(R Z6845 u52 52),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z669 u78 78),Z4472,(R Z7607 u108 108),(R Z669 u78 78)⟩,⟨Z1659,Z5534,Z1659,Z1659⟩,⟨Z2700,Z6194,Z2700,Z2700⟩,⟨Z3378,(R Z6971 u94 94),Z3378,Z3378⟩⟩,⟨⟨Z926,(R Z4770 u84 84),(R Z7728 u94 94),Z926⟩,⟨(R Z1948 u40 40),(R Z5676 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u88 Z2898 88),(R Z6531 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3618,(R (R Z7063 u74 74) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,Z7234,(R u65 Z130 65)⟩,⟨Z1289,(R (R Z5226 u84 84) u102 102),Z1289,Z1289⟩,⟨Z2327,(R Z5812 u102 102),Z2327,Z2327⟩,⟨Z3110,(R Z6746 u74 74),Z3110,Z3110⟩⟩,⟨⟨(R u88 Z393 88),(R Z4237 u84 84),(R Z7392 u52 52),(R u88 Z393 88)⟩,⟨(R u76 Z1430 76),(R Z5422 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2534 113),(R Z6059 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3253 127),(R Z6877 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4540,(R (R Z7638 u94 94) u108 108),(R u15 Z739 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5555 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2753,Z6231,Z2753,Z2753⟩,⟨Z3455,(R Z6990 u94 94),Z3455,Z3455⟩⟩,⟨⟨Z978,Z4813,(R (R Z7760 u52 52) u108 108),Z978⟩,⟨(R u104 Z2065 104),(R Z5715 u100 100),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2946 113),(R Z6583 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3656,(R (R Z7104 u52 52) u74 74),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3699,(R (R Z7126 u74 74) u94 94),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4853,(R (R Z7809 u52 52) u108 108),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2167 106),Z5749,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3001 106),(R Z6663 u52 52),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R Z7262 u52 52),(R u65 Z226 65)⟩,⟨Z1316,(R Z5257 u84 84),Z1316,Z1316⟩,⟨Z2362,Z5865,Z2362,Z2362⟩,⟨(R u127 Z3164 127),Z6784,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,Z4352,(R Z7483 u52 52),Z512⟩,⟨Z1499,(R Z5472 u100 100),Z1499,Z1499⟩,⟨(R u113 Z2575 113),(R Z6103 u74 74),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3292 127),(R Z6906 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4608 u102 102),Z7684,(R u15 Z768 15)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5606,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u63 Z2811 63),(R Z6406 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3521,Z7015,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,(R (R Z7163 u74 74) u108 108),(R u1 Z39 1)⟩,⟨(R u88 Z1161 88),(R Z4872 u102 102),(R Z7850 u52 52),(R u88 Z1161 88)⟩,⟨Z2229,(R Z5774 u100 100),Z2229,Z2229⟩,⟨(R u63 Z3025 63),(R Z6702 u52 52),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z300,(R Z3982 u84 84),Z7294,Z300⟩,⟨Z1369,(R (R Z5275 u84 84) u100 100),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5986 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3203,Z6828,Z3203,Z3203⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4414,Z7588,(R (R u76 Z616 76) u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5519,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6155 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3324,Z6944,Z3324,Z3324⟩⟩,⟨⟨(R Z885 u22 22),Z4696,(R Z7706 u94 94),(R Z885 u22 22)⟩,⟨(R Z1922 u102 102),Z5655,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2859,Z6490,Z2859,Z2859⟩,⟨Z3589,(R Z7044 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3769,Z7217,(R u1 Z91 1)⟩,⟨Z1259,Z4903,Z1259,Z1259⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z5794 u102 102),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3083,(R Z6731 u74 74),Z3083,Z3083⟩⟩,⟨⟨Z353,Z4038,(R Z7351 u94 94),Z353⟩,⟨Z1401,(R Z5304 u84 84),Z1401,Z1401⟩,⟨(R u49 Z2518 49),Z6027,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3237 63),(R Z6853 u52 52),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u14 Z688 14),Z4498,(R Z7618 u108 108),(R u14 Z688 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5539,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2717 49),Z6202,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3394,(R Z6977 u108 108),Z3394,Z3394⟩⟩,⟨⟨Z937,(R (R Z4774 u84 84) u100 100),(R Z7732 u94 94),Z937⟩,⟨(R Z1998 u40 40),Z5686,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u88 Z2903 88),Z6547,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3633,(R (R Z7071 u74 74) u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z160,Z3832,(R Z7238 u94 94),Z160⟩,⟨Z1293,(R Z5232 u84 84),Z1293,Z1293⟩,⟨Z2331,(R Z5816 u102 102),Z2331,Z2331⟩,⟨Z3119,Z6751,Z3119,Z3119⟩⟩,⟨⟨Z406,(R Z4242 u84 84),Z7415,Z406⟩,⟨(R u76 Z1439 76),Z5429,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2538 113),Z6070,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3259 127),(R Z6882 u52 52),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4548,Z7644,(R u79 Z744 79)⟩,⟨Z1786,Z5564,Z1786,Z1786⟩,⟨Z2767,Z6254,Z2767,Z2767⟩,⟨Z3462,Z6995,Z3462,Z3462⟩⟩,⟨⟨(R (R Z996 u24 24) u52 52),Z4820,Z7764,(R (R Z996 u24 24) u52 52)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z5720 u102 102),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u113 Z2955 113),(R Z6591 u52 52),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3665,(R Z7108 u74 74),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3706,(R Z7131 u74 74),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4857,(R Z7815 u52 52),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z5753 u100 100) u102 102),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u106 Z3005 106),(R Z6674 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z237 65),Z3878,Z7268,(R u65 Z237 65)⟩,⟨(R (R Z1335 u74 74) u94 94),(R Z5262 u84 84),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R Z2369 u42 42),Z5872,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3177,(R Z6807 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4362,Z7488,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u14 Z1506 14),Z5497,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2594,(R (R Z6125 u74 74) u94 94),Z2594,Z2594⟩,⟨(R u127 Z3296 127),Z6911,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4620 u102 102),(R Z7688 u94 94),(R u79 Z793 79)⟩,⟨Z1879,(R Z5613 u100 100),Z1879,Z1879⟩,⟨(R u63 Z2824 63),Z6426,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3539,(R (R Z7028 u52 52) u108 108),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3745,(R (R Z7167 u52 52) u74 74),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4882,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2236 u108 108),(R Z5780 u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3037 63),Z6711,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4000,(R Z7321 u94 94),(R u15 Z309 15)⟩,⟨Z1376,(R (R Z5280 u84 84) u102 102),Z1376,Z1376⟩,⟨(R Z2476 u40 40),Z5994,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3217,(R Z6833 u94 94),Z3217,Z3217⟩⟩,⟨⟨(R u15 (R u14 Z621 14) 15),Z4422,Z7596,(R u15 (R u14 Z621 14) 15)⟩,⟨Z1606,(R Z5523 u102 102),Z1606,Z1606⟩,⟨Z2678,(R Z6163 u74 74),Z2678,Z2678⟩,⟨Z3342,Z6962,Z3342,Z3342⟩⟩,⟨⟨(R Z889 u22 22),Z4710,(R Z7711 u94 94),(R Z889 u22 22)⟩,⟨Z1932,Z5660,Z1932,Z1932⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6503 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3595,(R (R Z7050 u52 52) u74 74),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3792,(R Z7222 u108 108),(R u65 Z115 65)⟩,⟨Z1267,(R (R Z5213 u84 84) u102 102),Z1267,Z1267⟩,⟨Z2303,(R Z5804 u102 102),Z2303,Z2303⟩,⟨Z3094,(R (R Z6737 u74 74) u94 94),Z3094,Z3094⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4194 u84 84),Z7360,(R (R Z377 u24 24) u40 40)⟩,⟨Z1409,(R Z5308 u84 84),Z1409,Z1409⟩,⟨(R u113 Z2526 113),Z6035,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3244 63),(R Z6860 u52 52),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u14 Z692 14),(R Z4517 u102 102),(R Z7623 u108 108),(R u14 Z692 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5543 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6214 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3412,Z6981,Z3412,Z3412⟩⟩,⟨⟨Z963,(R Z4781 u84 84),Z7742,Z963⟩,⟨(R u104 Z2006 104),Z5706,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2914 49),(R Z6559 u52 52),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3641,(R Z7081 u74 74),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3848,(R Z7244 u94 94),(R Z165 u12 12)⟩,⟨Z1297,(R (R Z5237 u84 84) u100 100),Z1297,Z1297⟩,⟨Z2341,Z5829,Z2341,Z2341⟩,⟨(R Z3123 u108 108),Z6755,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4250 u84 84),(R Z7431 u52 52),(R u1 Z415 1)⟩,⟨Z1464,(R Z5445 u102 102),Z1464,Z1464⟩,⟨(R u49 Z2546 49),(R Z6082 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3264,(R Z6888 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z749 79),(R Z4560 u100 100),(R Z7657 u52 52),(R u79 Z749 79)⟩,⟨Z1791,Z5577,Z1791,Z1791⟩,⟨(R Z2778 u22 22),(R Z6275 u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3489,Z6999,Z3489,Z3489⟩⟩,⟨⟨(R Z1045 u22 22),Z4824,(R Z7773 u52 52),(R Z1045 u22 22)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z5724 u102 102),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨Z2965,(R Z6610 u108 108),Z2965,Z2965⟩,⟨Z3671,(R (R Z7113 u74 74) u108 108),Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33626 ok33626)
