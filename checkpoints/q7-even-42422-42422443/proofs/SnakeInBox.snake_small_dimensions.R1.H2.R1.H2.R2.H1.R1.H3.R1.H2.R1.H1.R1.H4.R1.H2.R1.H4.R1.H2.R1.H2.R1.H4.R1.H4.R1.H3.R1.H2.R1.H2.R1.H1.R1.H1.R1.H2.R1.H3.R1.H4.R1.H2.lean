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
private def s32885 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 6936804531906789441586) (lf 57349)) (node (lf 6509830161) (lf 119856431841296) (lf 6509830161) (lf 6509830161)) (node (lf 50033081278475) (lf 1008901980485746734) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 1044940129527726140) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 3211609) (lf 8560262131081817030716) (lf 1006739467)) (node (lf 4094009357) (lf 117653516058648) (lf 4094009357) (lf 4094009357)) (node (lf 16175079633) (lf 123159932829786) (lf 16175079633) (lf 16175079633)) (node (lf 7986896979) (lf 1062963874087403600) (lf 7986896979) (lf 7986896979))) (node (node (lf 114909770817673) (lf 113262784528408) (lf 114909770817673) (lf 114909770817673)) (node (lf 958521) (lf 1008892084880932892) (lf 958521) (lf 958521)) (node (lf 12691900403601495457816) (lf 1062972116733624328) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 141303956185305) (lf 7969930263337716285448) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537361555) (lf 1080981571400237142) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311931) (lf 8855220876281263800364) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 882810541734133802) (lf 1990891) (lf 1990891)) (node (lf 2056439) (lf 9002812830075578630164) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 3391803) (lf 8560226096787239862322) (lf 1089541)) (node (lf 126456052433064) (lf 8855419019271705673744) (lf 126456052433064) (lf 126456052433064)) (node (lf 1663173) (lf 1008906378532257846) (lf 1663173) (lf 1663173)) (node (lf 16980484331) (lf 972885278027612228) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887652990688889487364) (lf 3309923) (lf 9002956971651933814852) (lf 9887652990688889487364)) (node (lf 16040452267) (lf 119852807913496) (lf 16040452267) (lf 16040452267)) (node (lf 981902380672499858) (lf 1080981565829988436) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389599349) (lf 1062972122102333528) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013723795) (lf 1135014318951071772) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 9150666010240467468316) (lf 4362543159) (lf 4362543159)) (node (lf 16846119115) (lf 1004410478438940684) (lf 16846119115) (lf 16846119115)) (node (lf 16980599027) (lf 9002677717688710758412) (lf 16980599027) (lf 16980599027))) (node (node (lf 10478020865789331144716) (lf 79170474541072) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 103916399599773) (lf 963864884029161516) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443580645) (lf 1004410480989077554) (lf 16443580645) (lf 16443580645)) (node (lf 8658034753) (lf 8560136008302017871892) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 8707746009480191049784) (lf 13221666949)) (node (lf 15637749897) (lf 92363272028184) (lf 15637749897) (lf 15637749897)) (node (lf 1062963874826322060) (lf 16912449600) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7584210991) (lf 1004418178912763974) (lf 7584210991) (lf 7584210991))) (node (node (lf 11610988677) (lf 3506553) (lf 8707800062571324244042) (lf 11610988677)) (node (lf 4362444817) (lf 6420223628153316507676) (lf 4362444817) (lf 4362444817)) (node (lf 12544308436063486623764) (lf 122609640030271) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16712130803) (lf 7969624018563054534664) (lf 16712130803) (lf 16712130803))) (node (node (lf 85771907383428) (lf 927848737836482614) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023593) (lf 819747495453573160) (lf 66524816023593) (lf 66524816023593)) (node (lf 794719) (lf 1004396185324437524) (lf 794719) (lf 794719)) (node (lf 14020088513050675347516) (lf 9002839847275296391180) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6936696433977169445004) (lf 8855193839290336739344) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564847) (lf 1080958476085788716) (lf 1564847) (lf 1564847)) (node (lf 1892551) (lf 1004406083345154104) (lf 1892551) (lf 1892551)) (node (lf 3285391) (lf 8560226080294565445652) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541666230281) (lf 3260753) (lf 7674728343549600366652) (lf 22541666230281)) (node (lf 1053937981860438154) (lf 837765192095219736) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8781650092566125265038) (lf 117661569302606) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584161873) (lf 1004421477716131914) (lf 7584161873) (lf 7584161873))) (node (node (lf 13892706439) (lf 878287698908119056) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 783712101364776988) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061472918) (lf 891817738707189768) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950812216) (lf 7674674271766769500168) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 963870385950048390) (lf 16107724912) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399648923) (lf 136350717116456) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248821457) (lf 1004417076045676564) (lf 17248821457) (lf 17248821457)) (node (lf 16980549821) (lf 8560226075896518934540) (lf 16980549821) (lf 16980549821))) (node (node (lf 1826971) (lf 8264961079325340647440) (lf 1826971) (lf 1826971)) (node (lf 11953940565910645915652) (lf 11677466670) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9150666052579048063144) (lf 1062972119954849848) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424537) (lf 7231970447087142141994) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 9518817189505810874372) (lf 3244331) (lf 9002839868166017318962) (lf 9518817189505810874372)) (node (lf 15100813457) (lf 138548129792016) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 9298167915131978907694) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15772246187) (lf 1099000917242314812) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033517067) (lf 3440987) (lf 9003074060844199149628) (lf 5033517067)) (node (lf 103915460059277) (lf 138546787123224) (lf 103915460059277) (lf 103915460059277)) (node (lf 1080987069898670224) (lf 131956428636256) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16846332147) (lf 1098992666073096272) (lf 16846332147) (lf 16846332147))) (node (node (lf 936836693155233932) (lf 131954482479128) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 958485) (lf 113260167282716) (lf 958485) (lf 958485)) (node (lf 15034163414) (lf 860268902083624972) (lf 15034163414) (lf 15034163414)) (node (lf 9445854497302812360920) (lf 9002956938666584981512) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12550627475) (lf 1135026965952036954) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860077) (lf 819749695819005996) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 936842187357421610) (lf 1876069) (lf 1876069)) (node (lf 2023647) (lf 7453313349478921994260) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 9002983983354093436978) (lf 4630585349)) (node (lf 1384489) (lf 9298239956233342550032) (lf 1384489) (lf 1384489)) (node (lf 1663117) (lf 12482936890) (lf 1663117) (lf 1663117)) (node (lf 16175177957) (lf 1044957722250641476) (lf 16175177957) (lf 16175177957))) (node (node (lf 86321394720907) (lf 3342697) (lf 9003056050843736145988) (lf 86321394720907)) (node (lf 4362461229) (lf 138546787287064) (lf 4362461229) (lf 4362461229)) (node (lf 48933972369477) (lf 8265123247394833252438) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028083) (lf 1062977068226936936) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161436819) (lf 11543273516) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558569) (lf 774711499179786280) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843419) (lf 945832893937762316) (lf 1843419) (lf 1843419)) (node (lf 16846315739) (lf 7969759128750899150860) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386186381) (lf 1134986279256260624) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916332482716) (lf 1116987273641459756) (lf 103916332482716) (lf 103916332482716)) (node (lf 16443547845) (lf 936853737799548978) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 7674728321559367811092) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 7969903268128231079992) (lf 4764803079)) (node (lf 32438747504683) (lf 1008898681950502936) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028331806791) (lf 131948912214080) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194319) (lf 1062958376529264710) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 3375485) (lf 9003074068540780544074) (lf 3154255887)) (node (lf 7583834153) (lf 8264898035527627112476) (lf 7583834153) (lf 7583834153)) (node (lf 48934106488855) (lf 666607518017028104) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880279) (lf 6936642379230459625480) (lf 16577880279) (lf 16577880279))) (node (node (lf 85771907383428) (lf 1135014320695902262) (lf 85771907383428) (lf 85771907383428)) (node (lf 12416630952) (lf 8043618178033072422952) (lf 12416630952) (lf 12416630952)) (node (lf 1843423) (lf 860288693830090772) (lf 1843423) (lf 1843423)) (node (lf 139105067245757) (lf 7674692288364302270476) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 221207) (lf 6715389541134645952528) (lf 221207) (lf 221207)) (node (lf 581699) (lf 8855446056262632734764) (lf 581699) (lf 581699)) (node (lf 13282160193960349040680) (lf 891817741928415288) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178761) (lf 9002956945263654748180) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740061028098481635332) (lf 3195219) (lf 9002893916859104002108) (lf 9740061028098481635332)) (node (lf 368683) (lf 1008901980485435416) (lf 368683) (lf 368683)) (node (lf 53331750412305) (lf 136353267253326) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192074449) (lf 1062960569982378058) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1140973581) (lf 13087408144) (lf 1140973581) (lf 1140973581)) (node (lf 133053390676114) (lf 8264925057125391384604) (lf 133053390676114) (lf 133053390676114)) (node (lf 66526426882133) (lf 909801897895477256) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775554793) (lf 7674692286165279014920) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 48932092846089) (lf 963883583041880142) (lf 48932092846089) (lf 48932092846089)) (node (lf 102816351084699) (lf 1080956277062533160) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 1044940126843371540) (lf 942181) (lf 942181)) (node (lf 1056887) (lf 9002983962463372509196) (lf 1056887) (lf 1056887))) (node (node (lf 1564815) (lf 9664200720) (lf 1564815) (lf 1564815)) (node (lf 12027736550504854511682) (lf 1080959575597252654) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1117024664621449384) (lf 882810542942093372) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3391773) (lf 7969840210036866383914) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 8707709977384637136946) (lf 1597573)) (node (lf 12282355881) (lf 981863889644453904) (lf 12282355881) (lf 12282355881)) (node (lf 13893197963) (lf 100061195796534) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930605) (lf 909834889686761540) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624254603) (lf 3408225) (lf 7674755369545411149892) (lf 13624254603)) (node (lf 103365704237196) (lf 14630469656) (lf 103365704237196) (lf 103365704237196)) (node (lf 102158438020456222141603906) (lf 138554572243056) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 1044950569250971730) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 878297595318222876) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 131951865233436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16644833497) (lf 860285394758287372) (lf 16644833497) (lf 16644833497)) (node (lf 9445854497302006923448) (lf 9003074032256896827400) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14698373275) (lf 1135039060579942512) (lf 14698373275) (lf 14698373275)) (node (lf 8389140541) (lf 9150404810258172526636) (lf 8389140541) (lf 8389140541)) (node (lf 860261) (lf 1062942977796333610) (lf 860261) (lf 860261)) (node (lf 1827007) (lf 8560117993903508357140) (lf 1827007) (lf 1827007)))) (node (node (node (lf 172037) (lf 3522881) (lf 7674692312553558081592) (lf 172037)) (node (lf 3825541129) (lf 783712100156669976) (lf 3825541129) (lf 3825541129)) (node (lf 14027366541) (lf 138550948364346) (lf 14027366541) (lf 14027366541)) (node (lf 16175177901) (lf 1098986074036666436) (lf 16175177901) (lf 16175177901))) (node (node (lf 11610988683) (lf 3342701) (lf 9002920943954426413126) (lf 11610988683)) (node (lf 3154452497) (lf 1008926169741606936) (lf 3154452497) (lf 3154452497)) (node (lf 46734814781461) (lf 9298167937122211463254) (lf 46734814781461) (lf 46734814781461)) (node (lf 138555110105330) (lf 1099005860212703327) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1946329107) (lf 1135014320024813612) (lf 1946329107) (lf 1946329107)) (node (lf 66524279136281) (lf 8264916056523206393896) (lf 66524279136281) (lf 66524279136281)) (node (lf 1794205) (lf 1044940126306500620) (lf 1794205) (lf 1794205)) (node (lf 16846119099) (lf 7969795157547918180364) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638229) (lf 9150287701274697891856) (lf 103914654638229) (lf 103914654638229)) (node (lf 138551150084252) (lf 117659287601196) (lf 138551150084252) (lf 138551150084252)) (node (lf 16040927463) (lf 1004421476105519154) (lf 16040927463) (lf 16040927463)) (node (lf 17249018081) (lf 9002893894868871446548) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355786375) (lf 3244363) (lf 8707800052675719594040) (lf 13355786375)) (node (lf 96218878664843) (lf 94562295316504) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912858300615) (lf 1117010363385823296) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911055) (lf 1098987173548294214) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 3506557) (lf 8707836094666878156880) (lf 5301985295)) (node (lf 11216124825265393434640) (lf 6862963500321660567580) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 135804250415315) (lf 1004400582565707784) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577650871) (lf 7969660047360073564168) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691192343) (lf 548928) (lf 3691192343) (lf 3691192343)) (node (lf 136351858475176) (lf 1080956277062369320) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843297) (lf 882810540257738772) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 7674728317161321299980) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319067) (lf 8855211853688846254096) (lf 1319067) (lf 1319067)) (node (lf 1630403) (lf 9298239971626505338924) (lf 1630403) (lf 1630403)) (node (lf 136905372803303) (lf 936849883938816056) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326217) (lf 8707908119275567382548) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92918464454789) (lf 3424597) (lf 9002902924058358759484) (lf 92918464454789)) (node (lf 7315234859) (lf 100059853537304) (lf 7315234859) (lf 7315234859)) (node (lf 1513262256791076880) (lf 15033172052) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 141303419314385) (lf 1099000918181838922) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5435957261) (lf 1080971122617221136) (lf 5435957261) (lf 5435957261)) (node (lf 3825623061) (lf 819740898383806492) (lf 3825623061) (lf 3825623061)) (node (lf 66526426882073) (lf 945830694914506760) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775456441) (lf 7748515291257270468616) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84628054252196339615170568) (lf 117660831105108) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224227824150620029098) (lf 9298239969427482083368) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13060808272824844976194) (lf 1062930883168428052) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 1007711) (lf 6789203541226405904404) (lf 1007711) (lf 1007711))) (node (node (lf 2214830105) (lf 981863889644290064) (lf 2214830105) (lf 2214830105)) (node (lf 127008023109831) (lf 11677630510) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 1004411581171810364) (lf 7315742795) (lf 7315742795)) (node (lf 3359007) (lf 8707746001783609655338) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 9002893911361545863218) (lf 1204363)) (node (lf 15503646889) (lf 1134986279256752144) (lf 15503646889) (lf 15503646889)) (node (lf 14027415749) (lf 117659958689846) (lf 14027415749) (lf 14027415749)) (node (lf 13429788191944845590572) (lf 936856481008582724) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 8560226106682844512324) (lf 7453250302387237781643)) (node (lf 129754989961356) (lf 16912449560) (lf 129754989961356) (lf 129754989961356)) (node (lf 133605361377491) (lf 8265123242996786741326) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 1098993765584617535) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 927848736091652124) (lf 10134659219) (lf 10134659219)) (node (lf 16577405111) (lf 1080949679992766492) (lf 16577405111) (lf 16577405111)) (node (lf 12765696389844702937114) (lf 846753702135431180) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8389615723) (lf 7674512144379207122956) (lf 8389615723) (lf 8389615723))) (node (node (lf 85835946946058649289785356) (lf 774698303697911824) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094009373) (lf 9297996777246626889772) (lf 4094009373) (lf 4094009373)) (node (lf 7852564549) (lf 860290894866645042) (lf 7852564549) (lf 7852564549)) (node (lf 8658067553) (lf 7305757411287486660628) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 7305793459875714990136) (lf 10000343173)) (node (lf 7046766601) (lf 85767544340504) (lf 7046766601) (lf 7046766601)) (node (lf 1941701) (lf 14630469696) (lf 1941701) (lf 1941701)) (node (lf 16980484269) (lf 909835982755938374) (lf 16980484269) (lf 16980484269))) (node (node (lf 95118293082253) (lf 3252619) (lf 9002956972751445442630) (lf 95118293082253)) (node (lf 7583686673) (lf 1135030259721961496) (lf 7583686673) (lf 7583686673)) (node (lf 64327403610133) (lf 9298240000213807661152) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 5460866824533992112136) (lf 2023543) (lf 2023543))) (node (node (lf 46730922074117) (lf 1008913530592428078) (lf 46730922074117) (lf 46730922074117)) (node (lf 3825541145) (lf 783718698434543656) (lf 3825541145) (lf 3825541145)) (node (lf 16980385949) (lf 1062926485121916940) (lf 16980385949) (lf 16980385949)) (node (lf 14020102025499227619436) (lf 7674674273965792755724) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 103914386137229) (lf 756683906530738192) (lf 103914386137229) (lf 103914386137229)) (node (lf 516151) (lf 136350985551916) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 1098983324385181746) (lf 16040911047) (lf 16040911047)) (node (lf 3187075) (lf 7674755343157132083220) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3457359) (lf 8560262128882793775160) (lf 13355901063)) (node (lf 102816082649227) (lf 1008900880973791256) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532684431) (lf 1117024657037197376) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 1004417079669555274) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 3408255) (lf 9003074071839315427408) (lf 13892722831)) (node (lf 3959873587) (lf 8264916049926136627228) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 1004406080123928584) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528305946681) (lf 8707628889501600137224) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642899) (lf 1597524) (lf 14429642899) (lf 14429642899)) (node (lf 94902964506261946789871642) (lf 11274977320) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12987084341976450596896) (lf 1004411578487455764) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304224653501) (lf 9002893890470824935436) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1826977) (lf 8855220860888101011472) (lf 1826977) (lf 1826977)) (node (lf 1459221260487139394) (lf 9297978763947629002798) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132506789388457) (lf 1004421476508172344) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293453) (lf 7674674290458467172394) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92368171745412) (lf 3424599) (lf 8560226102284798001212) (lf 92368171745412)) (node (lf 368653) (lf 102258876825624) (lf 368653) (lf 368653)) (node (lf 14027448465) (lf 119861129461846) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011731837136) (lf 1004421478118785104) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114908697059465) (lf 107214597963800) (lf 114908697059465) (lf 114908697059465)) (node (lf 7852154901) (lf 8855274910680699322396) (lf 7852154901) (lf 7852154901)) (node (lf 66526963769369) (lf 1044909887320743944) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303956283577) (lf 9002893888271801679880) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1946378251) (lf 136352529055828) (lf 1946378251) (lf 1946378251)) (node (lf 1548349) (lf 95669054717996) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 860285396771553322) (lf 1876163) (lf 1876163)) (node (lf 2105591) (lf 7674647256766074994708) (lf 2105591) (lf 2105591))) (node (node (lf 2214797329) (lf 1134986279256588304) (lf 2214797329) (lf 2214797329)) (node (lf 1035941177349128326) (lf 136351119769646) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040960235) (lf 1004418178241675324) (lf 16040960235) (lf 16040960235)) (node (lf 3522847) (lf 8707800044979138199594) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 7231952437086679138354) (lf 90117)) (node (lf 6510092321) (lf 123154966773776) (lf 6510092321) (lf 6510092321)) (node (lf 58829174300683) (lf 1080959575597416494) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943787) (lf 1044957721713770556) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885787659) (lf 3277145) (lf 8707836083671761879100) (lf 2885787659)) (node (lf 7315365933) (lf 123151745286168) (lf 7315365933) (lf 7315365933)) (node (lf 15101206673) (lf 131956025983066) (lf 15101206673) (lf 15101206673)) (node (lf 8255332435) (lf 1062963868517261392) (lf 8255332435) (lf 8255332435))) (node (node (lf 720655664502898824) (lf 13086916632) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852204053) (lf 1080949679992602652) (lf 7852204053) (lf 7852204053)) (node (lf 12691900407449987498008) (lf 1098983321566609416) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 141303956185273) (lf 8560226073697495678984) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361547) (lf 1135024766928781398) (lf 10537361547) (lf 10537361547)) (node (lf 4094124061) (lf 9150368781461153497132) (lf 4094124061) (lf 4094124061)) (node (lf 1925315) (lf 882798991828877354) (lf 1925315) (lf 1925315)) (node (lf 2056431) (lf 6936804515414115024916) (lf 2056431) (lf 2056431)))) (node (node (node (lf 872488965) (lf 3440955) (lf 9002947954557074407474) (lf 872488965)) (node (lf 126455515512966) (lf 9298140877041540218896) (lf 126455515512966) (lf 126455515512966)) (node (lf 15906463941) (lf 9150666024534118629430) (lf 15906463941) (lf 15906463941)) (node (lf 139104127639725) (lf 1004421477313478724) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887652997286160605194) (lf 3178857) (lf 8707836088069808390212) (lf 9887652997286160605194)) (node (lf 16040452239) (lf 123151745450008) (lf 16040452239) (lf 16040452239)) (node (lf 1089988771729391762) (lf 1080987063388209236) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121131093) (lf 1098997064119550015) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161207443) (lf 13087604776) (lf 14161207443) (lf 14161207443)) (node (lf 3825655849) (lf 9298239962830412316700) (lf 3825655849) (lf 3825655849)) (node (lf 138003407855819) (lf 1004411577950584844) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 6789167508031340363788) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478020867438799912972) (lf 1008885487810838544) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 139100906021037) (lf 981879282807078956) (lf 139100906021037) (lf 139100906021037)) (node (lf 15638241477) (lf 891817741525762098) (lf 15638241477) (lf 15638241477)) (node (lf 8657969249) (lf 8707709960891962720276) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 882786900221427845) (lf 3211591) (lf 9002893914660080746552) (lf 882786900221427845)) (node (lf 128105521160329) (lf 11274616856) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695823) (lf 1117005965339246656) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 1004421477447696454) (lf 7449731119) (lf 7449731119))) (node (node (lf 11611119757) (lf 3539321) (lf 9002947967751213940810) (lf 11611119757)) (node (lf 7583834157) (lf 756690503600504860) (lf 7583834157) (lf 7583834157)) (node (lf 12544308436063486509076) (lf 860264503768612872) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712130791) (lf 8707493781512778776584) (lf 16712130791) (lf 16712130791))) (node (node (lf 85771907383428) (lf 107214598209590) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023577) (lf 100066832859176) (lf 66524816023577) (lf 66524816023577)) (node (lf 778331) (lf 860285395295158292) (lf 778331) (lf 778331)) (node (lf 14020102025498824900668) (lf 7231970430594467725324) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 270363) (lf 9150341744470226436112) (lf 270363) (lf 270363)) (node (lf 4362575929) (lf 1116987273641623596) (lf 4362575929) (lf 4362575929)) (node (lf 1908841) (lf 882810542673657912) (lf 1908841) (lf 1908841)) (node (lf 3293443) (lf 8707800032884510294036) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79790579942186610048679940) (lf 3293521) (lf 7748515319844572790844) (lf 79790579942186610048679940)) (node (lf 1053944578930204810) (lf 95661806960664) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8781650092016033906830) (lf 119860592590926) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8657969233) (lf 1044946177043005514) (lf 8657969233) (lf 8657969233))) (node (node (lf 13892968591) (lf 878297594512916496) (lf 13892968591) (lf 13892968591)) (node (lf 102266796662930) (lf 95667980976156) (lf 102266796662930) (lf 102266796662930)) (node (lf 9076798001593970114710) (lf 891787499385962504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643491687329514818043960) (lf 7969822176946659196936) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 31337759285257) (lf 16644595832) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393267) (lf 138549740404776) (lf 138001394393267) (lf 138001394393267)) (node (lf 9445746397715736690848) (lf 945837291984273428) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 16980484285) (lf 8707800028486463782924) (lf 16980484285) (lf 16980484285))) (node (node (lf 1237135) (lf 9150404794865009737744) (lf 1237135) (lf 1237135)) (node (lf 125357547602052) (lf 95663149285422) (lf 125357547602052) (lf 125357547602052)) (node (lf 1080992019110461608) (lf 1098983324787834936) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490073) (lf 7305757423382114566186) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 7231970451485188653106) (lf 1106053)) (node (lf 123156108116112) (lf 8855364976076177129488) (lf 123156108116112) (lf 123156108116112)) (node (lf 99740291233317385788735498) (lf 9298276001523035996206) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234301610) (lf 891820491177246788) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3490139) (lf 7674737355146901635140) (lf 9597722763)) (node (lf 130304812884139) (lf 13825064984) (lf 130304812884139) (lf 130304812884139)) (node (lf 1728595) (lf 136354475212896) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 1099000918584492112) (lf 16443662547) (lf 16443662547))) (node (node (lf 936836693155233928) (lf 136352529055768) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11363716799950966112276) (lf 117658213859356) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 136354476007638) (lf 666609717040283660) (lf 136354476007638) (lf 136354476007638)) (node (lf 9445854497302812360888) (lf 8560262102494514708488) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698111123) (lf 1080987068958376032) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 7896026213243641315372) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315726437) (lf 1004421475568648234) (lf 7315726437) (lf 7315726437)) (node (lf 2023615) (lf 7674674278363839266836) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 9003056040948131495986) (lf 1409392645)) (node (lf 466985) (lf 9298275985030361579536) (lf 466985) (lf 466985)) (node (lf 15906463885) (lf 123157785346106) (lf 15906463885) (lf 15906463885)) (node (lf 132507057823917) (lf 1062957277017636932) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95117487743115) (lf 3178861) (lf 9003074065242245660740) (lf 95117487743115)) (node (lf 3154485265) (lf 1008923970718318616) (lf 3154485265) (lf 3154485265)) (node (lf 64327403610195) (lf 9150566962934502342742) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104933028069) (lf 1062977062656868447) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7748434236364146507923) (lf 13087637548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 94569274638376) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980386011) (lf 1004418175020449804) (lf 16980386011) (lf 16980386011)) (node (lf 16846315707) (lf 8707628891700623392780) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361549) (lf 702640711002193936) (lf 10537361549) (lf 10537361549)) (node (lf 138551150198956) (lf 1135001672419377196) (lf 138551150198956) (lf 138551150198956)) (node (lf 1099008067021611204) (lf 936846585403932722) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17249050865) (lf 7748515297854340235284) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9597689991) (lf 3342663) (lf 8560199078488010473528) (lf 9597689991)) (node (lf 10994736874783114616842) (lf 1080956277062172696) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 61028197556295) (lf 136347495596096) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 1062958370959122502) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301739535) (lf 3391869) (lf 8560235120479169036368) (lf 5301739535)) (node (lf 7583637521) (lf 8855193845887406506012) (lf 7583637521) (lf 7583637521)) (node (lf 103367511432038939215151126) (lf 1004384089891045384) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880247) (lf 7231790284410349322248) (lf 16577880247) (lf 16577880247))) (node (node (lf 10470203524) (lf 13087752250) (lf 10470203524) (lf 10470203524)) (node (lf 136351858475176) (lf 11274813480) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827035) (lf 828743701672427540) (lf 1827035) (lf 1827035)) (node (lf 16980599021) (lf 8560136003903971360780) (lf 16980599021) (lf 16980599021))) (node (node (lf 778267) (lf 774698305040252944) (lf 778267) (lf 778267)) (node (lf 614467) (lf 9150593961442522431532) (lf 614467) (lf 614467)) (node (lf 13282196222757368004648) (lf 891813887665029176) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3211529) (lf 8560262109091584475156) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061028098951421958) (lf 3227987) (lf 7674737350748855124028) (lf 9740061028098951421958)) (node (lf 7315234859) (lf 1080959575597105176) (lf 7315234859) (lf 7315234859)) (node (lf 62127843434513) (lf 138552290541646) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419347177) (lf 1062972121162809418) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1140973577) (lf 107212048072720) (lf 1140973577) (lf 1140973577)) (node (lf 1089973376620322962) (lf 8855220867485170778140) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 48934106603545) (lf 1004413776705437704) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905775554777) (lf 7969840191345168711688) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 84626873552489231146975240) (lf 981897981551394894) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 8265105207707556298792) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 1044916484390510612) (lf 876647) (lf 876647)) (node (lf 1056863) (lf 8707908114877520871436) (lf 1056863) (lf 1056863))) (node (node (lf 1826959) (lf 927820693310537744) (lf 1826959) (lf 1826959)) (node (lf 12027664488512300269574) (lf 1116988373153087534) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 882808887433527356) (lf 1925227) (lf 1925227)) (node (lf 3440925) (lf 8560136020396645777450) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138823) (lf 3326257) (lf 9002857882564526833714) (lf 1138823)) (node (lf 11745435783) (lf 1008885487811330064) (lf 11745435783) (lf 11745435783)) (node (lf 14698504331) (lf 1008906378532094006) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314408036) (lf 909834883244310596) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476787339) (lf 3440993) (lf 7969903274725300846660) (lf 11476787339)) (node (lf 129754989961386) (lf 15033171992) (lf 129754989961386) (lf 129754989961386)) (node (lf 102157552558725185994768402) (lf 138555109113976) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 1044957723190165586) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570207763) (lf 878301993364799516) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544570728470) (lf 136349911810076) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 67626072694859) (lf 1004400582834143244) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854496202495295672) (lf 6789068428839538032652) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8043618171440365453450) (lf 1135043458626453624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221912093) (lf 9297978762848117375020) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852630117) (lf 1098971775352168490) (lf 7852630117) (lf 7852630117)) (node (lf 9445859000902036996286) (lf 8707691946493453205524) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 7969840217733447778360) (lf 4630683653)) (node (lf 7046897705) (lf 85766202163224) (lf 7046897705) (lf 7046897705)) (node (lf 1941713) (lf 13825065024) (lf 1941713) (lf 1941713)) (node (lf 16980484325) (lf 1098986069003329604) (lf 16980484325) (lf 16980484325))) (node (node (lf 86321394720901) (lf 3285391) (lf 8707800060372300988486) (lf 86321394720901)) (node (lf 7583686697) (lf 1135026961187029016) (lf 7583686697) (lf 7583686697)) (node (lf 64327135158293) (lf 9150666042126304673878) (lf 64327135158293) (lf 64327135158293)) (node (lf 136355885498596) (lf 1099005867393450088) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5704425491) (lf 107214061174830) (lf 5704425491) (lf 5704425491)) (node (lf 4362543145) (lf 8855211866882985787432) (lf 4362543145) (lf 4362543145)) (node (lf 16980336797) (lf 1044912086343999500) (lf 16980336797) (lf 16980336797)) (node (lf 9298289549712696230074) (lf 9002812825677532119052) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10805813397) (lf 9297861653864642740240) (lf 10805813397) (lf 10805813397)) (node (lf 1564735) (lf 119858310889516) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 1044940128856637490) (lf 16577798375) (lf 16577798375)) (node (lf 17248952545) (lf 7674737328758622568468) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1171591) (lf 3260747) (lf 9002947957855609290808) (lf 1171591)) (node (lf 129204361732267) (lf 11543085080) (lf 129204361732267) (lf 129204361732267)) (node (lf 131405666967751) (lf 1080987063388209216) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911023) (lf 1098987168514957382) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 3539325) (lf 9002983999846767853648) (lf 9731956875)) (node (lf 11216124835161132302352) (lf 774704902110019612) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 119311441748119) (lf 828737104602660872) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 9002677715489687502856) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 1597504) (lf 5838675991) (lf 5838675991)) (node (lf 16644513960) (lf 1116985074618204200) (lf 16644513960) (lf 16644513960)) (node (lf 12987084341976450662480) (lf 882786897200971796) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 17249050869) (lf 7748515293456293724172) (lf 17249050869) (lf 17249050869))) (node (node (lf 1319063) (lf 9150359758868735950864) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 9298276000423524368428) (lf 1663171) (lf 1663171)) (node (lf 132506789404841) (lf 1004417078461595704) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178765) (lf 9003056024455457079316) (lf 3178765) (lf 3178765)))) (node (node (node (lf 756683911430455428) (lf 3490133) (lf 7969903270327254335548) (lf 756683911430455428)) (node (lf 59927477723179) (lf 12214255640) (lf 59927477723179) (lf 59927477723179)) (node (lf 1513271052884099088) (lf 16107044948) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 9445818464107210014928) (lf 945870277333106768) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5435957257) (lf 1135014318145765392) (lf 5435957257) (lf 5435957257)) (node (lf 499763) (lf 100066027552796) (lf 499763) (lf 499763)) (node (lf 66526963769429) (lf 1004418174752014344) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775325369) (lf 7969876220142187741192) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84628054252200188107210760) (lf 119859854393428) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9224227824150620029082) (lf 6715398563727063498796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 1062972117538930708) (lf 1892581) (lf 1892581)) (node (lf 974943) (lf 6936777493816350752788) (lf 974943) (lf 974943))) (node (node (lf 2214830097) (lf 1008885487811166224) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151111) (lf 117659421818926) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 1004413780195098684) (lf 7315742763) (lf 7315742763)) (node (lf 3408159) (lf 8560181056392919564330) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597579) (lf 3506487) (lf 9002902918560800620594) (lf 1597579)) (node (lf 12282355847) (lf 8855401004873196158992) (lf 12282355847) (lf 12282355847)) (node (lf 1712331) (lf 123157516910646) (lf 1712331) (lf 1712331)) (node (lf 139104396091627) (lf 1004417079266902084) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1155085) (lf 3539297) (lf 8707800059272789360708) (lf 1155085)) (node (lf 1433647) (lf 113255335444504) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 9298140911126400680014) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007157) (lf 1099000918718709842) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 107212853379100) (lf 10403094675) (lf 10403094675)) (node (lf 12282388631) (lf 8265105201110486532124) (lf 12282388631) (lf 12282388631)) (node (lf 14698569931) (lf 1004406080392364044) (lf 14698569931) (lf 14698569931)) (node (lf 8389615707) (lf 7748299120674179547148) (lf 8389615707) (lf 8389615707))) (node (node (lf 10477894764999764770828) (lf 819734300642705424) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8389107757) (lf 11543248940) (lf 8389107757) (lf 8389107757)) (node (lf 958565) (lf 1004406082942500914) (lf 958565) (lf 958565)) (node (lf 8658067521) (lf 7453331363877431509012) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 7674728341350577111096) (lf 13221568645)) (node (lf 57728185999369) (lf 1080949679992307736) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613965) (lf 15033172032) (lf 1613965) (lf 1613965)) (node (lf 9298240007368016167084) (lf 1004413780866187334) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10537279629) (lf 3375481) (lf 9002983994349209714758) (lf 10537279629)) (node (lf 4362444841) (lf 1117024657037197336) (lf 4362444841) (lf 4362444841)) (node (lf 64327135043605) (lf 122604673818632) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147479) (lf 6272523563778688778248) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704458261) (lf 1080971124630487086) (lf 5704458261) (lf 5704458261)) (node (lf 8120639529) (lf 95668786282536) (lf 8120639529) (lf 8120639529)) (node (lf 2072733) (lf 1098955282677751820) (lf 2072733) (lf 2072733)) (node (lf 114852675792889672658419772) (lf 7969822179145682452492) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537312397) (lf 92368640737296) (lf 10537312397) (lf 10537312397)) (node (lf 516143) (lf 138550008840236) (lf 516143) (lf 516143)) (node (lf 1958119) (lf 1098976173398679602) (lf 1958119) (lf 1958119)) (node (lf 3195139) (lf 9002920916466635718676) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1630343) (lf 3178833) (lf 8707836081472738623544) (lf 1630343)) (node (lf 129205167055019) (lf 1080958476085461016) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092566125297862) (lf 1135039055815114816) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695761) (lf 945866978798223434) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222795) (lf 3441023) (lf 9002984000946279481426) (lf 11745222795)) (node (lf 102816619585683) (lf 8855211860285916020764) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061571270) (lf 882810539452432392) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926621024313) (lf 6789203534629336137736) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12282159239) (lf 14362894422) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 117659019165736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471083827036192) (lf 909808494965243924) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050813) (lf 7969885229540465754124) (lf 17249050813) (lf 17249050813))) (node (node (lf 1269911) (lf 9297942718657935556624) (lf 1269911) (lf 1269911)) (node (lf 1459212463387459588) (lf 837765192497971246) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136904835899561) (lf 1044940129259290680) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326221) (lf 7969822195638356869162) (lf 3326221) (lf 3326221)))) (node (node (node (lf 92368641532038) (lf 3490135) (lf 8707800054874742849596) (lf 92368641532038)) (node (lf 892973) (lf 12482723864) (lf 892973) (lf 892973)) (node (lf 132506252353743) (lf 123159664394326) (lf 132506252353743) (lf 132506252353743)) (node (lf 1153054011731804368) (lf 1044949475577888848) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 88520417976457) (lf 107214866432024) (lf 88520417976457) (lf 88520417976457)) (node (lf 499769) (lf 9297996768450533867548) (lf 499769) (lf 499769)) (node (lf 12691900407449987498068) (lf 1044957718224109576) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905641238745) (lf 8707754990291166740488) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3959660571) (lf 138551552344148) (lf 3959660571) (lf 3959660571)) (node (lf 4362575931) (lf 7600842279266732589100) (lf 4362575931) (lf 4362575931)) (node (lf 1925351) (lf 860288695306485802) (lf 1925351) (lf 1925351)) (node (lf 2105583) (lf 7969795161945964691476) (lf 2105583) (lf 2105583))) (node (node (lf 4362346521) (lf 113259361976336) (lf 4362346521) (lf 4362346521)) (node (lf 1035945575395639430) (lf 138550143057966) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846266603) (lf 972882535489667132) (lf 16846266603) (lf 16846266603)) (node (lf 3178789) (lf 8707836073776157229098) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 548869) (lf 3162411) (lf 7674674294856513683506) (lf 548869)) (node (lf 10805813393) (lf 131951059927056) (lf 10805813393) (lf 10805813393)) (node (lf 12175328519692063694914) (lf 1135002771931168814) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250187) (lf 1062954528037240892) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033271307) (lf 3293529) (lf 9002983988851651575868) (lf 5033271307)) (node (lf 7315234829) (lf 131948912050200) (lf 7315234829) (lf 7315234829)) (node (lf 16174948497) (lf 136354072559706) (lf 16174948497) (lf 16174948497)) (node (lf 7718199347) (lf 1062972121565462608) (lf 7718199347) (lf 7718199347))) (node (node (lf 7674566190327676371080) (lf 117660831105048) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 499733) (lf 1116978477548437532) (lf 499733) (lf 499733)) (node (lf 136904298930391) (lf 1098953083654496264) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956054201) (lf 8707800026287440527368) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12550643867) (lf 1008926176385433690) (lf 12550643867) (lf 12550643867)) (node (lf 8389107771) (lf 819749694476828716) (lf 8389107771) (lf 8389107771)) (node (lf 1990851) (lf 891817740988891178) (lf 1990851) (lf 1990851)) (node (lf 2056415) (lf 7231952420594004721684) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 8560262125584258891826) (lf 1409359877)) (node (lf 126456052383878) (lf 9150593946049359642640) (lf 126456052383878) (lf 126456052383878)) (node (lf 13624713357) (lf 12482773050) (lf 13624713357) (lf 13624713357)) (node (lf 15906726061) (lf 1044942878508122180) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652997285959254020) (lf 3211625) (lf 9002983993249698086980) (lf 9887652997285959254020)) (node (lf 1071961176664260750) (lf 131948912214040) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089990970752647314) (lf 1117015860944044116) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389566549) (lf 1098997064119607384) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013756563) (lf 107213658685480) (lf 12013756563) (lf 12013756563)) (node (lf 3825655833) (lf 6420241649148895789096) (lf 3825655833) (lf 3825655833)) (node (lf 138003407855771) (lf 909804096918732812) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599003) (lf 6936741460621285212172) (lf 16980599003) (lf 16980599003))) (node (node (lf 86322065875085) (lf 1080943082922508304) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021021) (lf 1008900880973955116) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443613413) (lf 1004411580500721714) (lf 16443613413) (lf 16443613413)) (node (lf 8657969217) (lf 9002857866071852417044) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1105927) (lf 3227975) (lf 7969885253729721565240) (lf 1105927)) (node (lf 127555698237576) (lf 92364614205464) (lf 127555698237576) (lf 127555698237576)) (node (lf 44535523139655) (lf 117653516222528) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194347) (lf 1044943978019749958) (lf 16175194347) (lf 16175194347))) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 9002956974950468698186) (lf 6346382602072256233604)) (node (lf 7583670289) (lf 92369446043676) (lf 7583670289) (lf 7583670289)) (node (lf 1761367) (lf 1004379691844468744) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 6567707497755597504520) (lf 16712130775) (lf 16712130775))) (node (node (lf 10470203538) (lf 981891933365026870) (lf 10470203538) (lf 10470203538)) (node (lf 66524279021593) (lf 9150404808059149271080) (lf 66524279021593) (lf 66524279021593)) (node (lf 778327) (lf 801722103908155412) (lf 778327) (lf 778327)) (node (lf 139105067245805) (lf 7305757406889440149516) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270359) (lf 9297915697060171284496) (lf 270359) (lf 270359)) (node (lf 96718788228421268288241696) (lf 1135001672419541036) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860044900) (lf 882806688410271800) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3318163) (lf 9002947938064399990804) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9739988966106397196292) (lf 3342673) (lf 7969876248729490063420) (lf 9739988966106397196292)) (node (lf 1053944579064422538) (lf 11677319192) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1712209) (lf 123159127523406) (lf 1712209) (lf 1712209)) (node (lf 132507192107241) (lf 1044946171204460618) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187857) (lf 878304191582781456) (lf 1187857) (lf 1187857)) (node (lf 133053390700723) (lf 783712102706954268) (lf 133053390700723) (lf 133053390700723)) (node (lf 1777753) (lf 1004411577682149384) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445145505848) (lf 8560117987306438590472) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 48929945329673) (lf 16913031292) (lf 48929945329673) (lf 48929945329673)) (node (lf 103916399583387) (lf 963862685006069800) (lf 103916399583387) (lf 103916399583387)) (node (lf 843877) (lf 1004418175557320724) (lf 843877) (lf 843877)) (node (lf 9445872513900345131196) (lf 9002956940865608237068) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564823) (lf 102264245534736) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 981880382318706734) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425576) (lf 1098979471933562936) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522841) (lf 7453331375972059414570) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 7674692309255023198258) (lf 1138821)) (node (lf 368681) (lf 9298086833846011674640) (lf 368681) (lf 368681)) (node (lf 14698537163) (lf 102266795671606) (lf 14698537163) (lf 14698537163)) (node (lf 1941613) (lf 891820484734795844) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 3318163) (lf 7969885260326791331908) (lf 10403029131)) (node (lf 130303739125901) (lf 688152) (lf 130303739125901) (lf 130303739125901)) (node (lf 50033618231379) (lf 138553498501216) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 1004421478253002834) (lf 16443662515) (lf 16443662515))) (node (node (lf 936836693155217544) (lf 138551552344088) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11437260579666835947542) (lf 119857237147676) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 16644776150) (lf 1004384090159480844) (lf 16644776150) (lf 16644776150)) (node (lf 9445854497302812229816) (lf 8707836055084459556872) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12550627467) (lf 1135030264486920288) (lf 12550627467) (lf 12550627467)) (node (lf 4362575917) (lf 8264961094718503436332) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 1044940128319766570) (lf 7852597349) (lf 7852597349)) (node (lf 1958111) (lf 7748461254658811691028) (lf 1958111) (lf 1958111)))) (node (node (node (lf 106501) (lf 3440961) (lf 9003074055346641010738) (lf 106501)) (node (lf 335881) (lf 756690501989793816) (lf 335881) (lf 335881)) (node (lf 1712325) (lf 131953878499386) (lf 1712325) (lf 1712325)) (node (lf 16980517101) (lf 1062957271447494724) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731940491) (lf 3195245) (lf 8560199086184591867974) (lf 9731940491)) (node (lf 7583686701) (lf 1080981565829988376) (lf 7583686701) (lf 7583686701)) (node (lf 48933972369429) (lf 8855446079352376918102) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135043461982863588) (lf 1062977070374420584) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1220629) (lf 107213927120940) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 774711500521963560) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101288605) (lf 972854491702034444) (lf 15101288605) (lf 15101288605)) (node (lf 16846250203) (lf 6789203536828359393292) (lf 16846250203) (lf 16846250203))) (node (node (lf 12684861595) (lf 85771570872336) (lf 12684861595) (lf 12684861595)) (node (lf 138551150198940) (lf 113261241024556) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892455) (lf 1004417078058942514) (lf 1892455) (lf 1892455)) (node (lf 17249050849) (lf 7969876226739257507860) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 7969930289725995352120) (lf 10134560903)) (node (lf 10994736881380184383498) (lf 783720896249823256) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 100949364644900102929465358) (lf 138546787287104) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 1062972120894373958) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723147) (lf 3416479) (lf 9002956978249003581520) (lf 5301723147)) (node (lf 7583834129) (lf 6420241642551826022428) (lf 7583834129) (lf 7583834129)) (node (lf 103367511432038939215052822) (lf 860280996443275272) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 7674512142180183867400) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 1008913531397734458) (lf 1237015) (lf 1237015)) (node (lf 16644513974) (lf 92364614402088) (lf 16644513974) (lf 16644513974)) (node (lf 1827031) (lf 1004403881905946644) (lf 1827031) (lf 1827031)) (node (lf 139105067180221) (lf 8707709956493916209164) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778263) (lf 94567664025616) (lf 778263) (lf 778263)) (node (lf 680003) (lf 9298167914032467279916) (lf 680003) (lf 680003)) (node (lf 13282196226605860044840) (lf 1004411580903374904) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3227913) (lf 8707836061681529323540) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740061028098951421956) (lf 3277139) (lf 7969885255928744820796) (lf 9740061028098951421956)) (node (lf 4094009387) (lf 1116988373152940056) (lf 4094009387) (lf 4094009387)) (node (lf 62128917192721) (lf 14362001492) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856721) (lf 1098989367538040895) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1140957193) (lf 963877532305375248) (lf 1140957193) (lf 1140957193)) (node (lf 4094107699) (lf 9150368772665060474908) (lf 4094107699) (lf 4094107699)) (node (lf 66526963769431) (lf 936853734980976648) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775554745) (lf 8707709954294892953608) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84628054144109948558278664) (lf 1008919579315667022) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 138001260044443) (lf 8855446054063609479208) (lf 138001260044443) (lf 138001260044443)) (node (lf 942183) (lf 1044957719029415956) (lf 942183) (lf 942183)) (node (lf 1007735) (lf 6789167512429386874900) (lf 1007735) (lf 1007735))) (node (node (lf 8191210140627507527822) (lf 79170474868752) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736546106338197510) (lf 1135002771931004974) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449976939) (lf 1004410481660166204) (lf 7449976939) (lf 7449976939)) (node (lf 3490077) (lf 8707709972986590625834) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 7674728338052042227762) (lf 1204359)) (node (lf 15503581353) (lf 1080943082922999824) (lf 15503581353) (lf 15503581353)) (node (lf 129207314800843) (lf 1116992771199598646) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630630956) (lf 1004413780731969604) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476885643) (lf 3473761) (lf 9002920942854914785348) (lf 11476885643)) (node (lf 129753983303820) (lf 16107044888) (lf 129753983303820) (lf 129753983303820)) (node (lf 102158438002440724053245970) (lf 981897974504915022) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 1062964968028889170) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422773267) (lf 878304192388087836) (lf 3422773267) (lf 3422773267)) (node (lf 12416639155) (lf 138548935098396) (lf 12416639155) (lf 12416639155)) (node (lf 12765570287405265141786) (lf 860288693293219852) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2056315) (lf 6936642381429482881036) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 702640708586242064) (lf 1286173) (lf 1286173)) (node (lf 68723839311917) (lf 837764092986343468) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315693637) (lf 860288695843356722) (lf 7315693637) (lf 7315693637)) (node (lf 8658067577) (lf 9002839851673342902292) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 565253) (lf 3178821) (lf 8707709980683172020280) (lf 565253)) (node (lf 7046766601) (lf 10469212184) (lf 7046766601) (lf 7046766601)) (node (lf 1712269) (lf 688192) (lf 1712269) (lf 1712269)) (node (lf 139104127590573) (lf 1099000917779185732) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95117487743109) (lf 3482023) (lf 9002947965552190685254) (lf 95117487743109)) (node (lf 4362461201) (lf 1080987063388209176) (lf 4362461201) (lf 4362461201)) (node (lf 64327403610181) (lf 9150593986731289870426) (lf 64327403610181) (lf 64327403610181)) (node (lf 138554908754148) (lf 1099008059235991647) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1946361877) (lf 13087653934) (lf 1946361877) (lf 1946361877)) (node (lf 4362543129) (lf 9150359772062875484200) (lf 4362543129) (lf 4362543129)) (node (lf 2072801) (lf 1044957718492545036) (lf 2072801) (lf 2072801)) (node (lf 2072701) (lf 6936804511016068513804) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638221) (lf 6346436645261274316816) (lf 103914654638221) (lf 103914654638221)) (node (lf 532543) (lf 123156845821996) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 1062954527366152242) (lf 15638257863) (lf 15638257863)) (node (lf 1157563659344281824) (lf 7969885233938512265236) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 7969939296925250109496) (lf 13355835527)) (node (lf 102815948431499) (lf 94563637493784) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532717255) (lf 1117015860944044096) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 1099000917913403462) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 3359103) (lf 8707908152260916215888) (lf 9731956871)) (node (lf 11216124835160998084624) (lf 94568469331996) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 119311441649815) (lf 1004403881100640264) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440295481) (lf 6936741458422261956616) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5838921751) (lf 136352529055808) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 1134999473396121640) (lf 1531963) (lf 1531963)) (node (lf 12986944728738332016672) (lf 1004410478975811604) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 141304224719037) (lf 7969876222341210996748) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319055) (lf 783705504295010320) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 100067235512366) (lf 1728707) (lf 1728707)) (node (lf 136904835915945) (lf 1004418177973239864) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195149) (lf 9003074038853966594068) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79174032212100) (lf 3539285) (lf 8707773033276978577468) (lf 79174032212100)) (node (lf 59926403964941) (lf 1080963973643681816) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101206735) (lf 16643981396) (lf 15101206735) (lf 15101206735)) (node (lf 1153054011731837160) (lf 1004418179583852624) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 79724190736521) (lf 107212852920344) (lf 79724190736521) (lf 79724190736521)) (node (lf 417813) (lf 837755296893321244) (lf 417813) (lf 417813)) (node (lf 53332287332377) (lf 1004421473286946824) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303956283625) (lf 8560172030501967134728) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84628054252200188107194376) (lf 123158389325908) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9224227824150619963546) (lf 6862972516317008347180) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 1098959680724262932) (lf 1925349) (lf 1925349)) (node (lf 115457138689183988937637950) (lf 7231925398996240449556) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346525) (lf 1080943082922835984) (lf 4362346525) (lf 4362346525)) (node (lf 1035945575865442498) (lf 123156980039726) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8255266859) (lf 936852082962071612) (lf 8255266859) (lf 8255266859)) (node (lf 3440927) (lf 8707755008982864412714) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597587) (lf 3522871) (lf 9002920932959310135346) (lf 1597587)) (node (lf 15503646895) (lf 9298122862643030704144) (lf 15503646895) (lf 15503646895)) (node (lf 15906513099) (lf 131953610063926) (lf 15906513099) (lf 15906513099)) (node (lf 16175177963) (lf 945863680263340100) (lf 16175177963) (lf 16175177963))) (node (node (lf 24740957921293) (lf 3162467) (lf 9002947964452679057476) (lf 24740957921293)) (node (lf 11142328850567594852366) (lf 963883575726948376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605092909203) (lf 9298167932724164952142) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121131123) (lf 1044957723592818776) (lf 8121131123) (lf 8121131123))) (node (node (lf 12013707411) (lf 1008913529384468508) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 8265123215508996046876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16846119123) (lf 882810539720867852) (lf 16846119123) (lf 16846119123)) (node (lf 8389615675) (lf 7969660049559096819724) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478020867438799962132) (lf 79169132363792) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8389107741) (lf 927836086473326636) (lf 8389107741) (lf 8389107741)) (node (lf 827461) (lf 882810542271004722) (lf 827461) (lf 827461)) (node (lf 8658034801) (lf 7674692292762348781588) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 7748515317645549535288) (lf 10000375941)) (node (lf 12416524425) (lf 774711497837576216) (lf 12416524425) (lf 12416524425)) (node (lf 15906414733) (lf 16107044928) (lf 15906414733) (lf 15906414733)) (node (lf 1957999) (lf 936857580520210502) (lf 1957999) (lf 1957999))) (node (node (lf 11611021453) (lf 3424633) (lf 9003074066341757288518) (lf 11611021453)) (node (lf 3020234769) (lf 1135039055815114776) (lf 3020234769) (lf 3020234769)) (node (lf 12544308436063486623812) (lf 105013293342740) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147447) (lf 6789032397843495747592) (lf 8121147447) (lf 8121147447))) (node (node (lf 5704491029) (lf 1135014320159031342) (lf 5704491029) (lf 5704491029)) (node (lf 8120639513) (lf 783718699776720936) (lf 8120639513) (lf 8120639513)) (node (lf 138553499271324) (lf 1099000914021089292) (lf 138553499271324) (lf 138553499271324)) (node (lf 14020102025499227619388) (lf 8560117989505461846028) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12684861589) (lf 7600815242275805528080) (lf 12684861589) (lf 12684861589)) (node (lf 1564859) (lf 963864884029325356) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 1099000916571226162) (lf 16577781959) (lf 16577781959)) (node (lf 3219847) (lf 7748569341049868779540) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3211601) (lf 9002983986652628320312) (lf 1122313)) (node (lf 837765199746654346) (lf 1116987273641295896) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8191291231262545068174) (lf 1135043453861691456) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194665) (lf 1004418179181199434) (lf 7584194665) (lf 7584194665))) (node (node (lf 13892706443) (lf 3473791) (lf 8707908156658962727000) (lf 13892706443)) (node (lf 133603213631667) (lf 9150359765465805717532) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191327264458147414166) (lf 882780300131205128) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66527500640313) (lf 9002812823478508863496) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642887) (lf 14631329882) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 123156577386536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272273) (lf 1004413777510744084) (lf 15101272273) (lf 15101272273)) (node (lf 16980549869) (lf 7674755338759085572108) (lf 16980549869) (lf 16980549869))) (node (node (lf 1269903) (lf 819734301314039824) (lf 1269903) (lf 1269903)) (node (lf 1459221259480481796) (lf 9150422825756193669166) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905372803241) (lf 1044957721445335096) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326229) (lf 8560118005998136262698) (lf 3326229) (lf 3326229)))) (node (node (node (lf 92368641532036) (lf 3539287) (lf 9002947960054632546364) (lf 92368641532036)) (node (lf 4094009357) (lf 524312) (lf 4094009357) (lf 4094009357)) (node (lf 123709085573265) (lf 131955757547606) (lf 123709085573265) (lf 123709085573265)) (node (lf 1153054011597586640) (lf 1044949469739343952) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 114908697043081) (lf 13086752792) (lf 114908697043081) (lf 114908697043081)) (node (lf 7852236857) (lf 10469507100) (lf 7852236857) (lf 7852236857)) (node (lf 12691792317210438565912) (lf 1062954524547579912) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 136905641238713) (lf 8560199052099731406856) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107144219) (lf 981902379597906006) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026797) (lf 783720898799976492) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990887) (lf 1004403883382341674) (lf 1990887) (lf 1990887)) (node (lf 2105567) (lf 8560090972305744085012) (lf 2105567) (lf 2105567))) (node (node (lf 6509830169) (lf 9664364560) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 9150512897748741242926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 972880879981101116) (lf 15906726091) (lf 15906726091)) (node (lf 3195173) (lf 9002983978956046925866) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90119) (lf 3195179) (lf 7969822200036403380274) (lf 90119)) (node (lf 15100813469) (lf 136349106503696) (lf 15100813469) (lf 15100813469)) (node (lf 12175256455500754599946) (lf 9150593962542034059310) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250155) (lf 1098981670956818492) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033385995) (lf 3391835) (lf 8707908141265799938108) (lf 5033385995)) (node (lf 59927477723149) (lf 136347495432216) (lf 59927477723149) (lf 59927477723149)) (node (lf 132506252353681) (lf 138553095848026) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577896691) (lf 1098992666072973375) (lf 16577896691) (lf 16577896691))) (node (node (lf 936828446616682632) (lf 119859854393368) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 958525) (lf 1134992876326354972) (lf 958525) (lf 958525)) (node (lf 136354476007638) (lf 1099000913752653832) (lf 136354476007638) (lf 136354476007638)) (node (lf 136904835801273) (lf 9002947931467330224136) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14698127515) (lf 1080983770423492698) (lf 14698127515) (lf 14698127515)) (node (lf 33539064438813) (lf 100067101294636) (lf 33539064438813) (lf 33539064438813)) (node (lf 1089999768121016514) (lf 1004411579963850794) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2023663) (lf 7305739396888977145876) (lf 2023663) (lf 2023663)))) (node (node (node (lf 73733) (lf 3350935) (lf 8707836078174203740210) (lf 73733)) (node (lf 126456052433030) (lf 9298167898639304491024) (lf 126456052433030) (lf 126456052433030)) (node (lf 1941707) (lf 1080966172667019322) (lf 1941707) (lf 1941707)) (node (lf 139104396091621) (lf 1044942872669577284) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887652997286160605188) (lf 3309929) (lf 8707908145663846449220) (lf 9887652997286160605188)) (node (lf 3154485289) (lf 136347495596056) (lf 3154485289) (lf 3154485289)) (node (lf 8929206034056095482002) (lf 1135039055815114836) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582389332) (lf 1099000919121363032) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161240211) (lf 107213926957100) (lf 14161240211) (lf 14161240211)) (node (lf 8120639543) (lf 6715389554328785485864) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956382669815962) (lf 936825694683004940) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 7674611223571009454092) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361557) (lf 1116971880478343184) (lf 10537361557) (lf 10537361557)) (node (lf 139100905906333) (lf 1080958476085624876) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906676933) (lf 909832140035276850) (lf 15906676933) (lf 15906676933)) (node (lf 8657838145) (lf 7305793440084505690132) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1006706695) (lf 3260743) (lf 9002902921859335503928) (lf 1006706695)) (node (lf 1400875) (lf 963862685005709336) (lf 1400875) (lf 1400875)) (node (lf 61028331806795) (lf 123151745450048) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194343) (lf 1044943972181205062) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 3219847) (lf 9002983996548232970314) (lf 1171471)) (node (lf 4362412049) (lf 756690504942682140) (lf 4362412049) (lf 4362412049)) (node (lf 48934106587207) (lf 860268901815189512) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130743) (lf 6789068426640514777096) (lf 16712130743) (lf 16712130743))) (node (node (lf 10000416900) (lf 1008913531129298998) (lf 10000416900) (lf 10000416900)) (node (lf 136901614297257) (lf 102265856147496) (lf 136901614297257) (lf 136901614297257)) (node (lf 778319) (lf 1004400583371014164) (lf 778319) (lf 778319)) (node (lf 16980599029) (lf 7453331359479384997900) (lf 16980599029) (lf 16980599029))) (node (node (lf 778273) (lf 6420241635954756255760) (lf 778273) (lf 778273)) (node (lf 565315) (lf 8265105209906579554348) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820840) (lf 1004410481391730744) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326211) (lf 7969939277134040809492) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740061023700435124228) (lf 3162451) (lf 8707746011679214305340) (lf 9740061023700435124228)) (node (lf 1417261) (lf 927837185984806936) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 131955220676686) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107217) (lf 1044957722653294666) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9346855575561) (lf 107212047908880) (lf 9346855575561) (lf 9346855575561)) (node (lf 133053122240658) (lf 8043564128240474112028) (lf 133053122240658) (lf 133053122240658)) (node (lf 53332287348821) (lf 909832137216704520) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955257345633878072) (lf 9002839845076273135624) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 48932092846101) (lf 113262784577614) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001394393259) (lf 1008898681950863400) (lf 138001394393259) (lf 138001394393259)) (node (lf 876645) (lf 1004421474092253204) (lf 876645) (lf 876645)) (node (lf 1056891) (lf 8707836057283482812428) (lf 1056891) (lf 1056891))) (node (node (lf 1826967) (lf 9297996761853464100880) (lf 1826967) (lf 1826967)) (node (lf 47834057990151) (lf 1008901980485582894) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117024664621465768) (lf 1099000916973879352) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3375389) (lf 7674692304856976687146) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 7969840214434912895026) (lf 1204357)) (node (lf 1315106069726691332) (lf 963849490866536464) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 15772278987) (lf 12214337590) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930661) (lf 1004411581708681284) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476770955) (lf 3375457) (lf 9002902928456405270596) (lf 11476770955)) (node (lf 130304812884109) (lf 14362001432) (lf 130304812884109) (lf 130304812884109)) (node (lf 63227757764691) (lf 136355548954736) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880275) (lf 1044950575089516626) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 878296495806578716) (lf 1204243) (lf 1204243)) (node (lf 11437512784544570728498) (lf 123155772080156) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 136354476007638) (lf 860280996711710732) (lf 136354476007638) (lf 136354476007638)) (node (lf 9187586568371679461560) (lf 8707908112678497615880) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14698111115) (lf 1117024662070427760) (lf 14698111115) (lf 14698111115)) (node (lf 4362575901) (lf 8855256905078282829868) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 1062954526829281322) (lf 7047258181) (lf 7047258181)) (node (lf 1958079) (lf 7969822183543728963604) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 7231970454783723536440) (lf 4630618117)) (node (lf 860201) (lf 774704900767711256) (lf 860201) (lf 860201)) (node (lf 15906513093) (lf 136351925076026) (lf 15906513093) (lf 15906513093)) (node (lf 139104396091565) (lf 1062972120760156228) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95118293049483) (lf 3244397) (lf 8707773038774536716358) (lf 95118293049483)) (node (lf 4362461225) (lf 1117010363385823256) (lf 4362461225) (lf 4362461225)) (node (lf 64327135158341) (lf 9150593984532266614870) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863588) (lf 1099005865245966440) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 46730922074131) (lf 981891932693938220) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339772715033) (lf 7895981175048344272936) (lf 31339772715033) (lf 31339772715033)) (node (lf 2072795) (lf 1004421473555382284) (lf 2072795) (lf 2072795)) (node (lf 16846250171) (lf 6936777489418304241676) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521223348365) (lf 8264843985735028801552) (lf 88521223348365) (lf 88521223348365)) (node (lf 1135011022429847708) (lf 11543412780) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7047274567) (lf 1004418177570586674) (lf 7047274567) (lf 7047274567)) (node (lf 17249018097) (lf 8707745989688981749780) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1122439) (lf 3195211) (lf 8560226100085774745656) (lf 1122439)) (node (lf 102816082665643) (lf 819749693805658136) (lf 102816082665643) (lf 102816082665643)) (node (lf 100949364644900102929432590) (lf 1008923970718318656) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943791) (lf 1098987168514752575) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301723143) (lf 3441021) (lf 8560262142076933308496) (lf 5301723143)) (node (lf 11216124835161132335144) (lf 6715389547731715719196) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 119311441748167) (lf 860285394489851912) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781943) (lf 7748299118475156291592) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910023) (lf 1135014320964337722) (lf 1677910023) (lf 1677910023)) (node (lf 136351858475176) (lf 1008898681950699560) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827023) (lf 1004406080929234964) (lf 1827023) (lf 1827023)) (node (lf 16980598973) (lf 9002857861673805905932) (lf 16980598973) (lf 16980598973))) (node (node (lf 86441664369572614215221262) (lf 8264916043329066860560) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1614019) (lf 9150666019036560490540) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860028456) (lf 1004413779926663224) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3293449) (lf 9002983966861419020308) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92918464454791) (lf 3391829) (lf 8707755018878469062716) (lf 92918464454791)) (node (lf 3020251149) (lf 1135002771930857496) (lf 3020251149) (lf 3020251149)) (node (lf 1513271053890756686) (lf 14630469716) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 141303419347153) (lf 1098989367538212938) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 44531361882121) (lf 981891930814890000) (lf 44531361882121) (lf 44531361882121)) (node (lf 466995) (lf 9297942725255005323292) (lf 466995) (lf 466995)) (node (lf 53332287348761) (lf 936823495659749384) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775456473) (lf 7674728314962298044424) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 84628054252200188107210772) (lf 1135020368882270286) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 7010609527555859234970) (lf 9150666016837537234984) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843843) (lf 1062954525352886292) (lf 843843) (lf 843843)) (node (lf 1007727) (lf 8707628896098669903892) (lf 1007727) (lf 1007727))) (node (node (lf 1318945) (lf 963849490866372624) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 113261375242286) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255283307) (lf 891817742196850748) (lf 8255283307) (lf 8255283307)) (node (lf 3522845) (lf 7674728333653995716650) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 7969876243231931924530) (lf 1597575)) (node (lf 12282306695) (lf 1116971880478834704) (lf 12282306695) (lf 12282306695)) (node (lf 8634058124478159274122) (lf 12214501430) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429734148749317144620) (lf 936856487451033668) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624500363) (lf 3490145) (lf 7969930296323065118788) (lf 13624500363)) (node (lf 1062952877763674252) (lf 16643981336) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102158438020456222074355730) (lf 1080977167783460942) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16309182643) (lf 1062972121699680338) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 13087506460) (lf 5570453523) (lf 5570453523)) (node (lf 12416639127) (lf 8043708243428550230044) (lf 12416639127) (lf 12416639127)) (node (lf 12765696389844703002650) (lf 1004403881369075724) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8389615731) (lf 7231790286609372577804) (lf 8389615731) (lf 8389615731))) (node (node (lf 33537050976269) (lf 756683904919994384) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 102266124582956) (lf 68723839311901) (lf 68723839311901)) (node (lf 893029) (lf 1004403883919212594) (lf 893029) (lf 893029)) (node (lf 8658067569) (lf 7231970434992514236436) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 9002857885863061717048) (lf 9463472261)) (node (lf 3825541129) (lf 927827290380009496) (lf 3825541129) (lf 3825541129)) (node (lf 15906513037) (lf 14362001472) (lf 15906513037) (lf 15906513037)) (node (lf 15906676909) (lf 909835989198389318) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940485) (lf 3277173) (lf 7969939304621831503942) (lf 9731940485)) (node (lf 7583834159) (lf 1117015860944044056) (lf 7583834159) (lf 7583834159)) (node (lf 48933972254741) (lf 9150666047623862812768) (lf 48933972254741) (lf 48933972254741)) (node (lf 138555110105316) (lf 1099008066416705644) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 46731190542357) (lf 107214061338670) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120705081) (lf 9297933724652820332584) (lf 8120705081) (lf 8120705081)) (node (lf 1843357) (lf 1062954524816015372) (lf 1843357) (lf 1843357)) (node (lf 68727329366077) (lf 7231952416195958210572) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12684894365) (lf 6420223621556246741008) (lf 12684894365) (lf 12684894365)) (node (lf 516155) (lf 131952938975276) (lf 516155) (lf 516155)) (node (lf 1908967) (lf 1098976173398417458) (lf 1908967) (lf 1908967)) (node (lf 3162371) (lf 9002902902068126203924) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1237127) (lf 3359055) (lf 9002956965054864048184) (lf 1237127)) (node (lf 129205167038635) (lf 963864884028997656) (lf 129205167038635) (lf 129205167038635)) (node (lf 113813078204559) (lf 1135030259721961536) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 936859779543466058) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745239183) (lf 3383707) (lf 9003056057440805912656) (lf 11745239183)) (node (lf 1466419) (lf 774704903452196892) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 860290892048072712) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077785) (lf 8560054936911655288840) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282159251) (lf 13826023502) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232299) (lf 113260972589096) (lf 67624059232299) (lf 67624059232299)) (node (lf 12987084341976450662432) (lf 891794096455729172) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17249050861) (lf 8707745985290935238668) (lf 17249050861) (lf 17249050861))) (node (node (lf 1564833) (lf 95667175669776) (lf 1564833) (lf 1564833)) (node (lf 1613893) (lf 8264961095818015064110) (lf 1613893) (lf 1613893)) (node (lf 136905372803301) (lf 972882535221231672) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244301) (lf 6936804527508742930474) (lf 3244301) (lf 3244301)))) (node (node (node (lf 756683911430455428) (lf 3359063) (lf 7969930291925018607676) (lf 756683911430455428)) (node (lf 499757) (lf 1116992771199516696) (lf 499757) (lf 499757)) (node (lf 16174948559) (lf 16912449620) (lf 16174948559) (lf 16174948559)) (node (lf 1085498367919587536) (lf 972891875097378896) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114908697059469) (lf 107213926793240) (lf 114908697059469) (lf 114908697059469)) (node (lf 958515) (lf 102265050841116) (lf 958515) (lf 958515)) (node (lf 66526426865689) (lf 1044940126038065160) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303956283609) (lf 8707745983091911983112) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1269787) (lf 131954482479188) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 783720897457799212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 1099000914557960212) (lf 1990885) (lf 1990885)) (node (lf 2105595) (lf 7305712375291212873748) (lf 2105595) (lf 2105595))) (node (node (lf 6509830173) (lf 1116971880478670864) (lf 6509830173) (lf 6509830173)) (node (lf 963883583311200390) (lf 131953073193006) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181262891) (lf 945860937725395004) (lf 7181262891) (lf 7181262891)) (node (lf 3490079) (lf 8560226092389193351210) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 873778601320824964) (lf 3359035) (lf 7969930286427460468786) (lf 873778601320824964)) (node (lf 100067236446342) (lf 8265123208911926280208) (lf 100067236446342) (lf 100067236446342)) (node (lf 14027415693) (lf 138550679928886) (lf 14027415693) (lf 14027415693)) (node (lf 132507057873069) (lf 1004418178778546244) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 80999653353768227677749252) (lf 3228003) (lf 7969939303522319876164) (lf 80999653353768227677749252)) (node (lf 11745452175) (lf 1135020364117164056) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970954113218) (lf 1008923970718318676) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867093) (lf 1062968266563772504) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161191059) (lf 1080971123422527516) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 8855446047466539712540) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 882782499154460684) (lf 14698569883) (lf 14698569883)) (node (lf 8255135803) (lf 8707529812508821061644) (lf 8255135803) (lf 8255135803))) (node (node (lf 10478020867438799962124) (lf 9663873040) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 68723570745373) (lf 94563637657644) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906709733) (lf 882803389875388466) (lf 15906709733) (lf 15906709733)) (node (lf 8658034785) (lf 7969840197942238478356) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 7969876246530466807864) (lf 13221601413)) (node (lf 15637881001) (lf 783718697226534936) (lf 15637881001) (lf 15637881001)) (node (lf 1941645) (lf 16643981376) (lf 1941645) (lf 1941645)) (node (lf 7584211023) (lf 1004417079401119814) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293049477) (lf 3449251) (lf 8560226109981379395658) (lf 95118293049477)) (node (lf 7583670313) (lf 6346436651858344083484) (lf 7583670313) (lf 7583670313)) (node (lf 12544182333624451366932) (lf 107764958093380) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986667575) (lf 6936606350433440595976) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980732527781374738436) (lf 13087719478) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953443865) (lf 8855220874082240544808) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826911) (lf 860280997248581652) (lf 1826911) (lf 1826911)) (node (lf 14020102025499227553852) (lf 8707691942095406694412) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 12684861581) (lf 756683907872915472) (lf 12684861581) (lf 12684861581)) (node (lf 1564855) (lf 1008900880974118956) (lf 1564855) (lf 1564855)) (node (lf 2023655) (lf 860290895269298232) (lf 2023655) (lf 2023655)) (node (lf 3252619) (lf 7969930269934786052116) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541129293831) (lf 3244369) (lf 8707908139066776682552) (lf 22541129293831)) (node (lf 1053944579064430763) (lf 1135001672419213336) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8781650092566125297806) (lf 13825114190) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194641) (lf 972888576562495562) (lf 7584194641) (lf 7584194641))) (node (node (lf 11745222791) (lf 3506559) (lf 9003074076237361938520) (lf 11745222791)) (node (lf 133602945163411) (lf 9297933718055750565916) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061571222) (lf 1004410478170505224) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950943320) (lf 7231952413996934955016) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429905047) (lf 15033983072) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648939) (lf 131952670539816) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272225) (lf 936830092729516052) (lf 15101272225) (lf 15101272225)) (node (lf 139104664527037) (lf 7969930265536739541004) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1564827) (lf 100065222246416) (lf 1564827) (lf 1564827)) (node (lf 11953940565910645915652) (lf 9297996778346138517550) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117024664621465828) (lf 1062950674377728056) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375385) (lf 8707691958588081111082) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1138699) (lf 3178841) (lf 7969939299124273365052) (lf 1138699)) (node (lf 7315234829) (lf 5637668888) (lf 7315234829) (lf 7315234829)) (node (lf 132505178595473) (lf 136353804124246) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852679251) (lf 1044957723055947856) (lf 7852679251) (lf 7852679251))) (node (node (lf 114909770817677) (lf 1597464) (lf 114909770817677) (lf 114909770817677)) (node (lf 466965) (lf 85767544635420) (lf 466965) (lf 466965)) (node (lf 103972048137830297584173080) (lf 1062924286098661384) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 136905641107641) (lf 8707773004689676255240) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6107389979) (lf 1008923977362178134) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026781) (lf 8264925065921484406828) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892547) (lf 860290894329774122) (lf 1892547) (lf 1892547)) (node (lf 2105535) (lf 8707664924895688933396) (lf 2105535) (lf 2105535))) (node (node (lf 4362346513) (lf 117657408552976) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 981880382318870574) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1004421476776607804) (lf 15906726059) (lf 15906726059)) (node (lf 3227941) (lf 8707908131370195288106) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p32885 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46a63c087770e21469e1de86890d1a0dda8d2c02f07c1468e044824c87c316541f051458b2a17cc1e38083005e09348a283e0907b223441e51a18b4a1d7c357519f8ec21ac23eec8270fb946762ba85770e652d162e08b44a33704f40ce519989e6155a8cbc0d7021146563cd83c4a3270f1c2ca83dc90db164c4365191a2161fea8c7c7210f521e4a8c6c3d10a9e15341fe5175841245d28c5c6f10e061e4a086c0890495041e08681d5020d462615982c913a9461e2cd85972155129e09484a686230ee418851858f8a20da8c1c02907b9460618a8b4485bf007c87c82df0639126e24d8c94a2ff153487d801f030207b2405c8d7101545f62a08559033645ee4489179919a1fa28bbc4f902951c8639187210b0d45d606b810aa2e7180432b445f8a9e038c22f517181ae041a8b7c82f112f226444b516d807a046c00f516b8e3e05fc1ad5169877a1cbc8aec6450f25456e2a583bd0e621e4a8a8c69702520b9a8a7c20f229b019c3e5c7fd0f8b231c3e547bf8c9619e20d8c1b120b2168c81f85a10b3e416c8a68f3b20ba0c2418382f71f1e40cc8038713823a45020d8c1b11dc608d401385890e26169c82d827b041e1ffc3df87d70f8a41248b28085014203bc893471383623b8c11a914f20ba15dc81f871306120c1c17b8f8f2066401c08e82e906be3f6c89c8f3b228300f489fc1b902811c4e0d88ee3207e009c3e29049079616248a8470f8e261de438747c58f8a0f1c89f47c58f8a44fe210903ea27b45543ff47c5a27a20f43e2880107ae06c4771914f20ba170c2bb85ab046a10ac184830705ee3cec7c79033200e44e408e82e906be3f6a89ec58907b944ce11a820e915f008c07780a0900b1efc45786168503210441a41b18362416c2d3903f22b645748a7905d0b1244cc41e87c510020a0479d808f1fb61ee61178269041d0a062c4914f20ba45742d3903f226620f43e2880110721efc3eb915b003215dc89e90490f723f6c117820f05020bdc8199147200d1ee641e87c5100220d43dc88050b4e40fc03f80130ae644e413785f70452092c14d8222a27b01fc00c800d012e3f6c13780a5061206540a08f8e836318348ae914f0b8616ac0d885f1227906c62e1860d229e16ac8ae913f20ba41240488f3b005a450440287b90ff606c417b9006a283457482480971fb617cc2e1860d229e16ac89f807f049a0d548a051678cba185a8b2c43b1e7545768a7905d009e45728b1c28522c3196c8afc5f10c2d45762bc830905ee3e3c8038039023a007a8adc5a7006a40fa8acc0c5034a06bc0f6515786ca07b28aac8b9115d454e32e85c8a29f16242d4903f078e00d48a7915190021f1441e83dca29f16a481f80350b12453c1b05145a28a20128a7c5a504f6416a1b0c22f041d06c62d190590b1215e42bb85731bae3764184820f1f1e08a411a83070082047477182e905ce40cc027831b04460d8400f80db03da06c40a0514d850a1834016905d0b1215dc1e383d70b56453418490071f1e0c1c08e82e920660d541af8fdb010617cc12688050f7220d445583e10d4a18628a6c5a122970bdc82e51498da2057c18e514786be0ba2426c84d228b231441a514381da3b8a8a0c577003216a482e82f705d2401a89ec5a720b644fc2d190590b1215cc03f83cb085a413432d913d0c2e4404204513f84e20a147ed808f1e7544f600d8013088611141fc9044a277004c0068074a27300bc13791378b3a083a89ac0fd00e944ce1e391311f1e006400683dd005e3cec0dd8142a263166401984bb07c144be33586650f2544b6368815f09bd44ae0fb81cf0aae1fc446b888ea253073c44388cd0fe5449e216904ca24b213446287d2a2471ba437a8792a24305cc372911f8fc62264460511d88ee446e324867882970ee40a886bd06261b9440b88d7117505160a5800f02893b0e13d82791d8501f604780c480f701f4005807a8ac715242b151198dde1c043c951178b6e08fc18b911580ae089233ec11b028119de33b877b0cf9444e2f88618a223161c32b86890f25046e08d811903d9117e32a845ea20f0f041524005800a000c883510f8a9e117a424c88d10914436462884c90831ee4420510b918a2012884c843109d21b639b86188f831f0443648a5800a00042d783ec8f7b1ef445248438f7a210a883c5f10811441642888b910d5440e30c9101909a231445550ff879e0f8a404c8b9101143f608f8148a1f705640ae801ea1f3056c0ab801e982b19e42cf867a968b016c1124b41823a0b9a35bc06f00e2007a358c6b70aee1ac2191c323066e0c841998b4486472d0460a832316a52d06193833b168129de53b8a71a1f20cf41938a70a1f329dc60a8325150d29de19b8321066a29da795c27b04f209a47954aaf89ea13cc2738aaea1ef198432f905ea1eb0474879c68d05cd43c600b857f044d43b618a834ca1d315f416e8226927724ec87690e8a1cf439c17d82ef201943be79782f71e9d43b618082ef202543ae3bf877704aa0dd249dc2fb21d523c63bf8777030a0dca471c8e312760ad447850e9a1d243ae18382f3201143a680082f7206d242e19a83371215439e80282f32061238e15b82cd11c532d6029805703d932ae65584f309d232a2655ccb509ce32aa872c03d0291438e1e384b707b53ae60138031005a3ae2870c2030789) (ReplayFast.packedGroup 6 0x49963cc8558a4c7093c3bb877b06ea077491e5261849e48f492fc78306e90d760bd871d06b949762ff825ea4b716a487f4f2784f23c9a92cc8b71055495e2ad920b02e522b63de88aca4ab200c41f525380e202d40835251878a486c0b9524f81a2113a926c7310a4d492e3158586a49302d4055801ea47748ec27152478c6219da922c21114ed49063959240a4870354085524183120b841bb523f81ae48f61279106a47745441bb52398fd61f840b748d38fde234a91bc265052948d606b91b2a467013c111511d8c92036488e81090856443a918c5b7044548be0a98172a45b1c6c28c522b881a117a914c1370339489e0fb8558a44b035c8835223a2f6067a910c0d723fd487e8b78558a43b16842f2521b8fc620ba28bc17d0e36123428b521981ae093c8ffc64b220d478e32a9106a39b16dc8e951ad8b4616d42f251998906158a8cac7c11075462645b88d4a30722dc44847f787ba20f43fb517d913a223a025c04b009a07b23e1c7c30fed45de0e788a0a2bb1e642ab51598c621efa895c81f06b5438e094869705d14386005801502913f1e45b874299571f840b948df878247fa46ec03d22b10b7e1df82de91b7150489548d9a3d632aa46bc1f722f923367d591e291971e7c8cc414b8662052a463c33122ed231615d8fc68e3f150c38f48bf805246b2391c72322b922e61e091cc916b0b2c8c44899876a46521f0c3c707c122361e39182821b17dc08647b98b221ee2205c3cb081515662a0855887d30f241f443ef87920fba189c3b9062510261e58408861f0ee4187430d87720c3214ec3bb0539222e1da90e0878b0ed41e243dd878e0f72419c03321c50f661e383d8892b0f3424a43eb87920faa1f6c3c907d912461e68490892f0f3424b4493879a124a28ac5430a2914662a18518889b151c22647f590661fd2418c83310612076419881c8fcb20cc3f241cf9132073a439c89910e51fb644c87ec904f226444547e391321f8a004c8270011204e41388129007209c40147db904e1f6a3e8c8270fa11f0e44687c2910b22344424863911a218a3ecc88d0fb1216645a8858901b22d44064871917e21c240ac8bf102921e645f8878916f23344654887919a221a437c8cd10dd20864668820913b235c44e47c791ae1f1a43bc8d710ed215e46b8856903f235c40f481791ae205a459c8b3116d220e459888290bf22e442f485191722142408c8b910211f5e45c87d69103231c440485d918e2172407c8c7101d1fe646287f88f6f23143db4867918a219a3bac8dd0ee9235646c87749143237c3ba489f91b61dd244ec8d50ee915c644f85708ff322742b847f7914215c20e7c7f7039d1fd63fc81ce8fe31fd40e747c78fe2073a004c7c700111f0e3e180088f771eec00447b78f6e00223f4c1f70a82156444888cd0fd205ec0ce88cb0e3a1cf444788d7103e0be41ad4359876e0d621adc3b706b50d761db835c8a2f150c28b44cb8a8a132a266c5450999113e2a3844e880f0f2c2034405879610122abc5410aad154e2a085528aab15042aa50eb840643aa1f1c3cf07c547261de91c8a3b30f548ec51818b8246028d1c5f72345129e34b84a6a2630f1c898516b876e45aa90bc5a321fd118e2a78462882f0f4c20b445d8a9e117222dc54f08b511862a78460893f0f5424f4377877a0dda1b8c3bd06e10dbe1de836e89430f5425043fb87a20fea271c54d09c513862a684e089bf153426f431d877e0c721fec3d107f90fe61e883f887eb0f441fa43f787a20fda252c3d50949136e2a684da89bb153426e45278a96149a8fec3d123f947461ea91d0a25b15348965149877e452290ac5a10d5d484e325867aa42302ec8cb520f8216014c111520d82de482e44987e1917e1f82152c21f044a16ec15247f38fe6073a904c57d0d5d21ee44c887a903322fc40c520780a607b2902c64b0ce9480e0c281c0a40316fc2db870aa3ff1e4c15181eca3fb016c2e083fca3f7037c06d801e87bf0f1c1ef51f78afe005c11150eb8a821e9c2ab509f831a43aa7e3c2bd057e27d27d5cfc7095612e425a8faa9f8f3f1c25984af1f593f1e7e384bb213d47168fb91c523f3290c1958b42a38b0cfc8e251f794fa303c1978b4a89470f5425151f581a607b28f9c59f0bc947c63cf84f323ca47be0fb889b033a1fbe41987ee8e3f05fc38f848d0a2d156e2a0855a87c700ec1f151ed8b6e17928f5c4f709e613a455551e98c8e19142c351e7912622f645f88bca3cb15040fb85568bc316dc2f051e39f62429425690a089471a5c25151e18f5618bc3b251df8a9a2d148e986cd09c147766bb8e9b096238d2251c1290945476e1e986090b0d0dce1de837299572abc655848d195d476608f84a4a3af473c8e951d58a9a152428551d3809e08928e8c54b0a9a127a8e7c5bf0b761e4a8e6c24f06e1472e1ea811f094547263938372a2bb1eac8ae51c787aa128a8e2ca73065229f28e1c5af0092172c03491c1914e1f3e44687cea37f00e403c51bd87a216d41fc508fa11e4254222909ca37716dc1104375877a0dd28dcc3bd0e4e0dd28dbc609012e098a8dac7950d421cf28d9c205017204228d8c58f0b95193e329864f0b0d1406263850087b70f1c1ed424d810609328a2c275228946be27884ef191546b62c783dea3572fe461f82b5140d3af607880f31d79)) (q (ReplayFast.packedGroup 6 0x376c6e4857d23621b4c8d04cc79bf6331a04fc3bd0756099c1d681951bf6342469f80ed0106027a6fdc3bf07821ad42be8df7844e37be0058015028d36fe01a93891c0237bc6df935d1bf6394466b936d07be12a435a868b1bed394611e93388697366401a93891ca23abc6f185af069608f4681804924da0f726ccc229077e08bc1a48dda84db4eb49c48db9274e36cc1368229046a4ce4667426d84da00d49dc820e84db0ef4133925d1af209b49a08d98a7731ff43de91b10da64d529dbc035275a4e2434d82f7060236546d18db3069608a49d988010ffa20f43de83df0d4646c29d9c20f0f72099c92e8d7886970efc1a553afa75a4e241df83c105ee00d46d18db5275e087c11493b3276b09ec107539585ee36729c7c7fd0f7a46c29c6c3bd077e0f0410f8221002a4e529b4d389077a0efc1e093a726d24eb46da8035271e15ec9d7821f04524ecc107826704e24e329d9c2290b5e4ec63fe87bd22a54ebe9c7857b006a0ef41e08013009e09946678d79046a4e74138820ea71f00d41de83bf0782088411382290026013c667939d041e099c138938ea75b0ef41df83c127570b94171857d275300541135369877a0efc71893691b394e9e1de83bf1b464da472853a584ca0a4a9d1c08f04c94e8604180a0a73f1ef42e4539d900220f4446536d804e16bc024883f106e1f4440187bd00ce083c16285c89a6f0ef4107913905ea0bcc1338d371ade4db4702539b877a0f049ccc609012e0992936c3bf107e20dc3e887bd00d2172c19e86d3069a378a40dd26d10354e5e11393958afa0baa3e5c7cb041d4e4e2a380d1039d4e464cd832d13394e3e12e8d78a71b097c6bc538b8dae2a5a9c4c3bf07824e1e2e0805b044d4e162bd8013044d4e0e2d783e8a70301441fd537f810a02929bec55d0a1144d60289134a6f7206c3f1816ea6f31a2c356537782521a5c17553758aba144230ad1550c294dce9b080a0a6a70ef41e09352a6e32ea41958b90a4bb0ef41e0925ca6df1214084536d83720ea29b5c58b22cd4da634682e4a6cf020c0525365837605129b1c019028d4d863eb87fea6bf010492d535d877e1bfc1a6535b8b421aca9acc801107a0f729abc1bb21c94d563ae86b0a6a7023c12e53518b5e01241f751b18b5e46c29a7c4cf23954d362da83faa6971a1408b8494a693047c0a353478072496a99dc3bd0c32029439a819507590d2e99d834aa68b010487f53438b520f8a9a0c75f07554cfe2d183e2a67b1a2c8ec533b8efe0efc3c583490e154ce61df83c1266f013c10f531989e24c6299ac39111314cce1db871d11394b360ea81dd25994cc61c2839118494cbe40b8828a65b4cb49978c6508d6280a997c46d08ce27ea996ca0518ce11a4644532b806a0f6492a820ea65315f41fc849d09c54c9e3d785dd0ce949d634a9274a64b3e2c1849052a563007c8fd92b0a647441c12982150b0d4c8610484870f66158a98fc1db0a4d1136068844ca63b1de43c38674a5831e64960531b8f621c328dcc0d301aa007a1aec3a323710c4e35f8155062509261cf824906b94c660a986bb09954c5e40c8822a62b08b47765313a3061d0a772c22d045e3b9240ec81d113545b6047916c98d331a4647531188ce2c42987c4e509f213b426d8a8ea44707dc0be92230aad4bde19892f6a61b11e41fc530b86624c260a886bd06254c1e13c8f3e9ed709e47b55305952646be8d78c7aa5e34bc454b4f6784f609e47b353038c221d0a980c15f09c5495e0fe9256a5ff07f40b952fd89da13bc54b52fb8d761b8297cc15102a62e2a97bc15125d9049e093812303d94bd601d8078a5e713d463a52f189e62a32977c00d002601e2976c79f03fa13e492b52eb83f60e443cd833507894ba61de818503d94b9e0c28374a5cb1ddc395872f182a161a971c9f708d2310a634c46718d14b8632a80e308c14af60aa92bca5bf4b1c49d52dd811e4b6e2ff8260a5b30984049808f02114b5e503846918d14a1e1d3863901860a623f8c18523911f9e34686b28bd305f48cd45e78bce15cc2f440eb830a4a1a074c17b076e07cc075819901d203b43f887e102d503ae3f587e70fc21f1c075816aa5ab181c13152d3833a4b460e4816aa59f04d40f8819c8e7f1c6c39f5239a472068a44ac03900e9216642c8894a59b030c0e052cb85b245aa964c2d906b54b0e0fe92c2a58f047417152c582be1382961c4f52583155c95fd1830e792ff606580c917f94af635f8310a36f117c8db91e2a577223c2ac52b991a6067a95bc7e10fe14ad6469873ca56700f406252b184a2441a957c5c100b60fea8f1c0e323c54ab605087db107d4aae2198298a5531ef441b52a7812e098293bc3bd24ed4a968c18556a547077408552a18c5e19e293ec1f709ea04dc93e91e4a53f04740a3529d8aea1604359528b84aa4a2a94dc63105314a6644388908f87045c3e152978fda20ba94ad25507bd45663d99158a5271eac31787bea5231e0c91e528f90ee223c2ad528d84364a2e16d801ea51306040c186b6a50f093c8dc5285816645fa941c1810306007a940c0bd053149fe2ad927da41605d293dc7db116149e63648792889b190c22652778e560dcc93ac6910f2549ce2e592718f7a1ff2937c82f24db225c2ad5261830a4982935c02f014949a63978374a4cf093c91e81dd2371) (ReplayFast.packedGroup 6 0x1ab2135c3df232a125208ac59f2709039e2f986190716468a04fd3ad013e0ecc666826b01ce0ffc2c88d111b3a10dc9d79368813f0ecc08a8027199a039c1ff8591013e4eb46da8d9d273a1f0e142820e813f027c1d9cccd085a09aa08ad3ad199e333407383ff0b220ecc08a8d9d07ba20fc401820f0f724ecc13d87c2822b0ecc0738ccd04d60ffc2c88115085e10641078db51b4e1ffc32e85f110090ece666826b01ce00d40168d9d08623442135c26b04ce38040738cd704d209aa04fc3ff0b22365404f426b81ce09ac1ff859119860ecc013820f0ff620043fe88410f9e1ef423543b38766039c1ff85911b2a336c018802d19c2027c9d6843d1a21338607383bf078236d467e8d6f009e36fc2be822699b70ffc6618591041e1ff43de87f49987039c9c48cc288d716bc02485c900ce11ac1f64ccf81ce0ef41df83c10af616041138015009e0bac66747c381ce0ef41df83c11b6a363c67e8265009e00649cb43b381ce33343e1939b04f60ecc66d85f319ad336e1ff80e7271222b46614cd7a75a35e23e1c0e727121f0c661d3ad1b4532fe89e86168f87039c1ff83b304f622b42f893ad1b4d0ece073826ba75a36a2073c0e708760ecc66183ff0b224e243e18ccd041e32fc3ff915504d617cc2f88d85273638da666c22f07fd32fe1ff85af0f860ecc66185912762083a43ec5af1087196c2e447c38f864e2472483b301ce330c1ff8591045e083c3fe87bd0fea10b474047f58b5e34523e1c43901cd0ece073811587ae33da073cce101ce099c700827904d2343a073cce119860ffc2c8938907661f0c02e8235041e1fec40087fd10821f3c41e87bd111a32fc7058d1d278a0f242d7834b276e0fbc03385cb03f2054c3db80e7022a045c3fa887d26311f0e6708cc307fe16441de83bf07821f0c1078ce7045208cc179821f04424ce44218cd7002615ec66d826507ba333441f88390be6020c3ed915526751f0e6708cc307fe1644400883d07ba1ffc8aa88010fb234749db80a101e21f0c2198e1699c3330c1ff8591271233846768e0b0b5e340c66d93390452083c3ff87fd22aa1ef43e184371c2e345633085c89a070ffc9c48e0b0b5e164411a8049041e1fec40087fd10821f3c3de83ed00ce172423593bc99db338466183ff0b220d841ff859126b1339e1ff85911b2a083c114809f267233f2670cce11ca20bbc6bd4ce1998636041338e0107fe16449c483dd106a44346818ce1199a09c467e842b086e339c67680890bee11142044d03907e200c1338e0119860ffc2c88d95271208d49b68d85013e09c469b4cf784f63522661c027006a008417782f71986336c92d8d02998739446e18d43268e378a421ccc31ca234523e1c3ff0b2238ac8b385f30be238421ffcd9507fe39446ed82ef1c610ffe6ca87c307fe10fc75443ff9b2a0ffc13382711b650ffe6ca8cf70f8634c41ff8e25111a20fc401802727a10ffe6ca91090f8634c49c48e4519ee012401383d70862109473d8e63088a0ffc6c6808904e2210c20443ff8f86380405e83fe90870efc1e08855109e200c421820f07da08a42d682209a6336546fd8597087a3aa23e1cd9519ee34c43e18ea91ad2159c6cc4d699b2a34c474787c31d5233dc6b485eb1d5e36342fb8e630846027a757ce8f004e0ef41e0826500fe08b40769373041d3a3e6ca826704de36ce7008d8c9b3336549c48e45009215946fd842f084639ec7318445010a4f041f64d699b2a1f0c7548d3119ee009c6b4820f046236626b4cd95271239143fd8801221a20f44468e25085e108c73d8e63088a021420447c39b2a34c467b80270b2e0a149e78e63010a1f0c40087d9107a22bc73d842d07ba38923e1cd9522120a142cb93891c8a012401383c903ca0efc3c583c1041e08a41188221271a376c2be85ad1b660bdc17a8eaf1ad24d7427091cb1d1e1a143e153cf9b2a34c4142859719ee009c9cd8d8d279e4f46116820ea79f020c40087d9279b03b405051098be617c46c6939b1cc522962228005221222921ffcd951c4a0ffc2128e6294170aac1608be887ff1e3c9c481e907fe118c3bf8d950c1a19d47128e4519ee10c473d865f088a03cc505426b8b16197430b826704d609fc7008d0ea797197413f8616a79316bc2e453c7809e2252456c58b0b5e196c2e488ad0c2d1f4e3e9910d08114f1666d80491c154f0e33d81090cc203c450553c1a21210229dfc2b91bef0b345f04d959bee0efc1e091bb047e350a6a4c2671c0209e41348d811a1e10f46c74d43a75a350c6a482f51b29350e17f8d42a77b10d470b4df7877e0f042db8df6a777303c1988c3e9b03099c1348e011b014ee637d85de9a870bbc9d68d42a76f020c0428e119b024e6c70853a780520f7c8c28066a72b4d6410753858cda177a6bdc26704d238046bd53418da629da936c33106862e12136c04904d938c69d68db29c030ef41df83c104be4e1412e4dfb8b2216747124de9964a0ad45944dc98f7a171a6dfc3bd077e04741754d5182a64bec69fd11f02dd34262d2875d0d59331e28d849e86970124034426d81da019a04fd3ad013e36749ca82f305ea38c46f48d510b4a1d7c6fd409fa7120ef41df83c1006a4edc13682f305ea0bbc6cc834b0b4a1d746df83ab04ce0a2c147820f10021ff43ec87bd013e331c0278e51044e))) (q (q (ReplayFast.packedGroup 6 0x8ec44692a910852c2e052878d0efa15242a6854b0a9e31fc5858c6118f231ec3cf817d11ae11943398cfa9a8317c43fc4c67866a28860b78a1ba4360f1250ac54d0a9e16bc88445c78c5a0ec2052c02d019e1644052854b0a9e09e41b088010fb220f42e385fd083a108c20b83dd00fe35bc70d45c7819e0d843ff915504f216440528a9b0b8e35046b985f322cd171e3c6877d0cea033c6fd842106c2200441e802d0b22106c1ee8a151c3d02960678c670b2200b470a827906c220043ec883d014a39ac04280a101e23a1421683dd1c5d02960678591005a09e41b087fd0f7a08bc32e80a51d26286c73885c70dae2882052c5f1010a02926edc5490a96376a70ac439005a033c2c88dfb06c2200441e8e1507ba396470f518d907e200c1b05153823a05021b0c02d0b2209e41b0513da4e6083a72cc433142b026c0f581d91c36042433080f10a9a152c50a4e158efa1e34219867a8d4f1a9c30885ce99d7162c7458e2922c2111430cc8ab221a343a052c5490a9620043ff87d922aa029430c81950e6a14f250dc0cf1bf63974400883d143633ac01c8e5924b6385272cc3cd234a12a4510c6131cc1286e3fe87bd100220f4749858b046a210c72c842d111a385250aca151442123450d51338b2244ca89ac591041d44268fe8e4c946f06f42a4854b146d440e2ff82629d5f1a3466b4c679aba3abc6338d61088a358404d80cf0f1a07ac3be81d90a9e4f0a633cc671aaa00bc067858f07ba20e48aa84331ae617c49e54c67885a033c3c6877d0a9e358422284391ae619cc32d8c669d5f153c2a68eae9d6715342a785af1d5f47f46ac4ead801e43fa74ec5490a9a322c97e8c7e9d2715342a785af23fa38ea740c54d0a9e16bc8fe8e0e9cff01242d7858f0a92153c6c280e5274d390e2a6854f23fa390a733c2350695391601c823d1c6138a62a6854f23fa3952712c5a721fd38462a68c6c9c0717fc31d4ddd8d1a370e08e82e89b670c5487a4d6d8d1a451a67dc5490a9a2a7e63d846718f9033e6d98d6d1c5216a454f8db31ada38a42d480cf1b863a740b283e319f5370e6b68e291b66033c2a4854d2686142c67d86ff02c637726b6cdb30a92152c7088e451ada389470187611b8538966d98e0b1d2638442548e9d0a92153428586ff05f63772708c0cf0a9215342848c6d18e213bc74e4db39d660c246b68eb3028a06f47574d35837a051255ec315069d2ae69068556956721341f04ab180a24632554c6ff23a92a862a6854f1b652a7e9a28d6c9537152c2a78a39812e182420b4a378ec214f24d4c68d05d123666348c8a819f033c74e86138a92153428440cf8c2638943c484e50efa23643888e11146e184c4d480ce946f15242a58ab109ce2a824d4c31f0d3615242468aa31b7e29fa309c4e50efa1e2488487091ada23646fd8e92819f26a43c6877d0a9e28e46b680cf0a76184c232867315362a7c09e8a36953f1524549846715292a6e2a4854f15462a6c2338aa48c2728e46b689a91d5a39fc20d8435085a399c69a8e290be200ac2ca8e4507be20fc41c87db22aa444c30982c51d01033e51c8d6d13522aa40678e451cfe10b471440cf8a922ae42a78a9f0f1a1df423284670ce62af2066c0cd019e1eda51cce110a9637ec74991351566123455448d99c2215242a6854b0a163a7446c9102935328e44d491358a76051251cca391ad944267598e110efa15243c48e9d0e1212e4881caa709da2a8a51cc439087e38a469a89a90a761d8c7228e03032e28e24d4c4331cfe10fc0f5854903b2153c54f8ab908d204244d44ec5a4b21cea757c3071c053aa62a6854b1bc53a3e02081469d0309fc6a14e7b8c5a19d2731c4fd110220da728c4850cf5392637391e70aa5391625d84b11d6638967058e929c2315345474dbf84061e9c38d8391266a36a692c873c8f97008c07682790f9601b2691c6d30a92153427c91ae998b15342a78d350b1e36fc6978e111c4a38ac6d4803507be20fc401820f1a46331471bc0391c63013c03c4d239a6a1b7468b823d107e200c1078d350a9a153c662ccc523fa36d46914da99b7e34bc7088e2b1c4a34d42c78da89c5712a46fd8d2a9c4b08bc69a4da99b52229c41e83d89c23343470883091a7938466868d351b7e34bc25b8e110da600cc2c783df106e1ef41178da89c2f0c541a44e119a1a384468d91a10d1a0bd46894e11860a34326fdc54d0a9637ea6dfcdbf1a69382e34591d09bf7047c2504de387aa129a6dfc22f1b7d376e3b18dc3837a14f26dfc0350b1e0f7441b87bd1b5215242a686d30a1d36d641b87bd107e1f442d780490b920b140334db380a20fda6d4c54d0a9e46c46d3d1fd1a45368e2c7822f265536763cc87429b331cc40c883749b2b150434f88cb1b1f479c3704b09a6222c226c6c7af0e2136162c784890cb20f646c0d2a90b9135ee11c91529af316dc6814d6f81e202826b4c2f706123b126a4c58b10fa49c41074d43810a028269bc7050f2534c62888d1d0f5e1e4a0c3c1870a4d347628886c50a11343e0428d0e9a2316bc02483ec9a1f17c42044d03862a089267ec5af0b9533de18a82e699db1b449804ce7810a17c4881840887b700d41ed4ce18dfe467a66dd3931141335e3ae8ccf8b4a1ad2666c5f30c31330e37f86b0900b20c446143ff806e44d21d9c5750b02) (ReplayFast.packedGroup 6 0xcc1ef88370f7a15b417a8d151b59033630980cd05ea36c2066c0cd009e123c09986130476163c01983df106e1ef441a910b0a96153c34682ff060a37646ff823d09420c5468186d3043e0b9c172857b23620a6c00c835f082e08346c5810d1cc11a0623580cd091e04cc11d858f00660f7c41b87bd07ca15243c482f50d023aa42648849a61e2a4a340c56d0a92153c50a822f1a2603f46c24515809e01d2235c48f0266163c01983df106e1ef4235856d045e1722235c46b0c26198432e8e7908663a82264c22f236111ae09985490a9a044663684ef18e1033670580cd0476123c099858f00660f7c41b87bd107e1f4441a8867108215242a6846b02ca33cc2638113022231ea235c841006604cc2c78613047633d411c8e7f08d639e21f3c68d19ed04460fe83e50ada14fc3c4930f02ca13bc2e28cf319760fa424a863f08ce1e8c3408683113a4aea066c6130476170c24781330b1e00cc1ef883f0fa21f7441a877d0a9215343c4854b0a9e2a3c5488a8b1526382c066810f022604447468daf25fa1a3467b8710819b0f9c1e4813f019a1edc0fb817d080213247338cf4899314fc26484c7198244a428a448f8c2608ec2a68e231092123c66f8165151e131c7058e1e891f123c424c6131c4608ec2e18cfb1ae637ec70f84c71c5e388c3c6877d0a9215342e186750cba32b455684f519411ee634686ae8c330a146a444bd846a3402253c8370f7a21f2250c23d1579123e3c881eb06120c1417f82f5091e38246f38dbd009e08f418a8d030afa3a02247c2f505fe0c149a18ded1b8e368411e868d091d0d76127835c891f1e340f5804f062a087c172840386be441a099c1330806382c18282ff091e387c6e384ad1552388a247ce0b096e12c47468df919c23752201c13308060c2471a4403826604b42a6854b097647741ea84a707df0bd46de4133847604cc2bb91d10b52169c21d8421085a0fbc259840282670f8c09944039ce234f475b828519d50fbe2c88d2b1cba39d474b84450c32458a099c23b0a9a152c21d84a1026633cc256861319e904ce0968eb908420f5c02483c90ada164411a813b0696470c3e487d10da621044548d1107de172427486bb0f3a0c2418282ff02661b843db88c110e612f424787f9080639c48cf8df289433ab4250456f9092200211dc23b1c5222cc672856d0b861ee42b782f7061233148b347b9804e16446bd827b1152200c899456f8a9a153c884423b8b861e343be856f047635cc33a854d0a9e47f4726865d18e515be17f8dcd155222cc67282ff1b9a15342a78e4302ca0bd48b383050d1a47f46d988b319ca009c11a85910ade0c543e5857b05ca369c6b7835506be38ec6c387b904d246448d1423b8b8602946d38cfb0b2222cc672856d0a9a153c6fd8e4123fa3acc7498e0f095235cc7218e4d1552373421a823b1c7d3a4e2e180a51b4e33ec6fd8e410a9e15348fe8e931d6738a4257843b1c1d3a3e00590fe9b6715342a791ca942b00d42c885c3014a0d8425b929491672a844598df10b8628546d9830519f536ce17982fb22ce36cc6e648b38b8628544598a3719f522ce02788b30afa1e440f582f505fe459c6e68315047a3a06172835f054906e60dc92b2942b38a41848a14956312ec1ef4a15916615f42e18cfb05ee0c048b38dcd062a2d02459ca1522ce4aa46e68ab10b8622cc17d80a519f637c43898da6942b28541778dcc942b0bd42e18e4519f515b62e185af0ada339450a8cfb1d02459c1778e451b993a062d685af0ada33945588a1525524bd46e64a158b5e15b467285ad11670bd417f9167255237322b6c2350b5e15b48b39301235e15942e182f505ee029467d8e8f1c52369c50a8e9311663a02749c03d24b522ce13d932a8adb4c0427285af0efa1e242e1856d1b9a1c440b48eb28d4f0054173456da60213942d7877d0f12170c2b681650d4e38a4384938a8d4f15b434683050b5e16b4749856f8f1a07ac6f8831505ce0b9400a835f220e089a2b6c5af0b8633ec747856d1b6638a22b6c5c3004e28542d780a51b4e4c048d7856f0dae15b445f91a08adb15942b6883f107620dc40188b30f7a1a9c10753018b5e16b42e193011c524c440528cfb1b4e00f417b830722ce04740a081b91d2637c2988c5af26020c2471451678a9a153c8b353018b5e390c55485af0a9a153c6e6930123fa4bd2980c5af05fe373297ac5af0b86029467d8da705de0bec6d287131be14aa611e804f1a05472e8fe8df0a35f16bc8e58e291c1646bc72084a91d01472e2d785c3095612e47208dfb19f546be2d785c31c16390425680a50876369a8d0c43b1d01459e8fe8da49d671b7454b4e418a9a153c8fe8e4099cb15342a791fd19c93a4e2a6854f07e937362a6854f23fa3732747ccc51ae6033c2d78e29019e16bc2a6854f23fa0bdc6d24da78a9a153c6d34d21847a474a662ccfb023a3a1467d80a5198a3a3c6904e85823a4d5a735c08f04c1396672c82ef05f6366a72ccdc105e6365a6b9ccfb0b4a02946b9843f268a34826b9c0a5087e3312686c04f25e933ee05280cf1a1a3acc2c88cfb1ae610f46aa803507ba20dc3de84371a2a358270dc31505c934562c8822f1a29385601a83dc9adf152c2a78091082d33ee0528d0d019e210c21d8d549087164401a83dd107e200c11793b48477)) (q (ReplayFast.packedGroup 6 0x45ac46289c0a713156c44982f98fc2206445e8d0102de0be437053858f92019a9b9c65d21353f067e18fc0915322a46524fd1a19e19748684fc38cc2197c7e84fc19f8619747e0536d840a02ec8d853698f2a1a84370535d89f22f229acc6ff0b5532ae3cf81fd09f2156a5c8ccab17220c845d4534b866a2ca29a3cb9b066a294a972c577076206d4972533b84064982229c45300b60fe2997c65524b531a663489cca6572ee45cd82b7065a4c445bc532980924e9a991cbb906862e6a98cd30b265e0f12988c211170d4c3e7468b2aa60b120c8ba53038906499610485750ae645d493253018412466297ec36504c54a3e0fd928ea5eb28f4979c2c914a132ae193833717092e2e27281fb078a49844168b8b19554b9610291b09717054c0a88b8b0a0a2e3296ec135258b48342ad52c394a20b344cc52bb827605ba592d2bb056e0b2459252bb96520acc5bb52a982de4a560e48198a51f13e493051b1a36249fe0f18102a4cb042c06c8656a2df43ac8b7888aa4c31e9c937888aa38347040334f0197520b2459a48df8092458a0dac2a10f061e343bd878707560ec40c281b51e02237a5e2cbc50d422f0a92dcb7924730adc5cd51eb83e248e2780cf0106ed477605d83b0a3af0cf452851d182762b5a8e1c7d91a8546c62ba85730f1e3dac0818aaf01ae195a8d7c6ff0a21469607689cca3431af437240a78eca2eea051c0a70006028a8b1c02922c5464602891bca2d70b0415e8b50a2cf459c4e582c91369459e16582cd1651458e0339185111945868f3855aa267035c10280bb020544a61a28a50a23b447419b83351575447662c833d1509444e15a8b80a2131a8419b903696df0e6c6204b5396de0b0c5a94fe797360e445dd4f7d8542195a5cccf7d07220dec5cc4f7d972a0e145d54f7781ae08140854e798aee15d42b987831cf20c5417380150312089c15083749ed707440ee81029e0304841734ee5840a070275cc661176d3ace02883f89d5319546684d819b020f7274ec4790cad3a5e2298cd09cff15d42b98e7e9d27081408146a7862a1a9c6814e8d85922e6a740c2c7174d39fe15082230026098273cc78306e20dcc1508e75812a09826a8c4f11aa1399e32793229cc307f493f4e5d8f064b9216fc58505bd39362cb91628c3300b430c47cb845a1f2a721c02f07b934463ca8d109af7162c6bd4e418b3a4caa71fc27b1ed538ee3cb93029c5f1e649614e2b890a44723f4c3850fd138a699c91d69c4712d46c24ce18b623382424d1eb109104ce27681328f8700b43e14e1f805e0f7a70ac5952225383e2c591609be70eec9c94ded89f24bca6e9c3a124c1232e2a088ca918f1e7c46342758b3a3852125c27504953736013913281d70e8c0754db383ee49921e3c3c7234922fe1e388be91171e9c4454dad851a4b726d3c27704d23faa6d0c1d103ba04226cac27704d23f9a6c5c3ab076206141bb4d878b1e22322f9c22b1dc9092e04185f3049536162cc83de9ae700e40a34d6f8da24b12691c5a10df647b2689c5b10b661e4a688c4f31b29340635e831099eb023c045910690b3156442c844e99e71e1c3c1869923d133ae00a815926513396300841699c317e42cf858699bf090c03d4cd18b720fe2662c05503d932ee65d8cc181e603c47604cbb9e0203b47af4caf860a0bcc7bd4c97840a03540f64c69858a0b345cd4b0b96160bd4184902296173f1417b8f7895ff2bfc17b82f51f6d2bfe7bb830920352af655e902b06123df255ec2f705ea3f4a55bd27505d12abe2a780d903d928560fd816e932b0f442e08720920b24142c348b383ea07fc0fd899491531b4c982426b89da09aa43ec5410a8a32ba439c873027a04d453f4873946604ec57f4849955e2adc55784eb195d1fde32685868d031e0c88745c5811e098a264c7a90e1112f60bd83830f3e07dc2ab8893111e224445e881f22f21b9c8b582f90339129e1048487021112860be846a891f07dc0ce446b83ee067a135c79f25f504ce3cf81fd251e4c62066c23b0b86184c066826b08d634bc05281330f1a1df42a785c3084210e42168e611d4219cc2478e7888d709ac0668e0b04761e343be854f0b8611ac69580a5084210e421681331cba3a5c3398e75091f111432d8c9688d703342d493450b8608ec263854d19f604cc636426b88760336309823b079215b42e1848f0b1e03340528cfb1ae637ec250826b1a5e3a847468db1006a1a143fb85eb0be235bc730426b8942170c0668cfb1bf60294247858f047611ac6898d2b1c561a1408b84c7006a09aa235c4a10b86033467d8dfb0c2635cc24785c3014a33ec25e823b08d639142e1858f006a0f7441a883f106e219c3e887bd094e13247338cf319a2131c9a544c98da633ec27481bb161512f62c7823b0a921534691846b1c8a129c453883d006a0f7c27a84eb18f5129e2c7856d2362171432e84bc8943170c0668cfb1bf6184c11d8d73014a123c87a831508d71e242e1877d0e22163c2358d2f1d42376401a8233086a39e4253919288d711ac74e86dd086a345a235c78d0efa15242a6854f0b8619cc23586dd18fe322c63484c71ce911ae3c6877d0b8619cc2a68dd51bc2374c263865b18f90336247846b019a1284099858f00660f7c41b87bd04760f942648ea90a921e2442444a1819a1a0424781330b1e) (q (ReplayFast.packedGroup 6 0x162476b821305424fc46688fff004e3fd402491c127913b5e2ed831f1dae119461e8c8f251e4f5276bc5db063e49949e24e9d814e011c134827b030236d415082111fbe30f41958c1c9c47046c0b04db5a726011a0dac36903d9029e053804727d606040da85db1b6a4e4a608ce6124ae054409d8c109b6b09a413d82a11b6a4fb407f8f2a836b029c02381b5030136d632a826904f608a42c4823d04260a849f893ed236233447ff8ff5004e10c46da8d871fe106d69f29392814f011c16182ad04ee4fac0c085770aea15cc3bd87871c46176c388870b048a139434d86ab036a195c06c8e9d17ce082423e80a702113a7616182ad17da1e5c0fe8a1b1d3a460c2ad41b584d209ec13b82a104223cac0da8fec9d3b38ec5f64e23808e0b0c134827b03024e4c150821127763f7a5c5c4f9187d286e161846727ae1954619489f89ea13e45e14809a56e05ba023c047176d201e3cd916a8beb07ec09a838f143605c2053c0f500e201bc2bc85750ae61e3c3c68787014e195a229d21b02e1029e11380a70d6e43e418e810d824a07b2053c0d90219011e0238181047a029a1abcfc71055093635e81512241029e0c0804700ba1dec3c380a70bb61c4438586ab14a62e6c9a38bbb056e1e9487b839116f208445c540a7a7d6060402380e5045218f4053932b14a62e6c5dc93d903f60ed415b87a501fa2de422982a1042219745c393ef1bbe3cfc7ef86bd102e20641b08829113e1fec1e285f506ae442c12644538aea162482f8f3d0f8600b43fd880122161f641258d431fba412c15092a6821b02340488aaf272e1172053c1810482011e5db93eb01ca060411480a708ca114c18f810d236207bc10282091736294c56a8bb5056e1e945bc8655008e49f45d740478b122eb431e8027041e20043e78067008e012442c4453814e4fac0728181045216242b982450b8616842d185db08a62e6c9958bb9056e1e945bc8211170e201c9ca8ede900f009c10788010f9e20f4033806d0092052c81c8e23208d1a761c7916e8bef0adc5bf40a7a7d6060408392650b96029c12285a30bb608a42c4932b272a40ea2e5cbb508ce4cbc5d6457183220624252410d83024fac21a80a7821a176c2d09265063e1e0c3bd8bb517362ee49b68ad514a64a3c1bc8397014d043691c80e5045215d42b98f051d3a107c2b984530b120a842b8865d0b963b5c77e810d22161fec107803508623bd22e5c027041e1fec400910b0f9e019c0248ff3021a42b22b8c41f0b1224a47fb93f11df63c3c77f85f70b5e0434403910b10121ef43fd8571041e00d477b85a90b961a747884ff7804e083c3fd880122161f3c03380491fea04348574f0581ca2de411485890caa084c6688f050cba3fda782d0d51e0a42cc9fcc0271b9a01248a6511f89f21e7c0b9911f0dc14fa650593e8a7ef03cc50253f5802a01d29f9d38d18d14fc61508ed8a7df294c9858b869fef0a6c1148f030542009c7fb820f0ff6442c08690bf084a4e5484c53ed85423fe43308ffea72b00d49ca46158c2a1ffa9f5d38d27d331a45db53e584220d329b0cfcb05ea40929acc1f5072e22620c0c18127ca4bd69878bb696674e2c5928b3283874edc0e152b98412120c0844e49805a36649d040a3805a028c6ccd361041d35a63839358841b05f495c873e830306041068181276a2d7a0b5c13502d511ae6b48ed305ea3b720c0cb2b045623140c0930f174e02ec56d846b094314d45e8446b83ea026c7244181965623145db822d04560b245928ba508d6366406b85790ae61e3c3c68205015202cc0d481ed03024452235c2c9164a19545ce8467045e08ac2508bab017611ac5694e49872e226441787ed1c920682780c535076139fe38385e69c9304f45e04d9995a61e8c5cf927d25e912865928655173a119c3d187830ef61d9434d86ab173e3c042798e4888d70e746d9889122f2026c23584a102f62e8c5ca8e7f1b31070e9878b32834306840e181a2a7cf00c410741818f1e1e3487c81ed0302086c00f53e59cfe3caa0bac6e711821f8c0b8c175038a05c2969c13d23e145ee0f98db31d02224c44880ed0fc245e4969516783920672740cdb322f6068a4e8c4351f812316462916716663a044e84ea9a782016c75453e380020f72659ccb7157613bc65953e1987e0b0c64753df987a30741958a94a7bb0b0c16289f6a7b7062435b5391a7b60cf49c853db93c60c944d34c2398460cf41938a749847308c1928aba9417282c16182c5055a27529ecd0f720a2197482753b1868a2a125a9cb5305760afc62c52518906143a8b5c1fb24a123168b588c527614e4e9c993d785860ab45f053d5890632229e9c52f18714f166478a95191213e49e2538ba7160ab415f8b3aa76f4ed49db53cf98fa32242778a94a7970afc5a553c5991245bc61e53c383220dda9c5d38b16a20aa459f53c180b6088a9dec2bb16bd4ede5af82bb18794ed615f82c316954ece54a939da73a323a9d8c2c513754c663d081fb26314e369d6938ca75f0f1440286e4a75b0b1416189e8a74f1a8c09d84f71f9d4e7627c84f71945363e3508d8f0ab54e6e35e8d10a72f016426a83faa5e337b49785393987a0aa45fb52238f4e488a9c4c1fd2711282e50589f5055227629c4c4f90d7a05443cf9388a71b28141608c3ca7170aec1538be8a2d7) (ReplayFast.packedGroup 6 0x46663ca869f0dc131a61a18ba68b97172c3258bb691ef04dc2aa920b02d9172e2e5877b11ee13949808c6891ef294c2e58c6904121dec47b9198942b2e6c5dd8b8702a2285247bc5cb27e623da9fdc78f0f1a19f29f9c50517362ec429a81531776285619a8a14a7e30e449f6c39d15a54bd67e6865d1f9523de02392f50b9631a49f6820901ae1dec24192b90ac645d405688f71deb3bd428653ed8c96194c02392f50b9631a42ef820901ae1dec2418f3d257214dc2b19175015a02dc2868ef5003a243c4968143026e3f0277ac6550f0e193c67586b6979b2ee452984f7175d1afe0fd86be944304ec3518d3e90ef0c8477a47df82a207f419292dc8b97172c5da46bf826a0e3c51044cb8d7e05443c187870fbe1f8440b8877105a0c4426592eb05ae122c5e686a90d31172e52985cb09ea2eba9eac4df09b605741fc45cba7aa4fbc2e593eca7df0cd45cd53ed83fa1e8c5c38151258a04ec5d7537187aa0f4426d526da4da4dc29eac21125e94f2e1ea86970b0d4f165da846717594ef6995889f14a94cbe01b807890f31afc0aa87830f0e21e440c932ea7770b741b9520d89ea07f409b920d23c94bd632592f4a5f708bc82c413389ea054c09992fb09664b129d6c68b0e114e2e8258a55027a28ba9b6d0fb09c14cbe26592bd09160b5c34c532b89ee13cc52c46e78d161aca371c6e70ed21b8a5f5cbeb17d94c4e98982a925fd4c4e5f082ab13d12e0e4e982b517054c3e5bc82b513992dfe5bf89cea60718a495b52ff93ae0b045f04bc58d462f1297bc893112222f445b86e10eda46d279fc4e11e7e136a972c09304c14ade2428676a4cb3fec7358f66a3a3149c0ed84e2958f04ec563482184f620827fcc71b02fa37a639e88d303392fae5f5869f17c520861348ff88fe720843f94047a3a249940238de9008e192c15352a7872a0d0c44c4ff1917a22dc7f8528f86864a3a7f8c6a11fe14a9640c8310854f4a9415d82a717c14a9659d82a916953fee134827b1ff528565d7813b142a4baa6f4c5d91bd149f61c8916e86af1e5497583910d420d5a8ebc33723ad499693280470bb247446f45265808e192c91ccb2b17360abc5bc51d1a3a21214023520fa466483a76cc2691db127562ec89d4a43f07f4688869f0eda38ba8e8d1d1008e273432589e90552275a90dc137034147be21685aaa3a3011c32591d123dd2dee5ce82b516f547be5cd82b516f1474616082ab17c1293652682b514a12dfe5d282b516fd34fe69f86e09d0304d474051b189f244863cf855a9bd318a433b49d58c52120433b49c7a41a15524dacde9136a271c15d82a713a9271e4e582af138d26d66f489b5136e0aa44dc4de99bd20af48904de99bd20aac59d512185622de2889c135073a36cc44988910fc245e40b681c9091d3a061ce8e80a16707c43ca84f91b3b4a946ce50af845e435a856cdb3073a4c4a82fc13502762c62825c13523a1411e0fe855b112245e409a92c51cc2072407681989fef47bc2ac4ff59616198455e4ff18e761db43704f2384f209a47914c1182a21e7497b92ff0cc21f8c46091a0808f011c6088a0ba76e2eda151c2a31509011e608804715290a8e16089a4808f3fc460882a3008e3fd41608ff72096411c7f880470aea15cc32b8f0f1415412e2cf85a50f0e1dec38484e50e160c7c1a3805d191230743d3838d02a245aa7fbcff11fea0b041548c11008e3fdc5fb939d208f3f1c5024fff89ee31ca7fbcff51fe20b046088a05008e3fdc06b8f3d1fea30441518511191e0d0c11e81b09fef3fd47f882a918222fda7facc1118793fce1028aae9fe330445db4fdd872e45ba608cfdd058630449874fdd98224f2c9874c11a7e6304402385750ae63c3c32b8fc781ae3cf279fc15909493cf621f92b89e1f082406c847d087e0422608cf0f0586304450d8c3a98233c3c1618c3b05463c3c161805d008e167c2d2877b0f0e1e8c79e870b068e1c2418f84e5182229f279ec2c327263cf453e87a3058601745c5925702a208446074f3da48a4e4a787c5cb008e16942cf82a30ef61e1c787823d0e153c460a892569e1f2ee4151925b176a017452992f726210a8e7888f0f05464ef47878bb691af072446b4f119e1e0a8c9db8ba69e0708bc78147bb80ce1f143dd4f03845a3c0a787c2a3276e4c3a782c38d26753bf63d3921f11151fa63cf881a85470a8c9c680470b3e3b5c122831f04220a8c3f48efd0b4a1e1c3bd870909ca30f4219926526da2a5460e8c89162205441c681351116285690d8a148fd30a8c3f493ac903707f440d4e798f46156a3f4c0470b3e09141518ed7042218cc9728e79260618cc161865526da30ec6198afd184a31043d184670fd13bfe0f88afc85472edc1518c689dfb3b5c023859f1df7084477bc34d04890a8e5db82a30866011a5c0c38f159d0a8e76b80470b3e0a8c122831f0b4a1dec3c39265021608145c0870909ca2e6c5da85cb15aa3bd61c7933a97033b5c151810b03de49941088b9b176a294c5c385cb17721e9440dd30b09f2206a599d113174d2c96599938b164a2e9c1578b809daf4e4c74ed25b176d029e5288a4d056e296a023c0a7008e36d66508a94855b36d415682c314c536d654282a914d532861618a7c830313bc65040a7a7d636d474e80a7008e09a413d8277030208f432a80e50452))))) (q (q (q (ReplayFast.packedGroup 6 0x11c325814f02660eec5428ab505820aec4d28a4b0c96242451043bb925204ce09985350775206e1c9816f826e1282099c64b010e011c1dd881b02de04cc5108b5282df011c325808702de0eec40d8ad705760d0c7ff8adb0c9614dc510891f12ee249c4c84adb86862dc45b489270a6e2b2a56bc64b1879288610480d70ef6120c95c80ad22ea3bd42b1461189ee0cf451043bb82de053c3258c8882df05bc29a80870586053c61d416f810e0b0c0a7816f0a6e30ea0b7c047010e053c15f82c315b605bc06b864b27fe18445838c4d026e45341dd8ad68c23011c32593ff010e184416183b110e605141cd8fa282df31545808b4f18ae311c0f8839f09ee04dc34f8e3b119e23443f087ed033a07240b783310422304a56dc0470c964ffc04382c505864f7446289f9135618441cf83b1067a4f9481a4ad789063f0250dc79514352a2e13d82791e3d286e0f884f7026e1a7c2604a158e3646220a7c14f0c962a540a789299942021a265c4671515053e0a7864b191e053c04382c3187d053e04384cb1252192c60e814f187924a6108864b276e021a265c08714360b0c49484cb181d24a60438211276922260a98c3690f31a2c28893d49037192c9c680868fd709e479a45cb84f64c1a295c7830ef610fc3b2451784f609a47b744cb8f46206a17cd20d039204dc8f8414f866213e40fe879f029e0e34416888a829f054435e82f882672554161898e810f011c099814f15ae17743bd8787010e2dd426587110e162b6c2c2868d0d1614ac28b85088a57121c33b85371e7a10fc0a281dd03c6034c083812b0d6d145e2ee85ca8997294c26584e526422ed2265c5dd063e0d1c56d85cb175e132c99086ff0a2e07ec50a8b87176214e4295887915aa2ecc3f585e9871e17a228bcb85174221e429b85350a5222245698bab0a2e2e8a265d2f9174a2e345e381fb0276132c0b745cb8c8e19245da877b0f0e14149d693d4810f011c2e58133029e2b5c5ba8a530c8a192432389290aa217743c3877b0e2214245bd8baf09ca4fbc0434b7b8f0e085c8a4815f19a24f2c2714929975e24a45bcc4f514a524a6529831f068e2ebc043cb9b0bba021c232867724fa18b45dd40878f4e039411486490c7a07f45d68b7912522e1c0a8808695b7191c3228ada96eb172c1b84adb9256161a56bc5cb247104e63cc9408825f1d7c35a408789ea15042ad92c524ae223c0978139010d2b460fa838f07892b3610084690ab52ae60fa8397113220148cc413394a604cc5dc4371a61e2e6a099c1330a6e0dc2469c57d0b02195a44fc135071e12860f884a086e304cc29a83708943234c1e243718266128432386450b96011c3c191d70762051482586b1178a3e947ca8b99069a0dc49f8889e8943496c5d38adb18d22f0427b84a1124f04dc0fd83971132234e416882f0fc21fb48b3469d82fa1c6c0ce88d3236913060a886bd1a7d04ce5298133177106660e984de82672dd40998ba5033214ec56c419986861e840fd838f078a20bc3f687c7177e1afc0e4919a82672dd429d8132829f496c5db41338266475c0cc84c10f3e13e40fe85cb2096053c5c08151157113063cf84c115a506668eb84f90f3e496c2e58047124e1a74566819906f219143c1837123d20e3c4874acd89f245ba0ccc38f06f62b420a7d04b09f207f4072928f11161194416882f0fc222f43f6816f02e207240a7805d020e026c0cc8acd15ae0abc3518b7d0dc51a7634e8ada924f1e0c5d3892715a619148f4813527e60de41c1837117292dd65ba8bb496ef0c740ad822286e30b741b88e7506e52dd65ba926d09f20d343588bc516f52dd692d8b750266172c0238b7696f7144482e4b778f0619145bb8205178a1ac48eb864709f22dec1bc83ab030a2dfc5d5889f251e0b7423292d906ed2dfe90f8bae96f7493c5cc851121092dde5e286b109f2051482585111f9d2dd65d38bd117820d0c1c8921e96e71e64a014b3383c6042a526c1e30211227e498858690e3144427047bb890a041a099c9cd0b9621c444f8b7f24b62ccc3248b7b08d204cc3dd87e9056a2e12099d1d70b9604cc44fca4d133121c65c18ba88f771e7c40d8b7289832e7c3dd8b848267172c5bf889f2602172c92d8b330c922dec23480470c7a4d440998379249d04ce2e5925b1666192427c879f03fa18f48d88893111e21c445e885726a22dd415a80c9173e2e7409d86a30266113c5d083e519da122c2604b7596ea0dec5bb535183fa46c44478857112622f427c879f251e2ddc5cf8b9d019204ec3518133089e39843718dcd0ade4d42927c6450f060614973837304c20b74927489f8b96496c599864909f21e7c44f932b871e2e6a980cad3056a2b32927c01b23d1227e823846917591f1e3e38a5d113e2f2a3e3d32b277a2efa3ddc151241911363ca81f726010eee10493fb007a4ae2043c3bb10ae0344927844d0f8e012404387baa81b0e0499d525b8b96496aa05c17b0706466aa04c1fd09ea04ec55c5407840a036405d940588f20422a01c13527e550060fe8d10a7ff17e431d53fd8c0639aa8f3d1e70dc54c061ce9300a7e707c42ab889311221f848bc9167a2ce05ba980c6a125ef4bdc2ab48d591921cf2443c5450a2e1c6c44388d4a41714dc0a2514d8b62177a5bec027229a37323fbcb7d056e2e7a328c6510fed) (ReplayFast.packedGroup 6 0x1c4037805d0f0e30440a690b3063a0b5c650835701b20de41d091b308ca2f6a895caaf19412e765ce904b867a31a25f3c23d17d92f6e0fe9257251e46c40e48c41184a223c38e912a86af02e4102878305220d5c825414d829a1cfc232925686af06141b9928b12a60d5c4b24b9d86b22fb402e8133173a4a9c31c879d1ffe17d42264b9d973a2f6c5f392f497671e3c3c6812102190d661ac813323e22eca1acd40706b147d612a8098a0971e3c3c691d725fe47d21acd1f106b22bd45d981329cc306349ed4bb3852a180c6504af58412036423e810895771e941e2435997da017455d8359223a2bd49d98a95187a314c8b784bc95eb04cc8f88af186f20a621accfc106b20cf455d43599f822fb455d92a723e204cc97b92f906f20e8c825873f052a091c8eb80d3021207bc1ac8c4c897b17d45d943598f3a1e1c8b783590cc23ffc61284bd27a50d6602e8e610ab6495c578888f0392207c57a835905ae4c0611e831c95eb04d457a504b80ba1e3c3c6846501f2040482581ed052a4bfe04a91d6a5f30a6409952f795764a9c09991f1189a0a641bc92eda2de1132578caf1026a4e24580504b829a4bb46264abb97da01745ce8abb17b6412c88e8c59273a1e9c2fa504b97da2aec5ce805d17ce4bd48258c3ea5eb1e8c2fa8c3ea5b314440d852a7989a13e47e04be795762e745f38b8aa23f07f488f52a387f6117293fc7a10789403617990229edf403417b907c97db2fb48f881070cce17e47b7430d82a20c328f8c0bd02652c4e6498b131fba30fa659ccb324fe47c455a527f89f213c465651f189da2ab2578c13515e12c8e59191f0a4db036422e4af995f2309c1c18b0298a71e7c3d08c529eff0bdc7bf52658f424eba92dc78305120dcc8eb524fa0b6197482c52398b5e35ea812d2f505ea4092825c3372095453e013914ea1bb015c5a94fd19fa2198432f90dca43f080c0fb81fd146547c662d839d16052b9e7ff8ef515cd409e27b84f118d913a65468a8f09d22a5a812d0250cba409a8ebc60304c93bd67ff8b23073a3102573c8a91c5e3bd4573813522ad46d66b788a8a29b16848a65189801a48da8b3c2050172040a717c8a91c5e30ea8abc7a327e544260e9927ea0970cd455dd04b157536a63c1877b0eca36a41bc933b17053bd66488c3d1dea2a52859cc0f056e2f525edcbdb1609412e54382b714d93ffe6098afc9f8329f415b8a6497db04cc05e8bed0266041c14a86031edf11e46504f1f80b6334260cc15302a230624aac21705bd242e9b8936c91fb242c4aa833d11f93bd63cd889e9ceb1e8444f4afb86f60e3c1c88afa90e321c42874b3383a62cca438c78710e12b9e54b8ae7153138ee14a829907420992717ca9319162c3c63d87a11bdb054c35f48a990924bc44544da9986a29f49d38c3e994316ec32b4c6997ce30fa626cb831875053e0a78c5297072e0c6444c1396220adc5714c0198e60adc5f84bff817a041a0d1c38f15a24a5c0d14bed826602f43dd4beb97f20adc6474be7856e2fe25f2c59f22992f6e57682b716412ece5d98b1e978b1e3c3c1878d0ef6344c8a685750cad2ece15b8ae8889b2bf4620844d18752e8e1c78b1497430e448844af9871e0dec57c4b2396460adc577c38f07222bba591c38f07222c8a5a9c78f0f061e343bd8b52973b32dc62a82b7180d2e0e15b8bf4811b023404581ec84fb1e3c3c6827d25ca455a5c0c05507f12df6241810696f7180c1304b75812a07b25a9d1cf044d053e62d844d160504ce043814f026629f41548a6495cf113451a4ae583a24a8a0a7c14f010e04cc9c942ab98ea1a94649414f8556021c0a78a4d855230fa494c01d248247a240dcded19150aae155853b028a021c0a782a910e60aac32281330a6a293428892650ec609dc7cf439b89f22642155c087029e0aa46208087029e0aa415585370736206a155c08707360aac043814f0552206c1028a4d0c8a04cc24292d90d4224a2526c4f909ee311a499c4451865206e1d886b110e605143508fa485f30cc450d414f829e04cc17c8bf684ff04dc3cc84f527e5053e0998bf904fe04cc0a7853b15c5053e13f853502662fd404384f9029e0d0c1c9916e829f2f8c3cf8087067a053a13fc13304fe2fe239fc1d3149909fe13f8133010e1cfc29b852915de2b845728ae70f2a07ec1ca92a70d3e1c6c6d4473f8266206c39f8bfa903704cc5fa473f84fe0aac0998087008e1cfc1a18395243e2fc239fc4850c8a1e0c4998beb17c62b848f4820501764b646d08109020e034c39f8bdb25ce49041bb83790d6e0b74191921e8e7f1c741c48e2e84ff0aac099808704fe2d4c99084e50a521cfc5f68c050f420d0c40d473f83e21e541cf8b7517c62ffc953817d105e20ac3f688b70e7e067a5bac79503e204dc34f8adb1ff22f925a9cbe718122c1e6008adb86862c1a13fc13317f6021c0f8879f09f2155c44d8831254e22448bc839f17d62f8c859813704fe0682155c133010e2b6c15582a913d12c1e27b892695b74bfc04349c789ea271a56bc4f713f9288624c8cf2934b04d40f887950d4213024c8c4f718e124a604386b10a2209a47fe491f89f207f4484c6a10f3e4bda39fc27f0e7d0eee27c844c85f304cc9eb808684fb180c12f414f89f207f417c813723ca483413e8891039245e40cd4133810e)) (q (ReplayFast.packedGroup 6 0xeee19e83ba90b3438c676444d97ce19240a689ab089a29a40a68be70c9226ac2268be517aa30ec15a8b0715d111360a68be70c9226ac31e8859089a29bc53e8337056a38bc5188a67105e11a444b8db2889b18f40a68be70c9226ac42c84f9135e0cf422649af856a2bb4461c46917dd216690f8a6d118622ec5fe8135073a1e644d78c4325c63a0442c917b01da0f9453b911309ca13bc6b78c50935f1e641ce8135066a068c078917a935726ac4f98a251346289c4d78adb142526ae0d5921f133e26c44d589f9077627da4d8c9b30f4e0f14417889713622e0450449b1936228ac96b8db297ab315c15a8c0893d70e444f54b818f2a13e42ab44f189e237b2544c14d133d29be53782b515112c8e5f28a24829704cc5f3814b086a491a0d1c13503452c8686f855d21b12bb619b8aec960b080415a9261266a0dec5ef4aed84020ad4577926095af3e0c17a900093cf080c937820324c24cd41bd89e693d70e1461349e38c6a161a4f0c8b70e71269615a933b06f62f724cdc78f0f1a437490382269323091428ac0370a29230e58282b515d922ee60582b518b922ce5f68b8a8d7f1afc5918a6c8297230c11f814b042e176445d8787026637dc45948c397b622ee11f814b042e053462a85d90f0e04cc47488b3a3d202c406082de90e304a425246bf866e081e19e8a7c835706ac4fb833d133906ae19a8337134d052e0a6814b0356081c6038a7d077313dc61a4207856a2fb45908a648357281c56b899e8297052c29a81ab02962f9c324866514ee170c4388bd90f061dec0ff82b517ae0de43b2869b0dc6230444b90eb17e906ae0a58be70b86053429a8a770266030c4f4864911860de44f0414b840e06ac60385c3029629f2103ca770356301c09980c30b862f520d5c99117ce192453b814d026618f435f81ab13ba26744fc89eb07721af43ca89a50a8e4da44d588bb0a5a227438d89f083571dec099814d17ce19a432489910d7e191433285b10b861e343c390f1116602fc0578207198206fc0d5850d05264e8c92d90fb22a2138c5c092e8916726cc4598c1113351afe53b89f7134e278c51581510f361afc06189b093232f9c3248a770b8604cc77a887113222f666078bd91875264615a80c3132121c65f386490cd229dc11f814d17ca4b5c438904c9deb2f9c3248a770b8605340998ef501863c3c4d589dd133a26944fc4ef581863bd25cecbdb17393ffe15a8a648297303c620879502952c8627b8bf0933726749c88b21133530460fd8fff15ae28244ef8c111359412e2ce93949e3f00dc03a48718c923c7c86e88709fff0d0c19889dc9f831e6442c4c698d421a8c50c4bd98f3e468461988c1112e2b325eac2b515de2f525ebd26522de1af45eb499195c6264435e8bd71fba2f624f0cef522de278463489ae93670e441c789b2918719240998ef513d21e0c3d08f0f23c21a6c37188c11186225c41890eb15a226ba787cf0f141226b40fa8fdd24ca1af44f04f0f8722282277ac9f71362278c51292d710ed2f560ff82b524ca1af45ea4e2f856a07fc93f8a31072e29ba50dc9dd13f227b450d89aa9bef24d415a89529b5307c409a92a88fbf1e8c3ef4cc1840e158a65bca6519430ad453e4c7d829a281a5f3cc5518fa0ae45f34c7d98aa37dc5fb499183ea2642634c1f50d7a264262ac14d1739304635e839724c92e764f48b9d140929a654182b514d1301e61f8bed856a2fe25f2cc07056a3152536ca87056a29b25edd3bf17d92e7615b89d693230e3c932481ba5e2264440d4b218d7a4992444c889164218c40994b21973a09145ed837911122e7433b8465029a0c7c5904bdb82662f6c14c4b2191522c8471781f924c230fc57e879f208d2f6e4448b9d178b10d433b4b9d911219a4454850f029a2c8411f8b9d1dc603cc8264b219152281c4d689ff140627a40a9879f067a1afa589cbf5056a280a573cfbf0612434a444c133111222a459048c78cc2231a444cb1311122b9c454850f029a3f44454850f140a323c63e8c89162207e4660879f02a60cf496e4b1391122b9c45481330f1e1e0c3c6877b1a262f145f28299052a2f6c1d18b1297b74e648eb801301264a8a444c8a902662224590c639162522265908379013622a47ff8c4d17b604d48f5916f11112c865738b211152143c7e8814d140a2fb65fb8be7856a30f2590c8a90f061dec8a68765162731345ed8b131dea4bb218bc78f0f1a0a54122834d062e2c840f64ae782662f9c5f28639048a0c7c5734be797b62f9c23288a90a1e2b9c3b081451b512f9e21a92ab02652f6e825911c973b0cf4591c335187d263e3c1878723a105365f6814d131e04ca590c36525fd263e2428241248d132e2ec862b0ced12f60fa926486b31214220435789962a4a0a6c14d152a3f040a6c359029a17e47878ca0829f0e0c612414d97da0d642fc805d02660d5c9ce814f0172447425e8be7029a314c590820500e201bc3c7878d0f0e0c7465080d9155e4ba45d9818305be0ba20a6c205273a01743c78cb7131e316494487a7029a44aa590c14d189912f65f6806f16a5053e1ac81330c722fb41ab911d1642314c9ce805d1646053c25e916f029d2c861ab8bed164232dc9ce805d18b21e9c88e85f486af0d64099863917ce2e748258c69254e31343ce813301720d642fc860d17da) (q (ReplayFast.packedGroup 6 0xe7e11f91ec83e71bf48cf419f83e60e7c04e819e984f1c9c1bb4c118e361ce2605c7af0f7d30263cc86a50e3a4afc2a94c079bb2375c0f64c058b3e177a601c6c30d82161a4f1c62f264d188e31189e297fb350c8928d0e97ef1ecc33d4bed8f460804236855a96a31aa426444d9a296401a036c4d900b20fea035c6c509c10006036800100d517d619a85f4967f00fc90b49c18af61604252801507f126de4db8b3f13820ad45a84be78b7a1e4a5efcd130bbd2ce69988bde85570aac35186a118ed26de59c82cd056e26da59ccb39057226e25f2c04f003d2f7e620837b18612f762db85de97b715f42ef4bd98b6a177a5b7cfe7071a2dba5ebc92b003d01561fd8055221d2f560288076977f1e0c3bb8674977b1e0c3bb86789767175c2e88720972f174c2ec8720819b03340674b818f62158a5b5c5dd16d31ebc33d4b4d8b6a178a5a4c23f1cfd2cf611687c2964717c4561c27b26d52b065608acb056e2b0a583c5b127712a261e88a88960b2d1c562837f16952bbe1508a0e95db16547214a258c0628924f7c1bb13dd2ba63ce8c52955b1b2467547c38b2e1f0a3f8c5c1278109ce1d287f081cf09cc0734aa58b763aa24eac66513a92a262dc858694ff03f433b4a79801e005403c4a7594aa2efc2778bbc94af139c27a8a5694df03f414c49819302261c246897694db01446684a69919a3eac25b84a91f9106060c08ca2935f26bc5348bf7055e30f2534c2b305922f82507c04f141d299e2598f5294c70abc1648c0294c305f40bd8b489483035c08142218b7608820c0c181154a28fe2738aac830313d40c04a33a0b208e47714a3196962d841a18a429457292c52082b7147d289e2758b6a944b16ec7be4a23a78a2eda510cb29147a0d0c59a4a1d82a2271e0fb8137138d0d5e1ab8a9494372cf45a682b716d1284e7c28f95095e3e32508d25504e9283e2dd8222941b283425d84b120ad283682184b3207927c64f88ecb1d9e12bc76949f193e212ec2588f0893e33be42598ef093df00f487e49e7891a04dc7de49db98e6317c2338c7093ab16c44d9c59f0bc526c61598a62935f2cec5a582b716bd26ae40a81b0934b31ec2758a9291cf2d845ae84ed16b5230e5b08b5909e62d72460c2a116f522ee22a917290e31a5c43848b384f609e47b143879e56021a1bec37d15fa2e6c1c38c2486fb0df41c9837f172d0df656a837d15ed130619884c0911f0cb41a18a7489d313a48138c7509d631fa444c20303f62a4a43cd32314a5215e0fd81f514691f8e61d87e31879206e2c8826e902b4bc440d8a9290171384454480583f605b23f1c46718651ee640d92f11505041621f81048d7f103422e426f84de392234ec25101560a522f4c24f030a0e841ba444f849e0e8c149444d8f0606245d9837687cb02f495c43b98b4a1ee218bcee701da3d02185c79f1b1d091e3cf84ed22c209aa0d5c78f0f1a180c13292ff012607b20bacd0103920d6a0a6c69f09e64b020a5c14b0a6e04cc5f38631029614ec0d58cb702ea30ec0ba81ab17ce192418b814d02ea06ac0fc8be70c9218f48d88893111e22f442b833d27123104350826b1866032c22783e5181e227c61b417583560ad45fa81ab056a2f9c32488c3029a06ac0ba830a829b06ac0fc8be70c92053459192d7117622cc3cc855b113620c49758c3e835705344cf814d13d205345038a03029a06ac5f384f9048e119433b85c314120e6e350869d25d5091e0a681ab02ea091a185c1f92362226c41884f906862c12123c7a109f2279a0bac14b02660e842f4414b900a1afc0a58a6d089a202c1dc817b07063ffc54192d314fd052e40a833d0d7e091c5f38175026618bc35f8815029a082c405830b02960de41cd86490fc630ec3cf9047062f11a4619414b8266052c5f381750c5e19243238645029a1e0c3c391e1052e475c00d913b0b0e21e4444430b97ce052c09983170615205635f8133029605d45f3862f0c9219140a68b2325ae202c8c4881514ee085c66880751112227e2888d6e902b22cc4d28c3e90172f9c09981750c5e0e8c2f448058a6a05d23f1c39b1ce90c5e5f3814b029a04cc2ec829523ae024c89d83168d7f05d429a814d133e05340d58a07073627a43d0889f13590c2e315829882eb05d465b830a8d3b201437144f1900a4da2226ca33056a28c21dcca79056a2982185ca8902eb05d40a689ad048f2bf415a8ae282eb2f9c0998631048e1afc2f4837917ce13c42268247135e0ee4099830b0f2a120492385c30d4204d43718175118203b43f687e31b5117a6099814b053113c64d7830b048e0ad456d8bf0861726bc1238c4106860ad43d08aef15a220b441787e10fda301427b85f501da36a2123c9af03e22f9c3238645029a06ac4d882470f2a17a418588e70b0e1a8409a869d1aa227c44f7849914361ac44d58cf305ba0eb2185c9b103562b6c47581f1113220b440a8adb0f2a191c32285870d4204d4278830b0d3a0b5c50786b1144228422f4c44d13aa2f9a123c14d136206ac4d781f117ce1924323864513f223cc4ed8a0d0f4249fc068813509e220b44178829143a20543f6880b048e161c3588c6914320c2c2f482d71442288a4d5cc691355091e5f3814b026618f43158295048e0a724d8c9b3073a27e24d7cc3f17da31f245dc8bb145526ae0a286b11f49) (ReplayFast.packedGroup 6 0x71c0e6876b03c90ae60cc8d910a21079669f81370a6e2c320ccc07f0a86150423282b903321e1c0f2868b09be074c2b18c8083cb1e1c9b8864d00fe3cfc22a81e50b522a220f2c64900fe150c32885a50b42126420a846f1905066615c807f0a8614fc2a08465221e11840f283f10b4e135c30686810b4219cc6408cc10a6a11942a18a9118722c346418c87026e196c56d8d6b190a47640cc468187a63a922d3c3d30b523a9226bc427093338b474f84b7095235c48ec8e9487d30f4c2d285a68573119415c8fbc83cb30c4345868703ca137a15cc2b9081a0fa2237c65b1c4d0ae603f846505721a2c3c393710ca10fa603f85a90b420fa420a8e1308de389a20ac41519be399432d8c56882b443441a827487d301fc2d085a51cd2218c75542b98f0e3df426f84550d0101fe7a9852900fd062e0c5801e80ff151c2a08c651ea633c403f83e90a7e15042328c9f07aa31ec24c8c710ca23bc426b83f10e5a161c20a845f221e2fd40f480d90f26280c7f382b919113f9e29f85410e461ebc646869f19153bc6328845b08c210540f18c7f0b0d31ee2a2854118f5327e2a285411fce3d4c1f48ef10d4a327a340c1db03c61a042934fe79ea633c42328f7d1fce1e1c3c18455263e137a7f3c4651ea63f9c0f18fbc9fcf11946788f7d1ea6137c3c084571f7b1034887445783ba115c2934f7d89ba136c0f1878708c106665c086c503313dd694b83c49ea7345429a83e90a8631bc2a186a5190d3a96207858699e333c42a185411d4a3202787c45b08ba1e1c0f184e29dfb1c942934ea599e23a942a0852f19193bc62a285410a5e32c2752cea50d4a0fa2765c19124993a966788e758a8231c2678c529080e0fa428285350a8614a4678472d8e521cb42c34e498c92443a6f5c0d908c136462a185410a0a32026c1c5991c9134562a18541190133c66378c870d3e32122d9c5b30d92161a628c7ab0cf111be32d846e8007151c2a18002909f11c472f403f807e43fa2d3c5fd0b0d11c60178861109a0f72237c5470a82337c237885d109d01fe03f85a708e1219636287088b4f169c2d184650cee19842a18541191214a4641447180fe0fa42d1847110b7150c2a085310a6e3202238c309028a35aa03fc07f08e2216c2138e1290b7167c4318e2688e301fc2a385411c5a11c4432885b18a121b6141886c90cb443466f84291c2511c603f8e2d07d2347c23883091aa511c62bb80f1005a0a142a3854108e221943ed93a1060e360c17b8deb1b3e04748a34c798d4a339a431c5470a861504330846f10b6218c88688a7080a15ac68a44078a86151463c4003908a21044288835080e000c1ee407f80fe198462b48618a8e150c77e407f87d215dc03f8d910b3e39d441a910d10c233fc66f803507c233a4678851b23b20c246644861906e21742a3854110c13a460dd92b29ceb16244468cff006a464a6c8ccf90b1200a47248e910aee39d48ec8d6b0976364273ac5470a86146c732888d106a443466f84071d56021421f8d3280ff01fc1f44d918a8631ba628c65f08dd01fe03f865f18ad01fe6288589006a392413a8835107e443440188411cea167c74a8ea500fe0c246b8407f8af2151c2a18039023e007c03f84071cd2024404b8d391b2244e411480729d4b151c2a2804500a20fac7254e7584ea20d442085470a8a0c246b58e75008a01441f58e469ceb162401a8e491d2209d441a910d0af215dc2a385430072047c8ec801f0a3601fc2038e649c9312bc7244c5181ca16242a38541006a31441ee4e4987be46546f2c5430a8a19fc24843e18a861514257867f07c246542484d758a8a15040b284ad09fa3bd4433887e87d30fa46f28ecb05fe35d21f4ce491c66151c2a183e910b6443473a8d3b08423bf47374e75887a3ad466f84251cdd337e2a385430be210121f4c3e91de23ac21f4c23f07d1217e03387d110c90fa666f8d050a8e15041f4884510be2186079847087d3392471985a319be34147658d750a8e15041f4865908de2184441839f0a8a150436987071d4a059428143e987d2178c2da8e5299bf3924719803b19be216c4208e751e1e3ac412180789e1f337c42d88411d9635d47848e53047a460417a8dba9e13151c2a2938299bf151c2a0847101ca3bc466f8eb08b5b0d8469d43e98a8e15141f483eb0b5a01242f182411a093bf604284069df3465477ac5430a8a044c2494ecb9c9238cc7658eb11d9f168c9a24ecb9c9238cc7658e6f1d9e216c778c5470a8219842374ecf8a8e150c8868405080e17c40428eb5087a34ea765ce49084238ca754c5470a82319273fc04907d539d62a38545008a01441f58e5298a331442384e498b3a151c2a0827518ae20dc42e8471058a0b2c9ca4c578a8e150462b4e43802a085c1714e2f8046019a6fbc2031df937b635486ab0ca137661df86c70f25375e30f924a9b67192c5b54da988fe32de02d8cb69b1f175c2e885869aa31b143854d01808e305265accb5044d33ae18482f71ee932de2e083f898ff1b342704c7d86ce4b5263ac57b0aea17924c9d27505c925e64bc897b0d46264a4bcc6a50d4225e2634c01304491a4e349868f0f25317636487930d26138a167c27906c208bc3ff8811059d315e13a8c5108dd315602d91bc98a716dc1124c5190be20e2621c4810cf530c634486870f25)))) (q (q (ReplayFast.packedGroup 6 0x18241e88aa10b822d1490392af02be014499780790076133c92d8ca7236e08141e091810dfe34dc8c789951ad134de1d684270531329e8f183c104b6329c0f681b506da34dc3db4ca795ea0404102910f194e1edc382879322b61c9c29e4ca785ba0dac2c3879318931bdc21385aa9633284c6538c491fba2c6292dccb724ab01ec028932f15ea144262cd23f179e0aec62c524d845606c2925c3ad0531129634984a496772d2c15a8b3aa45319e433d85b523e5480e1d09202a43f3f74562521d88fe19da903c5bd0da24e028fac18d23e92d5e2338b56a3e3425c86984bb1f7d3fde0fb8ff697ef121c5fb51eb81b211fc08451e18b7a1b149c051d18c0e0d9c13251c39fea2d7a536c64914d946c61048b80a343169438451958bf217ec3c951898d4a13d4206517b8b4a1a2c35a4f7b9f9e0bdc7bd4c5b86020bec84246258c6e18942c34a2994520b1c62d5173875a0a428a6c64f0b0e17fc88341b5863606d251dd05f027a28ea8a5c7770d3126562e083d10c6a161c4ca869899674a0c10281ed021202a487c48e799660afc47351478bf217fc9125081845e420255fca3d16622ca455f8b35166e13e47ee513ba47a0a6412983ad21e21322656c4f5195944e619a84e724f944ae11593d8a24b1ea435a51218f0e1dec38850f18d521aac2c350dd8ffa15ac9cf50a7a14e19849b950a7a132197c85350d98412042285dd35d14b52fa65f48fcd096a3f525f4c4b70976437a5f1c6c509bd298e5318be3056631224fac7af0331276614592da916b22d44ec82b1055e27d24ecc9d9058e2fa285bc03307b942ce325814aa0db1de43c3867aa0af438c8a45055845e433a823c0d90c9211fc88750278c5a19e2800c28104e93ffe7f384c89fe317fc14685c49fcf37b4355918e9f7b08048904f7d8c5a1eac9024f73965627340308a529ea7146c4384f3f870a0b64965931725790d2e0b4834a9de349cc1b04ea983da040403d4ea588a232da73ac5d7180539962be85770bbd388e22883f89c431a2c28d84a49b3b0bdc18383091ee536466c882f5060a404a6c8cfa505e63e0242cc859229134fe13c8f1496ab15d42c086b493f308d49fc49c593f227141668b5493f30b2416589f899fb146c99e4cf184064b02675c0cd186133062a69278997b15f42bb85e49963035c654c20501764dba175d27505d5327e3d98631090219e264cc0d7094e321e3d98487087e19e2642c0d707c931ee8a48c5784220d4a5bac11b028d21be13983730e561ad2261c557098621bc44845198ab24a6428c435b8eda0d6a58dc42708bd088611091bb0cf52b2e2b9857d0d6905d61c28174812709740498b7495731b1c3884a13941a284a549c87119d92a462ee8676951317542ed85869497388c0f649a399d6406417a8fb091ab40fc82a84b11f1d22361a093b0880f101c846487da0da41dc222907290c715ec2ba85de902f17743d783470e2104361df8157021a1ede363831c8f5b4a0c0e04773a3d219d239cc597197e1f0a35fc7c3005a1a068e188008ce72e3c1958a5a8c9b0a2c92e45a78f5e19e229fc6fb2439135e53f8f1e8933046c6b9446f83f607fc4d144598c461d92041c0830f6d115e2a6854f030d1156956888c882b1e6c19b8899105a3fc4415440d8f323672203d0bb095e42da1f8c591046a37349388cfc865b292c09a8aca82eb0c9c16c871d0f2a1a8446a8817103e05d215cc7f101c632da0f2c1f72581066e36284da833347a433d41878b6a0fd203fc07f0a8e150c6318529030d063e2978c988317063c0c541879d5201fe03f8465033216942d0867703ca10341f88199065a11940c38541191201fc2d285a903ca1a6c3b881cb038e1dac3a98c710572323429884411d3e1ce47168b0f0136234425b87ed033506660c3819900fe1d4c35a43f1830e01fc37b87530d610cb629481e58a86150464081870f66150c64181870f5a0794369819900fe1ab42d285a10cbe198475541e59a2a061c3d88543190906660c381990f5a1ec4358807e8333345403f868b030e1dec3bb8465081a116c22b910e830f06640c38e748333061c2a1852918dd061e0cc8535030d07361968ab8833301fc0cc86d30d61061e0cc86d300fe1ac42a185410a8a061c2978ca8833306640c385450a822aac2a281990a82061c03f887d039a2c6c2a18531195107362a28541189e04dc0ca85450a8225fc2a18ca90ee214fc0e581c70ed6073465887251bda051419a8cbd1a961bb43c941a3866a068a0e6c69b03c906662948407030f150c232818703aa06640e68d150ac6141464241cd8332150c2a08c81030e0754232856309ca1b4c0cc81cc857301fc2d085a90cb610547134199833210340c3852f0a5207a429f807f18620ae440a86ad0a2216a42d285a11c42105474f42b9833214bc03f87710396071c3b585410d8a456c294869b0a620fc20ccc18703c601fc34d87710396071c3b585410f0e116427081990a0a2a4c298852f161e32340f2c39d057106663c3818703c6116427085290a21061e0f284651f7a07943c1819908de126426784551d96061c03f869b0ee2072c0e3876b0a8214bc1f8cc8d15262c3c1f88c2a8933119435f446f8a5207921f8c38b05734ad491441cd8a8607320f2c19909ca150c6c882b9190a0736548833d0a86321403f869b0ee6) (ReplayFast.packedGroup 6 0xf3c43e8585003a15e40088cf10a7625643598149119933c6031896310fa16142bc83cf12ca1abc35090a480c70f3c43e8cf100c640fc1a38d9c80c70f3c43e801d00223aa483280631eaa44fc1e7887d05fe3eb2031c3cf10fa3bcc0138cf104520f44846804907a6424c13c80ed010a02843ea87c500c63b0619a895299e30f3c43e8ef3045a248a43ec9531dd608a4678904b07a20f4c16082c3055223a44b08935208e121406b895710fa32a41c9891699e33bac11483d119e216748258ff505823b0446f8f5a99e333c453683791dd608a4825809b05820b0c474896101764c8448b922312bd33c67f38cf1122d3fd613c904a99e30de41e783d5037a14ec29b895912ca257c7d5871d19e13f9e0ca83551dd608a477e801d002e006c2c1801117ae098c1d782c31ff618b44b04efd84ce412a775c3cf07a6248c16382c9057647dc47489611256488406b921922ce252c48b837f1dd60a2c14483589dd708b47754ea98786254a6f4d10b234536a66b489589b3b0f3c2c2801d127e0b9c80b82f705ea0b648528fad1b3a252a40bc6c7102d36762c2801d0af2004435a8273029136463c087770e1935a61e783d51f56429469fcfcf0962436a69bc70b19471e043b24c99929233b44c14c5987a60f5477e4a6989ca29a25eac47707a20f4c3f54ba188f249b25a4c64b1931244e48a892102ea244a59ac39923352afe6ce8d9095630c641124aa189de495a483c01d002e006c0088bd691f7241c76588fa94db0f4c1ea894b1d962572510c94719da25fa505c6c526e1265609e86a51bd1250e362850526e1118e32a83d107a6038c231485d87a20f4c32484628fd7192422d477387a20f4c31e863f08c6259a264c3d107aa05440a983e9928633b44b8436d8cee157426442b98ae615f42e88772836b1b1c9008b7683272a843f883c1032629b40da83e905721ebc1b687928b13288455f43e9a40e2d1215cc2b9036a162451087f1255e2d140c98a6d07822a8490381b506da1e4c3d58aaf25de282c1e8827704f209ec1f4910307563d321f4c31f22924a341af803905fe34fa15cc7f1168a4abc4ca819314da1fc41e08aa1168a481c0da836d0f261eac65b8a0b0b820ae42c48aaf255e0f4423b9149221e46dc304835f05ba161c42e83e9156209dc3f54ab196522cdc5d08b3490bb172c33b8b29166e2cd42d08ba08b131fc40c98a6d155e06d4957865907822a84028914d196e2d142218a0b240e0db43c987af169208bc1158bd518b219c48f691b70b4201e471b8021194645241af8589106e217423993248b1316245588d37060e410a69bc58907b92ac68178f83156240da651c7f1032629b41e08aa1168a481c0da836d0f261ebc1a94c599692487471f89cc97ab00ec8d6921d17a92e2e5c58a7c96930af45a4436d94da2abc303836c989327345a4c2c717350db65368aaf255e0f0455083d106d92abe15c910686db0ae42e08b4502be4bbc1318e5d06da3aa2505c051265d26568c08c7a836b1fc40c98a6d196e06d44ca8477245126563f88193057229b491e805100f64cbc6d4929b057246cc3d583ac911b414c17d907c857f18c490241b580f636a43188c0a83271fc41e08aa100a206d42f385b523222d348f0938101c619542bb859f239a057c97781c3247a01ec9978a7905320ba418e8b492316137c0c98aaf040a1d3c1d641938a4a064c1d3919c8387070c50582bf1d1906d603d92af168a1fc44469181036a31ea291cfa3061242220daccb7111a148c37f918100a201e401c81b508f2470a291c88d196e01441e887f105722a945a291e3240e4cbc2e085231946042488791b7040a0d4c213913a8a474abc5a2815f240e137c8c08cb700a20f4455082b9154a4cbc53c85c108f248fc1e08da10212443c10283531ffe0ec41b987770a461292446ccb700a21fc415c92af154a2d148f19207265e2bd453c815f0b8206d41e09149111a2abc080910f0c12265426f90e3279648fc62488c303624edc5104c499c421c3a4cacaa5057232dc9578b4502be1fc41e0888d155e04048878205229201441e88aa123c6481c9978af500f200ec2e08995189234dc8db4c4987820b741b591db0f2631243da49959ad21442446ccb700a24cbc23c8da0836b1fc41e08aa100a20f4415c8cb7255e17045528b4523c6481c0af807b265e2bd44ca84df229a48ac7ff8fe7036a040463d8353221e438c34b923f18b2476c446924d0b9642ea7f3c3d115421fc41e08cb70b822d149038fff255e057c26f91e305723f9c0dac3c118f606d48714fe780a201e401c807b168a481c2e08cb70fe20f0455083d1020244ac8c08ff51fce0d4a915ccb700f601449978af50fe20ae46518109040a48ac29e514d996e01ec55282b9229949563ab874b0f25453623c8427221d2c6614583b0932b32dc4ca8b1924a9329e2d2914c994711e465b4b19996e01ec028932f00f200e455285c105721fc41e08aa1163204048878ca3194e46047fa4ca7884e44aa651c6ff0dee30c41f4912a963332dc15c9404932b0ae465b807b00a24cbca0283d115421fc415c8cb70b822a945a29207255e057c03d8051265e01e401c803b099e496c65384e515ea29e41e08205132a45246b489a90456284c58c8ca29ad31ea47f38d50932b1fc465b91e3154a0ae403d8101221e)) (q (ReplayFast.packedGroup 6 0x1a7c4a78983121a3b2c29b89890286279c49043b792b2073c2c285790d5a00741e7801107aa0e2684e90cd09623f6c29b8142839f256423285850af21ab4065896307120edc0e7844708c611b4222844888db12c400e801107a2050c7db446392c625943ca83d1088e16142bc86ad07aa42e41c484451d32073c23280cb07a60fa45368957122e256c22d86bb0c7a221a223c38b12c5073e4bc8537071211942c285790d5a258c50583d107a60f5422390db2172111428584c51e1e073a223c5310a6e0edc1c485850af21ab44b184b1088e11b42468462888f14dc23283cf07a20f4c2228e4f1f6e06ec0de844120e218342238989130a119c4c3863112a60e544974447888e144c4b2807f14161e5460888d11192225c44e8a2121d6254a1dbc3b70a6225e42c285790d5a0f3c1ea90a1076e0f4c23283d1211e11b424689630a6e118e2318bd5039f25bc4a0896d039e2402231c95708ca0f441e983d517423c3c476846312fd11b623283d107a60f544b5853717422f54787898511de118e2368980876f16142bc86ad12c60f3c1ea83b7071642821dbc3cf0b0a15e435683b707a611941e8908f0196258c224c24907d30f441e983d5098a3c3c4a0896f12320be448043b7871211942c285790d5a032c4b1801d00220f441e983d50d3e12cc4a78ecb131212344c18f0f12de050c7d343898b0a15e435683cf07a60e244bc909487130e2429883890a6e16142bc86ad07a625e41c483d5218a12c47dd81bb07a242c47368a0b218e11941e784410c1a01fc232896307a20f4c1ea850b19da3c3c1db8795089228844c283e912d911264b18795089223e44a281fd1822460c465444992c61e5403f80cb0d7a073c48088fb07d3112450a8c10839f1af40e743b79416263448689490f3e07f4260438992c60e241c5c69f12c90e262c285790d5a007400883d307aa431425881431f7509264ad848d14d907163cf8552833f282c1e990c30aba431a065c19f0a6e258c065891b0b0a15e47f386ad06aa282c00e801107a20f540a48d69122633b4286419f833e1c740658963038a247448d869f070a23d20e7c331280107164ac853112c6067c124819f12c607140ba8946838b258c0cf87950e3a0edc50583d107aa33b44be81cf07d225d44b9897102fe0e244b381c5105e2284321893712a60e044458341042224920e2c89710f6209c2ab8553245a071422284cc8713282c2318ba117aa24dc475897717da19048be41cf87a20f54676897d12c6067c3ca871d0b0a15e47f386ad076e0f4c34f81cf12fe28844c2871f091a209c86290b91142112c31f896d17aa262a0e7c19f12c60f441ea8ced0e3a0e2c1c481ce8717282c283880684930e1438e81cf829a080c4a9419f9fce2592065cfe712ca1b8448186e107d20e2c4b187950e3a05ec1db81f10992067c0658937039e259c1248ba1019223aa124ca0b07a20f4c1ea88db12ea11d42948f0f08b625f431e9176839f151c66d40cb899207c44b18a0b08c6254c4b3834322de25a42a38975105e073c64280ca833f1b841f489630f2a1c741aa83b70036160c131892d033e24dc231895312ce25a41608547105223ac44e80d70ee648844bb419f899207c40bd8249104a1fb46f9819f12ce2e8447546e18716258c34f87950e3a1cf446887ed119e22f40bd8a0b259e23f448286e09ffb11d44ab4fe78a6a3f9a0b7c7a1068605ba1f4c96307a20f541f44359879e0f4c05e83589fcf257c4ac853b122e258c50581f71fce3baa7fac1f723ca3f9e448917928150fa635d86bd07d13e9e2228fa69fb73f142578fa89f4f0f3c1e88fb7095e3e9a7e7c1fd25893d6e5ea89609e5342cc33a4eeb8f3e4792754c07500c537a610280b9148136a61c88337111524e61e983d5113a4ccc38d8938920b16142bc85830afe0f441ea86bb0d7a241467688f89b3b0aa449a4c9986823f72510c3d107aa1aec35e8a2092fb15142a1897c97430f441e98ba092d30d0c9ac48fb87a60f5447d494187a20f544a08ced12d109ae3cf8a0b07a20f54370826b0d7a326266dc64319b5340e5058ffb100d27864f0889091eb282c0f292c103fa23d2678d2a510450ed61da895292732614765894c8c7f18fc320896d08c624e2505ca0b11fe13ac4ac4a0b92b6282c4ac40cb819623aa505c4e5141623fc27b8962997f0e5c967929725d525ee13482791e5124c60f08792892f15142a1849690730c1c1828fce900f20e465f853b0b0a15e435a837900c6017400e8011028e35a44bd89031262132418f880712a532fe2c2801d0af200440a48cbf0d6a36a265fc8390ec2004400e81490b0a35a4496891b12060e8c09a82e91ef524c62c2801d079e0f4c498830105de40a486390a505d209d41aa835f106a37a47fe49318b0a00741e783d309b240fc174827506aa0d7c41a910b2092468c7ed4839879e24c483282751072455465f8cf107aa41fc1e99073079e41942c2801d0af200440a486b51f3e1cd42588e15125a18e48414cf18b0a15e429d86b4997f007400890850612051c7cf493192620bcc1828cbf20960074008814104520c1417d80170afe32bc6818f8e997f0f3c008901722a63eb2498c307060a161400e8579002214ec35a81471f9d243e1c789310a76243a43ec83d04e91ace0138597197e083a031c06307aa) (q (ReplayFast.packedGroup 6 0x444fa490d802232ca483c011194d241600890f08c4b004431246238022188a15cc0110571240e0088e7492030044544445980221162396c0110e5916ce00885b2831700440c547ad80221eb20ccc011033123fe0088be491fb004494248fb80224a0a47cc011172d23de0088bb291eb004460148f3802237b2477c0111b1d23b60088dd691d7004494548e980223982472c01125111946008865091c7004467948e18022338246dc0112561233e00891b8919b004473348cb802245b2327c0110c9d23260088e5c916b004494648a18022492244ec01123d1221e008918e90f700448bf472180221c8242ec0112221209e00890f8904b004487d46b780221ada00fc011003d161e0088586903b0e5c9ac9259049120261c292ca900f13d495d4273905a20a440c881f04e51fce1348f268f2b054c3d38aa0870f0a8414a83868ee709e413d8f568e7b1a9439e43d387a611023a1c7830cf51d060ef893088db13d4236471f83ee502a370c3a324cd190e04f8cea8c831684583463f806a44da237c20308dd18f63608b50879f023c1e7460380fe357a2c2c07f1c31160e03f8cee8aff01fc73e457980fe36aa2abc07f1ba1154e03f8d888a6701fc693451380fe3a0a279c07f1cad133603f8e72899301fc74444c580fe38f2259c07f1ced123600891fa88db07c447b446383ee444a0d1c1fb034509f6301827c88971b2c4aa4449873a2dca223c1f11d01101e3cc90ac85bf1b2c16f43e98b76266a1eac32b26310f4e298841687a3036488743b780fe37d21dac43f05210e2e279915c86ff309c1d4435b8a52105a188c26904f23c92106c2930522183404d820c852f2a44859427386b60c42124c7430ece1d020e7c5b70482474a0bfc37306de181c73540eb8dd61bdc3c940d18cce19bc61840cb8f0e1dec38440c798de30a463b8c6d1e7e305a031cfab119a29a469f401d807601da00dc0110e561cbc6c74017916a26da008c95300220b0c00b40119416201c00d80110a521422008c01b1416201c0e780cb003a00441ea806312b625744ac814711fe04ec2468f8d0dfe3f24352853512c9018e00d8a0b0a12201a00dc01b1416005c0e780cb07a20f4c1ea8ced12863c3c49f895912ae257c47f81510f46119c031401b9416201c2ae801b12bd018e09d8fce8037241c00d846512a6005c32c81cf14164cec47182cd07220e3c1bd88f311c203ac472401b92a6119400b81cf14164cec15b837907220e3c1bd890f003624f4490894f01ae374a00dc0bd0c7214ec14b8911049e245200bc8ff12a6018c49f8151141607ec00b80d112c9005e0fd8f5b12ae151c031893f02a2258400b8935018e161400e82e702fe245c139801b06f6252a068c3910f36319c09d8958818f031c068885d12ad05fe1da81cf141604d4404817702fa31644ae401b80c624fc1da8585003a0b9c1398533129625740bf87f32595005e065837f12c2073c505801d002e006c00889531b6611941248bd71e0a0e2a124c961019609241bf43898f5e48121bfc063002e15fc1124313903a0c4a031c0cb14160e241a38953076e017403187070e0a25841f4805d080e47dc909864b08ca073c505895f1e0a0dfa203cb4923ed0ede0658389068e004400b807901960e2450580630dfe0c5400e8011028e11aa1c4c9610712254c1db8923058e23a21f4c8e91246018447f43b78712254c1db8017002201e48fb864b16920dfe06b81cf1416007400b801b00222f5c4af9167247e245c4a5837f22dd0f3e1448c7c876f0e244a982bb12450e264a98389042236721c5c48112bd0e264b08017002224ac1c48075090a032c2ee92468713032c2ee824486b309042f1426b8c624c9a124c7af0bba0afa0e7cec111fd07162418bfe833f081490840cb8492073c0cf826b122e032c4b0862d06b1032e0cf80cb125618e42278953056e24d2065ca0b12c607144af80cb14da3bac448917903ee25640be8b3486b3071400d8583090a0d641c4864b0a220984681438998a2067a135c0cb1295092629d819e839f071450580170022144475441c58a6a067e4b28963141616142bc86ad039e256434f81c5033e2c8400e83cf00220f542198388838b067c4ac89630d3e1e540e282490a8e073c2c285790d5a032c1e883d307aa25341da8a211d962614608826b119224e422590c3086643220cfc38b033e1c6c0658a6c833f282c2c285790d5a073c4ac89630d3e0fa4223819f0492101c22587950a8e0f441ea873d1192227435e83b719da24fa1dbca0b002e004428683b700c6120c03a44479d461574743440794160f3c1e883d5080e157485a43e992b2258c34f8795038a032c50583d307aa25345108ecb130a1c6c39e88cf117a466419b8952871707144af895912c61a7c1f485850af21ab40e78959003a0f3c00883d50aba427486684b1028e3f12135d0b5086642f20e2ca0b12c6073c13581c5113620c46d4895284d725e40e789631416071444988bd04d60cf4486424992b2258c1c5824912be073c065896314161e7c4b28447038a224445b8c1114d9111e0658a6d1416258c0e781c5112222dc3cf82490e361cf428883e994160a0c40342499ffa25644b182490a6e0fa2124c959039e16142bc86ad0196258c1ea896504921a7c86643b792b2073c0658963003a00441e983d5076e) (ReplayFast.packedGroup 6 0x2d92200c4f5144d0ff65228a4709ce29221f7c045034a19f21ecc4450092217c239423b808a01641fc41eb8cbe259a0f0c7b10a0a21920ecc56b0811052601b8e30827f013c120923082270e5c6fb40cf8afa15dc2f140cd8ffa1ef49e440a5934a139c27a8a8e80cb30dc2778a7c808b184c052804500ca115c06687851ab102960228149037a43840ec895900ca0ff41ec8da480cb011411d80ce808b0784066814903b225640228daf12ae254c0de90e10e26029469540458ada0114066877d0a9215343c48709115101160a48d3500ca15b408984c7019a07641f781eb085a04fc200844507d601141ec440188020c242108d5c880303342108e7083d7033471a83091aa904fe2788d608227131c2a684a918d901960a48d35108e220c3e0884b0fa21f742b684c7079213b406685490a9a153c1f781eb1aee341c08984ad02ca009409f8049001212542498aab153a019428084010d0611a43cf851883d7211c3e084c7029207643c681eb061219fc2558cfb092a043c18a823f05c6100c8dd456d92b236c42b68d67023a05240de81d921c2439469780a587b20292276c4ed019a07643c883ef0a9633ea3c8cd35029113b60f080cd0a9e254c2b684ed23221e4426387848f2303340f08953095a38423c2c3091ca913c606684f089db1df406687890e1213b42b6c0cd06123a9a278c3091d1507ce142904a819b07cc06643cd8b4a256a0f9c14903e607620a4c3cd019a05221e6c3cd03b225740a443cd829216840ec86fd12b21f9c5548db0829325641e684f11b7a38241828d77023a15b4753827726ae34f46b98d07045a1e140a481950b1a38d421c842d1d6e3a2c2cb80ef01451e160208e350b1b12a4720456d92b236f46bb811d03b24d5c8ea8d3d0e0e02922a5c04f07b113c618384f103b208fc18389591b36076418a834903b113c64ac8d9b0612353c08e80a526ae346a1ecc23f1af10f360f08e9b060e37e20f0c48b1c1637ec4ab41d992c607646f381e1060e37020f0c96303b2379c4ac8d970612353408e81bd03c213c46e341e192c60f346f081e11afa07646f383091a9a06f42a5854d12b2365c6f18dd5095e0f6468b8295228a0d541d443d992c625646cb81d91bce0c247428d4c879b258c0ec8de70612376c6a641e192c607646f383091a9a25646cb835f1b8615f454d8dcf037a04740f0878d07520a241458d171bc21a0466a8039009e090446d923283c3258c0ec8de7019e16342b6854b0a9a25646cb8de31baa19fc1e68309014a1e1468b8dc7087e12bc2148de107b207846e74785814a10ec68b41e78032098a0f0cd4110690766066896312b2365c0ec85a10d1a1ad43b0896a83b316844b189591b2e1a343c8878503d6079c3be85490a9a07640f08a37023a3774757935706ea37843f386b51256345c14286fb120a301c12b893092b30bcc17a82d712c6256469a8d4d19f607cc1f7495992b2258c6e085490a9a2aa46ff89690dfa22a24b4cd4f014a4d9468d496392de03344b7896d12d225cc4b1496d92de16844b9897106660ce418f87910f0a079c3be81e10f1225b451b831d0d1a04746ee8eaf0fce24ac2c3935706ea1bec69782571bfe3a841438a5092e725bc705854d0a9e25cc4ba82fb146e37e426391ca92eb25bc705897305fe15342a791fd1aca131c6ac497392e20ccc19c854d150125be4b7897312ea04746b9497592e20c041188d0692e325c44b78973023a0c0417d8e09037a376c9ab81491d6e34f40208285209638d24b9c2ef060236f24b8c0cd12d215342a7831f0f12079c4ba91fd063a1a3417d897312e2382c2a687611bfe37c46fc84c716b525ce17d854d0a9e0c7c3c481e712ea47f418e80cd1c1609044bb87611bfe33646f889731bf125de346897092eb0334705854d0a9e25b48fe81cf05fe359c6b28d59199625ce2638169151d25c63be87890d6224dc388496f85fe0c046bb496d863e43d451b8e5892d725ac6a682fb1a9d25ae17f83051b8125a637d91d487fb15342a785b507f9259e13d822d0d6525964b28339066629f24b2ca43066a2d2a4b1c2ff1acd258601c814092b3256470482f31b79257e2db85e292bb1bf4276495b8bfe1d7c145863a92b30bdc1838d9a92af152c2a683ef1bc6254c6b244f180820522276c5490a9a22a2101c20309da1aec27849558e0e0d4a4a9c3091d350fbe1f78d7705ee351a1f7c30907dd23b636186c10f0e23b4993439b867a0e6a265c4cb113a066433c85d311d9253e3d592a0929b0e048b7494b86123dfa4a4c61d0c52161a4a3c6210c6623d2126c1fb0f4209324a2c5b10b463a3c1fc4917922e056426e49438f56409a4a0c2f71e5924fe1848f70927b05f496749398d4a3fe214bc4810c620a5c64f412f8b4a04ba49bc5a10d6924d62cf863a926329d452b8a5909d62f1a02cc059198924be3d19226925b025c30482609257473c2db80cc9047208c492c81906190386070801e829b08040a6492388be32da490c051003914660be81f70a3124761178591004e246e02480f323821fd248cc27b20951a0613c80ed004e1a0459e491789b635bc36482e690b332dc42c49158f0e1dec38549138b0e1c8c2ef491180824d222e7c5b70b421bd48918c310c0e161a1acc5b706b117362e785650b99243e2dc8be689e30cdc27893348023)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4acc0078fa30a460bfc17a903507ce404213ac2bb057a27a212ecc35058227f2010d03706123e0a00ec43f00f20fdc32583110bfe09e413b83c1003a167c33585b70b0e1e2446f401d87ee007424283f700f2007413b8279020e008413b82791e9616447a4822f003a041c0c98f450fea229c41e82751c6200ec7a1401d84ee09e47a5807907ee192c1e0801d04ba0854337894901a2237e33e90ee84bb08bc03bcb4b058226ea00ec27704f23d2c117807907ee192c32c867b1e921ebc00e821100ee3afc07989e9140e277c1ea899e80ef01e413b827907ee1964117801d0043085411e8f3512920c041778f4f0d1a3cba00ecf4904ba013c0c98077003a3d14010817f1e8521f663982c318690fde21f8079062217fc13383f70b3e1b7631d85fd87820a842db85fc87ef09dc13c8079062217fc1e0826705424edc10882150dba09141fb863309aa0d321fbc3f71c051b7603c93b7042a084418882a10bfe09e413b83c104ce08f479a86dd0c66135453b46dd9c0616941808f4e8bfb177c26ac8f509d90fde2bb85a51e9e0fdc877447f8ea21e221fbc30916823c52188c26904ee01e48f1831108563f941fb9221196e3f8c23f8da70cda365422289fb058230ca23fc659087a3f8401a822f02ff16bc0bf43f784ee0c4403c8267271a451c912804702664ffc2dd89050a550aa61cc8afc833313541fb417f8b1e360203cc07902fe08fc1534079833210d403c4199a62609dc13c807904f63d342178f431e9608bc9c9865908fe06642d78cb71e8906662c882a90b9101e603c81991b5a19dc9c94199a62601e413d826904ee05fc7f682a7272608f42fe8198855321f4453407984ee09e413d8f4d04ce0c4496d800d002601e40bf9313047a041a12ecebf01e626ea03cc267136a01e4083419984d209dc6ca8feb1daa24747f1417fa626066413b827b02fe289c133892d1b5a41d49fe907b07a232dc837844517de0aa4619417f84f209ec0cc827704ce3d3412e817f048a0a9a0bfc267033205fc13c827b033209dc1338f4d25b617fc0068013012a097c36e80792726199451b46dd84ce066413d827704f23d342ff825f25b60254009800d125a3d1c9898a1513ea3d2c2c88079272619648238a45196e3d149e488a7107a1b7421782751e851b769c98f4916d624cc154844a84bb16dc96d85ff0b3e004c04a825f0b0e43a4395837282ff00dc0278e6b011e15ec0bf825c8bfb257465b444b97c229941a18bf8833309dc50a826904f60c446bf8fed0332167c21e8fe10b3a4c4c36e8ed50b6e4e4c332866b089632dc9579387208e45242fe867d0b0d1b7609f81988897039446f8fe2833309dc18882a713ea099c1228037009e29a407e93930dba1ebc5b58d0103322d4c056844a8dbb4e4c1348feb04ce04cc33d87b30dba29345fc46dd8dba14447f44a699e3e0c42103c207187d295e28c82269497014478f4a479b1a1c3c2d288f4948b1e0c023889d27762d4a51bc5d30b3e19ac2a78586944f12149c9417f803e089c0c482db02fd27d613b89f49443047400f4a15845627d2505c4850c521874477801093eb09a413d82791fae40d46d68f3488d311a44e649e783ae07a4084496b8ba62522026c04d12d601d24ebc7790f0e19e24dbc12102c10ee63468901077111a65d684691769264e21d8f128acf09e42b347d384f2264a2b3c9930ace1f4a4d2c5970b363f524cdc9ff056a30da4c9c0f1131b00b46cc89888fa703c404287d31311262e1808fc4931300b46a14987910613ea4c2c2850be21ce22d3c26118ea4b6c1308b7b0af6169c2f14983a1a60bdc80f498191c619e24bfc9d713d20abc4dd497d8cfa0b9a3a0c605082d1496292874080370ef400d84088827062c209809892f3063400f49779ef60c2417a902892eb2ee45dd8bb11736080c5da497392e60bfc1778f7892e73e2c17a900492e30bd417f900692df3efc17a901e92db06340c4801e92d702f439f4969845a24624b1c02327992576215904692b70814309495996be26ec5ae8deb16ad255e27a813b066a1e9c1c793f292a709640c6925f220d24ae02b805303d9244e094869719ed01ce17a9011062a04b469085bb0afa013c11e821f1c0a148c17a834f0df24044432851919ee0dac007922500e5243e5528aaf0fe1069622b81a503d9243601c8456919316dc0e7866b1192161c365840882d707d419a816a91bb03fc2b646ad8542475a02cc6ad00b21a1c34486690ce2102202ccbdb0d59011602280588b9f01142e748cb808a243a443c0451225034602280d081d701140754865808a264a42fc0452329129602284a490bb011492a4847808a24323f3c04514951f760228b748fa3011488c4093808a024a175c04505d512660228498821b01140864793808a31723c8c045156d1e360228bde811b01140464693808a1a4a3c4c04518611e160228cb48efb01146ec4723808a325a341c0451a2519fe0228d308cfb011493a4613808a4ba22b6c0451195049e02281268a9f011493b404b808a012a2a6c04511b9152602287228a3301148e74501808a38a2278c045231513b6022888689cf011489144c1808a44ba24ac04522d111ce022885c88af011433e411b808a046a204c0450f2507b602281ec880704dc27b84c088032a0c2738a8087fb0ff42008b6709de) (ReplayFast.packedGroup 6 0x13948da4a378a32089248bc4090a320c4c11248a780ee12149db44d7a2a2245a032c065003a099c26b88a7240a1eac1d548a789ae019400e82670c5a0eaa33fc0f101e609a475d44d780ca19fc8ff8053114e28dc26b8f2a946f229c03282110c964c9c77b48a780ca19fc1088215114e34848ff805324423c7c7918a77086636ca453c8a7146d0976031825c946f19fc0328211042a47fc0ee864b078209141a687af146e0ddc33e8948946f1e048d08a36914f019433f821523fe077432583c1048a229c51b8377106e43b251bc5fb13bb1cac2c348a78c52019233fc0651efa19fa188c00b06210c9e646832719251b3666086cd0b0d0c9e54c87e9183d0c2e35e8327061519fe00e826707560d9c12d8a37114e019432582150422084c6908f1f0cfe0a8e15185ca8cff3c7c00e8267076214dc32583c10cfe291c53b881513b928de06b8065003a099c65483b0944f14446a8850889df2a3462284ef188d100620084f509d6313a50ac1fd231127ee68e84a500c50536100814d0eda34424fac1751915229e0328f7d0782007413383ab04220194325824506ce229c10a834d264e1ebc47d87090d822522483cc0f187e4c2453e48ff83fa2672463c8a90a1e3d9a459c7b3188520ce920837710431cbc2c3400181da00023efc51b14711d6e25884bb1ec91b3e78b8f21095e3c6a329c75b081101f60df807c86271b3c365858685a71814204407989ea04ec13d8fcc80cb4e34169806500f20c4c11e82110ca610b48cb46538b9638fc08088b30cc24f7a189c43b05a70b4c189821100f220cc2e54313847a0192169c06505a60c4c00e8267244a08541088d210f06011c32789150d1a1aa46c5431380ca03f41698079033e0f0400e8267042a0a841d883a904b6241418942d380ca01e410a82111a420b4c53b85ca85a7084403282151a4201e407e801d06f2194c6da93e127b21f7a161cbe92145019603c8065070e19541508435104245d47bb87e305860b4a032c2450422035c03c83c1003a099c03281031d2608241d883a9069a1ea4393883708123d9c36288de862716ac26a42c5858a1f7a032c313003a48941e78245042201e41e0834d106e231c218801d244a0f3c03248fb8dda1be42044313803a4894108824500f2099c189834d079e0f043d884090dda06fc2d583a904b623d2189c2130422091403c801d244a0f3c67a831f01ae0f04133834d106e019423280ff06261b1447d43139b6a1fd40fe88df120e23fc6078313186d01961e0801d04ce3ddc16983b105863f443d4806511fb1b1420448fb881223f43d483b0918f10c48ba47df983a0f5461e42c58586231c607427984f23ce20d2c63311f501e613393eb00f21f7c1e0801d04ce451c11e81a5042a0b1431983b1126710cc0cf47f598760b0c644407984ce4fac3ef8215042234843fa82670266035c8a38079003a29dc9f089330d421d8c64882c318811fd61338133042a035c8a3807904221f7c03792250782007407e80fb1fe215b41af801d06f24f8455e8b0b0cc230743fa8c3c93bb09e479d495d803205820bfc02f0cc205fa499c2791e81248e27b813b02e1246e3b183b091f70f042ff82a105891f7e13387df27d50d961b281ec8fbf10fc122831f0422085400e826701ae451c08381031d261194104834d076224143ac88fb019613944838c3d1876303c53e87df15f9241e1618f05191123fe61e8e79187523ee00e80d71d26099c1d883a90e4e0d34081820907824894453840906be1b1446f82791ed20bdc79848df80ca0b0c9e7406580ca30ea463c8c70fd1237682f8a3b1519229e1a688378de61c14204483390260b0c9ef4813981e0c9453e47f587aa2a52085c1d703d2042a3bfc6b7119e026236ec77f0f1e19d2329cc23058629c22fcd391058229c22e6c8f50e150fde78683f720b515362a68f48834b194c0d245bf922a4c9a151c2a3264e29da2a6c0f101da3ba2291c5bf15610f663d58675008e04cc44e86a912290b1626a863a85474f7c15182c3058a0c944ee42a387b20b0c15143f782d2058c7e643d9933a0b145424395813e07b4413878484eb1ea43b2407784ea01da1c9c22511f6209c0f64311802a23fa169d3b7191230f454a8b11042209143d38c1d063e05449068c7285770aa41ca8393162906be04781af256509de0b28833230a00020d2c7870ef6011c09985f927fe241438540c587862d2a03cc3c10b4a241c23f863a80e7167c2ff86dc803b01e406280e5057609ec13b8269003a3fb413c8f4d00e6419c218907b267e3bb498a8027084a117c83a8cb720de11141ec82c3186501ce15080d7078201cc07f82d3007a237402b81a480e701cc98a8eed0b3a0a8406b80e5062210a488740c5857609ec13b8269003a3fb413c8f4d00f2099c1e0829f0542023c06281af05a73e8c29182ff0b9e16841cf903485770aec13d827704d200747f68079210e164411782791e9a01cc776802705a6419c2188eed210e41ec48d906f084a248a169c0731dda421c2c8822f05a6039423c8311a2c632dc024906e85a701cc0729087045e41ec3308eed210e0a6c6c3883f106e204c3de82d30b9a0cdc3699035057b315c1a64073853e0f0402780fb0ada3e8c03982ff20690aee13d8277003a09e47a68bc5271906be047854d035e015c2b640c5818a)) (q (ReplayFast.packedGroup 6 0x4ca162c5d70f5e174437884ed00360eaa04ac09525f90b060c98d6f039d0ab613185b718d104ce099807300ed0a8e2948a3884fb0d7c17285810b8906fe039938c8267099c099807327d504ce023823f00f208440df8267008e17740998073054506fe00e81bf086a0f620d4c07314fa0b044cf40b38bb2174c3c088f90b8e0eba03cd31300e701cc03c93b680e701cc03c8047003a099c13e83c101ae192c059859f0cda451c083810911920e9410283ae816709f40598485181502ce023827d169248840398079003a099c63a80b30646064c9778a3b04c63d9c1af8c7b0a1d02ce3dd807384fa035c1e0807904ce011c00e8073055a081405481a9016616dc495839280e7167c8a389d5244a47b41e78a4d00e50ab613e807904ce00749db848515521efa153ce6b0aea169a13ec079054d09ee07a811b0d6d09de1bb872b104109a63c486ae83d32bfc4d1932908d503fe2db8784812710cc083407980f2099c13e80ff008e167c00e91470ec618ea03cc047048209a40498047003a099c0f480ff01ae3a4c795807905421fd203cc09304fa01e4083848311be3d9a134c0470482024c03c81070906231a049c0470482024a07fc27d2725024e05680bb016e01e4023801d04ce024c07f83c104d2176c3fa83a90c9e0a841099241003d09a692891750a1d03fe04980bb016e09f4023801d04ce0ab407f8707013e1fd43c183a927fa2a2413481630a2e1c4c1bb81d103ba0fba07fc09300f2007413380bb1e02143a049c07904fa024c9c9827701fe120c6da88df1ff60a8400e8ffb079e035c1e0804709e2084c13d856d07ed09de023809304fa4e4c2ed80ad017602dc00e82670426007c13b83a90c9e0a84920427784fa01e40238093272646c41e09225047e173c46f827b21be0c0482d410b8f0e1dec386409384fa4e4c21a9175058901e6023824100f202ec13e82050206035c9c94079808e09040498047021601e413e801d04ce041c0f484790fea2894795410b808e090404980470bb6175403c822901ca00741338107221207a423c806b237a3d9c761875f21c2251454582770ee5024e03c8093020e120c1624079808e090421a80790c8e02dc02385db0e0e02b413e801d04ce042c57287f50f060ea44608a8906ee09a48a9851702c60ab4327821305c2007a3fac5db0dde175427687d1075e1cbe395872f1201191e00e82671e020b1203cc647086a46c4056827d016e20943238be313de21f43fa80791b691d7e36284ed0761191e13e82c5090645d49c942c584fa00741bc93e10fea36d49c982110589182e2da8c7e8b8f0ef42048495892a2772253c60b0b6509f613e80bb04ce00742e3827d017612141ecc267008e1774099801d155219e21b2c72b06ed09f63dd80938482011a032c3650125011e0238065054d097e47a8708808f2c54133801d15562a6c12f8047026609f212fca9b04ce011c099825f04c31eac73d425f95364adc00e88e715360984990804700ca0074102825f0cde042406989d9102a25ea13ec0fd0cf61eac8ee4261808e2a6c12f87b30a21097e54d8267008e04cc728404795562a6c00e82670f5e09840238a7f01fa19ec5a880ca808f099c1308a9b04be18f43169327008e227212fc06515362aac037826104ce007440b83b1040a47ac12f8f2b264e1e1c0238647019609f45bd889d00321a2c9ea816084bf2a6c00e8065155601bc1308267076208141d583bd102e1ebc253825f25b6006406981090c26199c47e816084c32a6c95b8a9b0c5a0f6437986ff068e2a6c3d78aab00de019400e826707560ec410282610176129a130c495077a097c130835f25ca102400c8613008e238a253c01d04ce0ec410283ab15361ebc5558071094e19ec68081091252233a253c48515350f6654d87af155601bc032801d04ce2d5c253875f07b1129e1338a9b00ca2aac03787af16ae1bac00e83ab076223a424a82050176282c97284a7013e097c9728a990c26057c2844a0b9e56469c5054b65890646c25adc85f0c752d5e900870b0d8e089a5a8c75f23b9097e303825e963f2ad409a8b1e8e631cc49e14b358f5619d2134c27b04d23f7a361c6c3044d03462d280d10d692c86319862106252c56032931291c7058426988e292bb004c4ae4b078b3a268a55bd149255d097e1b3825e95570194555931295633104557c6a1187d27d661589f518352aae54d87bb01762a6c95b801d1536099c2e341e983ae07a40814aa98f560ec23a1c7770e852a8682b912c953b14c43994a9b80ca4e4a54cc5190f09073635e81cc951309ec76c46538e9e194a522ce0103aa291207bc0ff01ee07b2522d2e50af61e121d2c7ab15121d342804065874a0194522922100ed2a2632583c10c361eac313874d15030c4c2044a7580a60892538c57b23a50c46009831086470d4419185ca914f2d2c5b1921f16b90e960328a45074a229c33b4a6d96964cec5ae4a698f521df2522c065276d239e13383b0874b2914316801d04ce019446280d711ce0e9405d910325de3a4a473c267003a0ea41af8a4500ca18cc3a687590bfe0f0447388f505421022473c2670c5a14d4319801d0ebe1d343ac83c10266102428c83130b0e28dc66090e111ce143c4bb4a4d8c960f043d788f508112916032801d04ce0ec45228cb100ed291649988c49477) (ReplayFast.packedGroup 6 0x7c4201473d873a1cf2403c7990e7907f60fe8806882b090c4aa42bb8576105203ec28900f909f6144827c918f0cf449142c184820b0245ac29f14890b5600e82d485a3007416842218d2a08820fbc1f722b9227606d8952913312048ac445580521152444c39d13290db698e836c90df061443744f783f6319a0b7c4f702dd1ce61428738870b0e146044345868a27da43cd149043a4f2a413c305060e3e52256c8271f0a12b481e4827895212dc7c6407980f24c92158c97f05620b1c5f040b795f602da242c827063902de9988c408037006c05e80b687b308b477040b7890a02da17cc29506be0a6205bc2f9016e006c083867707b204fc4a79219246a492a2b8c22f209d121e34b857121c502de00d8631003602f405b92b70422121a438c33d1895202e19b8335154d1fd619a8a968f771a4c26f47139c8240fa371c4e51015021e2ee862f010d1b76190833514e519fe09281ec849b2d746fb8b4a816f02dc12645bf9a8649ec8af40b7839e02da1cbcac516c60e5c5a545898f5e1c2a2acc189114115266468c71187630ac444871d0d4a14363cd8ec5113112f64fa8c8c894b177415c4449904a137a1bec0710d6e209409384e285731eac15c86750c8a2414065424d890a093217cc631003502de24280b685bf049c25242ada3a20a52153c79913c21562126cbff003502de923801a815b23e4204401b890a006c3d5801d0fea18b400d40878f561b7498e82b90b7e1524482401b816e00740438b491962006c05682110b1102b600e80871692006c6588b9106f9006e24280870c961ebc6058db30cf6006c1564087897a007437180ad090a1c4c224932104121ecc29b850d1c560a9c16f8b910cfe021c5288bab15a62e7c17c8b84810f007422487b30dc61c4c25e8537015a4c842868485041238ac15382df172219fc2e187bb10e2093402e8107010e321a438cb93159e2b6c5c447bb94be293c51781cd14a91126371801d10f21122243c485027e041a224c6e30e2602b400e84490e26121425e80b7003a02ec083933f0a220fde825903e85bf0efc3d98209090e1b448a48ced0b6e483c43886970bb21cb444e8408854f46f48c89242815b121425e86770f760a9c10c82171292091403880ad05be034c79e40ad8cee1eec153821912921874981821720da1b8c25e801d00e20b7c1fb80ad07f21cfc98093cb09c625d23ddc4bd054e091415386e300de2d4c5fb801d17222e6c444801d17762ee45c38bb527362eba371c6e30f751d7e08080f903d91cee5948a3d166e2cb4597913916611b8e2ee82a6897b121425e46cd97361d7c31d46478d9a10222d3c7af0571152e04f804f15ca24aa25ec2a7047e19dc11e83ce8353170c33688f903521b8a20ac73b27da2eaa1bec71308910d8e1c88414854f007405b8b2a84f723d412f8745081108861b182e4816f12143b989430ee622d41108229118e152c242810715ca02ec05b8c7511be2ef413d92210b8a0ec42d3427b890a088445a88c70a9608a40838c870e26237c5de801d0c8e02b405d8ae50b860a9c3f883b106ea09ec6b7837d0979237e11488c98b3e47b22a5c8c7027e2d2411488b504420074323871323da38c401c854b032609ea2a5c5a10362152c4bb48c7890a22d438988c717ee00740838bb917762ed45cd8c9901762b52463c4850452052445a8bf7003a231c39f85c10a2231fc4ba48c7803a22d4323822917ee1c4c9198e3101ae00dc0848205089122d624287af045208843dd801b10fb00743fac0870cf1006e33683cf0f5e1b1c1df885f0cca17442eb92ef0036440c027922104451eee24287ba87570ec44ad83aa8f771ebc33d8773803a021a110c22106a300745cd4221890a08a41a88b490f6608821a8c2290f760d4400e83290fea14443b94821845a3b8a3fac7bb0fe700743e347bb890a08a4156c7af044248843258c0b228e484c60a801b05591dce11481b123da4bea194c33f0652293a3b1cbaf16f22ed23afc38f15a91a6e3c4935a83531a6c0d4467f8cfe2f0a39dc391071e2b7a25ecbb9097a1aec5d84713803a139499087c68cff2ea452e8add124e2f4a253c781094d11265298bbb176a112456a437f86fe0ec2323c64717520cfc52e4647868244a2195cb29147a0cac59344bd97362ee425e8ad48a33027c28c463b97364cec5da45f98f361cec92c92ea8b4f0dcc12c88b48a2f128c03144578e6214f2008c7af20da00442d2870a88232a741d743f78822411a19dc33906660cec54343d98c96283a1e7c43f020d006e47a801a874b0ef40f64393920a1d92170c03d08ad09ee44f850e84f33a3c8de425d8c0e10220ccd1f916950116022819903d906fe65b8a3a83531eac3b2413398fe089a039c31d00e61de43c38c14816703ec13d407985fe262a00ec01d037d01de9ea81e3221d01ce189831c808f05449bd930a803b01cc03b8047047e01cc05993c7008e01e42ee82110266007417080470cda01cc1bc81a90bf209e475e89e9140e0f544ef40b3816610e409940b380e601dc03c82e10266011c33680730bba02cc3f9823f0482084433f93911e4502ce02385d300f20f04099859f003a099c2ff85870166011c039813300f2174c2cf85ff0b0e19ac1e086650d261e2412e40b38bba199433583230a6e02cc660850c8647177428842e1887e))) (q (q (ReplayFast.packedGroup 6 0x33b43af848722921c1416f8433070d033e0c081cf019d08768e985bb0c86474c28085730671033e0c080cf069e0d248d491d30a0215cc2be91248303033c46f81810b420d620c0c8df069e064c6b78181019e1b4c250821d12ea04ec51588fd0df21d0210ec07b069e033c0c986d311be35bc0c084a1049603e4292813b043a29e431185210d56193c1fe91068c4704ec3469361045e290a290c13b199e148454a421d832635bc1df801d11be087439d85e1a5e6296a292c8df12b514864bf9024819f033c0e780cf069e0d2438740cf8326237c6b78521019e29e48e3806312b5148646f834f032635bc51f870e869f237c2f385e1069e149419d88e90a4206c437388d48a4b237c2f388e90a49178646f85e7032635bc4548353067614847c7897109462352292c3530676148482e903f09763e3a291c63905290cae125832b127512867d68f1d1f6a12847e54521a0b20da481f44a186c208bc9c744178b2244f21d2c2950c460a621b4c01d1b450ce63a486b486670efc0af91490ebe26a42438369121e33b216fc52505bd0cbe243875e824b43cc346812502420e94172432d86720ccc528424b9476092a188c01d0621092e4b2824a862308ac82542c18f521c2a125c32f11be0cb4125807b082a179c4f38da10e7e1bec2918078849717841968193065e0c4446f84171e7240ec828904d15da20d4885813f05820a6c970824b1fb20a8c0c0441786a60c441a483bf065a1bc438182d30bc2198c97784170a421282331c1931489178619688df0bc10cb61978663065a282c1a983490dfe1b4c3ca432d83260cbc46f89af00f629e41e080d70e7e436408486e3040a01ac4b081811f7e3f44867822f0659198e1978a0b06a60d2436986630dfe1e560c9832f0f2a42648458f510b2208bc2d78ef08f2b0074825822f215e0c5417b90208cc70cbc0c98a0b06920d4c00e88df00ba26bc6b7807b01ae1e548d886392366060482a88a6865f28ec03d8193065e4b845078dea865f064c03d832f09ca0c4446f805d25de26bc06b90d902121f8c1ab8663040a0b244938c8912ae31ca3a0d2330ae615f428c87470d691286027813f070e27da197c8df14ba0cba1e9c9050a790cbe03d88df065e0cec8d887e306b70cd41ab432f80f61d0497781930e7e0d6c18888df12b246c403587e313b20cbc20b83d30a5e0604250495991be179c4ac84e9132927660c089e08dc7064c2f38995009e1b8a4acc19313b1234e3ef82948e83109c188460191a61e22169c60105a50d6e18888df00ba0d4c1a483bf0e8201ec977835b0326198c2728d6f0301198e0728959149e1f8c1ab8ce50a62249c2fa86630f4e2db2522d2e1027d04460888a8c8e830c441a98349077e01ec977835b0326007446f805d0e821bfc6b789af14ba060451187e306ae48d4164892719121e9c2fa474186920d4c03d88df25de1cfc18883bf06b6064c5228a5d0e0a1b1c3a085090a36138a52ec193149f4b844d74a4586920d4c03d88df25de391418883bf06b6064c6b78a3f83020c544bb4a3b88420c4251bc7270d691d063a08ce50ef90d6e8d88af5146e0d6a51cc13502e128de3008605106d28c659087228623237c188933f0bc21102188c9650621286e9a58a3c86230c446868440862310e40c9831111be01ec50d8a0b06220d4c37f834911be064c03d89e71b421cfc2918a1b062a2c2a517c2052405286e936801d09ca26bc06b90d902121f8c51182050c72128645382c90941148e53c852300f51286493838f22de2c7c65c8ab50f361282505c01d2076413c43cc22f2095217643c8cec8e4718e43b9885c8a4746fc3918960862301ec29188df21b2035c4d7421d8f52237c3b98b25062248944fb91a90c0e250c1a4821d1209148e686852293ef1df451b49f5a46a188e12783ac8a47110446f85230bc3167c4af45238882064c7188039009e01ec39f85e100d636844f388df135e035c0848205030227841a48315043a148c3c1877315de0ddc31191728a47148c91249e1803a23f44b283f68a470c7c291834910ba0c544538b19195e42024eec6ab09d9178668685e093b335bc8ef49a3a096425a2f0c8df134617842cf84409347013c03d81930e7e279c3718995803a0d4c19d88fd07ed1b8e3718a3b0ef21e0451b498f88ba116c97081d503c606aa4c5c2f905d125fe17c89a892ab0efc363885e929b31cc5f882b7186923a69d987b90592230a471c3bf1501188e31e86228f1f2d1497042b391d20acc1648ac089df471c03143fd84a6238a195c75f14e20252194c32906550cbe2bd85750bc506061fe818086530ca45c2832f14a113ae241878f083614f44aa898e8803100427582c90f4a2d0c5ae8f11148513ae6208c3b181e29f43cb8f10880330f46488c89129a30b21fec40107fa0b242758a3f156913ae2758cac83030604277897b85920ff24baca631435256e6398b59059230d23cad2b90f292556269851f0ebd254e95c8bb4928b014474b49438f021ddc384479594a62e6c5da8795176123a64748b028fbf1f7c22049298b22028a493cb09161d248e360862484f71ea413d425582524ddc12a801e91fb08ac97d433b867628c2474cac1055e2baa159cac105662b82473d339009e4cdc06b82a491c708742c343d188f20f4246fc01b00f506be70081ae8807) (ReplayFast.packedGroup 6 0x8f40214795861242123c6c00f27e9149e05580b2877b0ef417144998316149a0e0c49903811d4611e80ce8e83145c9c34043887e010a309d399131d010e0498042891b08b48254043859608fc02143298e8a1d443c6421d9ed61e12097c6a516c5010e10e828f025e2df45ce82cb043a04bc1478639042608543128d3500860a2c1478537084e0eb4920848d0651157e6208c91056e2fea10ec43f043a04bc5be8b9c876b184c132421d876a08742af809f0c7204bc15083530f621e2466747098412290210ec21d0abe04bc2ae9175059508762af821d025d157e04f812f042208541a687b10abe18943c482a10769157e0978211069a1ec410987090a0a157c1da809f049e0a8414f8865157e05140d387e68e131ec410a89230e111be6060801e85971be41658a05059227a232bc66114090af61468092825f04bc1468093057918d610a82a109a90af65ce82bd08662c6c3a042bd857a04bc12783c10516099c10a82a10c6a2ce4369843316364cb465b86568c6b17fc31a84d48f170d1c9c346ed859a3072057c0af017e007a2a4c315275504be21f812e872f0c641a641e9960e07a2097c093072e04bc37f86390d610e5e09782670a921bb44098b9d23c64cb465b85110da62c2c489878b072e27c43ca83f10f9604ec7d946ed91be2e722a4c29106f204bc3068145074e0e844098b9d09ca0c7c8f1932d0a924cec6208a1514f90b2e16582c71879145e8f18cb68437089c1a38222831b07540e0412f825e024c5ce412f88ae18e4148818d0436478c6f48517159645ec376812f0d1a12249ea80a5265a25ba28bcde923c6010c0659107091a1fd410a84330c4a2ab4052883e88af34d414842ab868e1e1210dc35304521ac413388150555063631c8291028a010c1d68457025e469c9208f6b031a007c10d82131739086e1a4821b002d115e1488639075a229c0a280431286032c22b834711d24e1c5ce8f6b22120ddc0358517129923a610a82130c4a490446d44578c720d2418a829108ae0eb2453c291028a010c31c88a706a5239e99d8c3491bf478c24448a7869a0c5410b8219075a18dc3128277248225e241fd32d15cd1fd68f187418df212249968f028e7712348834467992232342338c6a8caf41e477483f120d50dae87787f5005e43bc3fa8741107e1f6c05093a10e75038632b840881bb0374070405380a611820dbc37b15ed06b6825836b036e06b2183c3071edd21f60d981a703d920ce00693628caf146432b478ba132432c25790d685570aac3c54813986a31cc16689fc8feb402c17b90688f774b1c5a0869525cd1e562ce859b0b2242a23c8c7790f021e1c323478ba09642923add04b20311d062ce8e1e8e7702147f24307860e40321b5c36b0d9f0c1c179902886d7421417b900e85d71e043c3878b0c8d079e303836b03ce0baa293c72d0a4d0e5e367875b14ce3d62126c39704991b9e3cf91610f3e1b7a331c54f0dce198a390c7210ec915362a680f101e63afa1b8c01d06e1198e2a7866280cb4b9403246f1823a1e4233fd1431e750cfe19f867e8c1700745c845c58dba204a2d9c5f112cd081e10383370fe9148677980ed1ea9127e00e89cc84bb4d4c12e85c485630ac429043458c16161c2d987ba86831a4c24f433f86820cfc1a24341933a0d044d34373a0060bdc821436586ca0a241b946e784ae161a290cb3b1375061e0608042822335bc29040a5814a044202ac055030d185630a820e865b412c81741d78f2a1d0439d88330de220cc00d832d0e7627543368b8103aa075c3739107136920ce19688330ee622ca419c8c90e771cec3cac01d0be62caa39dc73b0e830cb43a0848311891d0619685e72362231239dc32d09020cb43d9887c8df326ec5a582cd16bd1bc630e8a46820b10cc082438198b60e02373c5ff0f5e175c2e8890309421c32371c22b104116ee2dd8f850972410a36bc6830b0d08c65198233046119fe4cb89c3068626e2331d2690b0d190e2d1895e8c472ddc8dd45bb896a12dc7ca452590761b5c4c34521a22a1382280c307206108c61188f0a89db2d1488a806a89431bd437484ed0f1224da196c01d1656007425584a100363dcc1968ee28943007425044ab803a1d8a250ce8d176d121e3448747126d116e23c8dea882b168c5a6440181ae4b921c0d033060e41721acc12105d10d3e1968a1a8673194422d432f865e31041ce8afc86672d8c5a58381168d0cbe1c88ba286571f8c1c78926865347d400f42dfa13a0bdc80a41b7860e0bcc80c41ada0d212d42559062829306dc0d681ec819f052406742af831220ca125c57324110606515818114d60abc5424121824219fa067ce37049610b4125807b0906033a131c7b1157108761a983490f621b1c3844181859226c2067c24b019e06040c9807b0a1210540e782df2291060646f89af019e092c288807b03021bfc2848a7906661bdc97782630a020874194874514dd0ca68e985bb043a190c6678a6e84c7239c1e086f70ee61e2407591d30c0e15cc51b82628303237c0c089ae85bf0efc0af832f19d906061e080cf0496144453c8d1d09ca01ec23288df00ba06041a488e70e1624543d491d30afa0b9c4ad82df247e259420042df819e0d24284807b003a0ca419584d3142506061e080cf0496144468e850900f6040407c819302be)) (q (ReplayFast.packedGroup 6 0x28c09b8195028a3e0246cc0ed045a0074013859711ab2cf440087d90142001c8a748cb93320c944e448c5886219da460c425203922ee85b8f80916b10f47994871803a3ae2419c7c30e721ff42b58dc89017006c05e8bb6879f231421980cf079d1fde2d086fb0dae48523cac0851c2a49ec9354763951a202c43847218f5217542ed87208e8b1de465146d78ea61d1c3c486d68e67205496c470591ee2efa30ac5970c291bce9b3927b19991a9e2bb85730d4d1b3e12281d688ff1eac2d087450c36199423f86d684d3168420488f904d111ee23d911a8d9b1dcc99393e88d5b027c4ee454d8a9a27320fec151064a07f2339c01b0fc60d5c46c892715d217d2323c01b00864a0231ec0cf020d17de1458e028a9315245d345b980e21586010929f1275152600d867286b7006c3f1801b06b514ae81f84d7803a412a26ac241019d11f603d81d688d716d471143f18d3e479c8ae43e98bba13a21bfc02d041d06be14f81ae86d71bec02c4053a70e014c113427d93362fca10eca651942267a06ec1dd01b906de0d683cf086606b61bf810704fa14ec1f8928106fe09f41028a41036e0d1c069822901ca3dac749801d043a22d421683e90af615f420d853123b21eec1b78733173220dc0d6836a87e3034c0de827c877b1de48a543ab953e31820dbc3ab012606da1d5c43f036f0dfc083848308ca0c7c28888151ece06dc87686cf119506de1bf81070906034c00d9281028a20cc6f7853b1d260e846f487b5036d0dfe05d827d828a034a0f4c01d176d06de14a81b70d5a102418c8a5683cf10fc04941a5803a2e942fb8bc881a708fc06981070176079c0f487a9068e09f405e852b0876069455f8549077a1c9c49141a58f52006c10a9225034a263a0f4c1e904fb079c05e837f07521c9c3d483470a320fc413e83ab0c7a032c173922527510eae1bf834707e209f448980d303ce02f41d487270f5214641d58b330de61d04271850887e3034c1bf834703ce02f41d487270f5214641d58ae5184e023c46088370812251c3b1437f81a62b9405e81e7069a0c5418c837f011e230432941e787e211ac06981e71666244c8768be3236202943ca41e788fa1bcc3828347017a11ac00d8ed70ee6079a23ed0ed08d72afc1f8c0bd07610eae104917511a9079e0f39224870f1d643a6864684b716e445d42578f0e241a069c43301a5088626b89b681a710d424180d3003a0a647b58ee5221207a41108213042a096c986825684b7119418f84e50d99095e03589310f29088600d8e9c83d343b455f41ab8cba0b42069c1ab01a607a406b8e9307520d7c1c3922483d306ac18a822121da3dac0f482090f622a620f4c1ab21da0c54489822101a61e2c00e86d322121dcc41b84dd014e006c49887f702760fc2069d0ed052a034c17c83ad1c86386c3d488e90cf906ae8848f6b0356095c0f480d71d260eac1d4837f04b647bc31a41e984ae1e2c0f4425783560de412b847d196e07a6072801d03d1095e232801d133a2af432e894a83d311ac55e89f915fd06ae069842d03d1034e14a91091ed6006c1028e93074e37a44a180d3036e06ac4ca857b0f0a0aac18c8561081107a62d582950452269c1a381e9042a094c12782a109aa0eb20f4c295003626a49c385ab052a442424181e91362095c1b388f5106e1384052897693630eb43d4852f0ca61d3c491890683d303940f449a7852a006c4d389a988f228924d3c34d06320a544d3834d0b56006c1d1825706ce238c24187b4934f194c1d64763803600743b18fd1176d029e00e801b014d055660c8a8f02aa29ca3fbc01d0fed239e05288e6933b006c52d8bc9179e4a3c5d34995928648da46acae50f091dee3bd87830ec912b625688d491972ed45cd87c726750ab646583fa836f034c156414f829e0e3c0db498f8b561c824c3c01d175d09d6393827491cf239c638497f9526452207fc0ff04891fde3fb8bc0839b2ebc5c38b9b17722b540e68bba9297252c81682f51fa925f62ce9186871b0bac271414f829e2bf2154c2a926562b52154c38d055115862b087b491ff2284884446f88de23fa095c46f12fa07e44f940dd83c604ac06e46f18b8e1bc24bec46f11fe2a0a3ccc7990ab5135e6b784d68c8f188432348ff840223fa1dec3bd12f925e64e489d313321fa44e7497594ea47fa2cdd04d1e7641242cd905c87b308ac1ec4571845615c22fcc6a10bf125be8d383ac92c318c402149598a32089a41cc2eb09bd051e0a393491071247e76482351f41229e16d88a687df00846e1893a83bf077c1f7433d867a247a4a6d2df00410d963958364928702e451748b583ba22d2483c77913f5223653b89068eff01c43bf4847877e211a253c787094d0046008867680b3168402c43ef83a20fba1c9c7a9072517e61c885f8873322341cc838f1749223656c838d160120e608c84e283cf079c20446cb8afa1b2c5bb48278c9e441a010c839104e0082175c77905d51406280830111191406280888c90730bfc17d83011f491e5641c879487e33f2c76883f11f69060e0c180988f2b1e547cf48df8d2e04a446f4923802a295a474c34705422d4a46fc0dd0ca2443a2cdc59b0fa5229e84f801e806300c40168f1890cb27145148b70907f10e402147f591b6089a3e5c243019d010e02187cb019d1f9e362890a8f97) (q (ReplayFast.packedGroup 6 0xeac0a984d500ba0074511832b105a1f840b5432b832a006c3f1846526b2119c31c93d9065614e64458c8884f3006c05e8243803a288a11bc4650036067c1ab805d07561f8c05281fb245e1f8441693350a76157a117c22f0f3e1e8461d422f99161e9c61f41d98b824b8201dc03b045a08bc2cd403b803a18642168fc50076090c76981d9084a3c84077802308463f5411b89a5050a23520eccfc51f7600ec2d181d91f6e09e42218237167e159c79041d9846e00ec1218ed30092195c7dd81d90a7108de01d85a3046e08a44af46578076090c76984251e4203bc2118fd5009238bc3e287fd0f8500ee01d853988763c8201dc5391da600ec32b82291c61195e2168fc50cae3eec7e985910fa5195e2118fd51fa608bc7e9842d1f8a17be32d85910f86437439c41d9810a008c07781d9270914e629c8f210cae03cc2f746579fa614e4790843d1faa197400e880b046e28122f7c4311f8914e67e9809b01da14e47ea842f00ba08dc7e285bf820e195a29cc65d0b1603b4011809b003a017411b85bf1f7610640838a04846f17bc76982371faa14e44b48fb08a7308dc7ea85391e4217bc769868108423eea29cc5ef1da608b400e8237134a009c10787ff22aa3f5432c853922be3eea29cc539084a3ec229cc5ef1da608dc4b48fd4846f14e411485ef1da608e411b8fd31f2a16dc48380548a73007429c8f21087a18668258fb08a7318c42f78ed3003614e22f7c5ef0cca18647908fb1085a090c7e985911f8a19dc3e984231f75199612186191f6210f4462461989ae17be121822f1fa5166e76982431fa5153611480ce8487033c99f8fb104860c447ca4539803a4692191c7b31e5107360e6814500aa177429b8510839b18b4318805509ca17741918537039a19944b5866b0a6e18c448d867d0f122afa0e6c3bf003a0732191c32300a9149e8d781450a72330a0ecd10d1082012422281d907d90a968ff82a50a4e089a099d3870265077e0ee81de8a931ebc38642e1816228820a1c03d02861e3407d80f5013e0b8223fc01b0a910ca62d2847f065113a60c287bb06dd127e95792e0835b06b41a944619dce0bdc76d4345836e0912162c09f036d06fe09a8ac680ef13d47fa4073a52222e202ac631087e01cc162805504861774336801b09d2127a039c2c50bde19b433586650b3e25ac30e84270d261b2403b40558c620152029d2af25c2014a02ac073058a177411485ef0cda19ac33281bf0ac610fc0e98055084e25ac3c4879307d2182c2cd4055837e19b4335856303a60b142e985ef0cca167c30e8427068a01520dfc427058a17bc336866b0cca167c4b5861d0d2606fc3c8807780ee136a0dfc6650cd617bc162896b0f1219f421385d30bba19b400d80550fd600743e38469130501ce16285dd0bde19b4335866500361534318896b0c3a1a4c33e912d00e6074c0f192af0482158c23081bf087e127a2a6c23f058913063c884da858b18c400d807b058a16dc4a4449f9976127a162c66d03ae17bc30e84c10c5a199400d8cbd0e5610fc59c82c5003a1532260c66b0b3e130434189030bc917be1e0801b0bdb18c41b840778b6a015403b83448a4f174c12243fb8092007414ec22d229d09be2d093b881430074079914e810300e487e4001800240ac040865d0cc240b42199022810300048158591045e028480c801d0c7e200441e808101ca09bc9e388ba84df0004815822f0142406400e863f100220f46c38edc83730a3428b40a1814240b42178081204603c445a40a181020004815822f003a06e4137901b0142408c0788d491e66229446040a1814206e2137c1b9053a408c050c26f203a17c4000902b045e1ce4050429d84de4074000902b045e007470788ab000a22c2137c0810832408c07884251e6506e6000902b045e164400e939520310206000902b045e164400e87d71dba2364816865d0102406431f87ff0ffa45543de915f203a4f2480d81b903250206000902b11b240b43eb8edd1b7636dc067823d20120fec04080a188623cca040c65d045e164400e802d06c209bc419873910021ffc36d86d50bda17bc3ec88110eea02840d5880d01020a721fdc00120562364816865d0fae3b74117801d1b72408c33b8913203a06e480d86190eb621c45028f330a4e3e020dcc7d71dba08f4000902b11b240b432e804f045e164400e8db90b820fec8a493870e820a6c04b82d1101e1ff41b093e71e6624ec7c08289016606e2489c8d9205a0004815822f003a383c2f888ad115622c480d8005a21a200c65b91350886001246cc001205608bc2c888d9203210bc21e90231e66108c3e9901c91b30004815822f09ad1f5e6dc805d0fae000412281b7205600746e687fd0f7a1ffc8aa8811045e23648168d7b0ad62b0a46cc01d139a091446c829b0c622e7246cc2d10cb220fa3ebc001205600744fc901b1b9a1ffc408805d045e1fc4552829b0a2e06ac81689bb000240ac117801d165637a491f828b160a404a000c7d71e6613540008edc88d7016c23547d78fae10ec80c47d78fae08fc18890088faf033c76e87cd803a1232066c591046a03346e6475b8b2203349f340a38fb222ba000c01d045a1d6c05188d9205a03b4116801d00021f343eb898908464072051c8d9205a03b4116801d014610e480c49078e0e47ca051c59d1c82) (ReplayFast.packedGroup 6 0x1c5c45e86df0b862b0c2c586771156119423b87f9186616bc7e041098cf6073433c408782722e741b88631029a14c45ce837105622a4423284e513d2042461d8201010e31043cc8891116e05340618c3518721c6c61d8af1100d05365ce82b106e205dc0438b9d056227a457e8a9108ca1394620821d08c603b42234087973a0ac42ee83710c5e021c4f18a91094a0c7c1a386ff0ef6119410e8c0f06da0e9c0a88c3b15fa271c61a413986e20ac45ce814d0272310431784a4829b0dc41588b9d029a05de14b8c3a82bb05dc0bd8c250746198a0a6d1ab0f3e27a4100855102ba2e7415890b306e218c410e82070f7205346558c41112622443d5894f250e1f8445e91790cea2bf44398a3903523f3c0768379252905765ce82b121660dc4232894f1882053605f873502722ac48d589e9021230ec100821d040e1ee41dd8afd00ca303c35e830b02a203cc88f4139817e042461d837105622e7447685dd102e3634607831f043a054409c8c3482130dc41588297173902fe1b882b1173a04241588b9d017e42cc8d5814d02ba28241c8833d043905760a68371173a253c943846502ba26b20a6c371173a0ad40a68bfb129e4a1c2328ae302bb0e3c947821c817f057405f821c82bb0dc41588b9d02ba28243178087094a4a1c548834709ca26b4232887713bd05765ce82b10722057454884651bee0cd410e415d8bda2e72082c32113bd02563188bbe80cb1cd41b88b9d155e02541bc810500ca2ce204ac371173a025438e8c2507420414032c63100c9025661d8b8b13d20804960406591e20b6c16e8371012a01944534105877e1cd48d58b9d056242cc1b8810513d230ec5588201040e05741bc8b39030a153c2658465048e09f436884090e2a0a9c30686750bb2174c2e3415d93d230ec10091ab17162422082c3bf23562e7415890b306e22c4c0a683370d420e441018dbf04fa280436884090e5204120a6c2b5066e0e440a68bf0820b132c10e8465251d02fe1b882b1173a09ac0ff8335056a2e741588371017e2fec99a882f112e1e6c3248bef020a042614b8b12820b2b3427a8bf0817f1774317808713c612945df86770b4e191437f846507260db41bc8df717e9025610b82b080cb02fc4c5404d808243f2010c5ff00420824026806508020412032c04d038a0082026c065019e01c4145804d0c6e0f8c021856080cb00842ff84011e7900860f3805300ca380c0848021009a135406c870f0fe6057426a870f0ee6025c3ac874d0bfe025492e838711c60f444ae81330ebe182c826415d819e135438792db220608441af8a7709b104260f380cf01b201342dc81e681b31d440f3406580a600840f3804d0ea2135403240d5836e0d22029c2bd0866033c03780710c6e0a341458021009a17fc39f805306264c0447590e3225a10e402182110a024abc9cc926d0211014e146873f0c6e0a2c010804d0bfe1d440679253009e140408480d900a62d4c9c38dea80a7076446682a111b6014c24e883880cb1c3c10387f3036100860108fc701a90086010863900420354319815d0385008601080d5078201342ff8065051a05b6219917080cb24d41a283ce8043013406a80cf0ea20844010828b049e2532010c065009a1d44010415d878217fc31a851081ab10cc6d681070c7a08f406a8065009a00860a2891b004103560268065051610e402181450041024e17588f50a1d01964998dad012614dc0ae85ff0a120354032415d8bfe003401c92db1286099206ac205002603540ae83b480cb14246d6820502da134c03293490f5901962ff828b0c9a01920b6c5091a3a10cc6d694070e7e05fa0a9c6890d69051e4028eff02d9013666b83cd028e033c04f85a50eba380c038868b0d0e01341278251190a0a843c487b50dee1124957845b0266029449980b7086641da026c6870d1a15f40a380cf0b4a1d74701806f00e2089c98084330099051e2d282bd0eba380a099c01b048604260a381330212033c038806f017a119439f815309aa32dc9a183e31c4a15cc14a8299044e0d6c0f784e10a220b044fa41ef8d8a34744d5419f81ae23320a3c01b06ae033c0cf87e303f6054c362831f02660424038806f017a119439f84d526860f8c7128573052a0a64759837909c6051c12a8abd0cc205cc4ed8c89183a20b43f081fc833f04241a6413382a602f4232873f019e01bc099816b1a3a05fe65b84e282d7137c26e85bd07f104ce08480cf00e201bc11480bd08ca1cfc0a984d502d607bc1ad819f0266006c3f180bd09ca133c4ed817f250e119c93e8c4c82ff0d5c49390fd026e3e147898f8702fe3e420cfc35b003602f4232873f02a60d5c26a805d033e32dc493806b13b61394195813708a507be23280bd019e0424037873f02a601740f7819f196e08642708c7f0f0e1a3c31287df24490866272867283df02f4232873f0a2204ca0b5c96111a5042665b801b017a119439f81530da2033c980807100de0d5c02e8d6f19da139424581290d2e233c08488470fc607bc493816b07ae389414c837913b604dc25f88750fde1f940ce81c9100905ae46982190c49054e1ad827900360d5c3f181fb02d6054c3f0882d003a288c0b98379053210e43234173957614e20a9c01b06ae1f8c0fd83ab02a60174052817282d7006c0b58237124d05ae00d83570fc6))))) (q (q (q (ReplayFast.packedGroup 6 0xca604f83288783027c36b43bf813e1fda1dac09f098109a604f826881a7027c069436b813e0daa156c09f055903fe04f80fe8757027c37841c1813e07021d3c09f10f905ce04f81728683027c1a04393813e1a6a1acc09f06b104e604f81388243027c0904149813e05221c5c09f16b50e1e04f872285a7027c1694385813e18021bec09f06f9034604f80d084f7027c13d4045813e01121b8c09f0ca5095e04f825681ef027c07b436f813e23ea1b6c09f106d0d6e04f892a86af027c4864059813e016211dc09f04750cf604f85ce866f027c44340eb813e03aa198c09f10bd0cae04f87dc8627027c3e8408d813e0232188c09f0d250c3e04f87888617027c3c24303813e1a0a093c09f024d012e04f804a85fb027c27842dd813e21ea16dc09f09cd046e04f811a83db027c0f642bd813e245a15ac09f0542173a158c30100750aae3279224854f1e0424a429da416122213fc3a1049e0a4a13ec3a100e509e635586a9033d09963b6830e8403035c1004263803a20841fb42558d46100a056c62f263a027c31787ab015a19d2124c00f05b61212123c09f0b3e1bd437485d510be24145ad420384aa3e5c21d82471f4209547cb8f1504064cfc764420384063e8c59e88010fb2080c7d182651f3a0a1445780070b2e03bc14e424784c63e742e18247123e080c7d1865b0491098e1018fa30cba170c123891f04063e8c13c8f9b0be2098c39c8f1484f3095420c8f96849309547cb82031f46108421d8f9b130a3c52123c2551f2e091c1018fa304ca3e7432d842108763e6c78a85f11c9a1ce44558229221a24841248d0e84cb09542168f9684c709542188f9684ab09547d0820310863e8a12ac7cd09aa3b22123c247017a02fc123c2471f2e007412a8fa109aa12347644255803a091c43c8f96848f006c00e8bb7048e3e741018fa30cba3e8426a84311d923c5420c86811f35091e00d82031f46007432f8bb68407091c2198f9d04aa006c21f82430405095621f8f1508663e74078801d048e2732124c4451f31091e21c8f9712c20c447c1424389aa041a11bc4650b7d08768cb806484331dcc9f5922500c9080e4388fa08403093c88382130f0607f42ac837480e7093c1b781dd00e507f6127829083ef2a340f7c13d1459079e4b0829483cb1a2c9a741e18b6e188a0e2cc3516b20b1c4fe41b7803618c44e641a9803a312459540b3813e02ca0d1c055148d06862ca915e82ff027c2b641798f6611ea095c12b0aa211ba010c01b004105de112857d0ae6209c10f4173855609120b7c94509d50576474824482ab1e2c12241478026104a023c331008d04e62d084a081eb0efc5184077a0963cda032c06500ee006c00e80c91d39014e032801b00ee007474e80bd00a5032605e80be80ef01940438a7d0036007474e8077074e0e846208c25280e14dc62687e3186a13d41c2407780ca021c00d801d1d3a2bf40648c4107463094032808714fa006c61e8535189a1e8c03b8c348193019400d8087187a1e5c53e8afd03e20de443980c90a5230d449c8c388193021c032801d00360de457e80f510e6139461e879714fa07c40728c4d22ba224c44887e122f24b3c0d081c902f203240a3840d0c1e11542618c3481eb019400d8087187a1e5c53e8afd03e20de407a8c3f0272313461a85290d3e04dc7fc8c3882730de419e40f5810e019400d8c3d0f2e29f457e81f106f200740728b65189a032443980f5039205e409c8447080e183c61a84f5098611542364139987a197c50a8c3481eb1e5c9678ff70fda197c468824881931a9461a40bf8036032414c408780ca006c07a855f017e021c5f581fb25d620bc44b8139189a0e2c600413980ca006c05f80f50abe4bac41687e1010e2fac00e8e9d1802231c02e81c481eb019400d808717d602fc29d8c13071e05bc60040c980420a42043c0650036021c0648535170503860fd838f066a3dd48cd40c9810e019400d853b1826019400d80bf0f4e15440fd801b071e0cd409a81a302e637dc04d882d105e11943f087ed020e123c02e92d0810f021c06480650036313405f80e1066a03d2086c8e51ed503d6a03801b22de37dc27a89da81c3021c0648065003631342af80bf01c20adc57180f504fe2fc207ac06500360cd405f40e180ca006c04380c9189a157c05f8b11066a006c13f8c7280a7006c02982988193019400d83910abd014e0298290810f019400d801d1d3a021c26a81c4810f021c06480650dfe2d92064c065003626bc043855f017e0e441a3831f0f360b140f0805d02aa45ac2728b64817f299415b8a94810f1ec400e806500363a744d78087048a01bc5ab85a5017a2bd405f408780ca006c00e8e9d010e26ba05fc09f0f622d5c30086b4810f1ec4104801b048a01bc0438b57013e1bac5aa8acb044e02fc57a8299052a03842398367233a14b41d640bf914203d408640878f621c4413186c280cb02fc1b88b9d0c6204e4272808723562e7415890b313d20dc464f8c3b045e08040328c410f56253c943867508ca2bf42e185d90ba623e47de815d1126224445e917901921ae40a6c09f0811032637286e706060bf40ce4065973a0ac41b88087216646ac09c84e513d2327c61d820117c208bc064814d15fa019453b8c0f273630d20a6c6a112a207dc1ce81e5081a224c3b6876f0e32) (ReplayFast.packedGroup 6 0x1d642d8541010201d46a98131961e04f46384081885a002202fc3b503360eca004c07500fa00242c2402b8a861504587852916190026301802b0096151c210843909e6144c1e5808510c221543ed88032686160c14287c326fe2ff4098805f001101d6025807526be161203ac07d00ea151c2a1854118c614a46324075841e099c025808126be114470981a7005a1dc42a381cb038e1dac2cb8cdf19ce01d442a87db11124dfa107c5470a8200745da84751759069e2198e2c8103012c040935f1c1902060408585041e15fc0d38f08841f4cfc2c183fb034f21144288861034d0206040820f066e212c4018233081a38b219bc3fb09aa3372119c081167a33743e58dc50b2e0074201420f8102389c784884510a22184709820f0466107471642339c4e3c2442588030b160a141bf82331c8a3712107c0811c4e3c24422885110c2384c42088a30b5e337420e8d7b1c5902069af804a80fb012c0408d0b00fa4d7c68f407d80fa083c0408d0b009612a4694933d05ef14c40a242718d0a045c24b420f8a6634b400e84011a72012c107836b1a6619740d0841b1a4901f601a807c841f14cc2a185410aba14bc64040818a6602042168d1e81030204299804b096200cc25b8d291a5a1a2c2ae820f1a6616841b586fb0e8e1d4c283830309a20cda107c5330b1e10cc20d8d39071a34920f9c5fb05b502060408d1f006601f6299841b1a4a10cc03e8d38810310b4299404b810210b4025418f99be384a04ec41f1cbd00a60148033199101f65598cde80970204025840500fa10d420d8d391a3e34942f88cdf221a20d445591311a16012c2028d3900fa21b469a8d188103012c03e853301020274266818f0b0a12ec4f78602831f012c21d8532813b12bc04e4081809614cc040809d88761612040c07d080a144c2c9804b0a6600d41ef8835221a337c026c42909e5012e025807d080a144c04e84cd009a1614040818f09e502062c985470102101a0d9c51b18dd063e17b81f2809b108427985471a1e21543ed809d099a00b4142830926fe0134301409d813a16140c781a7884213ca0c7c5471a1e214c3e080811bc9027601783e08097012c03ac5470a8231c423a8c5e809b0654026404b809609c403e8075085a027420d8e12813b151c040c593050a31e203ac593096a106c427404b80fa09c42c9842d08a6012c2a3841b0826384a025c45300fa09c42c98547005e0f8425d80750836012c22340758aba063c03a853b0a8e150c2a0841b08f214bc72d8a1f163a027467340758aba1504646404b88a615740c7937d099e134c1078081007206cc0d383cd009601d2107c271083601f42c98547003a339c674820f1c71063e2a385430a82063c64e44538d4a01f2223cd5b08270a146734271880a09c42168e2c84e3101403e8599005e104c74f84b5080e39a413884471c9509c6202807d04e23aac25a85450a82361441a883b1082220c1fd84fb19fe1b643e58dde888f151c2288c5e882700bc03e8599080a150c2a084711b0639a474a855d0a363202140c281232509c625a8270881b2114428841d10c2384a202c439080a103403e859908e210fc200440d884e10cc27942718a8a1504138440982ce220c27f440790c2213470f440588661612201c22b06fd1006219853287ab218421384f285030a0478442718a4a36120f9cf530af101f603e8eb5099210bc7198437083a34ec737859d08e1068666f9101034101f603e83d51c6607cc729900107f507ce1388d3b07aa38cc03e8597099207cc23882351cde11ac75843fb8a8e151473f427189920fec3fd910d19be09c21fdc07d004e165c1eec01d27a10f561ea8d3b086213221eac07d099210643408e6e85070a6c043407d9a0a01f426a8eb080fb132403e842d1c6501f650885ad099201f42188e3280fb132403e8271883e39ba03ec037099203f403e85470a8617c420288551006153431f407d84e20a0c6c9807d1c0d0e361ee884d19bd083e00e80350a8e15141168049041e15bc1f543458a6225fc284427b8092028203bc07704f603b4825904120720b062cb83fa84f7412c76f42778f6619d2021c04305310806313861b04f504268598108817302e461a801b059231ca0e0c0bd0c7902e65ac80b9130d042e10288e501fa070205ccbf102160de405c8201029d02e606b82051bd202e408681c082172fc406b8c350422042c1028de9017204348d9807103da119406b84330d3a209436e83e511cd042e5f88213042a0f5406b810b09aa01c43a882c1017a02fc13b83ac8583135406b827905821c3c1f28d1c84ef48f4127896d122a0a548d3862482172fc41098211042a0f5406b83450bb608fc4668581080202f438491091ed602fc20183ad247a093c13b865519a2042c8a8838d0a11100e00d85fd0a45100606b85db119a09e415a80bd1ed625bc05f434587aa2fc41a28279017a3dac05f83ad049e469c667829487ab2fc406b8c350ec610048d9821108ca37dc64283d4880310045f843d587aa2a8a200c211069a32143b1873304220d3464281450ec6035c46688150a223e3c4b883090d1a41721eacc2107aa32921e8c32b007200f408143938f560e4a1e7c773220e4fa206ac0d500760bd400040d585ee24fa04fc09f01a90f3604f8ff2854b027c1524345813e0d120d6c09f0359)) (q (ReplayFast.packedGroup 6 0x13600d8033003a01344ab8b9a809b00740268b30809706541bc801d0576255c38f8b95062a4722019c02f003a266400e801b14b6294405382c9042228f2017c31f003a00bc019804b1332007400d85e08097007418f802f0066012c4e7801b009b2f241648ba4809700744e381511392006c5c782c9170900be18f801d009600bc4e3815112ae2e12017c01d139e2e3400e801b179204dc0ca8773028a00bc5e5839904061d441d883a901a61c9c1b7404b803a296418f801d1332006c52d87a3125e226c4188ad114a100ce51e8b31143a2c9a014c31f00522e92017c79d04a900a63d188d7138d009600e8962801316841878586800700240148003167e06ca001c025005e12cc00481f3009600a42d080030b6a009401784b3006601342f182290012007420f8e5f19be2154401863e809b00a402586f5004a00bc25986590bba19a403a830f11de181400e81a11cbd00ce0018029004a00bc25985b50096168400485df0cb200740d0809c805f069c0148003009616842da86fb0bbe14fc0e686590012144c00e81a10099000e001802e8053000c014802f834e1312014c1a70afe00bc01284b3038e1614019855700fe012c01484cd099e07942518972805300a430182ef022d00ce01981c7036500ce0178025034e12cc2bf80330c0600a426684cf09460bd42bc4033834e00942598527009500be017808100060024107800900a208f4997402f800600240178cd30aae0ffc6e5402f8102000c0d384c500a200bc17f8602805f00240678895028602a4059402b956e1d02014c4b11df222fa012c02900fa00cc015802f00d200cc03e8cf90b6a012c2d08029004a12dc37e85e5003a0a0203ec029004a12dc0b2823280d300a401284b706d100ce26a8029004a12dc01983690afd00ce00483ff005f000c0178ce30052009425b823302ce372c3e583691c8d00be0018029004a12dc01980090a8a15040b284fd110620ec1ef8595087e392a012c003001200bc00481c70b0a00941ff8cdc804b071c02580251c4e00a403486fd05fe3712034c5b5009616842c28287022a179432c86710cd238b4114830f003a161c2f586b2804b08d4012801d1b99009602581c7005235d470e868b02ca00942c285470a8615142a087fb100244343e7888500d2140c00386d31d4a384c684840b0be238b2014c0090052065c014804b00fa4d7c2c28009007a4d248a98e1d1b3e04f40c7407d83760022017ce0d08621312014c029005e01f2107c435098900be4f780088053000c00482851aae0a7452582851ac612a40018d57009615142a08029041e35ac01785a10b6a13ec36985e5045200742c6420f850a33240148d630952083c13881691a9509c602585430a8a22fc41a8867092609c408783e71a890a761428d630952000c6ab86030012012c2a28541003603f4014802f09f61b4c14383691ad50a1e2d08bd8850b4d94004428184523902119c5450a82398c1ed420f8a8a150425484fd005f150c2a2887f1106219c41d802f092107ce21b8e9e8007002421a81f3038e00242c28513000601320f9c43f0011072e47085a1180a07cc2c340038a8e15142ca8cdf000644341f5883527c5063e0048437083e063c71641c7809616a401f8008836716140d3c4350011065e6a984310c05045e0048e850af101f603e80088103002421a858280fb10d4301402f8ad20f7a015c2ff19a50026040802b0a520024015802f0a8e150c23a8c9480130024015802f0a8e150c23a8537162d0026015802f00961dc42a385430396071c3b580090ec211d44448c9a801300bc015855d022e002403e81971ab621848868433106a2bb46b84197801201f40cb84b71bf900ae2a185411902216c015854118e214bc3b881cb038e1dac2a088891919045e17b81171a2904f68828270822f00bc23a848309020a72040c41b005f002404085130b2a04f4301807d005e012c8c98471106a13cc43381a70af209c408b41a780fa002404085130b2a11c427981a7009604f430190f50d1a06cc363857f0dea0b4c37a8937090e0c0c48241b38102144c03e8009005e46348c941a780fa002404085130096467c1db8287034e15e4346935b10f215fa0d3c04b233e0bcc1db411799fa1332040c04b26aa151404084cd0a8608cc025813d1d5e15e408b849310d222040d983b70a821b4c10784fb0965020609e804b0eba1694301868b267a069c9bc851d010215fa119c13d03660edc0258eaf0af2002425484b326aa083e02586ff05da155a0d9cd350c0504f6004820f0a26165409e84cd00fa150c11984b3096e101c0d984f28467083c28982330afe0a04262804b027a1334004868b07ae133c6638440850301f4004802f050108ce025813d099a01f4004820f0a261654345802f0b4208cc25b84b30df64de439a87470ea61d8418183b70b0e065c14386f30f2a154c30484f28467012c2d0813d099a01f4004820f0a26165434585470a86101c2798e21198e048c24d840f0ca20bac2c383bf0b6a1382107c04b027a1334345800900fa15142a081a70afe109c68484f30da61bec37e88610966155c42984b70811069e004858f00fa109c23884f2827b01f400484b11dea21ac3e0885110760f1c1ea85128103238416d40758b4219c416d83030bc9002600485470a8601d423a852918c5) (q (ReplayFast.packedGroup 6 0x3cb407689bf0276265a0c7c5b7019e015c11281572462445c0a293570a761ac437d802f056a075c4d9829482e316dc02b8225063605ae88b893b1a6a03520b3c57b0aea047a0a9d387056a1d020a1c15711fd04f62cf8244823f179402385de822f4b8430941118e5e0c4a074c7b30aba1efa042c707005d01a60428047019e00bc19d8263010a01a4338802f008e03a419d904d019e46b497090450222109482441119dc603cc023801b088a1b8c4de40e9810a011c06781d704ce01a43388055005e006c65d833f1dc63cec82d904d0dc6001a042c047019e03a401780690ef21ecc2db8085168a4abc0eb824f154103a6017804700d21de43d985b70a2e021608888a880d3015402387bf005e47b424089ab067600be026802f008e0d240268047011a00bc02685d10bae192c17e872d0dfa445c02a8c0b008e1ebc0748069010a0a7c1a08117074e051208bc047003610b408b40e9809a01540748c0a822f018c0e2402f809a175c02a87af0c96045c363802f0efa054c2a44117809a175c2e880470c96006c4ba81391b222934129847c809b192c5b487af009904263d792050c961874027c04f16d21ebc31480d104bd02166b784ec800b00147c58085085a3e12002c0851f0a264c0428f8508ca00140848ec7010a4cfc7c24109810a3e1411681090b2e3e4c2118f890ace110c2228cb71f0d0426116801d010a3e143e98f890846001c7c94085810a3e4c0848ec70a9a2462042c01d010a1234763410987ae0422078c5b501a502160678229010a135c7c24085885e4cfc002c0851d8e15347c88f8b0cc2045c08f8677000a10940788f12800b3e4c7c5801d1f1217c470788ad115622c40028f8681e303c4502411f9f223e2c330801d087a3c4c07881b71409045e7c880e5022e3e4c21e80211e26206c7b6411780363e2c43880bd0bde3c4a042cf911f16198402e80f3010a19dc4388bff140902167c88f8b01e608e4330801d087a108c7898f89010a258c3ea880f022b0b4414182d4821300742468f8481a709bc023853e8147006c4e6408d8352006c0e1404f84020ae2026c4332409004e0f0801505d1001e077859706fe453c400800701450046103831f01a61ebc00980110afa16042bb81a30b9a1a342e2808d0f6d004618f80d3002210cc009c31f01a64c74009804d042e1ebc33a8d8d0cee3a5c2ae8344809b034c18f87af240a2efc026801381a60cec3d781090cee2efc9028675086a191402780131c7600741a74109863e0cec3d780d3238a1b1c4aa85890b4a10cc36385890e860044526868d0d9503a621a829481a7011c4b240b391ee0c4a058c3ed088a108c82440a98042489204ec655144a145a048c435003611e42198773144a0a52047c145040a0f42046d3970a6e0d12040c1bf03ed01fe3c086c5055901a63d7877d0c0e23bc188912d255d01665b7863a808f011c2ee805b216617642e9808f039a08a4046867100b223e40a6842d00b2205403f8477003610d4297806904ae00543c683f9010101663388815003a196402c8435012210b44be80630622161c2f582c30c2e22c4401863f0f863d52048c42d00d3007432c841b015239043e58069207d023604e80910bba016c214808c813b177402d8815011e02741208cba813b177408487ab00b620542e1801b013a268450b8a19073627b204ec5dd02121eac02d801b0b86205409589e91406267c5038a0906860fc2048c5dd00b6006c084812b0f5620542e9808f01220fd4058809d267e32ec4f489ff13fa280c4cf8a0714121aec1a18d10813b174c04883f50bba016c40a801d011e073432c8229013902c62ee805b102a00742ec808f039a1964114803f013b090404e40918bba07344eb805b102a42cc00e85d90ba6023c00d822927aa0244059803f01a6161c0748469018602c4060820b1216270428f823a81d3425c8f88e408167275c9ea88150166034e34b89768167007400d86590b0e17ac0598469052a094c02940b3a1a21ce47af40a9803a390484990a30b663bca050c1bd053102462ec85dd04d21eac9bc408f8bba016c288408d88be014a034c2ff0561016e3d984810211011e00e805b09ca04b42ee801b00d2294c4e68bb903f2011c0458b8680d3177402d82970a21016e00e8ecf00b617742ec839f04820734114806900ee32dc0bc881504c5022e108806480d31774103405b814200f42ee85d9073e09040e685d30116074c0ea805b00d2023c04882a5094e35bc8969149196e237c3248671075501a601e801f023e05ac224806908ee392202dc03d039a004c02d890b086a275a045c03d0bba17641cf82410ba6077c01e835b0152022c047808d02be0a92054c35b104a288400f81ed2292047c18580e302d502867678241039a08a432c83e9255e007404ec08120963bcc851908d12ce165c02485f10142424c20f89a281033d9c8258ef321461484160908c80ff0e4c358407d8df619044318e65077d01d63b080be80d30bac207816a809f1464111404d848a013c4ac4003800603a2025c7550e920532019c24506de0e5a017c7050ef900a618f801d006607c409b8029139e271c27a8555039222448bc819d071e272a014c01b006604dc0f8802f063e0074026834704221f1c0d2855512ae224c4488ba700521f848bc9157013605c402e8f6b0095) (ReplayFast.packedGroup 6 0x9ac00b40a1809a00e4122804700ef005c0a2404d8692002c01c80a1007a01340208b45238a01da050cc530be501361a4804f0142006c315862f007200f40058c53044a087c2f9857d168201344dd81990d5e02ba050c2cb0016019406b80a1004205da050c349238a00e4020803d0016314c5a285f300ed005e02780390142010c00b40a18116013c01c82cb008737a403240178596002c0278039008200f408580a105320a44021813d002e0a845ee824f02362532050c03d02120284027410b809e00e4020803d048a34d40214109809e0a2c0844017802e09142db82268213013c01e8456809f1dcc046801d007204b409b831f0276013c0a2853b026604241b68715021603cc528899914aa297c99381ff0d4a0e44306850c821702341a3801d06a22eec3cd84e5003a0e4427b8151170d0426088808c809f00e40468109009e0442084c13b0265013e09d808d025204dc09d800b009e0424085404f8ee602349f486cd043615ec027413b826e023401c803d1ed600a41628145040a14ec56586b10dfa05ca09bc137027300a40324137807202341228133811a04a602393ea824716ec003403585862fa47d784b9215500b601a802d1ea1046e2ea8138823320543f380a4804722a4287802280b7006c046801d139a2eec5dc8a5303f22e6c02d80ef0c1a2f341b1405b803a294c02d8011177200745da8bbb16de2dfa02dc01d15aa2ee45dd808d14a60eec02d8bb482233bec032410b80524faa079c01d2586296a014c0f30052042c00e853b15aa006c14d8a53268e2edc5cd8bb502a21e9490680b8821714d4014407f8f524abc03f86ad1aa100a600e802914a5040e08892d5062503fe38081110dde0972014c0d7011e00a207ac11b02fe1adc0814029853602e4079808d0ee6084c06b82110152007407f913315aa04dc07a9305003a2b5409b8029021503d6046823f01e900a6072801d1f8600a49a380048217006c5e48ba717a211fc27a8fdc81ff023400d801d09aa01c43a88bb717364d1c87b800527b204dc08080fd15aa1eb41bc8df712a503d6192800481e70074988808c81df011c19140dd82f64b22069ce65242902c62cb8832814704cc996409b8b5e105a040c33908ba1a2c34680dc80f3168408f406d84060bfc56b406b8452033c78140678b6a4e5a02fc0f50b8a015202cca07191e0b3461f40558eba1d5c02a86210c66173429a8511102a001a02bc14510e6001202ac7570e960c0c2cf811f128e0e1a01fc0f90215001e011808d000e08a429540238046001c81f4023804623f477e4007800e3b8c0d883e28047001c77181b1027e0904034895e800f015c0038431209a109421e904920b617c40f54007800e008c2ce8439207d008e02e80070cfe007479d802307ba20043ec8989084e4122003c01d1e7600fc82c805d20b6015c02a8229085a001c826405780ba098a01fc03f20b6015c826865b0b86016402f80bd0cee4fda02fc03f00ae41342e1805d1e7603bc33b823680af170c02e823100b2099c02b405980ce119401f85c3249e1dcc00e8bb7166a09dc02c403f80be00fc033d04d01e60074051887080bf00fc82685c300ba017c79d828d048a2474487904480bf00fc82680ef0136170c02e9247046d00fe306803f0b86017436785c300ba08c413383f680af10b41fb4055a24e3b8c02a8415208a012401386e301e609ec03385650b2e1f2482d8841016101568b2805520b63b8c02b86812091015e20c904d00363b8c07786e3137500fe217905a801f01ac02f85a1007e005462982290b6e073c00c800f01a6047c37481531216007400280571c821c4c17a8a8f2072400c2638129207901ae02f85a11d59017e01f801518a608a40079217003a001472083092085015e389800502ca390476f403f807e001402f85a300ad017e01f8005001e43fc02b403f802a16842db8227001e00fc02f864f00da034c08f8153095a1bd416d806b0e5a0d02036c5a121fd017e2db85a1001e1a2c87f80d30959015e506812901a900fe0408241008e015c88b81e303a6076c2db803f063604848a882e7024a0b8c07f81610aee1a54348805f0bd2093c8f1806d0bbe4f54282814509124cb403c406d9142290202fc081007e445c0e9831b00ae16dc0f1812100be088417386910aee0b8c09280470bbe1d0498d835f09560e0202fc1d303c6048417386950aee011c2ef8773062500fe2db816b01a605ac2d08081024600fc756805e807f445c040816b007e01b42db81d303c609040918119008e040c114807703961a2c25688128233020408c805e824702040e9816b0b42011c2db81e3048200fc2ef81030ee60cf41e740778b9601da036c0810b42011c02b85b70bbe4d34036912d02a5031e8258372815f118418b80ed128100fe88b803f01aa0464057403f83c6074c0ed85b70b4204ec0078019072a00fc3b99107056a047a01fd1170276046400785b703a6078c0ed8019072a055c0ac81230b4202040238057119a0d942ef80d30d5200fc21484ad0932031a09dc5a10102011c2db85df02761dcc09c413b8102017e03285b701a6168402385df00ae078c10888cd02c2054c354868b00bd02be06a9141127502062db8057044a0c6c0ab911703c6074c0678171031e001417a808d1db608b409d80af010104ee0678edb0206)))) (q (q (ReplayFast.packedGroup 6 0x426c9f580218042086200ac015011a011c9f4808d004a426c2cb823f20760904777802b0ffe455400e80451fde333439a87fb2216090c05d8ad50852424407391a320c20d541d74025808a3fbc046823f20760904777802b10021f64213843f21223d440448024808b023411f8047008a0054496844126ca023411f8019804640ea00ac08d047e40ec1208eef005620043e78027008e08a43b9801d0052084400c92e1211600541a59097008a012407f8b90809302343b9801d1ea2110407680970546040c4bc40458b3e017c701402b80ee0c042cb909d0056426a00ac773220e036c7f7808d04823bbc00c908b00920f240148027047e40ec02387fb009a0054005873b021e020c7488f5080331dcc00c81d5220e0234108802904823bbc11f903b003a011400a81af1ea203b446540458ee607548838029011a0904777823f207600744cc80ed1ea206bc011c2ff1f51006604682411dde08fc81d80470032019c84b81690099006600c808d0426090411f903b008e07b465b91b712da002c00a804c8033023410980e32379003630690990cee04b2000c433003203f414a800109ca006400680f909aa008c06591070906014a011c001003a04a2000c751019e01c407c81010656008c241800d09aa1c3c067801900de01c407e80f90202289c3d480450a7a106c000818b02421dfa022c5090032033c037807101fa03e408088e505ba106c04c4001801a000201fca7d15a228d2011c4830ea2081c2888006803f067c0324019885a04e403280cf001a008426a85ab08f2120c037807101f2040414d825304a2067c00f80f50242049c55683bd00321a6404980d28033003406784d50f0208443a8870b14ee008a006c0750d6201d4067807101f2040406e86f70dd61bfc565832b16aa4df42ae800d007e0f4c0b7915b061e0d6405b806c801b03742ae937d00ea2d54067807101f2040456586ff0dd61bdc03780fd003611e4022837d003200346b69149144a089c075830f0fea096420840dd8ea2033c03a8acb00de4c3407485c501ba001c067807100ca00a42418251023103a604580ce801b106c006818307a5037606784d500ca08f4890922481b3053c1014075820203e407e853b06ae01d43b0801d27160aa4101404588f203e408080450906033c07e810d00a201c40c5853c818f2c444d682cd15f9023e127873080fb1bf401dc1670b42047c2d8803b04950106691804700f9005677781631f51004e2db811f00ca003e009800f047e167c14a8015047e175c1a94013801e004c18c80d905420dc2009c00f047e0d22007c0410b4615dc13380dd001e08a4032821105ca031a007c00f0bae006c06e80d90082168c2cf8577250e004c334837100ca01a40748507038a1b442688a1321c2314a009d29313ae004c918400f801e005605e82ca801f03642f3801505361ea406e85a30aee1d3c165863d0122035c1b8877d062602e404786c5001e13ba06ec9650bb6081a06cc0410b3e036411f857505320a4c9d182110bb608a42d1928704ce053c53b832c81b30104943857707de1a9c0a28abe81a7018c05c40418b3e0e8c3bd8040802b15dc2db87a90bb648c48dd81b5002a0ba439383a308b1030e16c8823101103060a288dd000902960bd833503ea0e3c0a882d904e60f143b3876919e202ba040c0810c620204316843301a2020606c883f27d501e63d487211a6d002600486f500f1010637080648057090411480470b42037409d80d30df61ba437a838b018201042ea8331077217dc01589010d16136c21986890186045c1338439084e06f40c38081014a4cb44d141178bee0eb439883d2818714dc2b183ad03a20dda020c0470b4204ec06986e90dea0e2c060828f0662175426a8bff02da11e402040c1808e168409d80d30dd21bd41c583310baa002406084d501222ffa060c147008e04ec06986f50dd20cc406e83b90182122499690e68183011c09d80d30dea1ba419880dd0b420ee4060886f028a04fa060c0dd008e168409d80d30dd21bd41c583310772054c95780c1052210cc08b40c1886e030c21580c1028a02020a9c9010d161bec0cd914902a5051e023813b01a61bd4374833101ba0ee429b920b027f0cbc036413b808e0ca431c824681bb011c37e832901b904be0978b58826f0cd435292eb105622dc41787ed0f36207490d873d0e321ce2099c00b253d04b632e81e88253120c3e3410b8036060409a82b2821306fc0f7410580364eca06ac50f000d015602a876480030354180800081e71d1c29e40dd8dfa034a068c08d0ee62dac02d404d809a03ca057c38301b9029e1ce893c81431ddc153400d801a051a03bc02707b9013e00c8248809b00a40534041870a161a01dc5a10781000601d800105e2035201ec62f1669005e08289e88017002c00b4039810a0e22005c041007200f40058107009a0b2c0278631002d002e0058017809e00f469a82988017013c31b8039009a01dc46485f30676005c027803d0016028405782cb00ca451c384885d004502be74b87f101520b2a050c60d0cde199c317861f057a1c545a58a4316c617e45b04077809a01dc2cf866d12bd01de00b86c7009e01dc2c4862f01a101360458016808301044b0804e802f02841a680a1009a08fc050804f008200f40f38145009e00e4026800b02ba) (ReplayFast.packedGroup 6 0x463188065042201943258047015a0e24077931d177e19dc2328a7700ca0d340158013002212f2009d23d049e07740f185172475004653b8327167200446fb8c0f02ea30fa001c1350706000a008ca7b185e1fa4606400d94fa2a54166899e801302f4000810700020044004843909aa00040088009001a039413380131ec643542c8898d0031004e26a80010022002400680e504ce10840098f610d7e42fa009c0010022002421080150062003413391350ffe45540098b231eb9004e13380010022003400a80090b16108400d80e5131a24a47dc81950cba2372008c0110a9a3bf2008c0bd020e00060088001008604e2008c065086604e400983a500220192009c0bd02710046008801f0d521aac009813904f20aac1fe8348803f004c1a683530422004494e801306a60d3403e8139086600040a580230096007c14c40238f0200ca00fc139015602d400884330002012c02480f7042e25b49d2401382724a1c009801f0676006c0a280c100ae256c00282c90211007e008801f027210cc00d876111e62894149401f82724a1c00880130906006c00f86c70dd61b148e28007018225ec02b401f82724a1c00887a90906053439280f280270044009802d004d004e008803b004d004601b831f0866004c0088a7700f24712008c43300261d1401b831f0272120c00887a9008a1c340118508802310cc0098745006e14ec0a2831f027210b4241800106761d8c024831d003e0044871401f8a22018a009c037003e04e453b833b0422112c3b1801b223a14ec0a28433085a120c02686d10a16212401a82b70cba21cc0098fca809b052c1b8401f8e9e00dc18f8139090602445348371238a3474360870f0bb6007a008c217009e004201bc0370a7610cc0008465009a0de402881ad013e1b1c048837080a337dc02b404d827214ec02680370866119400d877b028a01440608057000a0b246fb810b247e2c12028c139000210cc29d804d006e119400d81ad008a01446fb8b0505922be2028c14510e60362026c13900020b149438037086610b4232801b0182051402b82b71bee02e41bc812300f24dd201bc4830a7600dc00082c50906006c0268a83156a0b24524404d890614ec2198139000206b402282c50a5e006c0268c89059230ea026cb5f169e2d9c5648a610f4a0382024c15b028501161d18274806f05140988004805b024408d402b91520352013c0010489008e23c88588043195491f40198842430200acd3500124d7c09983068023228405f400d80120034008806b0b460e7c008806b0e0608a4488807d0b46020470b89810c8500462b8933f07b1003611480cf045a3c0c1ec8ecd00fa0c247834009802a32dc0048015003216d403280210046009c2cf909b0b42427400692af00221e3c071845f02be003c432873720c210a40a483a4804f005400481931dde00642da80650042008c116859f212e315401781791185008e2f1802f023d0086032800d002a145c12892af003203c401183f3213a0b7c010802580162882004c019001208fc81d400980ca003401191e3002a00642da865504a600240124023996e0052010c3091f5100660069247002a00340108023214e020481d851705160062011c02700424264015802304523d4414d83610ffe204416880ed047a3bba015c00d0042005484c80271ea2145c0118229053640ec10882cf07864184145909b111e02c2013c0150022292c006802b05124184010824f213200540dc90a7004608a484d858b003a3bbc01380770ffa1ef42e482290ad627ac30a402b802a145c0104023802a064c5af82391ddd0086010906100460c147d44023801a008c010829920c206ec00582f322a64052010c023002a00340108441052a096c9cc82f906ce405417782df20760dbc8cf402180420054015823d02aa0442015c00d0042005481d824500a200dc17f82ef1f520b8480a4023810240ec0108015002209140288895004500863f8801480330bec830401580ca006400a908b0022008428a903b04523bbc1228027005620043e7834b212e40ec01682448043422c040909b0b2e1d4477780770ffa1ef491c823f213100660678eef004e006481d822b002a422c010909b0b2e01dc40087fd0f9e1ef41a59239212e4264016c041004b0c0484e4021a076003414780c520c100660678eef0102426c845859700ee1ff43de9239213200441a98085059500567a8802d002a0064114822d019e3bba00cc0812136422c00e87c310021f3c00c823f047a426485380cd1ddd006684580cf04da3bba00ac015207608ac7a8801100323bbc07689ba8033033c00ac015248a40ea00ac01d005a40ec11586d3002a40ec1158f51002200644dd80ed09aa3bba00cc0110482084477780ed002d0056845809b2131004600e80150452006400884d501f6426401680212076009484580650b5e08449a08416804b019400c801101f600b400e80150452135484c91350ffe204400d80e5053602740d580a92135008600c801101f600b400e80150452135484c91350ffe20440728081214e045200cc21d017a003200ac1c1001900465ff800d802a003484d80110042006400a808d001a426c04093c70489004600a80110ee619ec3d582bb0762418200cc015001a426c040801880230054006909b010240ec0088015001a)) (q (ReplayFast.packedGroup 5 0x20b440c800515ee00841f28926800b28d416c830c8007000c0088065000a0d4c0408038800b000c032864b002202340068007001600f40028068800f000c008800d067601ec03280070b8601a402084e5001e004c5a58c3f14fa01843508ee680270b1c5b0839b1485003e4f48a070736267a003c735001e00540018011001a0cec032808d248e119400b800713d2281c4cf811309f226b42f48012800f005c0018011011a491c232800f002a003419d812b003232dc00e800711860b1c3dc401d867608bc032808d09ca156c4498819003a093453685e90665007601582c7113e223200cc0030022023423b9246802f000c0088095011900560018011002a280a006c0030022019404687af057e000c0088965001900565ae82c7187500360328003005e192c059800b0626175c2e880a100821394007801100f602343188c0b08ca10d4009800d062d004e4f48a03281a2792007c0030022019444c808c8017000c008800b16c500360018011038a04bc352800b98820b1c50440058c9600f48f68041001d000e0098017181e000c02c86bd002a1e744f4800d03f2054430888128007004c0028c25002e303c4f4800d02a2002c06385c50005002e0098005184a14ec620800d002e303c2e280c30a6230e2002c2cb00ca085400b93eb0026093c00c823f0bb61cbc2f485c510e600140058141023a0aba00cd3eb00ca093c1658213042a005c0098019010226442e2801d10e6001400588950282047409e82ae803b093c1d081851ba613a40c6401980ca4fac1278295002a004c03293eb04fe21cc0a289d0802f022c1654015987a004e0068013002a0b2c9f58087003a084400b801914124cd441787ed105a20644ef830d05ae09f404780c7014e280200ec013002a2814165808713ca0dec10889df002e0b640118aba802b07ec0064013803a005416681ff0596021c1088c1d06420b64009801e804720b440c830d0019007616693eb0596021c00e8211078600641c88c90803300641ae83a30e4e07440ee807324c6049402a401f962214ec648800d266a2494416401da7d60b3404382c7003a031c00f8c8303220d74648800d026e204a00fc01d018e05f416693eb003e0e8c6488cbf0019007e00e80c7059a021c9f582cb049e07fc44e801f06ea07f40c482130df1007e127872719221e6c106401d810e4fac1d08dd304fa227406f80252599006629d808100224fac032844f063e031c009c00d0026005400181510dda303a00acc25059a30b2009c9df13d202944f2401180ca011c325801104c200745cd80650c96011c068805b16de119401784e504222e1c19088b30c75) (q (ReplayFast.packedGroup 3 0x1411481c101190016001800500ca03240144005800600040328029000a1d4408391750512478c005400580060de40328029000a006c0038001246a002453d8a9514fa290c3d282110b8a29cc01f82d9105a20a440c881f04ca02ba004c00300ca00a406b83e5000601940148001246a001c1d68379000a002c32a81d923c64b8424f80a905120fcc121810700ba01fc00180650052002400d820721ee08bc08285f51879002e00480010036002a003c00901ae000400d923f0042093c003800b81462ffa003c00104124364226854b1141001600480d7000248d400d8afd16222b1451a88570f4a084419a83c515e6) (ReplayFast.packedGroup 0 0x30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32885 : (runProg 6 (evenMask 217) (s32885,get4 s32885 0) p32885).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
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
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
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
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h26 h36 h76 h82 h83 h88 h90 h96 h100 h102 h106 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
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
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have good : Claims4 f s32885 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,Z7567,(R u1 Z3 1)⟩,⟨(R u15 Z767 15),(R (R Z4863 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1886,(R Z5490 u106 106),Z1886,Z1886⟩,⟨(R u113 Z2738 113),Z6522,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3726,Z7724,(R u1 Z195 1)⟩,⟨(R u18 Z1093 18),(R (R Z5006 u76 76) u96 96),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u102 Z2070 102),(R (R Z5779 u36 36) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u49 Z2926 49),Z6646,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z397,(R Z4092 u76 76),Z397,Z397⟩,⟨(R u26 (R u18 Z1303 18) 26),(R Z5144 u96 96),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R Z2266 u36 36),Z6024,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3114,Z6864,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z645 79),Z4684,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1504,Z5324,Z1504,Z1504⟩,⟨(R u113 Z2534 113),Z6310,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3253 127),Z7106,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z35,Z3591,Z7615,Z35⟩,⟨(R u83 (R Z965 u81 81) 83),Z4895,(R u83 (R Z965 u81 81) 83),(R u83 (R Z965 u81 81) 83)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z5634 u106 106),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u102 Z2787 102),Z6551,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3773,Z7758,(R Z270 u38 38)⟩,⟨(R u83 Z1168 83),(R (R Z5037 u76 76) u106 106),(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨(R Z2131 u106 106),(R Z5840 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u26 Z2978 26),Z6684,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z446 65),Z4188,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1395 26),Z5190,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u110 Z2329 110),Z6064,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3151 127),Z6900,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z4744 u76 76) u106 106),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1534,(R Z5367 u96 96),Z1534,Z1534⟩,⟨(R u113 Z2569 113),Z6412,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3271 63),Z7125,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,Z7650,(R u65 Z70 65)⟩,⟨(R u83 Z1006 83),(R (R Z4926 u76 76) u96 96),(R u83 Z1006 83),(R u83 Z1006 83)⟩,⟨(R u102 Z1973 102),(R (R (R Z5716 u36 36) u96 96) u100 100),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u63 Z2815 63),Z6580,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z292 102),Z3863,Z7801,(R u102 Z292 102)⟩,⟨(R u24 Z1196 24),Z5058,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R Z2159 u46 46),Z5930,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u127 Z3045 127),Z6726,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4440,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1412,(R Z5236 u96 96),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6112,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3202 u46 46),Z6981,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨Z718,Z4781,Z718,Z718⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5400 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R u83 Z2636 83) 113),Z6452,(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,⟨Z3324,Z7155,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z158,Z3692,Z7690,Z158⟩,⟨(R Z1072 u81 81),(R Z4954 u76 76),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2028,(R (R Z5762 u36 36) u100 100),Z2028,Z2028⟩,⟨(R u24 Z2878 24),Z6612,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z344 79),Z3980,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1280,(R Z5091 u96 96),Z1280,Z1280⟩,⟨Z2240,Z5994,Z2240,Z2240⟩,⟨Z3094,Z6822,Z3094,Z3094⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4580 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1479,(R (R Z5275 u36 36) u100 100),Z1479,Z1479⟩,⟨(R u110 Z2494 110),Z6144,(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨(R u110 Z3222 110),Z7019,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u79 Z750 79),Z4834,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1737 u38 38),(R (R (R Z5454 u36 36) u96 96) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2695,Z6488,Z2695,Z2695⟩,⟨Z3434,Z7434,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3521,Z7577,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z793 79),(R (R Z4867 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1894 u38 38),Z5505,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2745 113),Z6532,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3737,Z7732,(R u1 Z213 1)⟩,⟨Z1110,(R (R Z5011 u76 76) u96 96),Z1110,Z1110⟩,⟨(R Z2081 u100 100),(R (R Z5783 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2943 113),Z6651,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4112 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R Z5149 u36 36) u100 100),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z6030,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3118,Z6873,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z656 79),Z4708,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1509,(R Z5345 u106 106),Z1509,Z1509⟩,⟨Z2541,Z6323,Z2541,Z2541⟩,⟨(R u127 Z3258 127),Z7110,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,Z7626,(R u1 Z39 1)⟩,⟨Z970,Z4902,Z970,Z970⟩,⟨(R u110 (R u102 Z1959 102) 110),(R (R (R Z5665 u36 36) u100 100) u106 106),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u102 Z2791 102),Z6560,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z275,Z3800,Z7767,Z275⟩,⟨(R u24 Z1184 24),(R (R Z5041 u76 76) u106 106),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2138,Z5853,Z2138,Z2138⟩,⟨Z2992,Z6702,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4275 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1399,(R Z5197 u96 96),Z1399,Z1399⟩,⟨(R u110 (R u102 Z2376 102) 110),Z6079,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u127 Z3162 127),Z6941,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z705,(R Z4750 u76 76),Z705,Z705⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5371 u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2575 113),Z6422,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3291 127),Z7130,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,Z7662,(R u1 Z92 1)⟩,⟨Z1025,(R Z4933 u76 76),Z1025,Z1025⟩,⟨Z1983,(R (R Z5735 u96 96) u106 106),Z1983,Z1983⟩,⟨(R u127 Z2840 127),Z6594,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3873,Z7817,(R u15 Z308 15)⟩,⟨(R u24 Z1200 24),Z5069,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2198,Z5959,Z2198,Z2198⟩,⟨(R u127 Z3056 127),Z6737,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4468,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5253,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6122,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3210,Z6985,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z731 15),Z4786,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5412,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u36 36),Z6458,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3351,Z7162,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3699,Z7696,(R Z165 u36 36)⟩,⟨(R u24 (R u18 Z1077 18) 24),(R Z4962 u76 76),(R u24 (R u18 Z1077 18) 24),(R u24 (R u18 Z1077 18) 24)⟩,⟨Z2039,(R (R Z5766 u36 36) u100 100),Z2039,Z2039⟩,⟨Z2891,Z6623,Z2891,Z2891⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4012 u36 36) u100 100),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5098,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2245,Z5999,Z2245,Z2245⟩,⟨Z3099,Z6832,Z3099,Z3099⟩⟩,⟨⟨Z585,Z4628,Z585,Z585⟩,⟨Z1490,(R Z5295 u106 106),Z1490,Z1490⟩,⟨(R u49 Z2511 49),Z6158,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3233 63),Z7030,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4849 u36 36) u96 96) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1786 u36 36),(R Z5461 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2699 u100 100),Z6494,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3452,Z7439,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,Z7586,(R u65 Z23 65)⟩,⟨(R u83 Z948 83),(R Z4884 u106 106),(R u83 Z948 83),(R u83 Z948 83)⟩,⟨(R u102 Z1901 102),(R (R Z5601 u96 96) u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2768,Z6538,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z227 65),Z3759,Z7741,(R u65 Z227 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R (R Z5016 u36 36) u76 76) u100 100),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2104,(R (R Z5787 u36 36) u100 100),Z2104,Z2104⟩,⟨(R u113 Z2953 113),Z6663,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4132,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1364,(R (R Z5154 u36 36) u100 100),Z1364,Z1364⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z6050,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3122,Z6883,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z660 79),Z4728,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1513 26),Z5350,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6343,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3262 127),Z7115,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3619,Z7636,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z984 18),(R Z4906 u76 76),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u102 Z1963 102),(R (R Z5671 u36 36) u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 Z2795 102),Z6566,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u102 Z283 102),Z3817,Z7775,(R u102 Z283 102)⟩,⟨(R u24 Z1188 24),(R Z5047 u76 76),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2145,Z5859,Z2145,Z2145⟩,⟨(R (R Z3014 u90 90) u106 106),Z6707,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u26 Z465 26),Z4312,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1404,Z5204,Z1404,Z1404⟩,⟨(R u110 (R u102 Z2383 102) 110),Z6090,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u127 Z3166 127),Z6966,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z709,Z4766,Z709,Z709⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5376 u36 36) u100 100),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2621 113),Z6432,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3296 127),Z7136,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3665,Z7671,(R u65 Z118 65)⟩,⟨Z1052,(R (R Z4941 u76 76) u96 96),Z1052,Z1052⟩,⟨Z2004,(R Z5741 u96 96),Z2004,Z2004⟩,⟨(R u127 Z2849 127),Z6598,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3878,Z7825,(R u15 Z320 15)⟩,⟨(R u24 Z1205 24),Z5076,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2218,Z5980,Z2218,Z2218⟩,⟨(R u127 Z3063 127),Z6743,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4515 u36 36) u96 96) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5265 u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2454,Z6130,Z2454,Z2454⟩,⟨Z3214,Z6994,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z742 79),Z4796,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5416,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2678,Z6467,Z2678,Z2678⟩,⟨Z3359,Z7170,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z179,Z3710,Z7704,Z179⟩,⟨(R u18 Z1083 18),(R (R Z4980 u76 76) u96 96),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z5770 u36 36) u100 100) u106 106),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2902,Z6628,Z2902,Z2902⟩⟩,⟨⟨(R u24 Z369 24),Z4040,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u26 Z1291 26),(R Z5116 u96 96),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2252,Z6007,Z2252,Z2252⟩,⟨Z3106,Z6842,Z3106,Z3106⟩⟩,⟨⟨Z589,(R Z4652 u106 106),Z589,Z589⟩,⟨Z1495,Z5311,Z1495,Z1495⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6163,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3239 63),Z7095,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4854 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1808,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1808,Z1808⟩,⟨(R u49 Z2706 49),Z6500,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3460,Z7451,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,Z7596,(R u65 Z28 65)⟩,⟨(R u83 Z952 83),(R Z4888 u106 106),(R u83 Z952 83),(R u83 Z952 83)⟩,⟨(R u102 Z1951 102),(R (R Z5611 u36 36) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2778 u38 38),Z6543,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z244,Z3763,Z7751,Z244⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R (R Z5020 u36 36) u76 76) u100 100),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2121,Z5828,Z2121,Z2121⟩,⟨Z2961,Z6669,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z434 65),Z4160,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u83 Z1376 83),(R Z5175 u106 106),(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨(R Z2319 u46 46),Z6059,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3126 63),Z6894,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z692,(R Z4735 u76 76),Z692,Z692⟩,⟨(R u26 Z1517 26),Z5362,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2549 49),Z6406,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3267 63),Z7119,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,Z7643,(R u65 Z63 65)⟩,⟨(R u24 Z989 24),(R (R Z4914 u76 76) u106 106),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u110 (R u102 Z1967 102) 110),(R (R (R Z5712 u36 36) u96 96) u100 100),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u102 Z2799 102),Z6571,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z287,Z3854,Z7786,Z287⟩,⟨(R u24 Z1192 24),(R Z5053 u76 76),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2152,Z5870,Z2152,Z2152⟩,⟨Z3018,Z6713,Z3018,Z3018⟩⟩,⟨⟨Z474,Z4356,Z474,Z474⟩,⟨(R u26 Z1408 26),(R Z5211 u96 96),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u110 Z2390 110),Z6095,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R Z3198 u46 46),Z6975,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z714,(R Z4773 u96 96),Z714,Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5380 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z6446,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3318,Z7145,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3684,Z7679,(R u65 Z129 65)⟩,⟨Z1063,(R Z4948 u76 76),Z1063,Z1063⟩,⟨Z2022,(R Z5750 u96 96),Z2022,Z2022⟩,⟨Z2859,Z6604,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z335 79),Z3882,Z7832,(R u79 Z335 79)⟩,⟨(R u26 Z1236 26),Z5084,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2230,Z5988,Z2230,Z2230⟩,⟨Z3087,Z6791,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1468,(R (R (R Z5270 u36 36) u100 100) u106 106),Z1468,Z1468⟩,⟨(R Z2478 u46 46),Z6136,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3218,Z7000,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z746 79),Z4810,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5442,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2686,Z6476,Z2686,Z2686⟩,⟨Z3378,Z7427,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3719,Z7715,(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 (R u18 Z1088 18) 24),(R (R Z4991 u76 76) u96 96),(R u24 (R u18 Z1088 18) 24),(R u24 (R u18 Z1088 18) 24)⟩,⟨(R u102 Z2060 102),(R (R Z5774 u36 36) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z2909 u88 88),Z6636,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z386,(R Z4072 u76 76),Z386,Z386⟩,⟨(R u26 Z1298 26),Z5135,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2261,Z6019,Z2261,Z2261⟩,⟨Z3110,Z6847,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z620 15),(R Z4668 u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1500,(R (R Z5317 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u113 Z2528 113),Z6298,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3249 127),Z7100,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4858 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1814 u100 100),(R (R Z5471 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2727 113),Z6512,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3467,Z7472,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,Z7568,(R u1 Z4 1)⟩,⟨(R u15 Z768 15),(R (R Z4864 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1887,(R Z5491 u106 106),Z1887,Z1887⟩,⟨(R u113 Z2739 113),Z6524,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3729,Z7725,(R u1 Z200 1)⟩,⟨(R u18 Z1094 18),(R (R Z5008 u76 76) u96 96),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u102 Z2071 102),(R (R Z5780 u36 36) u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u49 Z2929 49),Z6647,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4096 u76 76) u106 106),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1304 26),(R Z5145 u96 96),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2267 u36 36),Z6026,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3115,Z6866,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z646 79),Z4692,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1506 26),Z5325,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2535 113),Z6311,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3254 127),Z7107,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,Z7617,(R u1 Z36 1)⟩,⟨(R u83 (R Z966 u81 81) 83),Z4897,(R u83 (R Z966 u81 81) 83),(R u83 (R Z966 u81 81) 83)⟩,⟨(R u102 Z1956 102),Z5650,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2788,Z6552,Z2788,Z2788⟩⟩,⟨⟨(R Z271 u38 38),Z3793,Z7761,(R Z271 u38 38)⟩,⟨(R u83 Z1174 83),(R (R Z5038 u76 76) u106 106),(R u83 Z1174 83),(R u83 Z1174 83)⟩,⟨(R Z2133 u106 106),(R Z5847 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u26 Z2981 26),Z6685,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4216 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1396 26),Z5191,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2338,Z6068,Z2338,Z2338⟩,⟨(R u127 Z3152 127),Z6934,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z697 u46 46),(R Z4747 u76 76),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1535,(R Z5368 u96 96),Z1535,Z1535⟩,⟨(R u113 Z2570 113),Z6414,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3272 63),Z7126,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3644,Z7651,(R Z87 u82 82)⟩,⟨Z1016,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1016,Z1016⟩,⟨Z1977,(R Z5730 u96 96),Z1977,Z1977⟩,⟨(R u63 Z2826 63),Z6584,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z293 102),Z3864,Z7802,(R u102 Z293 102)⟩,⟨(R u24 Z1197 24),(R Z5062 u96 96),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R Z2162 u46 46),Z5954,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u127 Z3049 127),Z6729,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4444 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1413,(R (R Z5237 u36 36) u100 100),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6118,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3203 u46 46),Z6982,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z726 15),Z4782,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u24 Z1617 24),(R Z5401 u106 106),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2647,Z6454,Z2647,Z2647⟩,⟨Z3325,Z7156,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z162,Z3694,Z7691,Z162⟩,⟨(R Z1074 u81 81),(R (R Z4955 u76 76) u96 96),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2029,(R (R Z5763 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u24 Z2879 24),Z6618,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R u79 Z346 79),Z3992,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5092 u36 36) u100 100),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2241,Z5995,Z2241,Z2241⟩,⟨Z3095,Z6824,Z3095,Z3095⟩⟩,⟨⟨Z579,(R (R Z4584 u36 36) u100 100),Z579,Z579⟩,⟨Z1480,(R (R Z5276 u36 36) u100 100),Z1480,Z1480⟩,⟨Z2505,Z6147,Z2505,Z2505⟩,⟨(R u110 Z3223 110),Z7020,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u79 Z751 79),Z4836,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5457 u96 96) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2696 u100 100),Z6490,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3437,Z7435,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,Z7578,(R u65 Z19 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z4880,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1897,Z5508,Z1897,Z1897⟩,⟨Z2750,Z6534,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),Z3739,Z7734,(R u65 Z221 65)⟩,⟨Z1111,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1111,Z1111⟩,⟨Z2083,(R (R Z5784 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u113 Z2946 113),Z6652,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4116 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1311 26),(R (R Z5151 u36 36) u100 100),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6031,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3119,Z6875,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z657 79),Z4712,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,Z5346,Z1510,Z1510⟩,⟨(R u49 Z2542 49),Z6332,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3259 127),Z7111,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,Z7631,(R u1 Z40 1)⟩,⟨(R u24 (R u18 Z981 18) 24),Z4903,(R u24 (R u18 Z981 18) 24),(R u24 (R u18 Z981 18) 24)⟩,⟨(R u102 Z1960 102),(R (R Z5668 u36 36) u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2792,Z6562,Z2792,Z2792⟩⟩,⟨⟨Z276,Z3810,Z7768,Z276⟩,⟨(R u24 Z1185 24),(R Z5043 u76 76),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2139,Z5855,Z2139,Z2139⟩,⟨Z3002,Z6703,Z3002,Z3002⟩⟩,⟨⟨Z455,(R (R Z4276 u36 36) u100 100),Z455,Z455⟩,⟨Z1400,(R (R Z5198 u36 36) u100 100),Z1400,Z1400⟩,⟨(R u110 Z2377 110),Z6080,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3163 127),Z6944,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4757 u96 96),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5372 u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z2593 u82 82),Z6423,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3292 127),Z7131,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,Z7664,(R u65 Z115 65)⟩,⟨(R Z1046 u17 17),(R Z4934 u76 76),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1989,(R (R Z5736 u96 96) u106 106),Z1989,Z1989⟩,⟨(R u127 Z2841 127),Z6595,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3874,Z7820,(R u15 Z309 15)⟩,⟨(R u24 Z1201 24),Z5070,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2212,Z5960,Z2212,Z2212⟩,⟨(R u127 Z3057 127),Z6738,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z4476 u36 36) u100 100),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R (R Z5258 u36 36) u96 96) u100 100),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6123,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u110 Z3211 110),Z6989,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4788 u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5413,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2671 u36 36),Z6459,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3352,Z7164,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3701,Z7698,(R Z166 u36 36)⟩,⟨(R u24 Z1080 24),(R Z4963 u76 76),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2040,(R (R Z5767 u36 36) u100 100),Z2040,Z2040⟩,⟨Z2896,Z6624,Z2896,Z2896⟩⟩,⟨⟨(R u24 Z359 24),(R Z4024 u106 106),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1287 u81 81),Z5099,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2246,Z6000,Z2246,Z2246⟩,⟨Z3100,Z6834,Z3100,Z3100⟩⟩,⟨⟨Z586,Z4632,Z586,Z586⟩,⟨Z1491,Z5299,Z1491,Z1491⟩,⟨(R u49 Z2514 49),Z6159,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3235 63),Z7034,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4851 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1787 u36 36),(R Z5462 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,Z6495,Z2700,Z2700⟩,⟨Z3454,Z7441,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3551,Z7587,(R u65 Z24 65)⟩,⟨(R u83 Z949 83),(R Z4885 u106 106),(R u83 Z949 83),(R u83 Z949 83)⟩,⟨(R u102 Z1906 102),(R Z5604 u96 96),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2774 u38 38),Z6539,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3760,Z7743,(R u65 Z232 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z5017 u36 36) u76 76) u100 100),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2105,(R (R Z5788 u36 36) u100 100),Z2105,Z2105⟩,⟨(R u113 Z2955 113),Z6664,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4140,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1366 u19 19),(R (R Z5155 u36 36) u100 100),(R Z1366 u19 19),(R Z1366 u19 19)⟩,⟨Z2312,Z6052,Z2312,Z2312⟩,⟨Z3123,Z6889,Z3123,Z3123⟩⟩,⟨⟨Z669,Z4732,Z669,Z669⟩,⟨Z1514,Z5351,Z1514,Z1514⟩,⟨(R u49 Z2546 49),Z6347,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3263 127),Z7116,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,Z7638,(R u1 Z44 1)⟩,⟨(R u18 Z985 18),(R (R Z4910 u76 76) u96 96),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u110 (R u102 Z1964 102) 110),(R (R (R Z5709 u36 36) u96 96) u100 100),(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R u102 Z2796 102),Z6567,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z284,Z3823,Z7780,Z284⟩,⟨(R u24 Z1189 24),(R Z5050 u76 76),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2146,Z5860,Z2146,Z2146⟩,⟨(R (R Z3015 u90 90) u106 106),Z6708,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4328 u96 96),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1405 26),Z5205,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u110 Z2384 110),Z6091,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3175,Z6970,Z3175,Z3175⟩⟩,⟨⟨(R u110 Z710 110),Z4767,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1553,(R (R Z5377 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u113 Z2622 113),Z6438,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3298 127),Z7138,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3666,Z7672,(R u83 (R u65 Z126 65) 83)⟩,⟨Z1053,(R (R (R Z4942 u36 36) u76 76) u100 100),Z1053,Z1053⟩,⟨Z2009,(R Z5747 u96 96),Z2009,Z2009⟩,⟨(R u127 Z2850 127),Z6599,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3879,Z7826,(R u79 Z328 79)⟩,⟨(R u24 Z1207 24),(R Z5077 u96 96),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2219,Z5983,Z2219,Z2219⟩,⟨Z3071,Z6747,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4516 u36 36) u96 96) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5266 u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R Z2475 u46 46),Z6131,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u110 Z3215 110),Z6995,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u79 Z743 79),Z4797,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5417,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2680,Z6468,Z2680,Z2680⟩,⟨Z3372,Z7171,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3713,Z7707,(R Z188 u76 76)⟩,⟨Z1085,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1085,Z1085⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z5771 u36 36) u100 100) u106 106),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2906,Z6631,Z2906,Z2906⟩⟩,⟨⟨(R u24 Z372 24),Z4048,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R Z5117 u36 36) u100 100),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2254,Z6008,Z2254,Z2254⟩,⟨Z3107,Z6843,Z3107,Z3107⟩⟩,⟨⟨Z590,(R Z4656 u106 106),Z590,Z590⟩,⟨Z1496,Z5314,Z1496,Z1496⟩,⟨(R u113 Z2525 113),Z6164,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3242 63),Z7096,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4855 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1809,(R (R Z5467 u36 36) u100 100),Z1809,Z1809⟩,⟨(R u49 Z2707 49),Z6504,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3462,Z7458,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3578,Z7604,(R u65 Z30 65)⟩,⟨(R u83 Z960 83),Z4891,(R u83 Z960 83),(R u83 Z960 83)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R (R Z5613 u36 36) u100 100),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z2781,Z6544,Z2781,Z2781⟩⟩,⟨⟨Z247,Z3764,Z7752,Z247⟩,⟨Z1129,(R (R Z5029 u76 76) u106 106),Z1129,Z1129⟩,⟨Z2122,Z5831,Z2122,Z2122⟩,⟨Z2965,Z6672,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),(R Z4164 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u83 Z1381 83),Z5179,(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨(R u110 Z2326 110),Z6060,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3127 63),Z6895,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4738 u76 76),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u26 Z1518 26),(R (R (R Z5363 u36 36) u96 96) u100 100),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6408,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u63 Z3268 63),Z7120,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,Z7645,(R u65 Z65 65)⟩,⟨Z990,(R Z4918 u76 76),Z990,Z990⟩,⟨(R u110 (R u102 Z1968 102) 110),(R (R (R Z5713 u36 36) u96 96) u100 100),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨Z2801,Z6572,Z2801,Z2801⟩⟩,⟨⟨(R u102 Z288 102),Z3858,Z7790,(R u102 Z288 102)⟩,⟨(R u24 Z1193 24),(R Z5054 u76 76),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2156,Z5874,Z2156,Z2156⟩,⟨(R u63 Z3024 63),Z6716,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4360,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1409 26),(R (R Z5212 u36 36) u100 100),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u110 (R u102 Z2394 102) 110),Z6099,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3199,Z6977,Z3199,Z3199⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4774 u36 36) u100 100),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5381 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R u83 Z2633 83) 113),Z6447,(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,⟨Z3319,Z7151,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3689,Z7680,(R u83 (R u65 Z130 65) 83)⟩,⟨Z1064,(R Z4949 u76 76),Z1064,Z1064⟩,⟨Z2024,(R Z5751 u96 96),Z2024,Z2024⟩,⟨Z2871,Z6607,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z340 79),Z3883,Z7836,(R u79 Z340 79)⟩,⟨Z1273,Z5085,Z1273,Z1273⟩,⟨Z2236,Z5990,Z2236,Z2236⟩,⟨Z3089,Z6806,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4568 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1470,(R (R Z5271 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2479,Z6139,Z2479,Z2479⟩,⟨(R u110 Z3219 110),Z7004,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u79 Z747 79),Z4812,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5443 u96 96),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2688,Z6482,Z2688,Z2688⟩,⟨Z3380,Z7429,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3722,Z7716,(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 (R u18 Z1089 18) 24),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u24 (R u18 Z1089 18) 24),(R u24 (R u18 Z1089 18) 24)⟩,⟨Z2064,(R (R Z5775 u36 36) u100 100),Z2064,Z2064⟩,⟨(R Z2910 u88 88),Z6642,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z390,(R Z4076 u76 76),Z390,Z390⟩,⟨(R u26 (R u18 Z1299 18) 26),Z5137,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R Z2263 u36 36),Z6020,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3111,Z6854,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z621 15),(R Z4672 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1501 26),Z5319,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2530 113),Z6302,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3250 127),Z7102,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4860 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1815 u100 100),(R (R Z5472 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2731 113),Z6514,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3488,Z7481,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3517,Z7571,(R u1 Z7 1)⟩,⟨(R u79 Z786 79),(R (R Z4865 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1892 u38 38),(R Z5493 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2743 113),Z6526,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3730,Z7726,(R u1 Z201 1)⟩,⟨(R u18 Z1095 18),(R (R Z5009 u76 76) u96 96),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u102 Z2072 102),(R (R Z5781 u36 36) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u49 Z2932 49),Z6648,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z401,(R Z4100 u76 76),Z401,Z401⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z5146 u96 96),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2274,Z6027,Z2274,Z2274⟩,⟨Z3116,Z6867,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z647 79),Z4696,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1507 26),(R Z5341 u96 96),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2537 113),Z6314,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3255 127),Z7108,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,Z7624,(R u1 Z37 1)⟩,⟨(R u83 (R Z967 u81 81) 83),Z4899,(R u83 (R Z967 u81 81) 83),(R u83 (R Z967 u81 81) 83)⟩,⟨(R u102 Z1957 102),(R (R (R Z5653 u36 36) u96 96) u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2789 102),Z6558,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3794,Z7762,(R Z272 u38 38)⟩,⟨(R Z1179 u88 88),(R (R Z5039 u76 76) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2134 u106 106),(R Z5848 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u26 Z2984 26),Z6687,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4228 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1397 26),Z5193,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2340,Z6071,Z2340,Z2340⟩,⟨(R u127 Z3153 127),Z6935,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z702,(R Z4748 u76 76),Z702,Z702⟩,⟨Z1536,(R Z5369 u96 96),Z1536,Z1536⟩,⟨(R u113 Z2572 113),Z6416,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3273 63),Z7127,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z88,Z3645,Z7655,Z88⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4930 u76 76) u106 106),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1978,(R (R Z5732 u96 96) u106 106),Z1978,Z1978⟩,⟨(R u127 Z2834 127),Z6590,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z294,Z3866,Z7807,Z294⟩,⟨(R u24 Z1198 24),(R (R Z5063 u36 36) u100 100),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2189,Z5956,Z2189,Z2189⟩,⟨(R u127 Z3050 127),Z6735,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4452,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1414,Z5245,Z1414,Z1414⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6119,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3208,Z6983,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z727 15),Z4783,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1629,(R Z5402 u106 106),Z1629,Z1629⟩,⟨(R Z2668 u36 36),Z6455,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3326,Z7157,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3696,Z7692,(R Z163 u36 36)⟩,⟨(R Z1075 u81 81),(R (R (R Z4956 u36 36) u76 76) u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2030,(R (R Z5764 u36 36) u100 100),Z2030,Z2030⟩,⟨Z2886,Z6619,Z2886,Z2886⟩⟩,⟨⟨Z353,Z4004,Z353,Z353⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5095 u106 106),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2242,Z5996,Z2242,Z2242⟩,⟨Z3096,Z6826,Z3096,Z3096⟩⟩,⟨⟨Z580,(R (R Z4588 u36 36) u100 100),Z580,Z580⟩,⟨Z1481,(R Z5292 u106 106),Z1481,Z1481⟩,⟨(R u49 Z2509 49),Z6148,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3225,Z7026,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4839 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,(R Z5459 u96 96),Z1765,Z1765⟩,⟨(R Z2697 u100 100),Z6491,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3439,Z7436,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,Z7581,(R u65 Z20 65)⟩,⟨(R u26 (R u18 Z875 18) 26),Z4882,(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨(R u102 Z1899 102),(R (R Z5588 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2753,Z6535,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z225 65),Z3756,Z7736,(R u65 Z225 65)⟩,⟨Z1112,(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106),Z1112,Z1112⟩,⟨Z2084,(R (R Z5785 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u113 Z2947 113),Z6656,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4120 u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1362 u19 19),(R (R Z5152 u36 36) u100 100),(R Z1362 u19 19),(R Z1362 u19 19)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z6032,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3120,Z6876,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z658 79),Z4720,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1511 26),Z5348,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2543 49),Z6338,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3260 127),Z7112,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3616,Z7632,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u24 (R u18 Z982 18) 24),(R Z4904 u76 76),(R u24 (R u18 Z982 18) 24),(R u24 (R u18 Z982 18) 24)⟩,⟨(R u110 (R u102 Z1961 102) 110),(R (R Z5669 u36 36) u100 100),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R u102 Z2793 102),Z6563,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3811,Z7773,(R u102 Z277 102)⟩,⟨(R u24 Z1186 24),(R Z5044 u76 76),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2140,Z5857,Z2140,Z2140⟩,⟨(R Z3012 u106 106),Z6704,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z459,(R Z4288 u106 106),Z459,Z459⟩,⟨Z1401,(R Z5201 u106 106),Z1401,Z1401⟩,⟨(R u110 Z2378 110),Z6083,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3164 127),Z6959,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z4758 u36 36) u100 100),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5374 u36 36) u100 100),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2594,Z6424,Z2594,Z2594⟩,⟨(R u127 Z3293 127),Z7132,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,Z7668,(R u65 Z116 65)⟩,⟨(R Z1048 u17 17),(R Z4937 u76 76),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2001,(R (R Z5737 u96 96) u106 106),Z2001,Z2001⟩,⟨(R u127 Z2846 127),Z6596,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3875,Z7822,(R u15 Z315 15)⟩,⟨(R u24 Z1202 24),Z5073,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2214,Z5970,Z2214,Z2214⟩,⟨(R u127 Z3061 127),Z6741,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,Z4500,Z512,Z512⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5261 u96 96) u106 106),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6124,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3212,Z6990,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4789 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5414,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2672 u36 36),Z6460,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3353,Z7165,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3703,Z7700,(R Z167 u36 36)⟩,⟨(R u18 Z1081 18),(R Z4964 u76 76),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2050,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2050,Z2050⟩,⟨Z2897,Z6625,Z2897,Z2897⟩⟩,⟨⟨(R u24 Z365 24),Z4028,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1289 26),Z5100,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2248,Z6002,Z2248,Z2248⟩,⟨Z3101,Z6837,Z3101,Z3101⟩⟩,⟨⟨Z587,Z4636,Z587,Z587⟩,⟨Z1493,Z5307,Z1493,Z1493⟩,⟨(R u49 Z2515 49),Z6160,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3237 63),Z7070,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4852 u96 96) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1788 u36 36),(R Z5463 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2701 49),Z6496,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3456,Z7442,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,Z7590,(R u65 Z25 65)⟩,⟨(R u83 Z950 83),(R Z4886 u106 106),(R u83 Z950 83),(R u83 Z950 83)⟩,⟨Z1911,(R Z5606 u96 96),Z1911,Z1911⟩,⟨Z2775,Z6540,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z237 65),Z3761,Z7747,(R u65 Z237 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R (R Z5018 u36 36) u76 76) u100 100),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2107,(R Z5818 u106 106),Z2107,Z2107⟩,⟨(R u113 Z2956 113),Z6667,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4144,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u83 Z1369 83),(R (R Z5156 u36 36) u100 100),(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨(R Z2317 u46 46),Z6054,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3124,Z6890,Z3124,Z3124⟩⟩,⟨⟨Z671,(R Z4733 u76 76),Z671,Z671⟩,⟨Z1515,(R Z5352 u96 96),Z1515,Z1515⟩,⟨(R u49 Z2547 49),Z6402,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3265 63),Z7117,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3632,Z7641,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z986 18),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u110 (R u102 Z1965 102) 110),(R (R (R (R Z5710 u36 36) u96 96) u100 100) u106 106),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨Z2797,Z6568,Z2797,Z2797⟩⟩,⟨⟨Z285,Z3830,Z7781,Z285⟩,⟨(R u24 Z1190 24),(R Z5051 u76 76),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2150,Z5864,Z2150,Z2150⟩,⟨(R (R Z3016 u90 90) u106 106),Z6711,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4332 u36 36) u100 100),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1406 26),Z5206,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u110 (R u102 Z2388 102) 110),Z6092,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨Z3177,Z6971,Z3177,Z3177⟩⟩,⟨⟨Z711,Z4768,Z711,Z711⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5378 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),Z6442,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R Z3316 u96 96),Z7140,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,Z7673,(R u65 Z127 65)⟩,⟨Z1057,(R (R Z4945 u76 76) u106 106),Z1057,Z1057⟩,⟨Z2015,(R Z5748 u96 96),Z2015,Z2015⟩,⟨(R u127 Z2852 127),Z6600,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3880,Z7830,(R u79 Z331 79)⟩,⟨(R u24 Z1208 24),(R (R Z5078 u36 36) u100 100),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2224,Z5984,Z2224,Z2224⟩,⟨Z3080,Z6782,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z531 15),(R Z4548 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,(R Z5267 u96 96),Z1447,Z1447⟩,⟨(R Z2476 u46 46),Z6132,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3216,Z6996,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z744 79),(R Z4802 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5433 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2682,Z6472,Z2682,Z2682⟩,⟨Z3373,Z7172,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3715,Z7710,(R (R Z189 u76 76) u100 100)⟩,⟨Z1086,(R Z4988 u76 76),Z1086,Z1086⟩,⟨(R u102 Z2058 102),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2907 u88 88),Z6632,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z380,(R Z4052 u76 76),Z380,Z380⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z5127 u96 96),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2255,Z6012,Z2255,Z2255⟩,⟨Z3108,Z6845,Z3108,Z3108⟩⟩,⟨⟨Z591,(R Z4660 u106 106),Z591,Z591⟩,⟨Z1497,Z5315,Z1497,Z1497⟩,⟨(R u113 Z2526 113),Z6167,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3247 63),Z7097,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4856 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1812 u100 100),(R (R Z5469 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2718 49),Z6507,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3463,Z7459,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3579,Z7611,(R u65 Z32 65)⟩,⟨(R u83 Z961 83),Z4893,(R u83 Z961 83),(R u83 Z961 83)⟩,⟨(R u102 Z1953 102),(R (R Z5614 u36 36) u100 100),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u102 Z2782 102),Z6547,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z261,Z3765,Z7753,Z261⟩,⟨(R Z1155 u19 19),(R Z5030 u76 76),(R Z1155 u19 19),(R Z1155 u19 19)⟩,⟨Z2125,Z5834,Z2125,Z2125⟩,⟨(R u26 Z2969 26),Z6680,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4176,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,Z5183,Z1390,Z1390⟩,⟨(R u110 Z2327 110),Z6062,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3128 63),Z6896,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4740 u76 76) u96 96),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u26 Z1519 26),(R Z5365 u96 96),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6410,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u63 Z3269 63),Z7121,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,Z7646,(R u65 Z66 65)⟩,⟨(R u83 Z1004 83),(R Z4921 u76 76),(R u83 Z1004 83),(R u83 Z1004 83)⟩,⟨(R u102 Z1969 102),(R (R (R Z5714 u36 36) u96 96) u100 100),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2806,Z6575,Z2806,Z2806⟩⟩,⟨⟨(R u102 Z289 102),Z3860,Z7796,(R u102 Z289 102)⟩,⟨(R u24 Z1194 24),(R Z5055 u76 76),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R Z2157 u46 46),Z5883,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u63 Z3025 63),Z6719,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u26 Z478 26),Z4368,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1410 26),(R Z5215 u106 106),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u110 (R Z2397 u106 106) 110),Z6100,(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨(R Z3200 u46 46),Z6979,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u110 Z716 110),Z4776,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5397 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),Z6448,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3320,Z7152,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3690,Z7681,Z141⟩,⟨(R Z1070 u81 81),(R Z4950 u76 76),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2025,(R Z5752 u96 96),Z2025,Z2025⟩,⟨(R u24 Z2872 24),Z6608,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3884,Z7846,(R u79 Z341 79)⟩,⟨Z1274,Z5086,Z1274,Z1274⟩,⟨Z2237,Z5991,Z2237,Z2237⟩,⟨Z3091,Z6817,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4572 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1471,(R (R Z5273 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u110 Z2491 110),Z6140,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨(R u110 Z3220 110),Z7009,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4827 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5452,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2691,Z6484,Z2691,Z2691⟩,⟨Z3420,Z7431,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3724,Z7717,(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z1090 24),(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2065,(R (R Z5776 u36 36) u100 100),Z2065,Z2065⟩,⟨(R Z2911 u88 88),Z6643,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z392,(R (R Z4080 u76 76) u96 96),Z392,Z392⟩,⟨(R u26 Z1301 26),(R (R (R Z5138 u36 36) u96 96) u100 100),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2264 u36 36),Z6022,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3112,Z6860,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z622 15),Z4676,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1502,(R Z5320 u106 106),Z1502,Z1502⟩,⟨(R u113 Z2531 113),Z6304,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3251 127),Z7104,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1817,Z5486,Z1817,Z1817⟩,⟨(R u113 Z2732 113),Z6515,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3489,Z7482,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3519,Z7573,(R u1 Z8 1)⟩,⟨(R u79 Z788 79),(R (R Z4866 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1893 u38 38),Z5504,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2744 113),Z6531,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3735,Z7730,(R u1 Z212 1)⟩,⟨Z1096,(R (R Z5010 u76 76) u96 96),Z1096,Z1096⟩,⟨Z2076,(R (R Z5782 u36 36) u100 100),Z2076,Z2076⟩,⟨(R u113 Z2940 113),Z6649,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4104 u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R Z5147 u96 96),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6028,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3117,Z6868,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z648 79),Z4700,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1508,(R (R Z5342 u36 36) u100 100),Z1508,Z1508⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6316,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3257 127),Z7109,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3613,Z7625,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u83 (R Z969 u81 81) 83),Z4900,(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R Z5660 u96 96),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z2790,Z6559,Z2790,Z2790⟩⟩,⟨⟨(R Z273 u38 38),Z3799,Z7766,(R Z273 u38 38)⟩,⟨(R u24 Z1183 24),(R (R Z5040 u76 76) u106 106),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2135,(R Z5851 u106 106),Z2135,Z2135⟩,⟨Z2986,Z6688,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z450 65),(R Z4272 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1398 26),Z5195,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2347,Z6075,Z2347,Z2347⟩,⟨(R u127 Z3154 127),Z6939,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4749 u76 76),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1546,(R Z5370 u96 96),Z1546,Z1546⟩,⟨(R u113 Z2573 113),Z6418,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3274 63),Z7128,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3647,Z7659,(R u1 Z89 1)⟩,⟨Z1023,(R Z4931 u76 76),Z1023,Z1023⟩,⟨Z1980,(R (R Z5734 u96 96) u106 106),Z1980,Z1980⟩,⟨(R u127 Z2837 127),Z6591,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,Z3868,Z7811,Z300⟩,⟨(R u24 Z1199 24),(R Z5066 u106 106),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2191,Z5958,Z2191,Z2191⟩,⟨(R u127 Z3051 127),Z6736,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4456,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1429,(R (R Z5248 u36 36) u100 100),Z1429,Z1429⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6120,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u110 Z3209 110),Z6984,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u15 Z730 15),Z4784,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5404,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2669,Z6456,Z2669,Z2669⟩,⟨Z3327,Z7158,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3697,Z7695,(R Z164 u36 36)⟩,⟨Z1076,(R Z4958 u76 76),Z1076,Z1076⟩,⟨Z2038,(R (R Z5765 u36 36) u100 100),Z2038,Z2038⟩,⟨Z2888,Z6620,Z2888,Z2888⟩⟩,⟨⟨Z354,(R Z4008 u96 96),Z354,Z354⟩,⟨(R (R Z1285 u81 81) u90 90),Z5097,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2243,Z5998,Z2243,Z2243⟩,⟨Z3097,Z6828,Z3097,Z3097⟩⟩,⟨⟨Z581,(R Z4624 u106 106),Z581,Z581⟩,⟨Z1482,(R Z5294 u106 106),Z1482,Z1482⟩,⟨(R u49 Z2510 49),Z6152,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3232 63),Z7029,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4848,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1783,(R Z5460 u96 96),Z1783,Z1783⟩,⟨(R Z2698 u100 100),Z6492,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3451,Z7437,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,Z7583,(R u65 Z21 65)⟩,⟨(R u18 (R Z887 u17 17) 18),(R Z4883 u106 106),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R u102 Z1900 102),(R (R (R Z5598 u36 36) u96 96) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2764,Z6536,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z226 65),Z3758,Z7740,(R u65 Z226 65)⟩,⟨Z1122,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1122,Z1122⟩,⟨Z2086,(R (R Z5786 u36 36) u100 100),Z2086,Z2086⟩,⟨(R u113 Z2952 113),Z6662,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,Z4128,Z406,Z406⟩,⟨(R Z1363 u19 19),(R (R Z5153 u36 36) u100 100),(R Z1363 u19 19),(R Z1363 u19 19)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6042,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3121,Z6881,Z3121,Z3121⟩⟩,⟨⟨(R u79 Z659 79),Z4724,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1512 26),Z5349,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2544 49),Z6342,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3261 127),Z7113,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,Z7633,(R u1 Z42 1)⟩,⟨(R u24 (R u18 Z983 18) 24),(R Z4905 u76 76),(R u24 (R u18 Z983 18) 24),(R u24 (R u18 Z983 18) 24)⟩,⟨(R u102 Z1962 102),(R (R Z5670 u36 36) u100 100),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2794,Z6564,Z2794,Z2794⟩⟩,⟨⟨Z281,Z3813,Z7774,Z281⟩,⟨(R u24 Z1187 24),(R Z5045 u76 76),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2144,Z5858,Z2144,Z2144⟩,⟨(R Z3013 u90 90),Z6706,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z463,Z4296,Z463,Z463⟩,⟨Z1402,Z5202,Z1402,Z1402⟩,⟨(R u110 (R u102 Z2382 102) 110),Z6084,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u127 Z3165 127),Z6960,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z708,Z4764,Z708,Z708⟩,⟨(R Z1550 u96 96),(R (R (R Z5375 u36 36) u100 100) u106 106),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2597 49),Z6428,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3295 127),Z7135,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3663,Z7670,(R u83 (R u65 Z117 65) 83)⟩,⟨Z1051,(R Z4939 u76 76),Z1051,Z1051⟩,⟨Z2002,(R Z5739 u96 96),Z2002,Z2002⟩,⟨(R u127 Z2847 127),Z6597,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3876,Z7824,(R u15 Z318 15)⟩,⟨(R u24 Z1204 24),Z5075,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2217,Z5978,Z2217,Z2217⟩,⟨(R u127 Z3062 127),Z6742,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4512,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5264 u96 96),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6128,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u110 Z3213 110),Z6991,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u15 Z741 15),Z4795,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5415,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2673 u36 36),Z6464,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3357,Z7166,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z173,Z3708,Z7703,Z173⟩,⟨(R u18 Z1082 18),(R Z4965 u76 76),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5769 u36 36) u100 100) u106 106),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2899,Z6627,Z2899,Z2899⟩⟩,⟨⟨Z366,Z4032,Z366,Z366⟩,⟨(R u26 (R u18 Z1290 18) 26),Z5101,(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2249,Z6003,Z2249,Z2249⟩,⟨Z3105,Z6841,Z3105,Z3105⟩⟩,⟨⟨Z588,Z4648,Z588,Z588⟩,⟨Z1494,Z5310,Z1494,Z1494⟩,⟨(R u49 Z2516 49),Z6162,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3238 63),Z7080,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z758,(R Z4853 u96 96),Z758,Z758⟩,⟨(R Z1789 u36 36),(R (R Z5465 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2705 49),Z6498,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3458,Z7446,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,Z7592,(R u65 Z27 65)⟩,⟨(R u83 Z951 83),(R Z4887 u106 106),(R u83 Z951 83),(R u83 Z951 83)⟩,⟨Z1923,(R (R (R Z5610 u36 36) u100 100) u106 106),Z1923,Z1923⟩,⟨(R Z2776 u38 38),Z6542,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3762,Z7749,(R u65 Z239 65)⟩,⟨(R Z1126 u88 88),(R (R (R Z5019 u36 36) u76 76) u100 100),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2109,(R Z5820 u106 106),Z2109,Z2109⟩,⟨(R u113 Z2958 113),Z6668,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4152 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u83 Z1375 83),Z5167,(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨(R Z2318 u46 46),Z6056,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3125 63),Z6891,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z688,(R Z4734 u76 76),Z688,Z688⟩,⟨Z1516,(R (R Z5353 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6404,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u63 Z3266 63),Z7118,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,Z7642,(R u65 Z62 65)⟩,⟨(R u24 Z987 24),(R Z4913 u76 76),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z1966 102),(R (R (R Z5711 u36 36) u96 96) u100 100),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u102 Z2798 102),Z6570,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3847,Z7782,(R u102 Z286 102)⟩,⟨(R u24 Z1191 24),(R Z5052 u76 76),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2151,Z5869,Z2151,Z2151⟩,⟨(R (R Z3017 u90 90) u106 106),Z6712,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z472,(R Z4344 u106 106),Z472,Z472⟩,⟨(R u26 Z1407 26),Z5207,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u110 (R u102 Z2389 102) 110),Z6094,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨Z3195,Z6972,Z3195,Z3195⟩⟩,⟨⟨(R u110 Z713 110),Z4769,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5379 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R u83 Z2624 83) 113),Z6445,(R u113 (R u83 Z2624 83) 113),(R u113 (R u83 Z2624 83) 113)⟩,⟨Z3317,Z7144,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3680,Z7677,(R u83 (R u65 Z128 65) 83)⟩,⟨Z1058,(R Z4946 u76 76),Z1058,Z1058⟩,⟨Z2016,(R Z5749 u96 96),Z2016,Z2016⟩,⟨Z2855,Z6603,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z334 79),Z3881,Z7831,(R u79 Z334 79)⟩,⟨Z1235,(R Z5081 u106 106),Z1235,Z1235⟩,⟨Z2229,Z5986,Z2229,Z2229⟩,⟨Z3085,Z6790,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4560 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1456,(R (R Z5269 u36 36) u100 100),Z1456,Z1456⟩,⟨(R Z2477 u46 46),Z6135,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u110 Z3217 110),Z6999,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4803 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,Z5439,Z1712,Z1712⟩,⟨Z2684,Z6474,Z2684,Z2684⟩,⟨Z3375,Z7423,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3716,Z7713,(R Z190 u100 100)⟩,⟨(R u24 (R u18 Z1087 18) 24),(R Z4989 u76 76),(R u24 (R u18 Z1087 18) 24),(R u24 (R u18 Z1087 18) 24)⟩,⟨(R u102 Z2059 102),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2908 u88 88),Z6635,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z383,(R Z4060 u76 76),Z383,Z383⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z5128 u36 36) u100 100),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2258,Z6018,Z2258,Z2258⟩,⟨Z3109,Z6846,Z3109,Z3109⟩⟩,⟨⟨Z618,(R Z4664 u106 106),Z618,Z618⟩,⟨Z1499,(R Z5316 u96 96),Z1499,Z1499⟩,⟨(R u113 Z2527 113),Z6168,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3248 127),Z7098,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4857 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1813 u100 100),(R (R Z5470 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2719 49),Z6510,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3465,Z7471,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3589,Z7613,(R (R u65 Z34 65) u81 81)⟩,⟨(R u83 (R Z964 u81 81) 83),Z4894,(R u83 (R Z964 u81 81) 83),(R u83 (R Z964 u81 81) 83)⟩,⟨(R u102 Z1954 102),(R (R Z5616 u36 36) u100 100),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2783,Z6548,Z2783,Z2783⟩⟩,⟨⟨Z268,Z3769,Z7754,Z268⟩,⟨(R u83 Z1167 83),(R Z5035 u76 76),(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨(R Z2130 u106 106),(R Z5839 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2977,Z6683,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z441 65),Z4180,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,Z5187,Z1394,Z1394⟩,⟨(R u110 Z2328 110),Z6063,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3140 63),Z6899,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z695 u46 46),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1520,(R (R Z5366 u96 96) u106 106),Z1520,Z1520⟩,⟨(R u113 Z2568 113),Z6411,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3270 63),Z7123,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,Z7647,(R u65 Z68 65)⟩,⟨(R u83 Z1005 83),(R Z4922 u76 76),(R u83 Z1005 83),(R u83 Z1005 83)⟩,⟨(R u110 (R u102 Z1970 102) 110),(R (R (R Z5715 u36 36) u96 96) u100 100),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u63 Z2814 63),Z6576,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z290,Z3861,Z7800,Z290⟩,⟨(R u24 Z1195 24),Z5057,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2158 u46 46),Z5915,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u63 Z3037 63),Z6720,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z481,(R (R Z4432 u36 36) u100 100),Z481,Z481⟩,⟨Z1411,Z5219,Z1411,Z1411⟩,⟨Z2401,Z6110,Z2401,Z2401⟩,⟨(R Z3201 u46 46),Z6980,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u110 Z717 110),(R Z4777 u106 106),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5399 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R u83 Z2635 83) 113),Z6450,(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,⟨Z3322,Z7153,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z147,Z3691,Z7685,Z147⟩,⟨(R Z1071 u81 81),(R Z4951 u76 76),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2027,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2027,Z2027⟩,⟨(R u24 Z2875 24),Z6611,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z343 79),Z3885,Z7848,(R u79 Z343 79)⟩,⟨Z1277,Z5087,Z1277,Z1277⟩,⟨Z2238,Z5992,Z2238,Z2238⟩,⟨Z3092,Z6819,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4576 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1478,(R (R Z5274 u36 36) u100 100),Z1478,Z1478⟩,⟨(R u110 Z2493 110),Z6143,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3221,Z7017,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4828 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1736 u36 36),Z5453,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2694 u100 100),Z6487,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3432,Z7432,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z194,Z3725,Z7718,Z194⟩,⟨(R u24 Z1092 24),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2066,(R (R Z5777 u36 36) u100 100),Z2066,Z2066⟩,⟨(R u49 Z2920 49),Z6644,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z394,(R (R (R Z4084 u36 36) u76 76) u100 100),Z394,Z394⟩,⟨(R u26 (R u18 Z1302 18) 26),(R (R Z5141 u96 96) u106 106),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2265,Z6023,Z2265,Z2265⟩,⟨Z3113,Z6861,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z634 15),Z4680,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1503,Z5323,Z1503,Z1503⟩,⟨(R u113 Z2532 113),Z6306,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3252 127),Z7105,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4862 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,(R Z5489 u106 106),Z1871,Z1871⟩,⟨(R u113 Z2733 113),Z6516,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3491,Z7486,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32885 ok32885)
