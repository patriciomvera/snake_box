import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s28757 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342709) (lf 90117) (lf 90117)) (node (lf 127005338443943) (lf 954876376337989676) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510330785989) (lf 1099000917242314812) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443547861) (lf 120959567364166) (lf 16443547861) (lf 16443547861))) (node (node (lf 1006739467) (lf 1117012562409111587) (lf 1006739467) (lf 1006739467)) (node (lf 1548467) (lf 131954281152576) (lf 1548467) (lf 1548467)) (node (lf 1567320846287716436) (lf 8707529810309797806088) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 139105067245805) (lf 7748515319844572790844) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12013723795) (lf 131948911886360) (lf 12013723795) (lf 12013723795)) (node (lf 16980091037) (lf 1004384090159480844) (lf 16980091037) (lf 16980091037)) (node (lf 16040911015) (lf 8560280116893024223240) (lf 16040911015) (lf 16040911015)) (lf 3293443)) (node (node (lf 103914386186389) (lf 113260167282716) (lf 103914386186389) (lf 103914386186389)) (node (lf 1810635) (lf 1004410480452206634) (lf 1810635) (lf 1810635)) (node (lf 7449731119) (lf 97867943788586) (lf 7449731119) (lf 7449731119)) (lf 3506491))) (node (node (node (lf 873778601320824964) (lf 3383707) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 15637749927) (lf 102266258800686) (lf 15637749927) (lf 15637749927)) (node (lf 8117540287063797563540) (lf 945864779774967878) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2039929) (lf 15571026024) (lf 2039929) (lf 2039929))) (node (node (lf 9887652990688889487364) (lf 864770297587662864) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 855784546461073558) (lf 131955623329876) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778327) (lf 103363220307976) (lf 778327) (lf 778327)) (node (lf 9445872513900345131196) (lf 972892981386952772) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537312403) (lf 1135009369000722456) (lf 10537312403) (lf 10537312403)) (node (lf 106115624304800) (lf 909804096918732812) (lf 106115624304800) (lf 106115624304800)) (node (lf 136905372803301) (lf 14496661516) (lf 136905372803301) (lf 136905372803301)) (lf 3522833)) (node (node (lf 270363) (lf 819747494782402600) (lf 270363) (lf 270363)) (node (lf 1062970471896088716) (lf 14966882372) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1657395039200723052) (lf 1062942977796014122) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3424585))) (node (node (node (lf 1613957) (lf 136352529055768) (lf 1613957) (lf 1613957)) (node (lf 33538124898317) (lf 9150449851752004452406) (lf 33538124898317) (lf 33538124898317)) (node (lf 135804116066455) (lf 990907373118521426) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284696) (lf 8560235103986494619698) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5301723147) (lf 117657408552976) (lf 5301723147) (lf 5301723147)) (node (lf 33539064487979) (lf 14967046207) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 8560090965708674318344) (lf 1892547) (lf 1892547)) (node (lf 2105583) (lf 9003056058540317540434) (lf 2105583) (lf 2105583))) (node (node (lf 14429642887) (lf 1135039055815114776) (lf 14429642887) (lf 14429642887)) (node (lf 1026937276495052932) (lf 891794096455729172) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181262891) (lf 108861583835156) (lf 7181262891) (lf 7181262891)) (lf 3522845)) (node (node (lf 1269903) (lf 9150449844055423057960) (lf 1269903) (lf 1269903)) (node (lf 102158438020456222141603906) (lf 16376127604) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846332147) (lf 127555295051826) (lf 16846332147) (lf 16846332147)) (lf 3391835))) (node (node (node (lf 1140924423) (lf 878304194132918326) (lf 1140924423) (lf 1140924423)) (node (lf 855780147877691534) (lf 116560715481146) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357961242) (lf 1099008066416705644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 1044942872669356088) (lf 16846119099) (lf 16846119099))) (node (node (lf 1224996691971784712) (lf 92361929850904) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 68723839311931) (lf 122604673761288) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443613413) (lf 9002857859474782650376) (lf 16443613413) (lf 16443613413)) (lf 8658067521)) (node (node (lf 12550627475) (lf 7084369465202851627036) (lf 12550627475) (lf 12550627475)) (node (lf 180326886850568) (lf 122606687027238) (lf 180326886850568) (lf 180326886850568)) (node (lf 13429788193594314408036) (lf 7305676356389798494246) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359023)) (node (node (lf 12953329821) (lf 963870381587218476) (lf 12953329821) (lf 12953329821)) (node (lf 8929206034056095482002) (lf 122609640030264) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250566740) (lf 115461338054716) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3178861)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 819750800968704134) (lf 981901273039798316) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 117112149942421) (lf 1004413780731969604) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798647) (lf 115462277578826) (lf 7986798647) (lf 7986798647))) (node (node (lf 9597722763) (lf 1135043453861691459) (lf 9597722763) (lf 9597722763)) (node (lf 2007219) (lf 9298276011418640646208) (lf 2007219) (lf 2007219)) (node (lf 14832853205) (lf 7231871349203642138632) (lf 14832853205) (lf 14832853205)) (node (lf 139105067180221) (lf 8707746011679214305340) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14161436819) (lf 837765192095219736) (lf 14161436819) (lf 14161436819)) (node (lf 516151) (lf 12818939916) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 9003074032256896827400) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211529)) (node (node (lf 103914654638229) (lf 9150539909450900865052) (lf 103914654638229) (lf 103914654638229)) (node (lf 15906463941) (lf 1004423674591936554) (lf 15906463941) (lf 15906463941)) (node (lf 16175194287) (lf 108863060230186) (lf 16175194287) (lf 16175194287)) (lf 3440961))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 9298113871936450363438) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834291348) (lf 1004423676470984774) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13872528070710259515496) (lf 129757136912476) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9731940491) (lf 95667175669776) (lf 9731940491) (lf 9731940491)) (node (lf 9076653868811560468630) (lf 9298140915524447191126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 115457848393736) (lf 1827023) (lf 1827023)) (node (lf 9445872510601273245884) (lf 1098997069488488516) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 117108525670533) (lf 1135012667535654936) (lf 117108525670533) (lf 117108525670533)) (node (lf 1597507) (lf 990868890211549196) (lf 1597507) (lf 1597507)) (node (lf 1117024664621465828) (lf 134149814779916) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277077)) (node (node (lf 221199) (lf 1080956277062205480) (lf 221199) (lf 221199)) (node (lf 13893198023) (lf 14966931530) (lf 13893198023) (lf 13893198023)) (node (lf 16175194349) (lf 8560235099588448108586) (lf 16175194349) (lf 16175194349)) (lf 3293515))) (node (node (node (lf 4765048839) (lf 878301993364799516) (lf 4765048839) (lf 4765048839)) (node (lf 1351112876580225036) (lf 9150539923744552026166) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 9076798001593970114710) (lf 1099000918718709842) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 8707908135768241799218) (lf 2056315) (lf 2056315))) (node (node (lf 9731956871) (lf 138548129792016) (lf 9731956871) (lf 9731956871)) (node (lf 103916399583387) (lf 1004384089891045384) (lf 103916399583387) (lf 103916399583387)) (node (lf 1089999768121016514) (lf 891787497708126216) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2056431) (lf 1099005866923688040) (lf 2056431) (lf 2056431))) (node (node (lf 10330320810210796666888) (lf 6862945485923151052828) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 98531217821735768159698950) (lf 945837291984273428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 120956211920916) (lf 15906726059) (lf 15906726059)) (lf 3522847)) (node (node (lf 1826967) (lf 117659019165736) (lf 1826967) (lf 1826967)) (node (lf 120410953392339) (lf 1004406082942500914) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 13153894456) (lf 16577880243) (lf 16577880243)) (lf 3277149))) (node (node (node (lf 2751602697) (lf 1080971125167358006) (lf 2751602697) (lf 2751602697)) (node (lf 8781505959233624260750) (lf 131953878499386) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407855819) (lf 76974940848136) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084829) (lf 1062958370958917688) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 88520417976457) (lf 981877083783626776) (lf 88520417976457) (lf 88520417976457)) (node (lf 35738221912093) (lf 1004411577682149384) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876165) (lf 972886380290555912) (lf 1876165) (lf 1876165)) (lf 17249050873)) (node (node (lf 14698373275) (lf 9150404801462079504412) (lf 14698373275) (lf 14698373275)) (node (lf 12175328513094792527882) (lf 1004413778718703654) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314358828) (lf 103365233573926) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3522863)) (node (node (lf 352291) (lf 864793387331960876) (lf 352291) (lf 352291)) (node (lf 51132995624981) (lf 129749620613176) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664576213) (lf 129754989428796) (lf 139104664576213) (lf 139104664576213)) (lf 3342701)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652230) (lf 14362001452) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510599237781) (lf 122610043617348) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130775) (lf 129755928952906) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476787339) (lf 9663873040) (lf 11476787339) (lf 11476787339)) (node (lf 134153036513428) (lf 9298140911126400680014) (lf 134153036513428) (lf 134153036513428)) (node (lf 139103053766813) (lf 6567806576947399835656) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719037) (lf 990910677894529084) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15944596496389) (lf 864791188308672536) (lf 15944596496389) (lf 15944596496389)) (node (lf 1564855) (lf 1004400582834143244) (lf 1564855) (lf 1564855)) (node (lf 7584161893) (lf 93467883945996) (lf 7584161893) (lf 7584161893)) (lf 3244301)) (node (node (lf 121506572181645) (lf 9298122869240100470812) (lf 121506572181645) (lf 121506572181645)) (node (lf 1941701) (lf 12819251250) (lf 1941701) (lf 1941701)) (node (lf 16040911023) (lf 129753781469226) (lf 16040911023) (lf 16040911023)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 878301992559493136) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532266470469812234) (lf 138550143057966) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12618104422856248573974) (lf 945866978798223434) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775554777) (lf 134156257230956) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537279629) (lf 7084387473004291375120) (lf 10537279629) (lf 10537279629)) (node (lf 31339772715033) (lf 9150666042126304673878) (lf 31339772715033) (lf 31339772715033)) (node (lf 942187) (lf 129751499767816) (lf 942187) (lf 942187)) (node (lf 1007727) (lf 9003074065242245660740) (lf 1007727) (lf 1007727))) (node (node (lf 1237015) (lf 1117009263874179096) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 1099000914021089292) (lf 680003) (lf 680003)) (node (lf 1117024664621465768) (lf 8560181039900245147660) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3408153)) (node (node (lf 778255) (lf 7084369471799921393704) (lf 778255) (lf 778255)) (node (lf 8781650092016033906830) (lf 1827032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952557) (lf 11945836594) (lf 17248952557) (lf 17248952557)) (lf 3227987))) (node (node (node (lf 13355786375) (lf 107214061027372) (lf 13355786375) (lf 13355786375)) (node (lf 1351139265865949196) (lf 138550679928886) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 136354006221012) (lf 129756868477023) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980599027) (lf 1044938474622779448) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706443) (lf 864776894657298456) (lf 13892706443) (lf 13892706443)) (node (lf 7010609527555859234970) (lf 1004396184519131144) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258181) (lf 1062924286098341896) (lf 7047258181) (lf 7047258181)) (lf 2023647)) (node (node (lf 3959660571) (lf 9150341751067296202780) (lf 3959660571) (lf 3959660571)) (node (lf 1035941177349128326) (lf 990873288258060308) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250155) (lf 972880883537641492) (lf 16846250155) (lf 16846250155)) (lf 3424553)) (node (node (lf 1318945) (lf 138549740404776) (lf 1318945) (lf 1318945)) (node (lf 133604958691475) (lf 1004423675128807474) (lf 133604958691475) (lf 133604958691475)) (node (lf 9224480056519836713138) (lf 1769528) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3514795))) (node (node (node (lf 92918464454789) (lf 13087801408) (lf 92918464454789) (lf 92918464454789)) (node (lf 12550856883) (lf 113262583201856) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675162) (lf 8117197971152999383048) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 127557845188664) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 720655664502898824) (lf 95660598984728) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12953559227) (lf 1004418174752014344) (lf 12953559227) (lf 12953559227)) (node (lf 7047274567) (lf 8707773004689676255240) (lf 7047274567) (lf 7047274567)) (lf 17249018049)) (node (node (lf 33537050976269) (lf 9150422815860589019164) (lf 33537050976269) (lf 33537050976269)) (node (lf 15772278987) (lf 1062940778773078054) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091621) (lf 14496874534) (lf 139104396091621) (lf 139104396091621)) (lf 3309875)) (node (node (lf 15302197380) (lf 1135009369000722476) (lf 15302197380) (lf 15302197380)) (node (lf 64327672045637) (lf 1004410481660166204) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028053) (lf 115461874925636) (lf 139104933028053) (lf 139104933028053)) (lf 3441009)))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 16643981356) (lf 57727112241161) (lf 57727112241161)) (node (lf 134705007206597) (lf 1062957271447494724) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 127557442535506) (lf 16577781975) (lf 16577781975))) (node (node (lf 7453250302387237781643) (lf 85771570872336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93694038668630720082395158) (lf 9150666037728258162766) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16980353181) (lf 8560054936911655288840) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527069) (lf 9003056046445689634876) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10182981046451145187346) (lf 1116992771199516696) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11806208975238779568160) (lf 882782499154460684) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 108807751488355205487820840) (lf 107761535320076) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3375377)) (node (node (lf 8117414157133615939732) (lf 136349911810076) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1941645) (lf 14966816828) (lf 1941645) (lf 1941645)) (node (lf 70926084186217) (lf 8560090984400371990570) (lf 70926084186217) (lf 70926084186217)) (lf 3260741))) (node (node (node (lf 10000375941) (lf 107214597963800) (lf 10000375941) (lf 10000375941)) (node (lf 128655344124075) (lf 9297996782744185028662) (lf 128655344124075) (lf 128655344124075)) (node (lf 135804250415303) (lf 1004423676739420234) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238745) (lf 8117459203021131530290) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1140973579) (lf 9298023783451228373008) (lf 1140973579) (lf 1140973579)) (node (lf 66524816023593) (lf 136355548954736) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990885) (lf 7305712368694143107080) (lf 1990885) (lf 1990885)) (node (lf 909407) (lf 990910679370924114) (lf 909407) (lf 909407))) (node (node (lf 5838921751) (lf 16107044888) (lf 5838921751) (lf 5838921751)) (node (lf 1728707) (lf 14966489108) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 97866467393556) (lf 7315742795) (lf 7315742795)) (lf 3391773)) (node (node (lf 1319055) (lf 9297978760649094119464) (lf 1319055) (lf 1319055)) (node (lf 1974417) (lf 15570108479) (lf 1974417) (lf 1974417)) (node (lf 7852679251) (lf 111062620389426) (lf 7852679251) (lf 7852679251)) (lf 3359063))) (node (node (node (lf 13355901063) (lf 878301994572759086) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 9150449853951027707962) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133398278219) (lf 1062970465587028060) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 909834881834975288) (lf 16846315739) (lf 16846315739))) (node (node (lf 1187857) (lf 10469212184) (lf 1187857) (lf 1187857)) (node (lf 9224227823600260169882) (lf 14966390792) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906709733) (lf 972880882732335112) (lf 15906709733) (lf 15906709733)) (lf 9445859000902036996286)) (node (node (lf 10537361555) (lf 1116978477548273692) (lf 10537361555) (lf 10537361555)) (node (lf 4765294601) (lf 1062972117538930708) (lf 4765294601) (lf 4765294601)) (node (lf 68727060930667) (lf 1062968269248233492) (lf 68727060930667) (lf 68727060930667)) (lf 3375405)) (node (node (lf 2214797329) (lf 1135002771930857516) (lf 2214797329) (lf 2214797329)) (node (lf 8929206034056162730178) (lf 107758515421240) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724936103172250681444) (lf 16375513144) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3260771))) (node (node (node (lf 92368171745412) (lf 14227767363) (lf 92368171745412) (lf 92368171745412)) (node (lf 16308986035) (lf 9298113881832055013440) (lf 16308986035) (lf 16308986035)) (node (lf 68725718605909) (lf 81372987424776) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 1098999263142838328) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570453523) (lf 113254932512792) (lf 5570453523) (lf 5570453523)) (node (lf 139100906021021) (lf 1062924286098661384) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577798375) (lf 9002956938666584981512) (lf 16577798375) (lf 16577798375)) (lf 3187075)) (node (node (lf 85835946946058649289785356) (lf 105563585773596) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15772246155) (lf 11409285162) (lf 15772246155) (lf 15772246155)) (node (lf 1135039063399416036) (lf 134151559610406) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359035)) (node (node (lf 88859811084653856798556166) (lf 12885426220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510599237843) (lf 118759873044540) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712114389) (lf 129755526299716) (lf 16712114389) (lf 16712114389)) (lf 3539313))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 100616656707719) (lf 13825065004) (lf 100616656707719) (lf 100616656707719)) (node (lf 134705007206611) (lf 891820484734795844) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298276040563618513108) (lf 127556637229126) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 2885787659) (lf 16107724912) (lf 2885787659) (lf 2885787659)) (node (lf 12685041813) (lf 136352327729216) (lf 12685041813) (lf 12685041813)) (node (lf 1567303803656110108) (lf 6272640657369000624136) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 139105067245789) (lf 972885284268572732) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161207443) (lf 136347495268376) (lf 14161207443) (lf 14161207443)) (node (lf 1135012671898730652) (lf 747674510333100044) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577781959) (lf 9003001974662858768392) (lf 16577781959) (lf 16577781959)) (lf 3318163)) (node (node (lf 121506572230805) (lf 9298086840443081441308) (lf 121506572230805) (lf 121506572230805)) (node (lf 1941707) (lf 945860936517435434) (lf 1941707) (lf 1941707)) (node (lf 16175194347) (lf 11408965674) (lf 16175194347) (lf 16175194347)) (lf 3350935))) (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 105564793733166) (lf 128104447402121) (lf 128104447402121)) (node (lf 9003002018649834406036) (lf 1004418178912763974) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528440393785) (lf 15839461484) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9887652997285959254020) (lf 9664036880) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1107989974220161190) (lf 136353669906516) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778319) (lf 107761266884616) (lf 778319) (lf 778319)) (node (lf 9445872513900345000124) (lf 990910678431400004) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 117108525670547) (lf 12885426200) (lf 117108525670547) (lf 117108525670547)) (node (lf 140750441922748) (lf 945832893937762316) (lf 140750441922748) (lf 140750441922748)) (node (lf 132506789388457) (lf 120955675049996) (lf 132506789388457) (lf 132506789388457)) (lf 3178773)) (node (node (lf 270351) (lf 864783491727196200) (lf 270351) (lf 270351)) (node (lf 1695823) (lf 13289119814) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723048) (lf 7305793452179133595690) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3162443))) (node (node (node (lf 1105927) (lf 138546787147800) (lf 1105927) (lf 1105927)) (node (lf 59927477723179) (lf 9298023804341949300790) (lf 59927477723179) (lf 59927477723179)) (node (lf 9076798002144061571270) (lf 1004423677276291154) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1121531563521933528) (lf 990910677223440434) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5301723143) (lf 119856431841296) (lf 5301723143) (lf 5301723143)) (node (lf 94905178124558541550665754) (lf 630578720997998600) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 8707664918298619166728) (lf 1990891) (lf 1990891)) (node (lf 2105567) (lf 1062970472834891868) (lf 2105567) (lf 2105567))) (node (node (lf 14429905047) (lf 1135043453861691416) (lf 14429905047) (lf 14429905047)) (node (lf 1630279) (lf 1004411578487455764) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 111060607123476) (lf 16040960235) (lf 16040960235)) (lf 3359007)) (node (node (lf 1564827) (lf 9298023796645367906344) (lf 1564827) (lf 1564827)) (node (lf 102157552558725185994768402) (lf 16375513183) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662547) (lf 129754318340146) (lf 16443662547) (lf 16443662547)) (lf 3490139))) (node (node (node (lf 1140924421) (lf 878307492667850806) (lf 1140924421) (lf 1140924421)) (node (lf 1071961176664260774) (lf 9298113878533520130106) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357895706) (lf 5460866824533992112136) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 1062957271447273528) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1224996691971768328) (lf 819747494782369816) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 33539064438813) (lf 1004406080123928584) (lf 33539064438813) (lf 33539064438813)) (node (lf 1941733) (lf 7748515291257270468616) (lf 1941733) (lf 1941733)) (lf 8658034801)) (node (node (lf 14698111123) (lf 7822239228152575868956) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 882796792805621798) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 8560054953404329705510) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3408175)) (node (node (lf 12953329809) (lf 12214255660) (lf 12953329809) (lf 12953329809)) (node (lf 1744981) (lf 14497079352) (lf 1744981) (lf 1744981)) (node (lf 139104933028083) (lf 14497054780) (lf 139104933028083) (lf 139104933028083)) (lf 3244397)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531660455) (lf 14227767340) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 134704470319253) (lf 945863680263340100) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986667575) (lf 14497169482) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403029131) (lf 79167790186512) (lf 10403029131) (lf 10403029131)) (node (lf 1548437) (lf 116562057658446) (lf 1548437) (lf 1548437)) (node (lf 139103053766869) (lf 972868788104249352) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067049149) (lf 9002893916859104002108) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7748434236364146507923) (lf 864786790262095896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516143) (lf 9396019212) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 81373255860236) (lf 1908841) (lf 1908841)) (lf 3260681)) (node (node (lf 121506840682645) (lf 9298113862040845713436) (lf 121506840682645) (lf 121506840682645)) (node (lf 13624713357) (lf 1044940128319766570) (lf 13624713357) (lf 13624713357)) (node (lf 16040943823) (lf 115460130095146) (lf 16040943823) (lf 16040943823)) (lf 3473729))) (node (node (node (lf 1409392645) (lf 1597475) (lf 1409392645) (lf 1409392645)) (node (lf 32438747504683) (lf 117659421818926) (lf 32438747504683) (lf 32438747504683)) (node (lf 1761367) (lf 1062958370959122502) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 134155183489116) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537246859) (lf 7084369458605781860368) (lf 10537246859) (lf 10537246859)) (node (lf 35737953558569) (lf 131955757547606) (lf 35737953558569) (lf 35737953558569)) (node (lf 876645) (lf 14496628744) (lf 876645) (lf 876645)) (node (lf 1056891) (lf 9003002007648207601732) (lf 1056891) (lf 1056891))) (node (node (lf 14295474325) (lf 13825064984) (lf 14295474325) (lf 14295474325)) (node (lf 565315) (lf 1044912086343999500) (lf 565315) (lf 565315)) (node (lf 9150666052579048063144) (lf 972880883000770572) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293461)) (node (node (lf 778267) (lf 1116985074618040360) (lf 778267) (lf 778267)) (node (lf 16040714443) (lf 14094426194) (lf 16040714443) (lf 16040714443)) (node (lf 16175194345) (lf 990910676686569514) (lf 16175194345) (lf 16175194345)) (lf 3440975))) (node (node (node (lf 9597689991) (lf 878304192388087836) (lf 9597689991) (lf 9597689991)) (node (lf 1351139265865949226) (lf 119858981978166) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 136903762043093) (lf 120960775348316) (lf 136903762043093) (lf 136903762043093)) (node (lf 8389615707) (lf 882808885621522488) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745239183) (lf 85764859985944) (lf 11745239183) (lf 11745239183)) (node (lf 138001394393259) (lf 747672311309844488) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876069) (lf 118756383064072) (lf 1876069) (lf 1876069)) (node (lf 2056415) (lf 1099008065946943596) (lf 2056415) (lf 2056415))) (node (node (lf 10330428900450345598996) (lf 7084306414808068325404) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 118211393151111) (lf 1004418175557320724) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943819) (lf 127553281785876) (lf 16040943819) (lf 16040943819)) (lf 3162407)) (node (node (lf 1564815) (lf 119858042454056) (lf 1564815) (lf 1564815)) (node (lf 133605092925651) (lf 1004410480989077554) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315731) (lf 13288128568) (lf 16846315731) (lf 16846315731)) (lf 3293533))) (node (node (node (lf 2751668233) (lf 1116999922186387510) (lf 2751668233) (lf 2751668233)) (node (lf 1466419) (lf 136351925076026) (lf 1466419) (lf 1466419)) (node (lf 138003407855771) (lf 6567671468958578475016) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889558125) (lf 1062960569982206008) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 9731940489) (lf 11274616856) (lf 9731940489) (lf 9731940489)) (node (lf 68723839311917) (lf 909801897895477256) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892455) (lf 8117459179931387346952) (lf 1892455) (lf 1892455)) (lf 17249050865)) (node (node (lf 8043618171440365453450) (lf 7084387479601361141788) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175328519691862294538) (lf 1004418176765280294) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091627) (lf 107763280150566) (lf 139104396091627) (lf 139104396091627)) (lf 3162419)) (node (node (lf 417827) (lf 954865381221548076) (lf 417827) (lf 417827)) (node (lf 64327135158341) (lf 129757338239032) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549875) (lf 134153036005436) (lf 16980549875) (lf 16980549875)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 1135024762163740716) (lf 1384489) (lf 1384489)) (node (lf 134704738771141) (lf 990899676537126980) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130743) (lf 134153975529546) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476885643) (lf 1080943082922508304) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 131955220676686) (lf 1499191) (lf 1499191)) (node (lf 16980353237) (lf 7231889363602151653384) (lf 16980353237) (lf 16980353237)) (node (lf 141304224653533) (lf 1044953873423073340) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 46731190542357) (lf 954863182198259736) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564847) (lf 122604942196748) (lf 1564847) (lf 1564847)) (node (lf 8121098345) (lf 97865930522636) (lf 8121098345) (lf 8121098345)) (lf 3260685)) (node (node (lf 121508719730837) (lf 119857237147676) (lf 121508719730837) (lf 121508719730837)) (node (lf 1613965) (lf 1564728) (lf 1613965) (lf 1613965)) (node (lf 16040714415) (lf 134151828045866) (lf 16040714415) (lf 16040714415)) (lf 3178821))) (node (node (node (lf 10000343173) (lf 878304191582781456) (lf 10000343173) (lf 10000343173)) (node (lf 102816082649227) (lf 7084387493895012302902) (lf 102816082649227) (lf 102816082649227)) (node (lf 119311441748167) (lf 118760812568650) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456473) (lf 882803388063350834) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537246853) (lf 9297996761853464100880) (lf 10537246853) (lf 10537246853)) (node (lf 66524279136297) (lf 131956025983066) (lf 66524279136297) (lf 66524279136297)) (node (lf 106994141370981130044981282) (lf 134149546344456) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007711) (lf 1044953874094161990) (lf 1007711) (lf 1007711))) (node (node (lf 3691192343) (lf 1135023662652096536) (lf 3691192343) (lf 3691192343)) (node (lf 1614019) (lf 860280997248581652) (lf 1614019) (lf 1614019)) (node (lf 1117024664621449384) (lf 990910674673303564) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3424537)) (node (node (lf 86441664369572614215221262) (lf 7822239234749645635624) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1974479) (lf 14765514844) (lf 1974479) (lf 1974479)) (node (lf 17248952553) (lf 103366038880306) (lf 17248952553) (lf 17248952553)) (lf 3277139))) (node (node (node (lf 11208351879) (lf 107214597963820) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 9150666024534118629430) (lf 1433647) (lf 1433647)) (node (lf 136354006221012) (lf 129757339123820) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980599019) (lf 1062952873400696888) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222791) (lf 927827290380009496) (lf 11745222791) (lf 11745222791)) (node (lf 9224227824150620029098) (lf 9127321608) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852630117) (lf 7231970428395444469768) (lf 7852630117) (lf 7852630117)) (lf 2023615)) (node (node (lf 6107144219) (lf 9297915703657241051164) (lf 6107144219) (lf 6107144219)) (node (lf 1035945575395639430) (lf 1004423673115541524) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 972885281584218132) (lf 15772246187) (lf 15772246187)) (lf 3162411)) (node (node (lf 2214830105) (lf 864786790262095916) (lf 2214830105) (lf 2214830105)) (node (lf 133605361377491) (lf 1062972119552196658) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 14764703800) (lf 2007157) (lf 2007157)) (lf 3162467))) (node (node (node (lf 756683911430455428) (lf 1116999922857476160) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12282388627) (lf 8855365002464456196160) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029609626) (lf 8559919828922833928200) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 129756868476984) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1204243) (lf 100059182366744) (lf 1204243) (lf 1204243)) (node (lf 139101174472891) (lf 122610043125768) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274535) (lf 9002920909869565952008) (lf 7047274535) (lf 7047274535)) (lf 17248952513)) (node (node (lf 51129237020685) (lf 9297996768450533867548) (lf 51129237020685) (lf 51129237020685)) (node (lf 13893197963) (lf 1062972118746890278) (lf 13893197963) (lf 13893197963)) (node (lf 16175177957) (lf 120957419880486) (lf 16175177957) (lf 16175177957)) (lf 3326259)) (node (node (lf 1368103) (lf 927847081589604396) (lf 1368103) (lf 1368103)) (node (lf 51132995510293) (lf 1004411581171810364) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980582645) (lf 14497120324) (lf 16980582645) (lf 16980582645)) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 57728185999369) (lf 16912449580) (lf 57728185999369) (lf 57728185999369)) (node (lf 121510330671253) (lf 1062972120760156228) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 129756465823826) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155085) (lf 756683905188560912) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 117661971955796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135028616763703452) (lf 8707628889501600137224) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664527037) (lf 7453376426261984362564) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10182981044251920580612) (lf 1135007169977434136) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 96718788228421268288241696) (lf 1004410478438940684) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136905372803303) (lf 108861046964236) (lf 136905372803303) (lf 136905372803303)) (lf 3440913)) (node (node (lf 8117414157133615939724) (lf 138548935098396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14832672909) (lf 13153894463) (lf 14832672909) (lf 14832672909)) (node (lf 13577380161132323242088) (lf 882798990016839722) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3293509))) (node (node (node (lf 1155205) (lf 107215269134360) (lf 1155205) (lf 1155205)) (node (lf 128654538793098) (lf 7822284278442500816950) (lf 128654538793098) (lf 128654538793098)) (node (lf 119311441649815) (lf 1044946171204460618) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956185305) (lf 8560181060790966075442) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1140973575) (lf 113259361976336) (lf 1140973575) (lf 1140973575)) (node (lf 66524816023577) (lf 138554572243056) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876163) (lf 7748434226463977652232) (lf 1876163) (lf 1876163)) (node (lf 115457138689183988937637950) (lf 1062968273408983122) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159251) (lf 16643981336) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 846758100181942292) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 9932570644) (lf 7315742763) (lf 7315742763)) (lf 3440925)) (node (node (lf 1564833) (lf 102265856147496) (lf 1564833) (lf 1564833)) (node (lf 16107815056) (lf 15570821224) (lf 16107815056) (lf 16107815056)) (node (lf 7852679219) (lf 115460666966066) (lf 7852679219) (lf 7852679219)) (lf 3408215))) (node (node (node (lf 13356032135) (lf 878304193596047406) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 9298023806540972556346) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 67626072694859) (lf 1062972122370768988) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315707) (lf 945863679390810168) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035172900632860393480) (lf 1080949679992307736) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1548349) (lf 801715506838388744) (lf 1548349) (lf 1548349)) (node (lf 16443580645) (lf 8117414143935113560072) (lf 16443580645) (lf 16443580645)) (lf 2105473)) (node (node (lf 10537361547) (lf 7600842270470639566876) (lf 10537361547) (lf 10537361547)) (node (lf 7047012361) (lf 1099000914557960212) (lf 7047012361) (lf 7047012361)) (node (lf 62129722712109) (lf 1098997066267262996) (lf 62129722712109) (lf 62129722712109)) (lf 3391789)) (node (node (lf 4362346521) (lf 837769590141796396) (lf 4362346521) (lf 4362346521)) (node (lf 8043744303020015894674) (lf 122608700391480) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936103172250681428) (lf 107764756545596) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3309923))) (node (node (node (lf 92368641532038) (lf 981902379597906006) (lf 92368641532038) (lf 92368641532038)) (node (lf 102816619585683) (lf 117660629778496) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398294557) (lf 666607515399782408) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672121417788) (lf 1062977062656868408) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10134659219) (lf 116553870049304) (lf 10134659219) (lf 10134659219)) (node (lf 12953559197) (lf 1062972116733624328) (lf 12953559197) (lf 12953559197)) (node (lf 15638257863) (lf 1044953869933412360) (lf 15638257863) (lf 15638257863)) (lf 3219847)) (node (node (lf 85837127663781805736280084) (lf 9150449837458353291292) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129207314800843) (lf 105014769418282) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 118758396330022) (lf 1957999) (lf 1957999)) (lf 3391803)) (node (node (lf 88859811120682653817520134) (lf 1080969471201902636) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119311307530437) (lf 990895278490615868) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664461525) (lf 134153572876356) (lf 139104664461525) (lf 139104664461525)) (lf 3178869))))) (node (node (node (node (node (lf 155655) (lf 3375481) (lf 155655) (lf 155655)) (node (lf 127005875314855) (lf 1135020364117164076) (lf 127005875314855) (lf 127005875314855)) (node (lf 121510330785941) (lf 1004411581708681284) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147479) (lf 129755660517446) (lf 8121147479) (lf 8121147479))) (node (node (lf 5033271307) (lf 16644595832) (lf 5033271307) (lf 5033271307)) (node (lf 16443220147) (lf 138551351017536) (lf 16443220147) (lf 16443220147)) (node (lf 1567320846287716380) (lf 91268592222216) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 139105067245757) (lf 8117450201319434911804) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12013756563) (lf 138546786959384) (lf 12013756563) (lf 12013756563)) (node (lf 532543) (lf 1004393985764278284) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 8707908112678497615880) (lf 16577781927) (lf 16577781927)) (lf 3350935)) (node (node (lf 103914386186381) (lf 116558702215196) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663117) (lf 1004418177033715754) (lf 1663117) (lf 1663117)) (node (lf 16175194343) (lf 103365502009386) (lf 16175194343) (lf 16175194343)) (lf 3375425))) (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (node (lf 15637749897) (lf 113261375242286) (lf 15637749897) (lf 15637749897)) (node (lf 9002984002601856041108) (lf 122610043633734) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 70926621122617) (lf 16376332404) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 9887652997286160605188) (lf 1116971880478507024) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1107989974220161174) (lf 138552693194836) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827035) (lf 108860778528776) (lf 1827035) (lf 1827035)) (node (lf 9445872513899808129212) (lf 1044953873959944260) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14295408787) (lf 1080969471201902616) (lf 14295408787) (lf 14295408787)) (node (lf 1153027620231151776) (lf 118756651819020) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136904835899561) (lf 127552744914956) (lf 136904835899561) (lf 136904835899561)) (lf 3195157)) (node (node (lf 778273) (lf 954855485616783400) (lf 778273) (lf 778273)) (node (lf 12322920488879339945998) (lf 13557555274) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200706664) (lf 8560172049193664806954) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3244363))) (node (node (node (lf 2617319431) (lf 107212853051420) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964941) (lf 113261912113206) (lf 59926403964941) (lf 59926403964941)) (node (lf 9076798002144061571222) (lf 1062964968028889170) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315186392) (lf 1044953872751984690) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 5301985295) (lf 131951059927056) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550600218) (lf 1004379691844468744) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 846751500763332616) (lf 1925315) (lf 1925315)) (node (lf 2105535) (lf 1098999269853921372) (lf 2105535) (lf 2105535))) (node (node (lf 963870385950048390) (lf 756690502258327580) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5839118407) (lf 909808494965243924) (lf 5839118407) (lf 5839118407)) (node (lf 16846266603) (lf 115458653700116) (lf 16846266603) (lf 16846266603)) (lf 3473695)) (node (node (lf 1826971) (lf 113260972589096) (lf 1826971) (lf 1826971)) (node (lf 102158438002440724053245970) (lf 16376389748) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 134152364916786) (lf 16443662515) (lf 16443662515)) (lf 3178845))) (node (node (node (lf 22541666230281) (lf 927848737836482614) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664260750) (lf 117660227125306) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003542139091) (lf 6124949611188743929864) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 990900775847247928) (lf 2072701) (lf 2072701))) (node (node (lf 9731956877) (lf 864783491727163416) (lf 9731956877) (lf 9731956877)) (node (lf 68723570860077) (lf 882780300131205128) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443547845) (lf 972885280778911752) (lf 16443547845) (lf 16443547845)) (lf 8658034753)) (node (node (lf 12550627467) (lf 8043600157037493141532) (lf 12550627467) (lf 12550627467)) (node (lf 12175328519692063694914) (lf 1004410480183771174) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314407980) (lf 97867675353126) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3457327)) (node (node (lf 105563922071696) (lf 1116992771199516716) (lf 105563922071696) (lf 105563922071696)) (node (lf 51132995625029) (lf 14967046200) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641320661) (lf 120958896275516) (lf 136905641320661) (lf 136905641320661)) (lf 3260781)))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (node (lf 1035923583082487942) (lf 1117009263874179116) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121510599237829) (lf 1004418178778546244) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130803) (lf 120959835799626) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476770955) (lf 819734300642705424) (lf 11476770955) (lf 11476770955)) (node (lf 2007229) (lf 117661569302606) (lf 2007229) (lf 2007229)) (node (lf 16980353243) (lf 8117315064743311228936) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719085) (lf 8560181066288524214332) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1220629) (lf 11677319192) (lf 1220629) (lf 1220629)) (node (lf 1581247) (lf 14966423564) (lf 1581247) (lf 1581247)) (node (lf 7584161895) (lf 972858892767887372) (lf 7584161895) (lf 7584161895)) (lf 3326217)) (node (node (lf 103914654638221) (lf 8043744272225569259548) (lf 103914654638221) (lf 103914654638221)) (node (lf 15906463885) (lf 1062942977796333610) (lf 15906463885) (lf 15906463885)) (node (lf 16040943791) (lf 14496907306) (lf 16040943791) (lf 16040943791)) (lf 3506497))) (node (node (node (lf 4630618117) (lf 107212047745040) (lf 4630618117) (lf 4630618117)) (node (lf 25841543503883) (lf 131953073193006) (lf 25841543503883) (lf 25841543503883)) (node (lf 12618104422856248672326) (lf 1062972120894373958) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872528070710259417144) (lf 129757942218856) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 86321394720901) (lf 100065222246416) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737953558553) (lf 136353804124246) (lf 35737953558553) (lf 35737953558553)) (node (lf 942181) (lf 120955406614536) (lf 942181) (lf 942181)) (node (lf 1056879) (lf 8707908145663846449220) (lf 1056879) (lf 1056879))) (node (node (lf 14295408773) (lf 1135020364117164056) (lf 14295408773) (lf 14295408773)) (node (lf 581699) (lf 1044957718492545036) (lf 581699) (lf 581699)) (node (lf 1080992019110461608) (lf 7305793435686459179020) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3326229)) (node (node (lf 188431) (lf 1134999473395957800) (lf 188431) (lf 188431)) (node (lf 16040714439) (lf 14966997074) (lf 16040714439) (lf 16040714439)) (node (lf 141303419347177) (lf 1044953872215113770) (lf 141303419347177) (lf 141303419347177)) (lf 3490127))) (node (node (node (lf 10134560903) (lf 13087506460) (lf 10134560903) (lf 10134560903)) (node (lf 11068532865973856059404) (lf 131953610063926) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 136354006221012) (lf 122610312216668) (lf 136354006221012) (lf 136354006221012)) (node (lf 8389615675) (lf 891816085010481208) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892722831) (lf 819740897712504856) (lf 13892722831) (lf 13892722831)) (node (lf 102816351084699) (lf 1004393985495842824) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 990866690986672136) (lf 7315726437) (lf 7315726437)) (node (lf 2056383) (lf 9003056064037875679324) (lf 2056383) (lf 2056383))) (node (node (lf 10330428900450345598984) (lf 92369446043676) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1035945575865442498) (lf 118757188689940) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943787) (lf 129752305074196) (lf 16040943787) (lf 16040943787)) (lf 3211559)) (node (node (lf 1826959) (lf 131952670539816) (lf 1826959) (lf 1826959)) (node (lf 118211795902611) (lf 1004411580500721714) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315699) (lf 13556596792) (lf 16846315699) (lf 16846315699)) (lf 3342685))) (node (node (node (lf 79790579942186610048679940) (lf 1135014320695902262) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11289920813158002606098) (lf 138550948364346) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675210) (lf 7231754255613330292744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558109) (lf 1098989367538040888) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10805715085) (lf 1116985074618007576) (lf 10805715085) (lf 10805715085)) (node (lf 68723839311901) (lf 1004413776705437704) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449944167) (lf 9002902895471056437256) (lf 7449944167) (lf 7449944167)) (lf 17249050817)) (node (node (lf 1286173) (lf 7822257242551085383708) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385788735498) (lf 122610043371558) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177963) (lf 108862791794726) (lf 16175177963) (lf 16175177963)) (lf 3195187)) (node (node (lf 1384581) (lf 12482723884) (lf 1384581) (lf 1384581)) (node (lf 46734814781461) (lf 134155384815672) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662549) (lf 108864805060676) (lf 16443662549) (lf 16443662549)) (lf 3375473)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 14630469676) (lf 31338833174537) (lf 31338833174537)) (node (lf 119311307415701) (lf 1004423676336767044) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880279) (lf 14497235026) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624369291) (lf 1116971880478343184) (lf 13624369291) (lf 13624369291)) (node (lf 31339772796967) (lf 136353267253326) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832803997) (lf 7305676339897124077576) (lf 14832803997) (lf 14832803997)) (node (lf 141304224653501) (lf 8560280145480326545468) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10182728842672787832836) (lf 12214255640) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1581121) (lf 846753702135431180) (lf 1581121) (lf 1581121)) (node (lf 7584161833) (lf 9395699724) (lf 7584161833) (lf 7584161833)) (lf 3293453)) (node (node (lf 6936696433977169445004) (lf 9150566931048665137180) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1941725) (lf 1826872) (lf 1941725) (lf 1941725)) (node (lf 8855513644349823500462) (lf 7231925411090868355114) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195205))) (node (node (node (lf 1122437) (lf 13087408144) (lf 1122437) (lf 1122437)) (node (lf 129205167055019) (lf 102266795671606) (lf 129205167055019) (lf 129205167055019)) (node (lf 135804250415315) (lf 122610043666506) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303956283625) (lf 1062947375842525234) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 702640716170477700) (lf 105562780467216) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 66524279136281) (lf 136354072559706) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 801715504221143048) (lf 1892581) (lf 1892581)) (node (lf 974959) (lf 1062968272603676742) (lf 974959) (lf 974959))) (node (node (lf 5838675991) (lf 1135024762163740696) (lf 5838675991) (lf 5838675991)) (node (lf 1630403) (lf 12819005460) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 91269397528596) (lf 1925227) (lf 1925227)) (lf 3473689)) (node (node (lf 1319067) (lf 100066832859176) (lf 1319067) (lf 1319067)) (node (lf 1695889) (lf 14764728412) (lf 1695889) (lf 1695889)) (node (lf 1153054011731837160) (lf 107764085456946) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3293523))) (node (node (node (lf 13355835527) (lf 107214866432044) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 9298276005921082507318) (lf 25841409253391) (lf 25841409253391)) (node (lf 16644776150) (lf 134155385634932) (lf 16644776150) (lf 16644776150)) (node (lf 16980599003) (lf 1098981670956531768) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706439) (lf 954848888546885656) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150620029082) (lf 12818907144) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693637) (lf 7305757404690416893960) (lf 7315693637) (lf 7315693637)) (lf 1958111)) (node (node (lf 3959644171) (lf 954848888547016732) (lf 3959644171) (lf 3959644171)) (node (lf 8486466157489704943750) (lf 1044916484390510612) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 972892978165727252) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244331)) (node (node (lf 2214830097) (lf 954858784151683116) (lf 2214830097) (lf 2214830097)) (node (lf 120410953375891) (lf 1099000916571226162) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867093) (lf 15570108472) (lf 68727597867093) (lf 68727597867093)) (lf 3195235))) (node (node (node (lf 79174032212100) (lf 13826023502) (lf 79174032212100) (lf 79174032212100)) (node (lf 16308953267) (lf 116561118134336) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956382669815962) (lf 8707493781512778776584) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 1044956066809086008) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3422724115) (lf 102258474057752) (lf 3422724115) (lf 3422724115)) (node (lf 12685107357) (lf 990866691188293640) (lf 12685107357) (lf 12685107357)) (node (lf 6912794663) (lf 8117513223126915891208) (lf 6912794663) (lf 6912794663)) (lf 1157563659344281792)) (node (node (lf 51131384569877) (lf 7822284264148849655836) (lf 51131384569877) (lf 51131384569877)) (node (lf 15772377291) (lf 1099000915765919782) (lf 15772377291) (lf 15772377291)) (node (lf 16980517101) (lf 127554489745446) (lf 16980517101) (lf 16980517101)) (lf 3359031)) (node (node (lf 30239724216359) (lf 954868679756480556) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327672045589) (lf 909830485197799484) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641205973) (lf 120959433146436) (lf 136905641205973) (lf 136905641205973)) (lf 3482023)))) (node (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 10920940896786378440712) (lf 1117024657037197356) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 134704470204565) (lf 1099000917779185732) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 134154512400466) (lf 16577650871) (lf 16577650871))) (node (node (lf 24740957921293) (lf 7084306408210998558736) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407757334) (lf 119860995244116) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 97865662087176) (lf 1826911) (lf 1826911)) (node (lf 139104664395965) (lf 972886384317087812) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10182981046450943836164) (lf 864793387331960856) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11806492703664705601568) (lf 891789698409218060) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 132506789404841) (lf 111060070252556) (lf 132506789404841) (lf 132506789404841)) (lf 3457297)) (node (node (lf 8117414155484147122316) (lf 9150666010240467468316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15906414733) (lf 13154902084) (lf 15906414733) (lf 15906414733)) (node (lf 13577380161132323242088) (lf 909820588183715882) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342661))) (node (node (node (lf 1220741) (lf 1597464) (lf 1220741) (lf 1220741)) (node (lf 128655344099466) (lf 105565330604086) (lf 128655344099466) (lf 128655344099466)) (node (lf 135804116164807) (lf 1062960569982378058) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360920) (lf 972892980178993202) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3154255887) (lf 116557896908816) (lf 3154255887) (lf 3154255887)) (node (lf 66524279021593) (lf 138555109113976) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925351) (lf 972875385174114312) (lf 1925351) (lf 1925351)) (node (lf 2105595) (lf 1098997070428012626) (lf 2105595) (lf 2105595))) (node (node (lf 14429642899) (lf 16912449560) (lf 14429642899) (lf 14429642899)) (node (lf 11953940565910645915652) (lf 882786897200971796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960523) (lf 103364025614356) (lf 7449960523) (lf 7449960523)) (lf 3473693)) (node (node (lf 1826977) (lf 7822284270745919422504) (lf 1826977) (lf 1826977)) (node (lf 1728595) (lf 15839256684) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 14496972850) (lf 7718199347) (lf 7718199347)) (lf 3424599))) (node (node (node (lf 7305658333200028598407) (lf 927848737299611694) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384971431) (lf 113262180548666) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033349713947) (lf 1099000919389798492) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846250203) (lf 118760409694264) (lf 16846250203) (lf 16846250203))) (node (node (lf 1224988445433233416) (lf 1116978477548142616) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35738222026797) (lf 1004400582565707784) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638241477) (lf 8560136001704948105224) (lf 15638241477) (lf 15638241477)) (lf 8658067577)) (node (node (lf 12550643867) (lf 7822203199355556839452) (lf 12550643867) (lf 12550643867)) (node (lf 7046995977) (lf 12819152934) (lf 7046995977) (lf 7046995977)) (node (lf 62129722662957) (lf 9003056024455457079316) (lf 62129722662957) (lf 62129722662957)) (lf 3457325)) (node (node (lf 4362346513) (lf 864791188308672556) (lf 4362346513) (lf 4362346513)) (node (lf 8929188018558074372242) (lf 122608834625592) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724918087124272316500) (lf 108864268189756) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3342691))) (node (node (node (lf 92368641532036) (lf 14362894422) (lf 92368641532036) (lf 92368641532036)) (node (lf 133603213598867) (lf 8855401031261475225664) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718605853) (lf 7748299118475156291592) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852565098911132447113276) (lf 1099008059235991608) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10403094675) (lf 117653515894808) (lf 10403094675) (lf 10403094675)) (node (lf 16980123837) (lf 1099000913752653832) (lf 16980123837) (lf 16980123837)) (node (lf 15638257831) (lf 1062968268442927112) (lf 15638257831) (lf 15638257831)) (lf 3227907)) (node (node (lf 85837127663781805736280076) (lf 9298023790048298139676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8634058124478159274122) (lf 860290894329774122) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 8560136018197622521894) (lf 7584211023) (lf 7584211023)) (lf 3440955)) (node (node (lf 100617059377319) (lf 1116998268757737516) (lf 100617059377319) (lf 100617059377319)) (node (lf 134704738771155) (lf 1004423675799896124) (lf 134704738771155) (lf 134704738771155)) (node (lf 16980549861) (lf 115462009143366) (lf 16980549861) (lf 16980549861)) (lf 3277173))))) (node (node (node (node (node (lf 155659) (lf 3424633) (lf 155659) (lf 155659)) (node (lf 100617059360903) (lf 963886874261880876) (lf 100617059360903) (lf 100617059360903)) (node (lf 134704470319301) (lf 909834883244310596) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147447) (lf 134153707094086) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033517067) (lf 16913031292) (lf 5033517067) (lf 5033517067)) (node (lf 1466517) (lf 9150666030031676768320) (lf 1466517) (lf 1466517)) (node (lf 1567320846287667228) (lf 6936723444023752441864) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 139105067180253) (lf 8560172059089269456956) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14161240211) (lf 819750793317302296) (lf 14161240211) (lf 14161240211)) (node (lf 516155) (lf 765688908842614796) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 9003056017858387312648) (lf 15503777959) (lf 15503777959)) (lf 3178761)) (node (node (lf 88521223348365) (lf 8855392004271011168284) (lf 88521223348365) (lf 88521223348365)) (node (lf 14832722117) (lf 122610043404330) (lf 14832722117) (lf 14832722117)) (node (lf 16175194319) (lf 107763548586026) (lf 16175194319) (lf 16175194319)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 3506559) (lf 1409359877) (lf 1409359877)) (node (lf 127554691580040) (lf 116559910174766) (lf 127554691580040) (lf 127554691580040)) (node (lf 9003002017000365523092) (lf 990900776048754758) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306077753) (lf 127558113624156) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86321394720907) (lf 1134986279256424464) (lf 86321394720907) (lf 86321394720907)) (node (lf 1107989974220062870) (lf 119861129461846) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827031) (lf 111059801817096) (lf 1827031) (lf 1827031)) (node (lf 9335178535360133824700) (lf 1062968272469459012) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10537312389) (lf 1116998268757737496) (lf 10537312389) (lf 10537312389)) (node (lf 140750441922720) (lf 122610043158540) (lf 140750441922720) (lf 140750441922720)) (node (lf 136905372803241) (lf 129751768203276) (lf 136905372803241) (lf 136905372803241)) (lf 3227925)) (node (node (lf 221207) (lf 11274649640) (lf 221207) (lf 221207)) (node (lf 12322920488879339913230) (lf 13556768842) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507192107241) (lf 8560181056392919564330) (lf 132507192107241) (lf 132507192107241)) (lf 3260747))) (node (node (node (lf 4764803079) (lf 878297595318222876) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723149) (lf 116560447045686) (lf 59927477723149) (lf 59927477723149)) (node (lf 9076798002144061472918) (lf 1062972121699680338) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410180968664) (lf 8560280139982768406578) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 9731956875) (lf 136349106503696) (lf 9731956875) (lf 9731956875)) (node (lf 103916399648939) (lf 666607518017028104) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990851) (lf 882780298319167496) (lf 1990851) (lf 1990851)) (node (lf 2056439) (lf 1062977069904658536) (lf 2056439) (lf 2056439))) (node (node (lf 31337759285257) (lf 6420223628153316507676) (lf 31337759285257) (lf 31337759285257)) (node (lf 6912860231) (lf 1004413777510744084) (lf 6912860231) (lf 6912860231)) (node (lf 15906726091) (lf 14496727060) (lf 15906726091) (lf 15906726091)) (lf 3490079)) (node (node (lf 1237135) (lf 116559507521576) (lf 1237135) (lf 1237135)) (node (lf 102158438020455122562727954) (lf 122607492333618) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 12616958008) (lf 16577880275) (lf 16577880275)) (lf 3244381))) (node (node (node (lf 1677860873) (lf 13087719478) (lf 1677860873) (lf 1677860873)) (node (lf 1071961176664227982) (lf 119859250413626) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733439131) (lf 6272523563778688778248) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084845) (lf 1044943972181000248) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 9731956873) (lf 954855485616750616) (lf 9731956873) (lf 9731956873)) (node (lf 68723570860061) (lf 1004410478170505224) (lf 68723570860061) (lf 68723570860061)) (node (lf 2007269) (lf 9002893888271801679880) (lf 2007269) (lf 2007269)) (lf 8657969217)) (node (node (lf 14698111115) (lf 100066027552796) (lf 14698111115) (lf 14698111115)) (node (lf 12175256455500754599946) (lf 1004411579695415334) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788191944845590572) (lf 11140530214) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3506479)) (node (node (lf 319523) (lf 1135007169977434156) (lf 319523) (lf 319523)) (node (lf 64327672045651) (lf 129755190755384) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114419) (lf 127555966140476) (lf 16712114419) (lf 16712114419)) (lf 3309933)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 1035927981128999046) (lf 1135023662652096556) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 134705007239381) (lf 118760409915460) (lf 134705007239381) (lf 134705007239381)) (node (lf 16712130791) (lf 127556905664586) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624254603) (lf 864770297587499024) (lf 13624254603) (lf 13624254603)) (node (lf 2007189) (lf 119860592590926) (lf 2007189) (lf 2007189)) (node (lf 14832853149) (lf 93467615510536) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719069) (lf 8560235109484052758588) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15944596496403) (lf 1116988373152940056) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564859) (lf 801717705861644300) (lf 1564859) (lf 1564859)) (node (lf 8121032807) (lf 91268860657676) (lf 8121032807) (lf 8121032807)) (lf 3178765)) (node (node (lf 121508719763613) (lf 117658213859356) (lf 121508719763613) (lf 121508719763613)) (node (lf 1810629) (lf 1099000916034355242) (lf 1810629) (lf 1810629)) (node (lf 16040911055) (lf 127554758180906) (lf 16040911055) (lf 16040911055)) (lf 3522881))) (node (node (node (lf 4630683653) (lf 878297594512916496) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 136351119769646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104422856248672278) (lf 1099000917913403462) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775554793) (lf 134155988795496) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731940485) (lf 9150404794865009737744) (lf 9731940485) (lf 9731940485)) (node (lf 66524816023607) (lf 138552827412566) (lf 66524816023607) (lf 66524816023607)) (node (lf 942183) (lf 127552476479496) (lf 942183) (lf 942183)) (node (lf 1056863) (lf 9003056050843736145988) (lf 1056863) (lf 1056863))) (node (node (lf 954848892909928580) (lf 14227767320) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 614467) (lf 1062926485121916940) (lf 614467) (lf 614467)) (node (lf 1117020816129425576) (lf 8560172032700990390284) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3375385)) (node (node (lf 778263) (lf 95668786282536) (lf 778263) (lf 778263)) (node (lf 13893165199) (lf 1769663) (lf 13893165199) (lf 13893165199)) (node (lf 16175177961) (lf 9003056036550084984874) (lf 16175177961) (lf 16175177961)) (lf 3162451))) (node (node (node (lf 11208302727) (lf 13087604776) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865973856059404) (lf 136351656640566) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14564376788) (lf 127558315868264) (lf 14564376788) (lf 14564376788)) (node (lf 8255135803) (lf 990895278289027128) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222795) (lf 837755296490422296) (lf 11745222795) (lf 11745222795)) (node (lf 138001260109995) (lf 860280996443275272) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852597349) (lf 1044909887320424456) (lf 7852597349) (lf 7852597349)) (node (lf 2023663) (lf 9003074085033454960744) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 8855193845887406506012) (lf 1269787) (lf 1269787)) (node (lf 963883583311200390) (lf 122610043224084) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250187) (lf 134150351650836) (lf 16846250187) (lf 16846250187)) (lf 3326247)) (node (node (lf 8191210140627507527822) (lf 136350717116456) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 133605361361107) (lf 122610043469874) (lf 133605361361107) (lf 133605361361107)) (node (lf 16309182643) (lf 14093533240) (lf 16309182643) (lf 16309182643)) (lf 3318163))) (node (node (node (lf 92918464454791) (lf 13087752250) (lf 92918464454791) (lf 92918464454791)) (node (lf 11289920815357025861650) (lf 9298276008120105762874) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191345281055680184474) (lf 7305541231908302716936) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 1062964968028782648) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805715081) (lf 1134999473395925016) (lf 10805715081) (lf 10805715081)) (node (lf 68723570745373) (lf 945830694914506760) (lf 68723570745373) (lf 68723570745373)) (node (lf 7986815079) (lf 8117477194329896861704) (lf 7986815079) (lf 7986815079)) (lf 17249018097)) (node (node (lf 15944730714125) (lf 102265050841116) (lf 15944730714125) (lf 15944730714125)) (node (lf 14698537163) (lf 1004423674323501094) (lf 14698537163) (lf 14698537163)) (node (lf 16980484331) (lf 111061815083046) (lf 16980484331) (lf 16980484331)) (lf 3227955)) (node (node (lf 1876137) (lf 1116994970222805036) (lf 1876137) (lf 1876137)) (node (lf 64327135158293) (lf 882808887433527356) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028069) (lf 111063828348996) (lf 139104933028069) (lf 139104933028069)) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 16107044908) (lf 57728185999399) (lf 57728185999399)) (node (lf 134704738771093) (lf 1044942872669577284) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880247) (lf 120960372670546) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624500363) (lf 1134986279256260624) (lf 13624500363) (lf 13624500363)) (node (lf 65424767508519) (lf 138552290541646) (lf 65424767508519) (lf 65424767508519)) (node (lf 139103053717661) (lf 7748398197666958622728) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224522429) (lf 8707908141265799938108) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 83418980732527781374738436) (lf 1080963973643681816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738222010401) (lf 1004406080392364044) (lf 35738222010401) (lf 35738222010401)) (node (lf 8121032745) (lf 103363488743436) (lf 8121032745) (lf 8121032745)) (lf 3326221)) (node (node (lf 8117288054694580748428) (lf 131951865233436) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1810573) (lf 12819333180) (lf 1810573) (lf 1810573)) (node (lf 1974385) (lf 7305712387385840779306) (lf 1974385) (lf 1974385)) (lf 3227973))) (node (node (node (lf 13221568645) (lf 107213658325016) (lf 13221568645) (lf 13221568645)) (node (lf 102266259726474) (lf 9150422830154240180278) (lf 102266259726474) (lf 102266259726474)) (node (lf 119311441748119) (lf 990902975072010314) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956283609) (lf 8560172053591711318066) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1171471) (lf 9150449830861283524624) (lf 1171471) (lf 1171471)) (node (lf 35737953443865) (lf 138553095848026) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925349) (lf 7231925392399170682888) (lf 1925349) (lf 1925349)) (node (lf 974943) (lf 9003056051943247773766) (lf 974943) (lf 974943))) (node (node (lf 5838659603) (lf 14630469656) (lf 5838659603) (lf 5838659603)) (node (lf 1663171) (lf 9932890132) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 93468420816916) (lf 7449976939) (lf 7449976939)) (lf 3490073)) (node (node (lf 1319063) (lf 9150404808059149271080) (lf 1319063) (lf 1319063)) (node (lf 16174932113) (lf 14967079004) (lf 16174932113) (lf 16174932113)) (node (lf 1990771) (lf 108863597101106) (lf 1990771) (lf 1990771)) (lf 3342675))) (node (node (node (lf 11208417415) (lf 1597484) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594852390) (lf 105565599039546) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16644776148) (lf 1044956066809110620) (lf 16644776148) (lf 16644776148)) (node (lf 16980598971) (lf 891820483057057848) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892968591) (lf 963856087935844376) (lf 13892968591) (lf 13892968591)) (node (lf 9224227824150619963546) (lf 9127583752) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564549) (lf 7748479262460251439112) (lf 7852564549) (lf 7852564549)) (lf 1958079)) (node (node (lf 6107389979) (lf 10469343260) (lf 6107389979) (lf 6107389979)) (node (lf 7047012421) (lf 1062930883168428052) (lf 7047012421) (lf 7047012421)) (node (lf 1941613) (lf 990910675210174484) (lf 1941613) (lf 1941613)) (lf 3309867)) (node (node (lf 4362346525) (lf 11677319212) (lf 4362346525) (lf 4362346525)) (node (lf 133605092909203) (lf 122608163455032) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676557187077582389332) (lf 15838576696) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3228003))) (node (node (node (lf 756683911430455428) (lf 14227767331) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12550824083) (lf 9150539929242110165056) (lf 12550824083) (lf 12550824083)) (node (lf 1810525) (lf 9002641686692668473352) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 1062970465587003448) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5570207763) (lf 105557411594264) (lf 5570207763) (lf 5570207763)) (node (lf 16980091067) (lf 1004423672310235144) (lf 16980091067) (lf 16980091067)) (node (lf 16040927463) (lf 8707809033486695284744) (lf 16040927463) (lf 16040927463)) (lf 3162371)) (node (node (lf 51131384569869) (lf 8043645193033766928412) (lf 51131384569869) (lf 51131384569869)) (node (lf 14698504331) (lf 12819185706) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 129753513033766) (lf 16980484325) (lf 16980484325)) (lf 3424567)) (node (node (lf 56628540137479) (lf 963875879145439276) (lf 56628540137479) (lf 56628540137479)) (node (lf 64327135043605) (lf 945859282216828988) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114405) (lf 127556503011396) (lf 16712114405) (lf 16712114405)) (lf 3506545)))) (node (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 11342766217) (lf 1135043453861691436) (lf 11342766217) (lf 11342766217)) (node (lf 9003002018649834406084) (lf 909835982755938374) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9150697582724241866934) (lf 14765719644) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9887580933094851559428) (lf 92368640737296) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135801968418983) (lf 9298140914424935563348) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 9127264264) (lf 778331) (lf 778331)) (node (lf 9445872513900345131228) (lf 9002902928456405270596) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10182981046451145187332) (lf 12482723864) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11806492703664705568800) (lf 1004411577950584844) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136904835915945) (lf 115458116829196) (lf 136904835915945) (lf 136904835915945)) (lf 3490065)) (node (node (lf 8117414157133615890572) (lf 9298275991627431346204) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15906611341) (lf 13154115652) (lf 15906611341) (lf 15906611341)) (node (lf 1657386792662171752) (lf 1044928579018096682) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 131948912074776) (lf 13221666949) (lf 13221666949)) (node (lf 1053944579064422538) (lf 8855301946572114755638) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 118211661586583) (lf 122610043732050) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284712) (lf 8117513246216660074546) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5301739535) (lf 9298113855443775946768) (lf 5301739535) (lf 5301739535)) (node (lf 1531963) (lf 9298276037806919712880) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 8117369107938839773192) (lf 1990887) (lf 1990887)) (node (lf 2105591) (lf 8707908153360427843666) (lf 2105591) (lf 2105591))) (node (node (lf 12282159239) (lf 1117024657037197336) (lf 12282159239) (lf 12282159239)) (node (lf 14295801989) (lf 1004410478975811604) (lf 14295801989) (lf 14295801989)) (node (lf 8255266891) (lf 107762072190996) (lf 8255266891) (lf 8255266891)) (lf 3490077)) (node (node (lf 1269911) (lf 105564391079976) (lf 1269911) (lf 1269911)) (node (lf 50033618231379) (lf 15838576735) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 120958225186866) (lf 16577896691) (lf 16577896691)) (lf 3539287))) (node (node (node (lf 1122313) (lf 13087653934) (lf 1122313) (lf 1122313)) (node (lf 131403384971407) (lf 8043735281518988918842) (lf 131403384971407) (lf 131403384971407)) (node (lf 67626072694811) (lf 1062977062656868447) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846250171) (lf 990899676335603768) (lf 16846250171) (lf 16846250171))) (node (node (lf 1224996691971784716) (lf 1134992876326060056) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35738222026781) (lf 105012487716872) (lf 35738222026781) (lf 35738222026781)) (node (lf 1908965) (lf 8707709954294892953608) (lf 1908965) (lf 1908965)) (lf 8658067569)) (node (node (lf 14698127515) (lf 6863008536317934354460) (lf 14698127515) (lf 14698127515)) (node (lf 180326886850628) (lf 1004400584578973734) (lf 180326886850628) (lf 180326886850628)) (node (lf 68727060930605) (lf 7231889380094826070054) (lf 68727060930605) (lf 68727060930605)) (lf 3522861)) (node (node (lf 10805813393) (lf 954863182198259756) (lf 10805813393) (lf 10805813393)) (node (lf 8929206032956583854226) (lf 122609103093816) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724936101522781798484) (lf 111063291478076) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3211625))) (node (node (node (lf 1138699) (lf 14631329882) (lf 1138699) (lf 1138699)) (node (lf 1089973376620322962) (lf 119859653066816) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 68725718556701) (lf 8117233999950018412552) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792886373586534460) (lf 7305793462074738245692) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14161191059) (lf 360472) (lf 14161191059) (lf 14161191059)) (node (lf 139101174472861) (lf 666609717040283660) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911047) (lf 1098997065461956616) (lf 16040911047) (lf 16040911047)) (lf 3285391)) (node (node (lf 86322065875085) (lf 8043708243428550230044) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663173) (lf 882798991828877354) (lf 1663173) (lf 1663173)) (node (lf 7584210991) (lf 1044953871946678310) (lf 7584210991) (lf 7584210991)) (lf 3473723)) (node (node (lf 96218610196615) (lf 1135012667535654956) (lf 96218610196615) (lf 96218610196615)) (node (lf 119311307530389) (lf 1062972120223285308) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980549845) (lf 14497136710) (lf 16980549845) (lf 16980549845)) (lf 3309941))))))
set_option maxRecDepth 524288 in
private def p28757 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dd641087748fd71fac3fe47c98fd61f223e3c8030f8d1e9640187a48e23200c38847d3901e1f4a37bc80f0ded1ebe40787ae8d7720a435d481f90461aea3eec8270d751f6e41286ba8fb3207c35d44b38fb212ca3ebc7d709651f563ea84b28fa71f4c25947498fba12ca3a3c7db096506ce3a381b28e8b1d140d947438e9206ca380c7430365002e380800a8dfb1bf400546f78dee002a7dcc3a906f90b0e18382c2858b0c1c1624461893e1182216c4a1085910be250842e8863128421843a789460e9a1b3c32f06cd0dae197836a86cb0cbc1b243c786620f1a7c6c21f1f193e761108f9c9f2f0c3c7cb434186660d02493c21f124d3e161878f849ef302c47bc4f9386723e4a7b1c5411ec53d162e78f449e230cac7884f2f860e3cba77fc3131dfd3ede26e8ee69def0c3c77b42638626098a134c31304d10ec625483b088db1294236437d866e0df2151c31105450a9e18882a685530c4415443d986720f6216cc30f05b10b4e18782d285a30c3c16843e186720f821edc33907b50d4e19a83528893129c2244447894e111a222c4a708890a8618882a0854b0c441524351866a0d421a6c33506990d3e19a834e87bf0ce41ef4443894e110a191c30d06450c86186832088eb129423a4471894a11c2237c4a508dd11ce252847286ab0cd41aa4fb589c63d027c5c3391f153d4e0f08f529e1b129c7864f1786223c5a7d9c0f504da3d2408e4fb1816e026c078473390121cca3a8c8090ea11dde40487769f5f3ea42ee4fad8b1216d27d5c065193d3ea63cd87fe9f4f1cac3ff45718ad615c4264435580b6141c1aa4fa581a6033c0104fa3802612ec0f84fa19a9237940b88d229aab35541f783eb1aa535566aa83f71d410f7619c83dc9f3f0c4c0658efe9f1b00d47c684b503e13e7627e8f43001a083a7cdc167018e073a3a0c7910e813e660ab864f077e11827cbc65705a50d0601b83409f2b13f429749b18b0a160c26448079012201a488c9111362239415788e293630aec15a89b092230af415982b912213d6e2748f5a92331afc363869e87bb173c1ee48ed923223b27c4c9c112f625c416e895893df37ec6a783ed1c390f7608483dc93833e244fe82df13dd26de49d89cf00ca231a16ac30f05a9249e01a804f00e5246648c82b7055a26da48cc9c105622902476c91911da0aac4934f9381fe0f7a7c8c4a708a13e3e13f80210466059416b4f8d809e083a7c5c4a5094e0f62282c5050a021b62136c1eb04d93e2617182e914b13e1e19c80ff07b93e1632b82d49e571bac7954f8386720f727c0c03300f13dfe153813f00f13df619a84fb06a13bc627e820a8ec33bc43b04f7b817a096a7bcc1df05f212647ba42d7861e0b5a7bbc30f0cae0b5a7bac15d03353dce2a980970479099e18982669ee30c340f083209a23344468b82431a4d3dbe1318eb38b2216342644e9d9d663a941ad8e9c9d670d741ac8eb29edb231c04e89989ed70a941084f6987560df27b3c6c70d7a19127b2c02d1ec13d8e0f4808704613d8626a833c8f371f3c3cd472b8f9e1caa7afc2bd0bb9397619581731e2239747aec79d0e5b1e0c3964f5b808207c27acc4bd097e198a76fc5071dbd3d5e2bf830b017a09627aac815102e1fba7a9c2ff1ea31bb41924f4f8afe157c2d04f4d8dc20c6a7a5c1e306491f7e26987de9e931dac3914f479e761ba436c476b901e1daa7a2c10907c10a6e184829a9e87137c0f84f41807607c279fc7851e7b20843b04739902e1ce279dc6530ca2132279cc54b0b290c9e18686f1064d3cde18683269e6b054c2314f338afe168a798c0391dea0082797c64f02ae0b0a796c30f0cbe3cae2c186d8833f032c0f180f0833b06740da819e9e4b12cc79285669cbb0fdc07a811c9023024c26084bd047e0584010470990221c22323ce5d1995190e32386bf0c853ca6375869e8f731ee4410872e9cbb0d7472e4f278cde159a792c7e1101e1f4a791c66f07ea177a790c5390ac53c7e16481ce9e3b1e5c3f1c8030fc503a60c680e901693c6e33885de9e331f842b146ff8dfe1ff42ef4f178c3a050c15247a38f46203c3c94f15802a003c03a4f1381d601d2788c4d7005e0fdc19e4f0f87de03dc08e4f0d8c3a050c2224f0b866216e407b83c68e531fac3944f098f46203c3874f078c5e18d436c40a582e60292782c62d1e071cdc3e8880a9e0306e40db82670d9e0a9a77fc58904cd201618481330c0e0a7431687751042201203ec08d016901ee03e800d00f53bf62948efb8c6618ec36c456980ae083a2b2c5690956159277cc5390acd3bde32f82d29deb03f407d81ce8e9f1dac40787fa84cb0c4c13246a98952164c1d846a78d4e1af435447058e0a1d3a779c6bb0b46207c778c8210fd93bbe3fd879f901e1e8a37cc6f90f3d1d4e40787528fbf19c42b347b38dfe1eca37dc6fb0fbd3bb63d288030f611d363a688110ed93bae2b38ee98f46203c3f047a990221d32130c31304c11c0e38187a89dcf10543b7474b901e1d2a3b7c33306811d563b788030ea91c763fa871c9dcb04f40a080209dc704fc09d8020864b0c341924ee1817a038276fc05b041d0c76182831c9dbb01bc03880209db706dc0df819a9db3133c31385d69daf06e40e0819a99d30d5c1ae8ce89dab1b1435e815d05a93b4e0298057039d3b4612382431a21) (ReplayFast.packedGroup 6 0xbec06586c104ce0804178823d076a13140ff81f305b61b0c35f86db20ae08a404d9093216602bc1cb839300420d4477a8107051a109c85a90af100a115c80b84430f021dfc3ae8783049e157c5598aa115563ef485bc47d08f62a9285ac99b12ce265c4c9896f130a157c184860702ae175424f864f058a1de43bd8813103e19dc2be8a96a16727b450d8a1712ae278c50a83070c9e405c303849f0ef6207c2be90b1876a280a853c0cb03c6067c85390571e6e1b047c68266900b2aec49e880514a142be534891f100a28d2856c2b50266181c14e50ab8a262732402c513100934360ba81771a19429e0cf909b0196429a854cf7308ea024c0b1823d098a0082853c6c104ce429602790a3806a01e2850c14308912786099813513c1041e0838103039d427e01b8078a13b04ac0ca4f7583363dd40ad823ca137078c79b5099801e005403c424d8196078c847809b21262af417882fb049a266284bc1e3212b1bcc79b509385fa3d42126ca1905de08a453581510c9a0b143bf875d049a157c1dc8ab8a123078c065908f84ca1b0479b508d99620d64702508b807602d2844c2fd0645421e187815d039d42160ae82d6a107057c1ba8472a0df019c81c40b3892a02cc83780209f7f03447df50638272418a840c1891de941f6162907d063941fe162907d8ef61e1a83dc08d20f3152411d47598afe0b74115824d0eb21d7479e878b04b2068c7ea503785f240da356c22b05ba09343ac875d1e7a1e2c12c86ad063914ce3278f568a6314c425a8532a0ef01140fd505b8b26416a83ac067029941ce2a8823c8cf7192c33d5071806601d2837c1590246065a836c143088d41ae1f08426a0d308a47cc50679f4a099a832c339066e11ba82dc0d704cd3d5e1158f5720b60b12831c60b053541861bb905f82ce11ca82ec6df03aa157c04e8f2aa007400c3d5473d81c21cf40bd50579e6e1afc3609056a0b71dec3b147418e8219e282cc039016941560fe826304c21b3c82a505783fa099c82ac1c7054d414e283805b06a53e6606b8f98a0a302843abc7170f39002e0058756a09f1e9437e504d9ff20c7a814c30f2051412e0198f61004141263998789063d411e28183529fbb19547ee5045883a1dba821c16905a9207611d82370aa62072820c4b7047509ee18e817d0e7e1e32103c20704f6008281fc6f31e9540f60ac815b1db940560a89014a07705640ad8020a02b0b9c80a5039826605327a8c1e31ea11d1638e87449eff14540348f7ea06f05747bb503582b2048c0cc50338d7e1b1c35250318ace40be38b87e8a05b15d4352502b8c2a1b621d2c581074940a632d82d50b93172436c502783c21bcc19250258b020962811c6c104cd408601680a2a03f014403a501d8aa208fa80dc2ed0dc20c721b0c7a106c1037e05e80dea0331b2416b501782a2405632682c4a027152411c501189ca1dba807c6e1201b0c7433d900b8ffa1e1a804c78308c1401e11582c4a00b1f6c801c7bd0861400603380e09fff057c7ee40b3816604a40cb4fe78dce3f9a7fec26104ce163411e4ffb86363fe67e0814c9fef3b8c1534ff5818a0e9a7f9c66108e93fc61a28fef8c1604e42184fcb8afa3f2a7f6c0bd1fd70c747e980de84fb196c0b0827d05b13fa62bf8fe79fae3f142d0481d82d211ca3a0c74110393f960ab864f05893f8e11d82d89fc33f4c18e4fdf82be11ca231c15308fa192c2314fdd86de11ca7dfc3730131209e32688270afe08ac3f68f3d0ef23efc12c4fdb86de3f660b4866108e51696089817a8b3f1694356859e9faf075c7eac6e706393f4e38f878c9fa3032c1324fcf863a09443ae878a9f9b05cc6a54fcb817e0e927e4c4db0a5d3f1e3f985a29f8b1e3c3fc4fc380921bdc3c94fc18e6e1e327dfc1a905893ef60a9864b077e11827ddc57d0b453e6e2c482649f33164c1324f7f81c21c842d1473d8e3a1cf27bdc7b30f313d567aa867a9edf1e6c3a34f6983c23cda7b0c04b009a073a7a7c00b0e8d3d3626c852a9e6b06cc3ee4f2b81be1684390c7210ff101ce01880b5002a01ca793c7eb09651f3e32587ce9e470fac69f4f0198d232c41228c8e9dc3349471682451b1d397665884d51945244619b8f6891db0c447bf482986263dba413c6df1e9d029601580a4900b0ad4402482589a63c8a411c4d31e4d20862528f9a902f127c7cc48158ca63caa407c30b1ef5202648888ec90070c147a647f586563d823e8c02f1cb91f3e24f8f348f8706ec78040e9806203a218fc305063d09661858258846307a4118422f83d208ba1b6c32f06d91e460ee8ee0853b0c2414e41fb83ce07ea0fcc1e703f1096e185825a86d30cbc1b4429986120a6212bc30b04ad09be0f5826e86370c1418d4319860a0c6219ec32b06790f1619883c486930cb41a443c186620f021e1c3310785118e24f8462874b128c1d247438f221d0a3c7c7910f1d1da63c887688ebf1e443af47218f221c820d9c7d103651cfe3e8873e8f5b1f443d647838fa21f0a38fc7d10e3d1cde3e887368e2f1e0c38b470d8f061c323b9c7830ee5002e3e7800a8f971f3c3e547158f9e1c523dac7cf0f691fce3fa87f28ecb1fd43b2475d8fea1d723dec8090f791e8640487a08ffb205c40a47c1902e1f023bdc8170ef51d6e40b875a8fb320843ec470190421c023bcc8210ef1)) (q (ReplayFast.packedGroup 6 0x11642dc84cf065e430c3d387030fd61ecc3a385d707820f1c27684ef09e219a4336813720092f4660886d122ee1b0c31e8af7189e31545e8862717c930a625384a916da0d5461244af89a212bc27984f11f023ebc1f88c289f5f00b48a883e31f5d3e0625384a916ea0d546174bd197a2315261cc4a7094a456a5e8c02d09a20fc419e87990fd62f44614c41f15452f461f884d1094e129407f911907c12bde57b8c43232a313257bd1772342313c62e91a7234a305426783e3067a1e5437d87990fd61e4c2dc91ab0c42175c3328af7187230548d1832f01360e845e887d30a6a30a42cb84e30af130a68d1851906ae084c61480511f0146ae8bb91a1234a0ef420f91a9894e11528d3c02d182a469620a8c4c97a307ac1438bd0a347129c25484f309e22dbc1aa8c2895ef0d7457b51a1818631328cfc0c3182146662a48578a2ef0a3c59c4757848a436c3ab87f4989f46648bb8c4f233b129c2fc84548fb718a440387daa33705d408e498d8b7245bc787497f88b225fc1a2898c8dfb1bf43d29132a333313c8cbc6c3094e1b448b34faf9f5e0cf28cac3ff22a1464e2dd85dea323188422a518f8f461fd2000c5390f621ecc3d2879906d600043fa518d896e08f254fc66f153d462e29c845906c946261ed8f8b002212e43b75187880e45628c2c4a70952454a37fc6ff0f31460e07a811aa30310248a8517f87f60d0287fc24521fd45f625284a922f7025c2a9837ca25f00bc8978f10a2f3005405a5177989e030e253844e8183030406186f6a017402c33b5175894e12948aa5173894e1294254834d069e12f400a837ca2e3046c8b7cfa70bbd45b615282a704ea45ae10284c8a2d3236449b847d1279459e31f8454a25f44bc3ce5025818a40928b2c0f10775458e147869ea2c315d42da515f863e3f1e7e3878aa2bb013c03c515b81fe0f828a8c4a7094a455a596d151165945662e18f8aa2af03fc1ed515586723d128a9c051069d454625384a906ae2c7c1ae834f00a22b128a7c66102d20b5a806c6e10c9640328a6c5390ac713542b1514b85ee3e128a4c4070681451e3778644a28b03bc1dd41f9809207e28a1c4b1078d45063da8770a27f05c4787513d8caa11b289dc085014144e60af8474a26f115c308844ea26b021402386f6a267021429c83689e373c6c0b887ff0e563c3a75ac35b1d6944c63db912f8e5a046a850c61d21413bae04285391dd60da2896c6e506361e3c315512ba0361c043c2427b83ae09ea894c00704dd203629d85668f1f1e3c40651258fd61f92789c0311e2527c617689f08e53047439487990679438e07f812e9e93130c3014b8b88b20f1a5c1c0f5005e046c7a4826c96fb1c143ce48e3828e238a5bdc4af04d92cce37b87228fcf44943f38566959f1fec2ec49c1a2520a044e08287225643c45ce8b3517562e5c78d91250ffd27061448bc1173a2ef48958b0921ca174c878830f0d8a1b4c1868fb5050e0a048718b3317062dec5be802f07ee03dc8968f0f0236051c56782250c7e2e2c31389c0a25b1ca43cc8f10a1c72e4c5cb8fb50656174c18786c50da60c3459a8bab005e0fdc2dc80f721c6089431f8bbb0c4e27042ee8fa70239438e59a8b5d03ce0c441898ad5008a051c08d890b0e46438c37b88f3045a241a895d12909ae2e72894c2891781158e19e8f1d0ac5449e1f5833ca24b1e6c788510d89b24432891c045028e01b278dc3ef0b723c6a890c3eb0bb9447e31385dca23b03ac03d51198b6e177287fc53b1045430e042845906d52e8e1fe864496bb44645dd8b5d218643fc5d1835b15a9446e0279070a2332d74188831304423bc288bc5c31f05445626d84130edd444e31c8528a223103c22b510f8c421772886c5af0a51442e15a82bb13b9442600681f0a187087c86151078b7644163f585dca207020c05051018aa6025c11f488f894603140d9488d911a0abc44750ff86220c4c87ec50700b6084287dc43321f301441a950f7810a028a789c0511e2543d61ce8196a1e7170c30150f1861e0c44877c1090b9e09fa7dbc03f1f6d2a1e54382b5147d242e1878313061a2474485822b11ed43b6187831321ad43ae02084e90edd43a64fe89dd056a23da873c9fd055a2792872c30f0626404a871c2af055a43827afc5bb01ea438c13687710ed61cac3fd8f5f0235438e15882b321c3046c7d385dca1bf1ca408a50dda05e028a86dc0830145411601f9044a1b313743b750d7811a08da86ac4331f0d434e21990d189f60d4a867c5bd01f20f12866c4e508260d02822c4e52089432e01f876ea19313941a050c78b761772862c5c31f25430e1888313009e0822860c3070c9a1f6285fc7750f093fae37381dd1fd50f5e25f835107ae112285ec6ef0a4e16d22e4c5cd0b9142ee37b872302350e9606283a4a1731afc36785b4a16b02c40ef819aa16705a43308470a15f031c06480209fa73f4c18f42c382a2193416150a98c1604e414e508f83c60c9a80bc2ef0456405a126c1e30196093484750a7826a18142174fbd9c060d646fb480585e20c82126c1e3214e0234126880506413cc6771802104e60a92402c2f1047a12dc7a0424f811a3cc2126d0a7011a078c79b832101961b0413382f103fe1b0c35e830d049a02bc11e84c50042041c854424d83c63cdc3788321061a429c126808d0de6) (ReplayFast.packedGroup 6 0xfa43884c53805644fa626c02d0679310e26a8ef8911f0c2c4474b67827e2d9a61cc2e91fad30b6272914885870b9c1614c2987fe435260dc48f210530560eb901a980312347ee4bff891e3ffa5fec32b1ec92e1601a8b8497a304342b3440b881643125cccffd046d2e5630e906c971f136c31c8f94971713dc27c86d88537181c14d4b8989be089a5c3c08d011209925c2c2251e852e0636786c90ba226c25b7c65916dd2dd602c834e96e706fc0db819696df057c1e9848f08e10f5e00b813d07ad2db62a184d909912dae27f835096d301540e74b6784060a9a5b2c1df0192073a5b0c4a9019a073a5afc1db02952ce619a85071e752cb63e387b09637162c2644b058abe1b7c2d04b01811a08f2560c6c10d921a7a4bfc6e90c791cf632b827105ee0b540df82a08cdb17e43214669855e0ab449d43558b7609b209bc355037a0714285866d0cd2461c39e8b27187e04dc086838f032e142c09b8c4d02e6129c25284a906fe25fc61a473d872619a2388c0f7171519b638886698cd213b41aa873d0cd91c4620980c289db0d54560850b09da04dc1c98b0489db0d542768ac08a1f11648a190c289db143c5b584ed16da1c445808413081a2dd45b784cf0b720e4c582837f07222da45b98b0d8a720022580c0c316d9143e5b683550a1e2b061ab8b648cdb0d6c573466986ae0d52276c6690a1619b41f18ac109da3042560c3e307ee13b462a466d95820f8c1aa915916d6139c336835b15e12b0633483e307da467a39ec4e70cdb00d410f81f08cd319b41f184b91f1613941c786688cdb0f8c1a0835507c60d6c0618af28cd319a462e83ef188519a61fa83e9189113b636184a70da218fc22844cb87c643aa1aac35509a213b402084cb0ede0d542678f8109a22c6c2764355958219b4285856706aa051c33443558e7a2c341998b2d1f022c041f1850b0ace0d54560866d004e046c39587ff0bba189c3344b2d961a1cf458dc41318512c36560866d06ba13b239ec4a7089e30a2276c4a7095213b21aac0f701ea2c3439e85cf06a92c3625384a501e603dc1f0873c958346145604b01894e12942dc85bb0e7a3d141aa4ac196ce2a7e027821f2145297e1f785dc86ab129c2548354911305d4339898c86ab2f341aa8b5e8e231c4427884f318511cf625384a916d60d5461147118d86129c368850b22ce129c22a85f9089d19b625384a915d20d545664669894e12a45ee835516c1175e046823a88bb313c09b8b0108ba0e4c59f45678ace0e5c09b8b0c8acf1b2c36185671672458c59c85670bae0a3c3348c6118ba19d439e46698cd219bc3398ac08cd3316c338828b17f9175e59c86c3189e1b44147863f178a2e543138abc8acf04dc1cc8b2d07222c6a257c45914bd04de09b8383189e12bc09b845d06fe2cfa257c66d026e0e041bf8c4f099a45f433484af17122e041958b87232a2e141f28f650f321fac2b385b909dd159e8be828f171d13be33785d6895f0dfc6278567095e16dc61c8bd1173112be2b3866906fe313c26686cb0d861b44147869f0c7a13bc38884af23451c463888c4c89df14ec12281e9099a13bc60a8c1d0cde2224792456786fe2e84627837f232a2f442b384cd153e1c441478c490b7a0a1c5ea45678ace313a388c02d065614ec12281e90fae1f4c79287110f26436c23f8f6497a314ec0f484cd17a20cac5d491a318860fac2dc8f6f1ec92f4629d824503d2133460684ef17fe3052334c37f0cd22f425ffc3310cde16e47924bd1a2fa2e645c38c11189a2ea619583f121fe3c747b24b99851e315254fc28f18b919b6627866d026d1f8e2dc85dc8cdb2d648b98c2d06ae314c5e88c1a88bb2a7c1ab8b42826f04dc22e838f005a2e8222ec1370cda11743f18c5315ef10440614ac185162ffa440c0f904dd1f8e1ca81368e7b0a2c600445d8cda11741478bc48acf13cc278828f1f01117609b866d08ba1cf45d48c4f099a2bdc2b3838f0ba6313c2668ac11741159e29c8085094a1e743cb87170acd1cf63f1866c88bb04dc33684110e7a11743f1c24705162e6239ec539186911765d486d10ba61b0c09b866d082218f420d86d50aae16d46278af708ee026c0e681bd09522e8422e805f22c9117604285d3099a22043c9879d0f2e1e7c38b87e3175a44cc1b5913b01461f7c22e80bf03aa1cf22b3c7e30146159c0b6866509353ebe147828b0d412d4e2a4823c95ef10148a84ac18d86129c3688881089e18f2440c33d07c63e446088c55224e30fa336c1370cda0e3c59f8357189d1d163a280e08cdb04dc6278b43230a2b241c7835d167d04de6279177026e2d4c5a3866d167e22045a18a9fa30a0d74564488186ae2cfa336cb5b189e2d3c267850f169616e41f38881168613c43364881894e12a41a684eb0cdb00241c8853916b1143e25384a507f6462224ec0110edd04de8bb8af70cda3ebc2878bd12302313c36186d10c7a12742528ac118aa30fc22c8881223204da287caf722ee19b47d79181189e401454f8c55099e30fc2dc83e3189e143c00491198a720e446294a9f98aa1b2c36184a5187e0f9c22c83910d3e2a7c62950058c42129c20a844c9f5f30d45e8c415018519b68bb919717a119a625391908013116419790c30f4e1c0c3d9874700120f1a277c4a7095213cc27884ed96ca0d54602413787ce))) (q (q (ReplayFast.packedGroup 6 0x34943138d28907320e415d883aa4df1b9c2d04f239e463512936ca4d055a24e2698cd31110a4314433504d9ba238843138e249a632ae45268939217e04cc8264ce98456095a551c3591a611efe4918a3d056a2a8a3afc75f0f7d2a8e54090c514790abe9308aa3055e15ec55186e5063e1e243c6878b0e661eb43f985a1149a265c50b8939145a2a4c303813305d23fd4674835b0299317662e896f05ba255a935c6c10d9e49a62f9863ea4cf17cc320459d8dce1674932cfc51fa9317617482df13d92a8e50c899905d23172405c6c10d9e1a64249848d0c7e286449d8ab913322a8c55a886b0dce202a62eca2f157231744cc516b828646ec8f2916a855f0aec1578914a40f3e5c9038f84a4c70ba416f88f4a4c3076c0eb88d8a4bf497c17082ed12dd497e53682df1335293e22b83cd08a91186325815308fa11824b4c969055a2372435c669149d21064358840a4bb01240fd525b8256067292cc12b23f1169623f85a49e6b12843028f34a4530e5c35251bf82120f7a45bd237089122be138922905a91e3e30382af0f1d22ae02491be912b00c403a488d912a223415d82b51155225645b8895055a22ba92bc34b00b949562d3923ca4a712241f08424a4a303fc20f51ff9e6e06dc15348818b7622028edc6c90d8247fa466c6c90d9e476a439c8d1055e233241cc83b055e20e2435c873055a21aa8d7c165235d493e10f82a686371b9418d524d92f2295c1738a84853304cc14c4907855e241a85fc6e515011e3e372878e950f032402e4917922e0abc4924a5394a62a1a674c6e519d13a4e54090bf14993a0e5b38f3099b33a4c741835d19b1492e53a847b14fd492626d91f4a48f13748fa524589fe0d328adc1b722b548ee25a923a9e5f109c229497792d63cbc4bb524380b62daa920c6cf0892478419c8b1aa47f248c0e98978a47b13648fa523b896e16522fdc5fb15810f4636486cf098e17441e88020a403130490052318dae1b2436a86c1246148e60458089039d472636b86d504ba097c8e44f1f8dae1b5491191dd1e3d48de02a8350a46b153411d52338126073a918c505042148be34f828d0d4948b614082d8a45709c48a59229837e0a92913c01b025d489600a8350a447153411c52218e0a2002405c2e9022611ec405521f802a034c7fe51e1a3c2112290ec2b5057628fa90dc03b00f9486617a9218a41b0c04906521984f2446290bc5eb0ba1218e2f586a2907720ec15a8862a42b124c227521389fe226a908c4f70a59483e25f84c30b29202e0e9831b0f121e34399873f101548360588499216a056c0ac8edd2009482e24c920aa08709e4821520b8aea2b02904c2a5054604fc106520782ca08ea8f0d1e1088d48162ba869ea40747d41135201898a16528ffc5e90d3d0f3e1e7836f08d947f62a18578a3f7057417a827105a947e624a819ca36b15342eb480ba36a052a39bc7371016144c31651f785021a828fac4f70a512c6e2c78b1aa3e709e416a51f182ba452a8f7c6c90d9e0f2c2f685d0a3d307f48f451ed83fa46ea8f5c039025d1d363a6826ea3d309d415151e7888a110c0a08350a2170ce419a8442a1cf442c87350578672173c26447c3a0ae07f43e1485790ae13228f2c2750549478e36086cf0bce18fa8f0c3cb08ad26a628989a8a3bf123423951dd812208ea8edc475037e11221d3c0c502720d1430583a6a3b308ec04880f0a3af0fec22451d585da255a7efc15f091e11ca248c4911fbd474e1638238a3a309c478b51cf85f6409a8e6c139085d45968b28ffca18b144c86250038d821b3c31f43a7a0060e9a529c2bb055a294a3dcc7b90299472e138914a9d3b18142184ce59d3a33928e4cd07039d471e77a8144a38b181c15a862c9cf319d43388e78a387115c1e48454a38310ac22a51bf89ea0d228dec16902c20f7a781c14d1e0618aa8ddc143054d07e627a81f8a373075c1768802a36f1f043c351b5834e05ea8d9c35101a609827eed18900b63f728d8c45708aa0fe422451af82c23b728d6c2a310113fee3728ffaa3570a041524ffb83b63fea0c2c08b0309469e0268448a34b123434f51a382d20b628c4c05b04193c163038f0518c145960679164a17f1b940ed90be99d3076c3c7c31b0f1e18b2672ccfb19d23392683c1c123120982676cced1a0e0d5c67351a180b210ec1a9519f8c0e04cc79a5179801a45e20c2c1850169226e1d6805b06a11eae44d806b11150d861b087aaa32f0a0c78b50bfa15a42fc18d5195855e23ca8c8c6c10d9e17dc292863ea18b1b8c86251898592024c7fe5181859208f28bbc2b5057a26828b2c08d04c1458e24a84289353145c4d4515b838e03c28acc3970d3d454600d80b4a293124c34f5143820e0f8289fc6070c59449e0288f7ca247032c88fc1df016203c288cc15d05a9435615e88f6a18b181c2cd862d2107201c3f8506f81960982836c25d0b293e067c089a8a0372ccc08e5005836a07040784fff83be06527f6c05106a13fa62dd80f504dd3f762c98b6a9f170eb45b5494b93860bbc4a54f818a2626aa7b7c1df01e126b607a8354928b26b44a282ed13453d9612e8238931b0fbc4c649118a9624427a2c4cf223d22261f4888889df134c2774f25842a448a78dc4d31e3531860ec906e98bb1b9c7f4482785ca209a62dc1dd1fd92db627b8b6c8e23) (ReplayFast.packedGroup 6 0x48fe1f58e149f8705347e083189d8312043cbc7c70f2d357676083ed1ab93c8e0b9811d000e027a4f7cfc31e4627ba917c4e303e13f767ee8d4f07e234fa7eec3f507e637ea44dc0eb0bb1218e7138e0106ae37d22ecc1d10d9e226c43185ab245e176491e915b1fba0a9c7de4fdd8b0a3f74768523d85fa40fa917c8630b5616a49358e968a0314041054e71947a0ac449146478c8e39c27e2cfc524e148861388f96a0db14048365217993e375410c8d6690c7074443191ad89ee137c296486390c6424c8d681d11eb6226c367926b22b60a9440492029b3b14e429d8d9ca3ef0e3c66549ab9346238415d89aaa35b1b24360828923ed218e8d681d11d960e4466585430d921b0419a84ff0aee0e5443184c898bb0a2c214476598ba1d92907c3950d4546fe7e28fd4a35b0744765926b212646fc367920f050246b2907c1d11d960e44901520d937e075c4a652039baa48066e4835d193d4786035814ca3af31bc1ab8c729d6f0d741ac8eb6a37f074476583910a023f7466551958bfe17cc22b4fc59f8a49ba8acc9f512aa0b7c4f5514d9bee45266a58dc10fa2389a024c0491e9d439e014914ca11b1404106506f9c620fdc6a6503187fe438a804ce2507ee351a7e1c9ef07de0fdc6f84a7d8b72177a44dc89b0b5629f27d7c5f30a5d29f644d839903a21b243608faf0a61226e1cc909303a21b2436086cf14fa0e5c1c986a50d3e332c2f9828509fe226c22b82a31f7b20246e84ed19bfe32ac1ad8e209d9713dc6bdc4d90a59332e6658caf194a0d5c6514ccb9f7a0d6c1ae8dec901726fc4a682df13751efe6bd8e710432332a2ecc5f312fd07463df81d10bb201bc1da8b6b10160e3c5c292729d770a046de47bf83a217645be83b910160e3c3df850111363a966558df306b237fa744c4cd09aa3a925c1c25d24692df636086cf24cd1c367538ecb07d63aea2ecc1d114fa176422b8b8524d5176636081d114fa084c33286c9076a115c31085f3232249ac350869f05ee0e3c386825301963a2411082811ffa005400e8f7d1d6616dc4b485d9170632946598c79190a07e45be8f108bb337b46fd8d6b03f2134c91085d8970725dc1ac8d6d1a8236dc7038295028e0fdc5c1470d9da21b0436481d114fa115c2f9869f071e0e0424686a105ee49ac1da83b922b6084c33280d90d9e488c907844f1d120884140870d08920f7c0798fc312d240c426a83590052346c6c88d888e1b2dac21980430e1a31a46588e5d191e328c0168d908e1b402438690319bf634fc68c8d8709a6009c6c8470d89aa00a4818870d1a16364469b470d8052051c036870d0f3a3c444f7833ca063360c6c88d14a01337e46eb8d771c62386c6a68dc3052a16e41f5814717053f0e6598c9d18f2323c6538ca3194a32140f58f11005e0cbc0438fc29fe3011c0228d6c9da3074436486c11da23ebe2f991589da3074474bca7d08ad173e2e791be9d131b243608fae9b2314ec122808320620282698ccdf1d2e0d7474447658eca25e253ec6c90d8229ce2ff9148947f149c93549779b92372c1ac8c9e92d342346fc48738866113a435cd85048a37a2420c2411da2364241cd261247d202e36486c1245d1efe5c492028eff1b9c7e38fd68ecb295c17189f88ebf07b401046d5a1ce4654481466988ae475c22a459d8b3a25a2327c77f0eca40922cec2bb10e510b628985a2855f19a443582bb1229074636486c1213615d415785910b26032c1ca839103a2017c7f6842d003a16742f9926b0d46088c17b8ffc8b3b1b242ab86c10af648f4438859d0d4617fc22b92728b3b007417b83011ffa49840fe8d3110722102216c2af0b2616440e88fed01de01bc02f80cb072a15dc2ba86c12136155c364857b0d9e3acc8f485eb0d46483416d82f7085a49ac320850b044641bc7fe91c9003641840988145089610dc90b826b0b3a2a042cf87f10fda1ccc3bc89770c9e074c491464f94ea248c08981488b3b49842ce442d8d921b041ca8577055e3acc2f586a30aea483436791e90b2616440e88fed01de032c1c18391213648f421681bf08e6193c541904d0daa115a327c575247a1b2436085eb0d46193c93986d588aa10dc8f78283084d193e93085750d921b0435182db0aae15ec22b87bf23c110b636b86d5039e087c68341d1855e032c1cc838307220e542bb85750d82426c364911f200a456c07881d1101648f42f986a305ee10b400e9008885b0b6c360923d0d9e190428586c908e6164c2a185570af63acc8b69009002a02645b58229050217441de859d0c9e112c3af859f14f628f453887f1068a182c3de842c8ebf27ec5398a3f14fa092c3af8ff08b3b16748f0844b240140261108ffc8c9f4784540859f12f229fc52b87f72496054c3279008a3c31674550926d132e2acc23d8dd29017164c2bb86cf24d6089c12e81fd248602644058eb30672112422a8ce490171b2436085eb0d460bdc2c986cf1ffa490c8f08455101548069368aab15260d146e542af855e15d418080b1093242d41da815b02b240149008edc855f15dc2ba86c12136150c2ab83b5241e48042ca8b6d09fe49ac1c882af24e738843dfcdff06ae37ca157d2010af61b3c22a916b055e1efc541480b8aea34846e8904d1f122a0c6f1880b12d20a2c70f81731a8d485e36486cf242d49c6373831e9077)) (q (ReplayFast.packedGroup 6 0x4d5e2908790a6ab12fc25c8528a18b083c778805304c93f860ee82e9013a3f827ebc2df1fad40e615a90c49f8b0ab47e247d3855a40e237bc3f1189907de3b581e70b7603d43e986f703ee0d52815c4a72055438625f84b90a5d1d0e2e4827e8c5b16e407b90e08347360c6d882c11b8d038e529893e81bb03740d180e288bf1b8c3c4878b100e1fcc22f862c86130c240998742a6a706fc16a53518dc2054c23e827aa69f02fc7f5507f85be3f5c0a8907ea69b1bc4191534b8de60c8a8f9c65b23e54d2617d8f70a68f12649665233846e024491953458be6190a1ecc46507b14d0e2e790a0a5ab03e496a51c78a3e149426450e9a38e073a36ac6d521d14d0626a84d109ae3b3a99fc4bd096e14a299ec61305494cee13982a0a6731b2416a5337a076065299ac9b10b6942ee0f38045028e42ea999c02b02e2028a998c3a9224d1b5618a86d49f9318e47e4532f83b6077444843a78b020e9a996c2ab03ea359a92fd25f1a1605d468b532b807a3d0a0f4c1e901061bda994c427089d4c9e112911ca64b087c8ae404983ce0122991c4a709524c52990c3eb189a3ea453e531f81ee0fbc98ec5b9078d4c6e37985b48f8306dc79b47bb8f821eea98cc5f50bca132298bc2851e2d4c5627d834ca62712345474167891a41820b1c16702c54c4631c845696772fec5f783f316754c3e146828905a94c360f18320a6174be4264837b08e54c260dc9094a60f05a433082d4a60b31141f68c18a4db49b4540474188fe1d042d2530389b6180a980c183025d4bf619b92fc82c7058c01052ff926e3c1615a8f04a5fb0dc426452fb89f611227f9c1691fe54be632c865d099148163759204a44f003c91352f789f2185426452f5807e10243b752f387e2312a978c1730f4e4bae3e48482983f10cc60f47b58f6a1ffa87dcb2325d62c7456184bf21f50db6251849f010e15041b652ef8942299450882e5155d43ee87d8b24a5af4b8c96b92e4a5db005c09752e18946127c97052eb96462bfc58e8c2916494ba61fb8002880b10147c952e5893e4b92973c49f094216e41e04b2d893e12842dc83e725ce2cb41e052e7893e19bc1f384809ef7127c25083eb0b723dec3fa52e58cde12027bdcf7b07814b8e251849f0a720d92970c08506cd4b7e11290a2a5bb05cc24152db893e128407b83c2a5b30d9c96bc79f0f894b562de826ca5a71bb419152d18a720daa967c3110c261b62954c6e725514b1e02d92c6a59b0c0435352cb8a42146c2644ed38c2218fa6d1ced30421324e6d18da506b6324a964c17313194b1e2838350a58b186422352c3859641ca95dd2bb04c54b0625e84b70a5d4afe00a80cf041e3bfa4c1c3451305171e2e585c70db14af630a86d90b96112295dc0cf04794ae67be84fb246e016c77f52b789fa083a95ac5c10b7e1b621e7c659079d4ace2dd80f906aa45041e252b185d60c725f2c121024e3e925f1cbe517c6073a957c4d90a511e46307860d09911c8637387910e423cca853c31f035a1e243998fc0a0930774156904918c141d63788f688ae31bbc2b8860d0bc618fa7e9c1dd1fa540fe89d8f0922653f4e7e980e08c5704d430286e5063e1e2439987bd100e2d7c85383ef0c553a7609a8e9c9f83076483a488f9f8249c23ecc6e90d3d117e35a85a2885f1604185849f0f121e343c287bd111e1f6422f842e85ff0bfc81f52ad887e01641a952ab8c22111a954c57f017a3dfa953ccab1c420d746f952a58a061b62951c0c51d1d4a865c58528a53f0d646fd529d9ba6375c3378dd8a537414c13385932489013e0108fa5009e099a558c1dd237d2a66558834515314a660ee831c8ec315fc12d876108593a3e2bf85a10ec2096a216c6e308593a062bc83a099af3a04747835d19ad3d262708f490af14a5e25f8528a52b40246f952938afa46fa7f0cfe101c54a4625f9236a51f10a421085ed07c14a367ee8df51c560fdc6a4528b87e637c2944c64d026d4a1e25a84bd0af1420e84185a2a50b37d41ae8caca50737d470b83ed1a914a062a28578a0fb1b2435e85b48ec7124c35341a18a42146c79d413785ba08ac373857f026e09640d181a920f904de3b18f3d0ef61e1416281a11fa9047e28e85231e75046609b8c4e8007047c0018118a4ff13ec296527da12a06e477f527989ee444a92fc17302ee34f27e6cfcd1a49493615b82ab1229486692f924ca3db2a1423e8a7ea3d32acc55d847d132d25364e8847d129947966ed8de706ae37728ddc5150b3d3c960138f249e3700ac78d506d8a9a41b285fc6e3217d42263769088a34f185c8f251898c2e47a2821c61323d93fd633090429f5f16047fa4f658a9a3d921ebc61507ad3a5e32d9218892319542484e898c3a46ea6c8c5072311306e32e8c1a96fb1b2436084f71d963ebc35048ed9baa226e93e8dc88bb301448d341d183a2176474b8b7d0b5614c22ecce9716fa424c2ec81d10d9e226c01b8079009e23b47de489b83a2176484c889b1d2e2df493c90930cca03643678e231ba237cc6908e89101200b46c8922b24fe36327d7c5fd1f5d3a5e2ec8b851d2d49fe2a6823c9d2f49ac93c8e969d97169c765527d86ae372a93dc051009a112422a527983a249d42ec52778022005c03c5275806a48ba937c21d0ea21e22930c093059a04140b5524b80a2427a921c05116d5) (ReplayFast.packedGroup 6 0x21c40be813300321304108801f098e09fc009807500ce0304378801d098a08fc18584971ed2007400980b50dba212c42a872f813a319414a8c6a8dbb02f4115884502a21b7456587448dbb02f414a8adb0e89125e6488295190505f600c801d098a08fc009807510c205f44188859092e212405a8853045602746334497897613147a981e110da4254429857910d208ac2af8c9a8223125c156811110cd0c161dc88688223125c36e8fa306720cdc7f9887f0182184c91582710f5207f49c181bf02620ce419b8ff3066a428408881db110e1cbc182884c8e5f007426282f50e5d0c16182815322551cbe11d82d08dbb1b7424b8701855a219a36ec497055a0adc36e80c104e21ea40fe884e8dbb1b7438080b7018200742628335066e02f405f885d270609c439b47018dba02dc060801d098a0cd419b872f105e4e0c13887010e6f06fc1d886c91fc51cbe1da885f0e03031443a46dd90b202f40628831076a2192325c613054d160684780c0892f21c4178934d0181122e3c98f10877f1b1c35143b78dc6144c782431b83b649c217fc6cf08910be61df91cc8183030422b875481830304442429b83a24d9a0bec067106103063e780c1066a0ce40be887d2142219c41e82b505360be49cf88830c96213439b883d03a60cd419c90a110ce04cc0608333029604342ff938685f30be40e981db109a0bfc43842f9876e21d415a8133091621fc24f93b505f21dd485681f31f3e217c062870102a6055c4268c6f10dd0be63c282f910de0c6c325884c863748f443882df06350be626384bb098a130417c884d247a21c442b82e906350be624b82f90b010a6e41e83350672428443382b50266122c43f883503b20a6c3978c60853720d47b1849f276a1dd438086dd0536055c13591f110dd1f3e21580c10bfe030419983390926115420f46dd909a4ed441a81531ec61c02185c3070616216a245c48b2279192e24b8333067217fc9cc45818dd6195c816414f86ae34fa060c885018221340a788830256221c36e8333067212549ce84270ba622140be883d274e0cd419c83b9106a11540ec806721423c0c15a8866829f165c0a7417d866a0ce430286072749053e060884d0256220c8908887110a1b749da8333066a0ce42898495273a4e3c213845510fe174c850849f0c961f6c30388668223128424f887a8183221c41e88851e6a20d4060885f076a21d40628581029d030679a88350dba074c9d3882b06520cd419b8339272e01dc43a82ed05761f7425187890f1a1e143c387330e7e1e0c3fe8b5f021e04441dc88832242053c0d480c10e1e05f443f8ff3091211b443790650d8e43040df84490c0a21f20bec47d0f9e19ec0be855f22753cd69d38f63029e448444183b310ea160442f807705da0aec0338ffa8fbb0aec8dc414f8dba074c9d393b5066a0cdc19c87dd10fe1224832846d029e06fc363864908923cd443e47dd8dba074c9d393b5066a0ce424f864b02a606cc8cf87dd10ce18149d14f63817e02f47b1426f8b7a09ba9dbc6e11fa54ed6182830b00ee217a9d9c3451f5d4ec637385a2a24315f42bf8f6390ea4e5c42f427b813a09ea400c1c50db11dce26b85bb25aa1dcc40091208f53184c151476d852a4b543b687a91ab51d569338b85275909be07c82c104de1d547b14ea789ae134c75353af87da38529d6c333066a49ca9d5c2891b793d2e3788f4aa7530884107535384e20a8c15086c726a5499e19983351d49497636386bd0c8140de37492669ab713d492e4d559aaa3aa46ad83ed1d793dfe146828f033931ce36386a081bf027406f4c6f803a131411d9036906f17fc353471b889e44dc224407780ee0934438414d83a23f4203bc87100ee4d2442640db817e15f47bf407790e24ea426384bb098a130442b883501b602740b6801d002602d400c807718d201a4033883681b74eac41a809d02da007400980b503aa4e5c3e1887510ce20f49d380bf00320ccc009833500ea019c63680db18de0d5c38d8c730e66149c0a682b511094eae41a809d02da007400980b5097613142bc88831a4e157c44353a9a11221c29d3c335067204cc09a93a590ce4e8e850887ca7430bc49a5539f910a1b8c441510b8896442a9cec333067204ac210513d866e0ce489e539ba11215e2885c61122154e660958426a72f164c19a833701ae0ec29cac1bf036e06629c9c3350666332a9c8c5270c7d3ae675c8ea307d63b129c7c15f20c91aa606b86a8a643135c990538d8c260a940db8326a71712d425f851b26694e261d992c6a70301449c08b6aa70f124c2134b6ba0b62dac13353858db211a49be46878d261a1c36c538384e24cf29c0c3b5258d4dfe2fb8642a6fb171c1ef42a984e20aa287cc5030c3a43e21b0c3611f5d4dee1da9126a147014485153798dd218fc32285f1089d4dde281861121f14dd62a185450db14dce75984c90a9209929b8c6bd0ba14dbe0848f0ca6db170c1ef536b8d9e1b0432245ef8bc617bc2645369847608dc2a882d4a0a32ff40169050a4a715249b45129a4a610a2118c2c1225208c29b4cb53047202441334e9d873e06623dcc1350f723a729b3c0cb04cd4d9601a8074a6c71524580484185b6210468847ab8f5601a403388e0a6c338c469482451b254d7e32f82d8a6bb0a2478b535b89ce07c29acc3a9258d)))) (q (q (q (ReplayFast.packedGroup 6 0xca65c28bb1186a2b2420b8ae91f3e2b24194803d04423d0a194cae9159a0ca461a8bb115920ffc5748ae30ce6135c61a83e3050e0d645788add14fa0a543fd876b25a92b8e5648ae905160d64571432995d22e141944ac9970a2b225f9cf110f261dac07a8f8e95932e8461a847717e6109c5748f631f420d645644fa1865245d47d080f506b22b727d0cfa31f4230d41f187230f26046c7888afd828e2bf27d1cc3507c62b745ea8147225d3e863b58c3507c63e7c7c7c5bb1f1e26b27cfc35915f93e3e26b8f11225e1e6415a91049ec73d8c017802915913d8e59f802715cd2fce5e68bb095d32ec45748bcd8c722c7e8d48bb095d34c8c6028bdd186a0f8c23b8c2f09ae2ba42138b4322ea3c445e687930f3203d42dd876b0fd644bc4d682b50bb92ba626b8bb1264630d41f183ff18462ba419e87990fd60a2c53e867317e52ba6991802d00522c7c9938ae89ebf13f49d44f47877201ea5a7c1cd039206f40e28b4e9e772bcc1ac8c109e6b2bf43378afa9e6313f42964f2b8726065a4c8c393164d260e25384a913062642566c35915993c8e2a4869b0af13c7e968800726393c161c98b309e0716ec37f4bd3894e12945e99155188d2546289851512a13b96268802f06793b8e00692ec969f2bcc5a7814717c53b761ae8c4e9d0745545f04b339666045a05fc0bf0afa157c7954c3581862ec23a6cc3508b230fa305c60b20c63a0c21885bd0e9a07e2759cd970c8120b60fe918903da07bc4168e9390aa2b6a741c60b2399399e2b685730991395e25281d10be61ba432a869f0db2369e2b785770f21365e2fb85e70991365618686f30b8d35862dd84d30ce214ec2ef87fb0ea61dac118462d828e18b26afc0f707da0f1237fc4d707e219bc37f87f484b30964358900699a719548d24ccf8c221902327c22b0c9e405a664c4d90af12da602c8b689937077c0588495192321ec0cb4c83812e154c11d4c6f8be6114a632c0d5004131860568ffe97cb46f47c243c781ee0f1a5c0c4fd09f601740104b6da00616d239bc4c9102a14a227fc4ff2549044639b81108027004c9b945ef802617ba58dc01327152b6e00990669597004c9ab4a3f8026471a4d8c0132631221e009930a910b004c97c488380264bda43fc0132669058e009816290fb004c99b404f8026013a43dc0132075047e009811e8343004c0d04571802615c23c8c0130f2121d60098be490e3004c7fb486f80264b2a436c01322d921a6009916a8ebf004c3af4867802646ba432c013207921860098e8290bf004c58d485d80262e0242dc01316d9216600990ae90af004c79840b3802602ca127c013049d21560098eb2840f004c10348538026412a428c0131361213e0098f8e9053004c414484d80263d1a425c0131e7521260098ee29047004c772471380263b72010c0130041132600984c88acb19bc2b240a5814a19bc38987170fd61fa42ef84b1104513be87f912509dd211e2258640908b076c7e14801838620023a2c6e10e8920f62bf93b0906b0bb49a8483383ba4aa23e7c4db24f1172e8e487ce87b3172c1ec48318caa477a37bc4d70ded20be0ee9270905b04ec99d482b85ee48821e7c489079d205e0098fa48fbb487474947db80563c8a2cec3150b3916960e985a48f9f153478f47c189aa1582299c1570a651eee28583368eeb076c15b83368eab0774949474585c24a6239bc7bb102d1aae15182a10d7e1f0233fc6df0abe19da33ec67f0d5619f2397c43320a51c0601784d71ebd1b7616a82d10aa2175a318c6310c6e1b622c0c60f0a11131e009865b0cbe4b2a23dc47b08fe2ada262d25f1f4113060eb81d5116912ee0a1861d23622e5219cc14719550cde373915e866b0cd4669835b1d0d0cd61ac835719b90cce1ad8e56803301d411340138666004c19a88ed00260ccc00c833525be25da194c35915c10c166648357199d0be61ac835d1ccd044630582f8818316bc665401f8dd228fc2da401d87620eea009c83d003e007408880130b0221c40ed858110e21b9c26384bb098a130443791212726142c42b82dd1f8e0c7200ec01324ce007c0608335067200748508613089e17e42c08871056e220c427823f8dde4e4200ec01f003a21c41568304803b160400f40138026006403c801f0182423c43882ad022208fc11284c50026006403c84c7097613049d683370652215c441801d098a08f4060908f10e2219c82a886f10be4a244434337866a0ce422790a110cd0ca6060910b26f2184c433430ba26e021a11fc3b9003d021e374926880ef1bc419182812719007e7d18111003e01dc1568867018200740fe864b038e3ff200fc30b003e006400980750dba007408884c5047e499c060863906520ccc19a8337067208843d48287191e32946548ca3194e32cc6428c790b72135c01780870a82012627a80f700911b7600c801300ea4e4a185c30b00ce20ba185c067003a0444262823f10660c2c115882c892f1b24351430b86660cd46c483591b0d05f61ae8da6803f007408884c5047e00640098075098e007c19984c1066a09fc108870110e205f41858833105e20b411584970dba0a546af83591ac11b7619983351b2e0d646ca430b82221c04438817d018200642608211003e131c13f801300ea0074185907500ce211c05a872f10a10c2e0ec81110e02) (ReplayFast.packedGroup 6 0x129a568d2970c05030e0618d94959b030c5b444ff818613fa39bc0c30e6d18c606186309593030c9ba4aa981864e124cac0c326f91a1e06186869323030c874498381863bea4b2c0c324651d0e0618742926b030c95e492d81864a82474c0c32471171e06185c691af030c95a48d38186368a429c0c3259d21360618b64902b030c5c545c9818617223dcc0c321011ed60619086849f030c12741078186041a3a6c0c310a51b6606190288da3030c7b046cb81862052282c0c30a091b0e061884c8acf030c78344ef81863cb2276c0c31df912a60618ef4894f030c36c41cf8186073a22ec0c30b8e450a0e6c7910c8107260618b6906a1046606186810d1a15bc28284c8818713bc5d884a7089e072462784a9094e030c8a9835709a2073422e802f1762017c08c8bb707c6103c1fc8ee5185e308c3c9879d0f3216e407b87af0e5a1fac7a2912f1abe3c3c27685dc839b07345d8450f8b720122277cb8501850c9615a8d5a839307245d041cd82322bdc5db41bd897e12e429640c3837a030c1928ae102322edc36184a70da2073422a840d0c7e2f6c991835917b90c9606183e3037a04645db86c30da22b645d8840d07f210447b18b1f0c7e4c8c5e283250c422e8426b862d17590c965a18359167d09b62dd8295135a1d3c7a240c381863e445d840c3837a1b4436180c30c8106f60de8c4f179a0c9499190eb04d90c960de8c4f02322edc2078419064906f627781bd09de129c875844f182113be253850f06ba13ba287c119176e103c1ae8af289df113c57944ed83a61ee2252d1f309910c96991826d9e76309210cc40d21d5072608c838f176d07162708f22837b04645db840f0832304208cc32517a208641928c4f186a0f8c23b845d0a1e04642779175037a10a462a8b4f179e0cfc07a85bb1e8a1fec3b5826d052a4c9427641bd864a1b4436181190c7e46a208ccc35233a143c1928c4f0232085c22e8219186a0f8c25384a9169e06f460887b51dca0a543c9874b1ab6454c61241bd864a1b440e4811903e60a9c8c383250d861b44322845d0432143c23b81bd038a12941c9837f032e2c9c3a68173132a0ad44b2450f864a117461a8477094e1294287856708524a3c079828d0d95159e253856708a91b2e1928c3507c6313c2878bdb1dca1e74396802f23362f5a2b3c325186a1b0c36885f90c7d143e1928c350d86129c3688567039b07340e481bd038a2f8a10cc219064a30d436184a70da223a42878ae715e6159e20991668a1f0c943658119189e23a45e88567125a05cc23b81c5037a026c0cb88d317b6085c61a83e300061c8c3a59185051230142878bca91a7129c2549185219a235c4698345184924b6365892d219a2642496c8e917411b2e192856717a223a46278c3507c611dc0e486d10d962f6c2138c1d22ea0a945e585bb1e8a1fec3b589348d970c9436886c30c7e313c61a83e3094a24b44c186cb15523c1426786270bc22b1623e8ab495531b2c4c1892d1e0a30d41928567189e0f8c26786271e8a000c2f085b90b761c8c339866f0ed62aa41ce8bd28d9711dc0e2832517a206f404d81970d861b2c25283910d3e45a24c1d185064a159c5e884770d961b0c0de81c517da2f741c98b13032e05cc1c8869f17d619bc4c1492d864a159c3ff872b15922b144968393162524b661a83e3094e12940b9802b022e24b407b8e83178d2b263ff872b064a159c61a83e3094e12941c98b3102e600ac08b892d01ee2f548aa8c48958b1ffc39587fb0ed630d4192856707c6000c0b9817507262aa61928567189e07243688b1705020a945888935935a0a547c684ec91d30c94474802f0acd23a61928bd1186a0cec23b86c3094e1b44474863f08aa10a2496cc3507c6460a474c3250ace313c2688c3507c60cf43ce872d000605d41449183051a2f223dacc3508ee10848ba8bce8a1f0a546ad4219864a159c1928c350d861b4408682190a1e1ed45d1863e8f6b043410c850f22ea06f40e48027064a313c61a83e3039a129c0e28455179e2f8c07a811b06ba1cac60887ff230e31542dd8f448a1f0c9461a84ef1dba30342098c3e8433017c0868325189e30d41de84ef0232086428784590f6a17e41928c4f094e11548b9835b18491ed61928c351dba3024209874c8a1f0c9408c81f3094a089c47444ef864a30d423b86c3094e1b4431f845508450c961928391170a2ec461a8325082a24b4277893515f513be2878bb1186a0c942098415170a24b45648aa90f6a13bc566837f168d13be28785b9176230d419284a7170a115431083e315da45f41c58ad109de2b12566c14706fe2f7a564cbed15fa2d6a554c92d170a2ec461a8325082a104c79a89350cde2fb40a38b5a926b2d640a38bea925b2ec461a832508261b0c36584770d3e06f420a81c5094a3cac8b4450f976230d41928415170a0fec209932308ee1b2c36184a70952308c5a58be115e2051c554850f0d3e24b41a2893495532ec461a8325082a0fec5a58be1170a2bc40a38413189206f423b81c5094a1994337916921ea311a3dacbb1186a0c9420986c30d9611dc2ab869f082a4c8c25384a5095211645488aa9068a30bc5a185b90e221ed4412450f87220c92194c79f0f5e143a192cc35159204ac5d88417065211dc36586c3037a0714143828b064a1a8c5f882d52431)) (q (ReplayFast.packedGroup 6 0xbbc1718a5aa2d708e411b84bd2449459e37586a0a2bf2ddc1218bbca28734941208d8ea283349468c83571a3544f669282471c5944be1c88ccaa25703bc07588652139053e6a5814f1a8144962138456a243351c6f9910b9c4a36f494a8bf2a20b35c471290f584da36f2108d2c5042143a66c38d19048a37e286fc4d1099a37e2278c4eb09e613c41a88d6ca19f360c6eb82451a2943066df8e2b1102385a85ec2f716a542be0ec8898a12f48b41815087812646027fec6f11e863cdc1788077001e06e47ce8ffc964f4b04297888309f62c9c7ac91c3089142061fd90ea84c70c4c13382631306033c9614f1fa0b60eea30fc3f7225d11c646b8f1e81871bcc186888508e2129c061861ea0cf1554264470ba1be1c2a832c4d92031418e26f8f409aab136c342892c884b10946aa892ea0ab023c1d8504b89b24abc94386950d1224b222ec45d094d40f630890368167031c059503b8d9e1b04320502d8c3a2182815c65b0cbe28fa7ffd36f1e2d3cd627d92c489df0c3c25384ef1e6904960928020910322048a090ce9cd3196c16c474f8e9e2092731c6c71ffd33467318cd106b239a2527ca4f02150b261648964a0531bac8b05023827a042a7f1cfe3060540665648578a00f0ad452642cb8aa20b2a7ffc5551db93fee87784269ff319848d14ff78dd616d27f1c28105b205940b0875e9f8f05840e7810105b13cbe2b9856d17ad393600a8e4c81871bcc18680c320563cba7e1cf1720a50b2e16582389f4b171c7c14b6d8dde2db27d1cacd06a53e7e7cf88e902d53e860ef81968d2f1a2c34b4f9f81da03940e74f919dba129a696c053041d013e00a804e954734b48eb835d15453e3e566834e9f1b12fc7c14f638c26021a7b0c6e910a53b9e01f8ee69e9f365c31f4f45886649124dcc2ad137134be282820e9a5b34b4697835b18d93cee02384f11e9d3cd632d84c8809f00340274f2da05618642644f2b88ae3b4c2274d5f947a357c5414f2380ce248a78fc5c7084d3c3e2f790029e0f3dcc1d04beb97d633f2684cbf31a113b3e684835d1d9d3c160838f828d2f1a5c2534efd89260e8277dc01726c9063e0c781e49deb0fdc1fa8ea29ddb13fc1a84edd8c36185c2644e9782c611ca746c23d1d07130c13f454f8a9e129a73fc39708510f5e929826287a30f441eb844e9c9b006c0a242c98592073a6d1c6890d2a129a2e6c5cd0cc5365621c84a69acf0ecc1a84d5f856a248a6acc2ef125133a62c688551d2e08f266ac743052132666628e4b06b2393264ac1d123f9324e14a92b2888301642204c559d121152408c34f1fda10ec40881ce989f1c4c42c80989893189c7454c47a2de047261fc86705ad05f66498c3f02fa325261fc35706b2326200cc1ed003130d63778d9717af1e4431f4335866a2f5c73f4c2f86420c8c0dc9022916322c417288b8984b1a8c36385091095187e21a861e984740147ff4c1d85ae197c2524c1197c21b1c0434c0d8cae2f82604c08d0dba08da045c08b0169296652c82e5151130160e081b910ea06525f8c4e323312fb6361857897d7051c6ac429f83e62d742e4829f159213225f1c1ef10c2132436386cf0aa92f862f98bdf8dd21a825eec235094b07bc252404f802e013a5edc44b20a5262e36386bd0c7d1ed65ed82eb05d2262a103c0cb062602b40ae91f10f6a081c02b8823121d2f6e53c82ef12e9254e02892c716d5252e4a582e905d6254a5eac4d90a922f525ebce8d06ba33525eac5790626097427e85290d871e443614bd38d1a235a5e8c43b069d2f3e01b901e979b13ec88645ad8b4e16b25e5d34b06461bc42944bc99e2a41e25e3cd9720051b668a3864309c21e422d6c51d09b216b436c84c8978b19bc33a8dea976f15f43bf4bb1a696425478a80e891fb3c5405a48f991e623c447c83a711f92eb67148e111a4e2d0c70d4ba3904611225d0c16308e1294e84790970a61245e442846c912b005c44a450f865e143a487c1010289038e529891701c5241e483890e9717192c15384f90a512da66e981731a29143e042853909a6143a5b2c2251eb52d6e77790c28783116425584ad21863bb41e043c38f3e1ebc968800707852d6630891e6968f0cb41988dfc967f372c6b38dd703ce13d46ec8b471ba5284e70f866f1c4928166ff8d7109ea2cfa4f3c1d1060520061a28dfe83d3440c0f4870e88d711ac40049d9942628144ec83a713cd2d3e4428472931b19bc4c64b4b96ba079c5de8ba517662f042598baa88bb221422e44c7861e131c2534b479b9a12cc6e74049865a01225a1c0f702e600ac194872302391c462dc8710931b05cc015898c967f388c70a8e0b1ae2387c71281e70967134c29c832f08b216e43eb84b30f4a1ecc78f40498b72134c042802b0a720122598c16306ee0262593c30d0de6205258fc165162f058401044418882411a589c57f19d12c4606880c707752bf68a785ce905f01940ec82b71ff220ba57dc527047e400c307860d1cce42f257bc23302ca40641324af389b249fa33ec4a7159a3e2a23fc47f0cf9015e02b8053039d2bc62dc8d5e95db104c8754ae9859a073a573c03526b52b8e0bf81ce85e7195c17986a295c33c5c87e4add8126073a56cce2d1bf20d741ab8cb1248638122e0cd251a320d741ab8c692486346a2dfc60315a216fc2e085ab0b66) (ReplayFast.packedGroup 6 0x1786080827e8bb712a48f544ad8bc212b42ed412d807a07c2092c12d02494a961358f168ad33b7c2b492aaa54311f446152998abe167a908c851242124962af8924a4ef032c8ee524b88224c0258bc2d305aa08cc58b5243930a29d416f8a60a23b49c418f90bf157125462618950a15742ac4e7495b950a157c4fc4111947a29fc53d811114ad25562bf857d12b5213e080884e8f6b1ed450789f505da25527ddc1bf1f7500de88e8036a2ef058c23a4e638d9e398a4f2d17705622792082cdf91a9a370c5f98e3082030404082523f8b0a1422919c6d30d8a18fa910c4e115921a042bc515d9a7e0f946a2514983b60cda894cdf31a8e0fcc70f5107a29238ba3abc7571b054296374863e8a9f152c2a740a587ea0292851d233005e00b468549b19362400a84fc8531a5d403e188861315911ac6358900ea0831ba45eb4f918f2240da751c6e90d4525d60dc83b092370c447c842ab856e0aac48d495d92c625d446a89871d462572699cd3302e2355a473c1d10d0d00de01b9349061a239c03d908f21364c340f186bf05e200d491048ef91de26e201bcf5b170a00da470cb35172201e61fb8bf2806f00d403c88e122ba00dc026864b24ea2b9c4669003009e4104770886b05020a2c88389bc9e8f3e647b986a891c300d403c8051006a3d0c47648578c26215a466c8cd11c100de47392751e8e492c01b909f22ba01348518a5b1011428e8669081043243ac1f1837f167d3d1e7a3880908aa42947444f479e8e14c485188ec91cf3d6c473510386fe382a473c8e724ea01ec84c80d9261a093417882371a42388c6f98d8d005a091488187170f3a0a2c146929517f9441e10b8d659aca35ac69a87011af123ce25e84b70a59239e93a8f4724ee490c29886211ba24a646908e231be600d496f84df22ba013429692ab0c9612fc88385f9051e239c7c188f2a20f37cc712910711ce3e0c91f51079c4a37cc26a83e322522ff41438799220e36f294cd37b00f5490e851927291e74ebc6a348cd91e6277415888f68daf1b5c1c0849b2486233294bc5f30d4d490e21b9242a51f01447c5463d8d8e1af431e528985ea079292fd25f220149e636786c90ba2217a934cdeb1a7a0fdc6ed52679f0627ba92fd30722f53af66f182471a41244e1f28ebc91cf239c4898a3b056224ba929cdd91a760fdc6e4524388ce477a91ed0c70bba16e46dd499d9c4a37cc1f88e1e92a312e42bc494f92a2267428b894ea473215413352339a3200ac69f521d83b6075c46d50f39b9e34546e68dd3168634ea85dcedd10e13eee0db8194898f1bbc26341198aee0462316c3ef0c593a8e0ed8fba992b0ee464a470187ee1c0257bc6e71d451d5e016875690d3187443449b393662e4a32dc65b2439033e0678af685e71bb4179450583e614127e2c02721751d060e987409f7715fc7e2427b85d209ea751c5151f7539961fe90f2935725644fe42b9857226aa6a9cea31d520fd46a9484990920a9272fcedd054d357e23a8401169d333672f8e6506b23332157c2af1abd48b649e82ad14a13ace1568a46970313e427d845708aa208c22483cd1701041608281ce93672d7410a8ad491cf26cc4734acb8a361bbc5658eb292270adc1558912a44b1bbc31f5221a13249dc03c84550da217648e1816a93870f2c2ec49b9938624a2477c9b911dd487613c82d2a3df47bc428500b954a29841708a7490071b8480588028ae3047c2b851f1904611128b3c85120cd444603887131046041c22446a58342459a2b8c6eb0d4a44448b3401f8a4e15c400f51e791fe286415d89f8a3bf03bc07381ce9e5b3cb42534b1b8dde2c6a47ac8f511ed47568ea89f8a213082c88482089413162428049e993be27d499689d4815b029c05680209197232c47b48f3856e0aac47942e785ce27a24f8c271240d25664ac82ed143d18ae16f89f0885f076c372831f026a18ac302842f1411476e36486a491eb241417088f4a3ab475450d51cd85c227b286ac121024e0082465c90505da232a6bed00b0639321e6438cdd042a35f2643c21b042e321a52dc4550c3a19a24d1c61d08990ae615c89fd056e240a15cc2b921a9268643d8a5a91c3268c47082ad134115c62b8860f010d2f1e2c18585178d17ee2fd91cca3af07cc105850596ba14128e6d1db10a127864f08844a393361c1ae8c8ea38f058c2374b4387d22d0a8dec1bf013221228dcc2dd05d20aec467519d89c2180a521c6612339270e4e182b1148502ce42680b2a35f04cc42251a9a346389a4dec8eb137e0ab44da49b3937a0ab44d951a7895204ba8d2c143234e13228d1ccad06b638028cfc6190a114676239847507f23e0a0b2c09910f60594181519b8bde1a82820c00d002a41040f842d9860609c416c44bb8976115252dcb1f06050df625a84bf0c05025604a816306f918b6013862c8ac319bc2b0497d9efa0d34006844b0edd25ce2a8823892d7296c4b9896b05ca25f28c4c551094d461e3778b1b217216d431f91858b06365a8c0c2371c9a25925e8cacd17a2073a884c4b522113fe61408ff89d6b08e411b84b7001e07c267eccfd1d6a3b1a8bec35d196145d66f38ca106ba376a8b9cd831bae090c6e34d119a2a375c1238dc690d721044358d10a2df11546f142a982861874154497385ba0bac4b9516d9a3209046c34a5b85d2))) (q (q (ReplayFast.packedGroup 6 0x39c222eca1b150a0b74536437985d6237a1b0c2cf0cc509be4fc82ad13c5098e2eb813b99060e82011c05d04c6192c188851b1d121bbc1b086130c82113c09d91ff0f521484138827510de21443658853110a008c1418303092a0aca011c05d04c60c441b0851b0c9606dc0df8e891f461bbc3098641089e0f8c3d4827510de403c2a78521038e214422e88530aa209bc29a85270b2e008c7a0886b134d008e86585711e863d0442080230ac625a2137c59704de2cfc1cb90ce86c3149c31c864684c701742938263061a26cc4de8b9284c701742d585af0a4e191c4c1837906c211c431984c7126a098c4668973265624544de493586f201741dc85ab0a4e16bc32389830c66131c238836104c625cc8678b7486c301742d585270c8e18cc26386390dde0d82472cdeb1bd219bc6f245719ad208546504141828215c2380c06711c911c602e85270dde0ee49a58f3705e2442c0dc86330c723bfc2d585af094e25cc1bc932b050211c449a87ab134e432c6598c9d0e0231e249acf0125a232640a388ea88e3017429383b9219e3e421bcc05d0a4e418a1b0cf432656004466a42b3889611c4835408d995a38041ac8df480bb023402e8227221611547448379011a0174113910b08aa3a24404934b26120d848e782b28b8334941ae8c6885670ee41cc880905e2404c159894886c3023402e822722161154744880926960bc48e79309263616142c3922319962b646b385c106c20de64d389e511fd0d867708f01048a030e1ae8d8680bb023402e80c308aa3a24157410581124152061c05d011a3a941d98cc680bb16bc0618b4708aa115c0828b27212a06e40db81b517124d2c145927d0a3a142c04683b905020a3452788a311fe019c8f7842b07c61bcc186859707660d8402e89350ebe13241bc853507420fe45f98ce31912339c6498cb697e72fcc6338c8b19012fce6318c6b17e631da1b0c34314060d844eb4c8b9a12330a5a3d34b05160234140828d224104162d780c3269602340828c8a8f831f043fa410588ae030c9a5828b24fa02341788281051a0f8c1d9810525ee2d1c9b08cd11b2b34641228d8699a333441228d3717e63602668cd0b17e6344a5a3c3e3190645ac11b83a100fe0fe45a38ccd1ad637c44b88d3e81872c9c84a81b517124d2c14591cf0a3a02341dc828d22f2422414083b30d560d4475285ab072e030c9468cd1199a4bb2668cdf517ce45a2666c3591a82381c5f98db6964f023488584551d122024844934b0de63cdc17881b709be2c9c22a4c999a9a34dc1228d0a97cf328c0a38d3e95bf32b40a38d48922b21ac140828d25a1023690185af0119185668a8d830482371a046c08d240515c606a925684df372464f8dd721ce3732046c26f0ae216ac2d9808d1ba22e4c22a8f6d122915c60468d1104df0ee464f88a300ce23fa046c08d05160a346e8845708aa0e5c213843312ed02368318b890a3a16cc2d58dd108aa3a24046857108aa115c2d585b30a3a0ecc1c28397193213bc66686150b2e0f8c56f85ab0b663df46b38433002e04ac3a18be719a2366c7198e4b1cb609bc72c4cd198f636725f3ce6b1c6a3684737826f1ca52b7e5ce8be71e3a2b7a666d0ed23122c0264cc4390c2b334464c8ccd0cea286a046d1731726023430a84c912ee15446ca4f6da0b64ae44bb4f1d805236766ce8562922b433c1658d9512ed0ace15982bd1229398604e859d8b3a258446882b512f5331e56582ae866739841998cc698cf00b42b149b585460a8476e81c70a8e46f24a4c9b511d5251e0e391bc9117228445282bb111522ce4a3822b129122c645882eb11652ba628484ee921f0a44080875e9173243c57448b391720b7445949b7866225c607b8fc4922b28bc4db8a6b1eda08ac63342b3922a0acc49d492183aa2242171c2e314dd0b9617782e512e11f0678e87c0923b248449482e512391dce14a8772a60317e487550cb994608546b54cfb89ba432a5bac7ab119a327a50ec03d245d26e600b930091df145450e42ab93720aac47746638aa2198a565d2c716e9110622083b092033af471147bf89f60ec2323cacb134e2404985864326fe3d9c9b58baf15961efc7ad81f1001a427c3788647119a4d748298ce492032b2c48082b91ba1240656589a722164c2c56587bf1eb6191c480851519f61eac126931c9203240415e8a1ca63b3644672530ba2163d6c26f93250a59442e56583b90f5632aa7fecffd26990ce66e883391a8d3e463d58c9e95974c2c5658f911eb63744831932b221535fe40a84c899170a2c8854b759d120d345ba8503054d1efe3df931d1afe322a98cc59326312b2e7ad92a7264e374428d8acb0986418c9958e672217351c6908df31c46091c6f1828d0502442a993d2a709be14bc992c4fb1d494c8e3088352a63b085c10a8cfa9aff086c10a8d7e9acf0ee48bc8d66a633035c13449b5936a0ad44e7461589861854277823ca18b13f486253099d123bfc984880892430bac16e8920a6173d6c9535301802a05ac02b52f99bf2376c1238d18a5ef328c976ccb318f22fcc64e52df89ba3cc2968cf01042a3592967d2091de14b2e2738f409cf7134426a8e7a98f700a40178c7aa57b136c31786350be640627c8c4df0a6223cc7c88cc8a56b136c29552b38abe250a954cbe10d8e40da8f5c1c104d1) (ReplayFast.packedGroup 6 0x274e3088ba291074cfc26c92af11064bea1d3c9f313a627741d389f695a3136c568499183ca2642835c6c123b5415603d8646a08f136436192aea01f088411280228b7f18e42df405988760162763c499033923be3d588ef195d3a668ad80f101962592748d06f1bf136b66d68ec69b57390c6d58ec51ac23b0a745cdfb19660d747174ce199c23a2c1ae8e989aa312643534d338d7e4dc2059d15b200a077c0598f6e9a5745f46fc4d0d882210541d04bdf847608dc2a8911893d3154411d497f83be066c090812713d125562628979132e255419b497b92f63434699497b9aa234ac0b98e908c7b25fc31e8da717bd25664ac8a8905de25ea75bc22b14d5051634a86891d6d016602c814484ef006c13b8b529ff72a548128a2e9e9b20c49438b4e9e0b10dc7824bc58ce62f1471845c99c5219c471543618b920d8425349ff9e9a34fa173c2e713fd3e8e012802b18f1343e6878d1d1a3e079c25944cd89a6133471741fb89e607ea4f4c85903051a8636086c90d4126964f489a49f3f13fc1a948e1972623845e04f91893602541d045178a2e42aa7c7c385122d3e1e9a18f169f0b0e4c6654f81a58e332a785d1311e153dce2f985771d193db68f1919110bd3d3e31c85309d1b212c751417d82fa0cd2551ca170a262862166c09302020b34746417d82fa09045514eaf95fa112271bce3719613ab69a08f4f1d5e134c7564f4f899a133c758465b9dee196a7a6cd4b06ba31e23f3c4d30fcd3d062f887629e5f3a9486892a69e533e2c6654e879bbe4662528cffb052126a611c84bd234123be7c089a911dd09a68298269263249124cfc02919b9259e36386bd244111f6528896708fa292a4acc95905d60ba44cf4e83858e3a0c8e9465da1663dcc11e865d08d9117e289845e8cb7196c26445178a2e145455c4dad9b5a3b246b08e44814b134c0524921a65e3a1c0ec88b485cb074c49042e385ca0b8c4cf4e87a65e248a71bcc8f194232cc6b08c9c9b4b3a1c7578e371b4a35847564f1d83fa416a75bc56f1e59034e13380d31d6d3c367098e2b08b2387277fc4991d453b761f883e51c393ae66f083eb1bd53ade58b83d69d370cac1968e9a951b12842518a8c82473b5c0914ea1894e14244424e9f9c2e0fac7154a3b9476126a74ac791244939c69268e70928f251c32540bf8dbe02fa742c0fd249535861218d608c171b84958425f8a9a097a217c2bb085d04e609c860a82cb00540b2481180a2204273ec0ed1f3d081e0538206989f01c46274d5f910a357a4bec4fb12f935563488d549cf31bc45eb4ce98c263d3a60ecce9246912ce1f384b297bb2f7460e4bb187722ec22dfc4db0b7d395e2468e5693e30bdc4f84e778dd2466a737c2ad235d11e623c89849cd7286c50a847d12ad39a63f584ac8a03140425c8f86958b2b144cc4a258afa2892635c1bf038e31aa4b6c2dd12d9396e24b91fc9cb3099c1eb81c11f0938d6262859c90f74a1c4a8801282b721ec0cd412382b604a409180209c67151c6644c4998923a1a6efc549240e404a6d0c27715b5042608489ee84bf097c8ee4d9d83fa3a226cdc4bf0c2e482257ec6bf15f935f676e886c82b7056c04c4111822229d2390c0670e41359e68b8d3d1bbe37945a18de080a73b7c35480529ab7381c1ad8cb29ab331e46a5835b1a8134262dc85bb1b7514068ab815f0a0133b64148261038239a2673ce0706ae38ba51dc1631475338e91390e323e12c9e35f8b27208d336e703929f19652d865b08f8e8b83170468c4209841243f265cc3571971334620f8cd107c108267cc8208869f4a6c06980d7069d09f6414827d102d33569428e268413082496384b5236524b6340868d125933469288428998f07041d84817902e0982562cac51579330e6f88dfb07ce37d265bd28307d24a2a645c20104ba1b0a644c3830d51321e0c18ee298ef414c78690fc8a033e1c8ab84bf169d01964868065135d08267cc92c710524a4413040539b2208242808053076131960688c64892f1b0424b43bf8d7e0efa0c1c18b0306073a635c0991045319e40a8f4c98c7212c3514bf388be0c6a5c4c5c71f0d2b7666d8e8506ba3a52489ceb912260fc456e491392263aa25bac6bf164d11e64cd847913252dbe1c1801c968f196c168885523d52c9e36386cf1e592bf636386cf0da63cb256ec3e71d412b6657e90ee94ef33b475b8e9f06b63aba524c985013a22f2521d18d03e128ee442847482d305a49838277148528a614789b293cb47544f28a8505de25e24f2c2eb05d2266a4d9c28b0d4d252660d8b6f099124d607a8fc4922b35ac6ad8dec91a30d6463448cd994221fe6ed83591bb9210642586a08f83024456e46cb802245422fac8e920b10de62fa837911a117d61748d588667189c267862c860b28a41158a6285f30ccc17c83048b8b0fc433787c08ae729241568a7688e30ad415d8a3a823f047c794405d886a2aa2011c05d004611c43d486ef0c2618fc2e2864b038e19140db81bf1d120c442b9900f09c22144264858107662f422b9c6ef0c2618fc2e2864510fe17d422744718d9601740119203230e1bbc2ba85730ada2f5c146822708e226f2365c05d0dde008c8c3934b051a3cba307c60f2645198e73c8e7d0ce639da2ebc6e11af9158e9168a8484df09bc47f44718426321c15588cd05d6)) (q (ReplayFast.packedGroup 6 0x212c27643058aee15bc5938da285c7260c32342d18be20aca14fcac508fa45a20c8cf17053e3a22044c1c7054a34b2039c8231d5d015e93c83b080731a8c01c828f050e015c90d808b0d9641648bc8089011e01cc09784150322112c78a82e313160c141cc82d0860b414c7cf87a90de22642171c0570d9600e43518073025e06442259059011245e4045828705164cac3198221269a0a8c4c842d1a006262c1d885550776008c74a86ef03de427a108c5270c76147c6318c228323064402b9059007201cc81886cb025e104420a828705160a3c171808f22f2471c1f180890116486c168845508563c5c18283bb07321d8c3a682111a622b7466b8ce10cde2b142dc8abb18921bfc289899e84231d3410886dd0be91d3626f824e8dbb1b746d2874d1b8a0b0448e8a6c8e9b1d341608d6111023afa3a6ce411982391c72485b921b917d62fa824f0dba358c6cf8daf1b52324c6cc46dd8a261b743318aba8dbb189c803891d128117d626f91c91b1d0c161dd805303de49e410483b085c7064402b9179007201cc365812f082a0a1c01183b308aa4b1c78b80231ebe332a0c8c057007223f2039c05722f200e403a805705160a3c0c8807307261a8c1cb841f05c6190c28f934d03ca17d49568ea485c7015c039839305c6008c1d9900f1f010b8e1cc819107260a3c1cb805705160a1c03981ef07c6416404780890072022c90d82d10ec60eec127830519b236b4171851315750b8e1718a1e860b336467686731b55093e8fa87bf0a5108461718a1880e701cc323419180ae05fe9139058824343f4108405782fe0a1c14591310dba302402b8191051e0e64966812b21d63dc44ce85c914c629e450782dd0609015e095817f03220a1c145828f0d461d3426f932b04423edc80780570242308c22b851f1d19048696688e480af04840c3817f0d4600e443a8057049e205a472cf71170a302436e8d851c6e17264728bc50b9138de71b8ddb1bd6379418283f1141d38de47a80671162229a6c2ccad1c6e32cc1f88ca2860b36146ed8deb1bca0fc4182474d8072048405580210d4605fc0c38acd0e9a3e1209fc13f05413ac6486893d123e209c47f4eab94d60ad451a474d82fe04840c386a301561d3248ec91d0cea3b3c758491d9a063b341ae8eaa91eb247447a5131830e1a8c0bf8121050e0a2c01c80570156008202bc057243e4ce456d51218d7a3a5a88cd0531995444e1c98022a217105487550f9a4661b5286ec0290dfd1a8e1cb8bb301360e4c4e0828f0d9a1b1414586a3172643b45ae830f06222f045c88b77172e0a5416086731471395601b80229ca70e4c8074e4f9f122e5a331c6631caa393c3378e52a1970e3c1eb90b4a14303d4832c1751c970fcc394c02f0e5124b6270825f1259308e26c92871c9614a24bfcc23200a456c4bf4fa780063e9c8634f83810a4372725c63b0c664192624cc491c952c7e8c087c1163e22e49b44f7782c60f7a76ecb1f1eed1f0672687c094bf16e452f46a58be61a92420c84118212dd603581db0dce145493790ca88872dd42214e699e2239a43cc4ec984423cc275dc4fb1d53136c8894e9f82e2255a72cc5311f2a008a6bfc4fb01fe30a421983db0972196498a83ad09d933fe01990308447088c01b4ced99fe3aa41ae8ec89987138c43d4c738a9241ec8ec4c6f89b618e42078bd32605310e0428c43205e4082617c03724052106374851f0a4a21025f9c6bf18e52fb634786830be620542954bd38d1e1a0c46b8d7e968f336c1fb8d4106b231e24f0c3b91f2a01ec01148f9834241f21d3c8f913c20e9a134c2690d512c5e2ff8c6e929f1a7c34386530ca228fa489c39903391e5e3cb833c9053330c76e8e9e8eaf375c68a87571b911f462898bf28d0f262c34f45ad959642822d3d0db205e20322b5c6f31f5911060e3844084fb319413e887088a30f8c228447d856a11f2228cf8312250f5e432803684fb1b3c87c83b084ef06744bd895684bf1bac26d86810ad6169c5e98d7e82c3374c69d8d151b9236c43e88dd88217042c1eb85891e3d042e271810b006a01040b0828105ee008c5f88cec82c3042c020803d006a138c0118161168e0a448cc85eb10aa39620b0c10b03da010401a8023185e0e6401e84e30c8e0584262819d26a60a2413c882923320b3c75188090a62253c6ea41618626058413c8855105215248cc86870926369c5ba845082c32d1c14886992331042e271831304fa042c36086c910aa2fb412f85eb04f20bdc351914b162e124c0df8c870521042e271827d245e0c4c56d826702c209dc0e3914b17e216b4145810b1d76399c2d885c69d772b6c271827d04ee0584917914b17e2147475d45ad89c609f42a48adb02c2452c5f885ad1d773bec1134bed8b1247f2573cae70c8d034e2718baf170a3a9427d85af221a14b41108dd101a62fb475d869b0c5e18d480c4ebb9be6351c71280791d752fb65c285af09c63a9427d910d175e378c95e903b17da152488540d389c60a2c01e828f050e378c81d925d01a63a1c885cd8d04820e6469050e78f260cf2674d02b19d1311e2dd80f5188d43467b086510ca628fc7b150cb856e0c7a859c0370c8d429e09a91e097e70aec5f94fd383b2019c37282bb214e3f4a855c1f31d1141be037803697470ed451249f7a4ca20f24f9c3b924d9) (ReplayFast.packedGroup 6 0x95459a828f21f109560868b93028a2e745ae8255051a0a045e0853b1721095604d81bb03860b7a0a2c1450b4a2e745ae830f06220c4c5cb8b7722022e9480990ed047208dc5de8b090986006c13f8b9104aa0a545c942df832a07d44ab4255848e0c3c188830d13b6277416f82e1188505162d281450cce2eec5cb8b3517261b341878311061a2e1456a8147121623d493183170cd6095436a89570be63bfa12acb5d04aa2ef45cb830f0376070c12086ad16123a74467466b861e0c4c47882dd1211199e2d282870d462d741878311172e2c245c882410582199c5c94145845216942ab866b0d4621ac1478287172e2f040a28b9083eb07d459a466b8b4a2cd45cb8b930cd62e4487889c105122eac78d8bc08cd708a42ab8b9722be2d7418783110582199e14a89da8b4b0a2c1408b9d051a23822a0c033082214da29dc3f704d914de77d812e83ef03d408a41b389fa4b3a0b7c8510b12366c504414b8866445a040c3f7005e0cac2dd80f502962ff430f87290cd6199c3c9879903a605bc3b587eb135a3fa48638133202a181c3be87810ef61ddc0d9881f053a020429b81f689631354832447f848e14e404287df205e4cca220c0f71e1510c62dd8fb284e700ac13942b187420ecc8bd4273804e00bc636425b9aa63bd41f98ec48463134c43a421d829612c43f341f582e22e5a0a5c4d30bbe3ea45fe41458ce2134c29d880d0fc21d4c3b585bb046104e6582855f0dbe3d5209acc8312ca25cc9118441094d043e48f896f043a043c7a58a57026a28d41568dc6826b247c1dc8a691e96295c61c87851e7a04e409a81450f161fcc3c387fd0c2640dc536855f0296142c2cf414b8cda190c53085d308fd04d60d68133026a28d45328e891b3a07cc510857f04b505167a58a5702720ee45348c390f161fcc3c387fd0eb61e243de87330dce247c0e981f5089e052c2fc8e6f029228d4086829103da09cc0a2885901520ac4536855f1f9e092c0b982290cf610bc53342b1877229a448f81d1056107d661c87851e7a1e3439f87890e66074c2258a6102262d7c1568a351d1236740f98205144215fc12d81a902f6169423b8a6d1ee64a5a0a5ca65089e052c2ab855f1e8229b20a5c14b08621ad48df414b86b6167a09ccf4b14ae247c4dd82b7027201ac6624139877229a45c285151ca1043e847891f12de074c10e83b914d2295c4f3830318721e2439987bd0eee0ac451a8133055a07d41098e6f0296044c0878a611ba2112c53281391fde15fc1ad833683eb247c51a82ad03e90ac67b08f630ca6194451f89bb056e01ac5ba884503e604c432541f5923e28d44dd81d3077229a4938878b0fe61e243a8806b0a2a2bdc5ba81f514ba07cc82d8a20843b0b6c7a5876483eb0ac40fa821c89670f8c43989ee868300dc8668d4f170a352c267917f1a8a16e41a0840d1a920f8c10f8d3503ce13cc2598d4d07120e746a18d0b0012150469b805902162f22259c4b306fe350a43ac0f50b7645c2427c147022920c689580368db316bc36c426989aa3c8206bc0d704d120761878fc68f7f13744be46d793d22072220c6cf08811a561978e9a80b30ee402c4187830e1a8c57142b3856610a2344d28f0dad04e609c90a882cb003c0b245f583da2f8a228c30f1171017602e8fa4885f005459841699fea05a2182c37911950bce1dc80591dee3e5c2bc429b89920dd48b3425d95962e520e2c86520090516309886081a7149c5e3405981a6138c8cc8059217a074434a86890a92421c8728145123639348ef405981a60e5427191990706071472d85490732439402c825d110208e212ec03700de01c41df80ef1eea3d445c2864324ee195c433914b245647cc42791df163e132410f82870a1238d421f90f281a7138c02c825d23323d442a49277038a081c0da81b7053608ec8098c831bbe006c13c865710620ed41c8839509923a8c9538f3519a21144069842e8537152402c864723323254872829b04020ed41c89047258e49ca12ed0e500b2138c8cc8c9505ee2d4c00a8391060a3a92103c39901e101661038bf10f7e00dc2fa909300b209741c88b85073219940658313038a15241da89530aee0e54820861910ea11546d182f3086e1d946f08d171bb64c846f54881806e087c14d4875862615241008c8b258e004c22b845507963aba40bc5171ba91efe1c885f500b22f54349c3b51f0117d65f8829b00b10bce07780cb062608cc43387132222477c08184a92651093e208922680b32fc480982f7049e0bcc2bb8549047642640e285f52026024c00d90e51bbe125c22a886904f2132410f8455170a467c02c91de85e7404c2fa81c50cae0bca127d0130cae17d40e2824f05e70bdc751424fa0260bdc6ef8287038a17d4103907b21ca320c2a491dd20260bcc349839118e606dc127845508ae109c71a843305f1093e22a84571072142c26c904b1106093c1ff8e3512a91a4e80985490476024c8e5461995fa1e4422a45f5a42a439447386930a921b3c30c85f4840f2fc41038f792025081e5f887bf0602032c5f881df038a15247ba849726c6081c13347bf89322fc20e2cbf109c215240e285eb0991071627084bf0d1a1a0428286dd038a0a24743474d844e191a36ec0cb247117d62bb884b1e5910be50088fb13ea2754506842f140d13b626f8ec888fb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23561fb88b787ea0e5460948458f76135c30447bb893e0e5497092f118251e8e0b992ea8eef0fdc30446a1893e1bdc1f88ec08c134b843d18c4c8903127c240459187e20fdc5a84269a2663ba4134455ba582438498184db16fa23c2295c1cb1ba10c7e6d3808686332dcc8d5819c859312542478f87089d0a7626d86390a550a661df808683ff475c17041318a160b82053c0a7138e0ee4550895503fe04c415b892e83ff076c497413192aa49c43c587f315ee0ed454540a792aa289c09880a683fb365c099c5510c6104c60998131077207f410081ff21d6480a0ffc4db0a5218e46e841fd87724d9c11387cf1ba1053687592a6826704c48648b8501964e0447640a7944e25540a680a7062a20e41dc8131141621e443b892f1542376418c8dd10f12117c22b844f0eee410c52381330af61eec801413382663f449b3805903e6375c14c829d09a6156c86385bb0c123c9a098c82d12bd033e4ef82ad11f5029e06781df029a032c05381fd04c20b248b281311ede017c416895f108a24ba0fec0cb043e447a053c0cf029a032c0fe81ff014d07f60659165243e2dac6ee8f6f21962e146ed83571bcd033e065815d03fa07fc17a80cf063d07f617a93670b1a164445b414d862a0b6c0a693670d4216442c687b503fa22de0ae84a483fb0c54805414d85b6032c0f9820103fa07fc0a680a7916e029c10f8f6e916f077c86a88b6863f077c86a8c6105220404010414d829a0ba4505414d862a1ed44b2865705b60ee44c388d512c61b9c0ed82ad063e05343c48059046a1ddc73b90ad1311259618a915905d225b2350c0cb26ce098402c86a092c33c3c361495f9d6624ba4aaca75049a289a498c5eb023124b636a8e61111918ae100862a9143134c53e41d7993e37541ad8dca83ab255c0eb81d5114105166a786271a9504d60a281348bc305142f0491d828a2c7a48dc145234d0b460a282d08f8305143e0490f828a308a23ec14508f9242e0a2892c921305144bf4211828a0842483c1451afd23c60a28bd291d30514637425f828a097a473c14517d9110e0a2844291cb051482345bf828a16fa2edc1450bb5238e0a28e988167051405942cd828a0b32470c1451e090d860a2836091af051475048d3828a2d82467c14518cd232e0a28b88917305146434183828a060a02ec14500b90ace0a282b2916f0514487488f828a3e92441c145137104060a281009103051480c484d828a259a2a7c1450a9d211e0a28da290430514888481f828a477a40ac1451e5920460a28bd08d2f051434b480d828a3552401c1451cf91f9e0a2904a8fbf051477647d3828a34ba361c1450d8519f60a2867c8f7b051440841c9828a07223dcc1451cad1e060a28acc89ff051427f4737828a1cda318c1450c611df60a28ac88ef705145544753828a26523a8c14513051d0e0a289648dfb05143a146d3828a23a22e3c1450b8d1b460a288d68d9b051446946c5828a213235ac14510291a8e0a287b8820f0514083467b828a2082335c1450da1199e0a28f6a8acf05142b344a9828a12a2253c145094d073e0a281ce88f718e41fe8ad0847708ec1008d9688f311e485b847b15390b061f982c08277435c09d463588264042317c1c7116d07660ec90008c574aec91c45ef898a21ac4ab4119828a0462173c2e712d6378a173c95705ce378a085c21f0215169e0ed87d285cf18ac17345a590aa3f422b9ccb1028e3532171c14505c514ee2f585fd099113ce2258f8688e31844423439d855a200a1c5c59d1a210c5e07a8e4a862719bc43a42c9828a172c13382c886230dbc1d8430f87020ec2186c3f90b9d0b86109803705bd0876338821c85bf0b7c90b821b042a35d216fcc85195e085c90b42cf828a136431a862f0a3e2b242f7901885830fc46a7427f859e25ca12ac1d9111e3f02116c22120c507d66588e2d1c62386c1998d4c8397072c238892e839715cc49841c3828e05cc00141bb865e021437e419986fe0ec20a2c145172506560b985a6828b05140cc8b34828b05140ca8bbb1f6e2eba0ccc145032a2eec5c28ad516ba051c0cc8baf210243ac5d583e3136d06661888199061a1b545ae81f3061e072c189807f17322ddc485822d120d06660cc8bc1032a2eec0a286c50da618843208fb7166a2e1410c908121d62b545d98bab07c6009c0a3862d0882134c22c8bbd07122e920ccc195177605140209115175d06560ca8b91051206545c88287166a43c45d58b5d09e605145e084cf0c4e297c1f787ff0e560a045cb8c5316120e6c1c5839d169506560a28195208a0654351850b028a0c3c0dd81c3061a2f049198627051643ac5cb909d1f1106565ae8295028a2cd40cc81951782132c1364199966a2d7410b850b03e906560a290cd175d05165ae830f0376070c188830d173a05145c9819513822c245c886a321da0a5459a8b770a762f041468b97058228cc4ed915f05d20bac4af8a390d3206620fac1f30622089c4718ad4832b026c5c98b5d061e06ec0e18311061a095413f82df05120a345c88195172e07d414a896105ba257a16fcb3501362e4c0a2850b173a2d7418781bb03860c345e092330c4e0fdc1368b9105020654727427f972605142858b5d061e0c441868287051e0a2c5c88bc124662e5c14a8627146e0b745204255828a142c5c98311061a) (ReplayFast.packedGroup 6 0xf4c1ac879f0f5e4b9c1c285411e2230f462c879906da1f245c6848302da486a1e9c223030e00a45e184d721cd0d9e2408bc316a20d9c5ab42238292049c2408bc3163230641e98c12830f052409384811786088c58c8c191826061c1e9d2d7070a301a0c3c22315ca05246098127163206bc5e183f507ce303c59e81871815088e0d78149178614d411183f107d616449798af51882061e8388cff009a012c0c342238a6a06bc0a4822307a600e45a843d38902052462c802f02f61752111c53509022f0c2a9802f06ce2be42408bc3005e0d9c0d786a118be088c5b880310e3a30ac1e986f909151c760d7901e8d4300c45e1802f06ce12041ab901f1855154e29a81af09022f0c350855300722d345ab92e5165a1f145a4879f06ae4b8c5a087bb16891a860d78535170a00e4563455380722d5229acbc3035e05240938481165e2ca456183f1165a4b9424287c5005e1be44938b0307a643ea0d7c1490a6a154c0d786a10e3a049c2408b2f15862e145958bc3165a0d5c87d471d81d62b5a350c127165203ac57a455382922e7c5e185530d420fc45da46a180522f0c242817b06ce17561c28c3686cf135c1b3455389022efa29ac14909022f0c24f810d0a6a009c2a98147173e16441ac84410a822efa2a9c53502922f640138bc3021a164426b8481093e0cf43c987af06b24c7c5f485419786135c19e87990f9205ec9728c41186e309c3dd8c4a8a6b04340a48481178606bc2c8802f090a03ac57c817b070a2baa242cbc309ae049c2408b2f16520d9e3cb92e4835f049c58c80eb15c905ee8c792e28293049c1cb8b0a824f2f0c1b384d3024e05240168f7b067a18243cc87c925ca05ec6188381188105ee5e18367024e052401684d3067a1e643e492e50c1206bc61b817b189506be5e18367024e0524269860907022e9a0bdc7bb07021e8c6134149829205ec0d7837f210230ca0d7c17b0292049c1b38bc3035e30c497387b10f8e4b941c78c36835f0dfc0bdc14917860d9c60381af0292301c0938367178605ec60992e50f8a1f2437c87e521fe2dfc242836f0a03128c54683c91515121604b8553093e45ec7dc83b51806230c1e98b63126e249c0338ae482f705240bd41af98162cb42804149824e2f0c1b38b9f094644cc3d387c925ca1ecc9738149071e42046204149871e128c89987a70f924b94625412797860f8c242812702924bcc8758c128293049c1b38149178505ee1c08c06829305241c78c0e8293134c25183f7169a05ec1c08c331dd619c40a4417b848e05261458bf8824f132c5cf814902f62f0c1b384d3005a3dec1fb85350baa06bc0938b36835f06bc6108b490a821264251849f07020ed42468c311186264c04e8eea8a8306bc24f8ab706b2123c1da854115dd17562518381086630c45a48eeb048e0a2c5fb4535893e1284557848d154d0f4e25184a11155049e0bd83e3089e10dc093803d206106be251849f26262a5a093c0ff030606bc0938c64835f128c24f848f151d05ee2428bb48293132c24283e317860d9c04d84810baa05246098591005a3dec62080ff18260e843dd8c27093e05ec1b783ab156a1d4c1ab863b18ad05ee3dd8c270946127c5468a95151e0f4c1ac835706ea2bd462b8a3f006d05265e183670ce212141f184a3093e06ac0d281af0d5e115c29a892b151e123c4c0811302f61cec39c87330f0e052403388bb211e0c74538453597860d9c24286710d721acc24f83b5076614d42478ab30272285229ac6710a6a1c7408986a10e62019c45147318abe0274462471d92ae157c4cb46a1835606940d781b102921cc439a87390e3a05ec0ec88988a6b1ae43598939027223fa242c3e317860fc41f383f50a6a12148758c0a8a6b0fc41f190eb181d12161b38bc308ee026c24290eb0902300c3dd83a0890b19bc23b809b0946127c8758b3d0a6a12143e287c90df21e7c3f290ff16fe1a848998c068d4303fc3508ae519fe025c1458287006e3b5c5ef821f03de307413346a1808e128c250835b0692305c27a8b6309da16ac2d9805c86cf12043508c1909960d9a3bbc0850946127c96c884486cf12043508c1906fe30f4274808509021a8460c8bc30946127c1b387a70f661f249738c4525ea2d5c422838f18b11a862408c511786135c24086a118561ddc62284330f7630f430483e3089d1eee21983a915191dde2408bc309ae0fac30492e7187a1ecc1c087990dee3162350c48106ae317c1ac8b8515f114061c08c12880b10442e388cb080a10d423284a689030e445cf86a109020e0c5e184d70eee18241f183eb07e20e542c88c410f46309c6148433097e0d4c2808ee28f470d5c1ac8c57170a2bd23bbc39916151a86240839107322f0c1ca8c0f09ae4bcc3048b248a6b05dc1458bee890312041c8838307322f0c5908c07168a14d41ca8c368a6b1a84339828b17e912061c8838307322f0c24f85350902301c1fb87a289032f0c1cc8383072214d424084cf0eee22dc24084cf0a6a1ddc3dd4845893e4b7229ac4a3093e2c6459083f7072a3c4459487930f321dac3cf87c906da0d9c1b28483160e01fc29a8175047a2c5415f82c71fd22c3a240c8d5108a2c645908b2b09b216bc1ca8f1116521e4c3cc879f0f920db42408b070cca4662422c8d5093e211460387a3872a3c4461b87a30f31)) (q (ReplayFast.packedGroup 6 0x34a20cac5571e0231a40d58cf918fa325c269866f005606520d5c53908b20f041e18f18834b10e4219842b10e21bf470b8dbf1c5635cc6498dd2830f13ec1d98fed258e444c2d585b30aae0ecc7be800d02e20e8426e86350ede0f8c27d93150872129c442884b09de10cc2158f7d002e005495c92c70aae27a456586fd030e286c7068e6b0cde473c36a8e6c830f4d847048d6f1b9a324c6dc417b914e019c482417186fe4cc49ac8022829713ec5ac931482270ff40a540d781ae044a0afcfc30411035e06b839901ae2efc0d78385166e2e9c017817b072e0fcc5da411382262e7a0acc90b0d02159a0a4c85b09b64abc0c384c8824f08847ca41138726035e24f80d702b2264c2518a8f02920ed4461809d1429035e1b38149024e174c35984a3035606940d886af01ae11dc1c08395091212340898ff303c20d945458aa502be29841da83b302e222f455086791036204c40c871f0ef21fcc16282291f32289c799835d01c10d960d78b3703c2044c1b38149024e05c41f6828d17ed078608980d7091a12241ca838102b205241b3802d094612844c78981130a266c1ea83b3132e157c1e9836507da30c2089c0d7091a12241ca838102b2049c25184a1077a044c4c78981130a266c1ea83b3132e078423d836c8227049c06b848d09120e541c0847702920d9c01685d30d721acc35781130a022a941d98aa102be05c433c88190fe60ddc0bd860909a2166a1bbc127051a2fd20afc1af02920d9c0168b4502f62d5a089c0d708ca119c09385c3091a12240ac81af0226139c146930f0c0634f49a692188227128c089892b029205c406b8465024e170c2468489024e139c146860310be18c45fc40d781ae0ee40ac814909460ecc4c088bb013a280a06bc15906ce0cec093839d02be3f6c1b783b5074213844268f4d20c211b40e08b530b86217c1d8817701ae0f2421e8f4911021bc44b5830307b1035e35981ab0942299497788c11556035c7ab8a2a82ef1384346856f09fe13220afc39d02b205242518981125605dc1c1837702be09141f285010cba2de20bbc4a302b22604495817706ce0cec09385d30d6606ac35783a107b2213434d846d152e1d0428043e5835e044c59b439d873a128c858439d82b20d9c19d812709420e741dd836f074213844ab8a11109a05dc23683d90b860f2434d919d0af21844378877c87b306bc1b3833b02922fd469e8b3b0eee2fea0bbc1af029205c40bb8b50873b05641b3833b0d72128c5018a1713f2228c7ed836f0eca0e842ab8ab082bf06bc0a48b5702e631620acc127073a0ecc0ac84e107060e541ec815f1e990f660938159035e0e540ce869b05b6155c1ce83b30ba61ae4359849f0d5e2acc55b867710321fcc5828a1482b30e741d9816d06ce0cec093849f094205641c0848f093212545538ab3156e2a741e983ed03c216fc1b68c5f260a0d5c2198c2a86db05241b3802d0abe0d9461d8c3106da307a0f0c14906ce00b462881e118650f4e0d7814906ce00b45a28b5703c3157c1b24159873a0ed41d981af06ce0cec24f86af16e60e841d4836f07a62acc461815925562e5455a8a4b0a264bfa0acc49f073a0dbc1d98ab307a60ea41d581af16e6049c2e986b90d6e1abc0f0815907b22ad428990830c510f66308863708961dec22441e1893e0e741da88c3035e1abc0cb81e1126e29fc7e99049156a13cc52543d5835e0d9c19d812716ae4c141ea8c51029616fc615835718bd0e761ce849f09462a3c0af8a8d035e0d9c19d81270ba61adc0d28381033a065c16d892b03c229c41ec83c90842112c54a82bb22590f66251849f151e06bc1ce8381033a2a341b3812715160f645a883e516922d341ea814b16820c041b685bf16a90f662518a8b093e2a3c0d7819d151a0d9c09383f307da310462583d502960c0461385bf06da315a1cec49f09462a3c0af8a8d035e0d9c19d81270ba61acc0d28491152e123c1d0819d032e155c16d892b03c24c5c538839d14890f4e24f84a1151a0dbc553436d86ae0d9e0a48b9f06fe049c822836715da2d321b3c127071e132c020863518661ddc6254365a5c23c2487b42238b86217a0d7c28f024d05260938149051e2bfa0a4c1270946127c0a483e3035e2c640178223165e0e0c5908b2507fa2c8c96d87b10f661e943cc836509560cf2111c1af163200bc0a483e3024e1fd43c987af25b62c8c1fe8b24835f05241f18127080e2c8c96d87b10f4a0dfc59092e307222cba0a4c127164a05249888b2a8293052458e81af06ae2c620d7c12721920d6c561414982922b0c1ae90eb1631052659281491652049c25090c916320fcc77287930f5e4b6c5918433153505260a4838f163105260a4812707da2c8c59285c3035e2cac26d85bf0c721a0c347844d0d6a10d439b41af824e0d741ab8ac3163a4a3c21983d90c6211320c3c5450acd05261c78b19005e0e04590839502f62cba093c1270292061c0d7838f165106be0938187035e2bfc2408b2f02922f0c1fa92d706fe2c820d7c187024e06bc5918481165e05245e1838f165a2ca20d7c149081243ac0a44187872605260938bc3029206bc0c382231632304c1fa80391679088e0c381af0292049c5e183f10b2200e459441878292088c0c38029090a06bc01c81490446061c0148485035e12045e1849f06ce) (ReplayFast.packedGroup 6 0x1ed415f8de5050243020f4c6cf0d820ee48d6909b03a207b402380e5070a106c1f3857b01620e5c054886113ca20e404d8b850a160ee40f4824904c208cc128855f146227dc542426193e625da124c1e9013609848b282291fb2092411991e9011908ce3ad87ef0eba1e2c5828fd5150907a650b83e907ca3f648b24047876a1b3c36084f70772137c14291ad04260744440841b170a456c0f6900507ce1b2406c823302da077c89180b31ede242433e85cb07562164145869501e6428c0238c991e02433c0a38ff10e1601b2023d0a301b2282c5a38ded194634646c3804703d10f161ac8d4084671b3c36084f70772137c29482850c8246b484d81d111022e14802841b07ce1b242bd850b046616542a6909710d60f1450b42338d82426c0e881ed22b640142c680cb04c2215411984a5243e48647c588cc84671b24367828113ce17441198f45150e0f44010441d81da02bc05484a90041106e1dc84ec87d339ac046428587ce2e141dc87cf24920fa420d85f9050a03b407280b10bb5106e1f483b90d82426c5c292490f9e0f9c2f9828501620ce41828419851a378a142c5f90be6162c2a685430a961b0484d86c90d9e40148ad83a10832126c23a841b050a4d7c14682e6850b0a1456c441b854a09741ee4419851a2422200c0b101650fa61dc924909ee365a1f3c3b907ce4c0492343e787220dfc26e86cf0d820ee49238b850c820e3c5608393200a423c7db8fa10d920ed41f388552102174414082792432359a1f3c6cf0d820ee49238b850c820e3c5608393211e40147db8fa109ee16542a686c9212e17ba1f2c9f913ee275a1e2c957107227e447f877f0eca0cdc15689e50e7a278a1cdc69706c90e1e5b991a105910d1e1c38367068d0e1e1b3839916d90d9e0049062868f0e6458d86ef230a16d2194c63f1316184c8eb42a18dfa0a420d8c04b0761047e00483b903620062024d2c7003100267298009009216bc8078b8521d6106c20e811f07720a2c13bc901195617240bd4171851a09da08bcf7f051a38d2024c0091a8e403c5c290eb07c60ce40248419080e387c70a839301ee32ac0138d2102e6045c3918329220501260048d47201e2e1465582211ae2374419c90eb0b5e388c71280491c3e0d9c337893c80930f8c1cd8387080234847058e15065e02144b84009a01e002411285230a4e1474150838f0b6616ac1c9837f02e20d1c7db90eb0442104c0248d491c1a348c6b98e171c563804013850e809331fc6388cef1a0633d4646804919d50a8600485af071e38a208ec147023500261f28009023a16bc23b85d3023e148c293851d0b6616ac1bf83b3068e245c1508dcf028e11548b485ad239e0aba150c5272382002407b83e50b720a8408e802707ea0f143db872d00ce046a1a3c3fb093a0fa2004c4770a461474210839308ce0f8c2d7847707ca174c08f8fb70a46149c28e837f0766245c6a28d4d1a16350c2dc81710cde134c29c8459001235041a38a9087cb3edc1f283e71a9d0f96233811d07c6104c1fd837f072608840138d291c3a384c6ec8d7902e60cc407b8085028e079c0228b32823b0e4c7db82250b5e04746408c7506fe33c48408b4319ed04761f3822518d204748408ca8823b3edc63c8fb707ca03dc01581731686047439587ff089219bc450444986fe33ca1f3c41308cd0a8622484771f6e148c29385af0a3a142c87582210826047c1dc88c708d611dc1c9837f122e0f9c45a8899033a2dcc16d828112420a843c788ac88d711dc1dc91cf06fe245c1f3889888cf149c22b444988ee148c28e842187f61dbc00885b30b560fa602e888f0ea62d3c21a846a87cf4a8446443e587ce0fa46a7437586ea245a1eac22507a90f660188f15030a03a4335889500410f56866863909b627821e9cdd31b92375c6d88dcf1a76371c26a80f920c90f266da8df11ad61db46f643c38c721f3c99f935511d10eae1d58f3884bf1a04346825f119d0b0601188e68337066c16086990d360a3c48941a3835e072c6e981a31b9a12bc6e740d781562182040c0d701010f0606b8ef28613035c18443bd81ae1aea1cec6910d0a129a1bbcfd313f10db60d18d3b1b92374c1f989ea85831264180903303360b041478289272a0a92160c19b1ea617cc15791951ba1096e2f585fd10bd066e24c92cd0602244c9668301033506c602882268337125c1df819b1ea606c41cc8ed70ade15dc1c183b104b642941cc8edb025621b4160419b83360eec0d886eb06ce482c8b043678b5e047a1b2c6e9129d0c7e27180128583115c1c8899d0a55096e2b7857509f62392127cf831df1078647c88528363078409580370c8e06c49a3831f08ad06c60d8830126563b1a0f0c1b106023b1a0d8c3011f6a35420cdc0b1033506be65b915d2505066e18081df09323b5c0cd83d71edd042e08592748357354c12d82c11aad06560c9824e830f115482a417182e2061c0ca8b85034b403c26f8e58832b14e427d85ab0b66155c2cb84dd1f6e0e4c5b283b31efa4c5496392b9001a005400b842b086610e431a876f094e13bc1f1901d034a06540d781b108b2430c0d587a726c232643d9931e8363021429c81b10e1e1c5c3cf87e906d6362c87f8f0c8363362c012824521b605cc6a241af8b2e347c29c855708b20f0c3f081af26c2134c2b041af8aca))) (q (q (ReplayFast.packedGroup 6 0x4be1c990eb1bc60fec206841506fe359a07ed1e90a262b1207dc537025e03f407d881e86ab219485a421787aa3d3a0fdc6370d1e3992002c76b0e960a5410b8355000a07ea0d8c05103610d361dd837307610666632819880ab0fe461484bf2342434c02a88b883d310440f441698866455482b90ef069a0a041bd8168886313ec8d0438989be0b2e27d847082b30f8c9468f93105104662f5868d07221a042bb856f10be132408c881502b216042ff844d24e504260848290853310e421984270bfe138437a8880831317c414c4181830206240e7427f897a12dc238427985961d42059c63b057e3edc1c8838f07261374875804103e22e142768279008e02cc84d93670ea2106c18189730bdd09e61c7837f09ba420402081f10a3e245c87583e3057e13b45c2863b0c7218847db839107260eec82d82790ea2106c4b9894704fe0a04218816d1ed243cc1378c991e024d845d681470712134c1228fa71b0110c6879843119323c049b08bad028e134c8b4862d1c2d10c67358adf11fd09fe8fc827f052109e6218885f0b160a0413c823923f217ba247c751091b1ad4238448b921a27dc49c43899f6e0fec2068d0b1a3e348c2dc80f7170a34546348147004e046c220872b08b21ffc68e88250712349a0cbd0d5032d12160ef8c908903213434686d102ed11ee9518a2288f325644d5447592962512238c52f001214a213bc2bf0a622e1426e80090a5213ec923846b07260dfc1c7847104ee496c67d819c88e30c844ba83ba84ef0e3c004933f07221a9c26e852926aa491c2358393008209dc00483910d4e13f41c984dd1f6e1bd414886b504fe3684315427f84fe17ba235c39309ba0ee45c2915b0a6214a499f935509fa13ec27c8d7d0dba2a1c1c8838f008243ac1bf83b5016619a4962846b0d4e4c341578d110cc62762235c28b08d60bf484d912108cd11ae1578dd088cf0ce48b48e1e8547398c1514431a0760fec93c4231804e08c220dd02b0ea10fd63a5876b16f641da107c883041d0fa63d58ca087a30f441f3c009077241521e8c6ef1f5a15b436c424f849e37641c7839306fe34546e68d3b185a374c1decb431b9d093e1c785d307260e4469d824f1a2234546e98dd7050200ac1fa866f02e6134c6238db0849f0dfc1c98391049e0e3c87990811ce5093e1c78dd909a60e4c69d8d151ba6373401581730cde093a1d5c5990ed20ef21b0c28d1a9d0c6627d83119d5200247e442dfa1ae238a152c2f7181909067ad8e58841b0a949a68213006e0b7c106908905e246b4109803705be137c3788f370372426c1dd82410a590a961099109042600dc323832703724d3417886f1054a0994188828d13161f4c006801514850c4695b8751002a4b0a152d34d05e2084c76f8f470de228240d2424189f61ad41888f58841b084c10641a5a1360eea0c8ce89040a064200cc019239e0d848f340d78e3e076200cc1a502de0eac15283e7105a0ee400c8431217210845b380d7107609141e88237001e01d40b783ab054a006421880d721720904149816d07d2051418c838f1d16189c6f3841b08930fdc6fb40d782de10c41d581a5217207b406b44318732090415284311bd605bc7178019034a0eac1f3882d2026413414983b902da20ec0f681ef07d20a040a289b51b8a00ac49380f51966051c08a87230ed64b541ad8e1d0e5e381a218c1a502de0eac15283e7105a404c120801905260ee40b686271bce0e6441d81ed03de0fa414081451b8226d401580f5135a249c3b88caf0e56213a20dccaf0502009c2188dc084830a940b78019034a0eac1f3882d08360f44121824110760e64210ce310c4e38b220dd01321ae20ec89e82470c4e38c200cc3e706c2473c0cd801911ea0b7452c4019834a05bc1d58361077207b41f4841b05023c5c0948455003201d48298ed0883706941b083ab083645bc0f680ab2059106e69e8361034a0eac7dd916f0c3a493c650814712750fa61b083ab02560a1c1458f1708a6378a1f3c3ab02de0f9c83e91fa87cf05741d581a505ea47ec9a98545040a12921e8cd8f0c4e364a1d5d1cf06c20aba152c361239e0abc14782a502de42e430d86171ccd0b7617582dd057629ba152c1a5051207b414682a5109202ac7dd43878bda1804428436182de0d8425f84c3097230d21b0c361073205bc3778387072a12f425a8f7f17ad0e1e733836182de461a1a3c507199509d61c88022834b069401b820d9eb6008a105c0371995069601b8f5b02de0ecc7c0416f801205bc01b82bf034905be0048037057e008c27e83b920aa18cc1058521001200dc15f8023041a214413a816e841b002401b82bf004613f41a3820d001a3d0a1a3c3b9001200dc15f802309fa14843778853110a4154319819b070e0d841328347050230121c3c0090772415431984c70dde214c1d58037057e008c27e933d011209942a88b01070d082e1058a09218a4afc17184c720e50eae004932a857f00247ad4285a6922022130ce711379080e10282a28253080c09f40ad83be40d4056819d0252056a12cc15104560962128d02b1ecd06860d08750849315dc2b78960846701647e841e98096013445c404789ee1b043678b8507720f9c14281d1008e039426f8529213619040f483ad1f1649147a291a1223e0e5c00b842b08e23e3c414880308f2) (ReplayFast.packedGroup 6 0x15b43be93770039004e1c880130de61bb436086bf01e6138c103839503f6044a103c0f30722004c37686f3250e44343a684e323321b049868321036a06e41cc83bb1f7e2dbc104905300b63ffc3af41fb851a3172089d287221a1d348cc8113261a42440f182070382071c8d586cc82274a1c886874d2332044c14582870642057c25241139e9206ac19c892e81e70e4437880139e6e06e40da909b0646138c0098015097a130c2a385430ada1df41ca8b6f0c222d3c3078017051a0f8414583390849004e79b81b92136138c07984bd0986150c2b6827f0efa004c5b7874d00b60d4c21e8c7681e7138c9cd85af0766008c9638ce4802b03cc294801481e71bc41fa40158de20732003c2370e5a000c1fb802f03ee001c6e28015022a03cc1f6852d043e044c71e81fb171e15020fdccbb06760d7472080230539044e017872d03ee14b400183e307da04540798015000e0fdc6e2821f26da119488b85c3051a044c65e81fb05820d7472242c189fa156c78b856883f732f4273833b06ba39140fd82c1260507ee90885668227139c9b68465222e170c08981fb086a129c428829d0a89087e7218cbf1c7e044c1ac8e38800f0a243968003000e043480440078e5a000c086833b13de08dc00a802f0e5a0454003800307c614b438b83dd0866087c19d90631995087e1fb83191c620a0410f4319872a38aa11bc015006d087e6f58d29048e408200ac02f0e5a000c1fb81f7021a0cec18c852f002a37144f783f707c60f742198ce6802b14bc29a8319005e1cb408a80f300060fb41f1852d03ee0a246dd828d26da0a2498380151b664db49838d81043e066c4ab82431b7e1a646e1421f89ce39949a688f4802b445c21a84e7006a087c2e18e9302264db48809223046e25cc46b801503f63a5a297c02f0e5a000c0fb852e8a6b0c64017872d00060fdc0fb833b0a6e33b42a5835d0a69152e1448e448a6f1cb4001802f03ee045418c853701e60fb41448541022615162a28cb9198115161ac835d1c75150665d835d1c8114de1f683f707c604346e285371aba0d7467c453786760f742198a7686330894017872d03ee14b400183f7001214bc110853706b20fdc086833b0632371470384df086213ec5c5816913dd0c6618c83c3051238e229bccb307860a2465f4535851232f2297c33b021a4eac94a452d87e6000a295c59d1ba114a62948009250e44342f381488a530024167890a8a4f0e141d843678cf60d9a0f4c1e920e1148e06789f48a3b27e460a8a1a853b103c26d88e705390fa601b83e88a1f2d0c70c45018de23b4a27fcbcf0cd113e603a81b1077513ce64192350361073e0e781071eed0a7631c837d053912a627c910c88c715fc8df4449877e0e545f9420585ea4d4c13891fb040a3b5432f8ce8886f24fc959890287eb1e4432243d3982a46dc23143a9a49e00da1cfc81f086e113a1c6cd0b1a520fdc68c43879c5e11246a543678d8a435216bc3a90741072649b82ad1495070e3ff872b0385068e1238e9e831b4c3c90c418581ea0a541fa40b58cde4b22045c5cf052100c61b3803b077200c41c9818500fa02d40458399095241f498d909705ae486478a9174830b05b41dc838507260d9c01c859707320e5c00c8dc91b9a375c69d8dd3005e39ec29c8e4b0b8a03d46ec82891b6102ae6fb8d3f1bf635ac1368db480630e4c1dc85a9015600c40cd81850b1246d42c1858506ce00e41488397251a17240c69057084e00648b98a0e831b07bc00c8c2e815700c40c290270b1246d42c185850d921b3c01d83b90072139c96582891b2e21441c385c301560e5c00c83d2815742141c6913901560e7c43081a280630d9c1dc917900623ca20c2c4f3031a161c2c28367077200ec0c281c907b2332a279c367077245e41c983d91e5112a61b3907d0dd63fdc254828d072e2b02120c4df0481098e1dd905b04c512ae3b1845688830ee491d8c94885f13cc5ca4413856e2dd2007c00f085d040e081844086f7104c9884189838206220b5c1c702d50d861458360842313641084375806e23ba18ac31522390b361fb8e68847f1ba43434189836a0b320b5c1b711c1015e145850120e20a1c1478037044a07bc11f837b19fe01440f48ee31cb6015c0c484fe80af012c0288017002a4a1c2bc84ab0a8e0dd402b816b228a19aa27fc28f006e08940f7911b09fe30921bdd11b006e4d2c004823f19fe084c0f7828f050e21748388f151df6047c2ba85b103ca19ac1bd86c705a648646e38de11bba36cc3b68d68847f41c4147803700a20054095819b0066115c227913713a608fc0f7928712a225247c945019e2a042c83c44ff8d7e115c1ff927b20e113de7888f5d25d113be3f38ecb121e18cc423405d87fa0172265c83b1a29110621f8f8d25590fbe1f7844084ab1ac48df41ad80ce4edc0d68254896f01ac44944af90aa4232018c031077223f20f6c1ed006a191a255d2872332196a254c399245112960dc8b6e89471ba46d384a6833306641dd42599e7a1de412c44a185e24a2224fc4551ba103a600a800d01d241bc0c2866a893b03d480d44998c2a0a348678615051612641c8828102c112661ca90ce85a31ba41684497810e44dc9a244918be2124c1b2444d8be621021eac6e50dc627ea17fc823004231941a582ff07610dee57488d702d5)) (q (ReplayFast.packedGroup 6 0x39c075803700e201bc00e80a900b20ed494a891b03064d240c992731bc6454c081825d0e1a091c6e886430da9055601b83b500e203ac07380ef170a45044a987bd1a4102a61da8059074202a404b917b08d21972054c3b50742025c8bd8021020e2e8204acd151ba605cc3ab401d82aa00740aa8095006e01c407580e701de066c2ff90892022246c144815702b6058c2298f17051a3e5c43580a882c7056c0ab80ef033600dc03880e70bfe246c0758155051a21ac0b8415b82ae02540aa81d1211203ac144869d0d061a3c4358a9f070217f415185550daa205458b8dd082af02540aa85eb0bfa00dc07580710bfe40445c2806f153e1b7464183a10d061a3c1da84570fbe49ca0aac28901de05540cd803700e2039c2ff891b0d3601640378edd21120e542708391012a03ac54f89b5022e1854054415580b2138404a803700de01c407583b9153e0a24147828d072a0bcc7a489b519364c3471a92191b8d025601b807101d6039c07783b90be617dc2f3908f0bf2055c04a855700b216941da83950706087c48d8a9f05120a3422092810f521314318912912b902562f9801d851a00740aa83b5006e01bc07380ef06a20254408415582c6007422b85f7226e113c01b80eb02ae01bc03880e701de20840aa815b0742246c0c6415588ae18dc89b844f006e01bc03880eb01de2e1454f828f10fa126c34488d6803b00dc075930d076a058c0ab806f00e2039c0778b85003a17dc2f38f6702aa21ac54f8289051e1b743d4925f10fa24741d0849b22ee073c21f927282ab055c5c28dd124e60ed47f68acb02aa148a00ec037076a058c0ab806f170a0df400e416382ce058a0c6c0970bdd059e146883101d64c342fc840f082e1154262935d0716255a0b1c28d10624c344f28de282af03bc0ab828d0641055e146803700e21394866876f01d601bc1c780ef208a32442fc812f12f6486454f93530a5502561da91530a0606fc04a90cd185a111204ac503076a454c0df803701d60714028807102c6055c25e8095096a0ee474041578936100c207844482ab0ed425e803700e203ac077805107720f8c8089287051e0a3443e815502c63e420aac03700e20f8c25f8b85096a180c14780ef01d60144146887d211e039c1da88111ece06346f141378dd20c8a086c27f0471038625b89cc81bb19540b340db8036136c13f90d9080e110a057c25f250d026e94c864d0fde1ff433f408f84fe194c2b3405d811e422a00dc01b01360a340578529001201741e1837b0c720c4422b841709fa09fc8fc82630bdd006e06d801b015e002475d863900ba136c8fa827f07760ec40e38eaf08a9036e05780091d760dec1c28d191a360894468401b8b8618e41fe84db1cca02bc0048ebb0a52017413f91f50786203406d80dd0b9e4db42058be50036067411e85ee81bb0eec1b78cc71801036e02e863907fa136c73280db23864db206dc19b0d9502be1bd82170c72136c72c405d877218e402e853081531b541b6405d970a18e4188805d015e02a40728b8080bb0ee431c83c309b647d413f85291d762e148ad900515da0a34147828907424c345278455232a1bd402e8eae8177184c77840b98926268c34b40a380123952031c5af0b561bac00488f903c206841e88b850ace1a7c778838f0045002e031819b0015018e005816d01b6298455080bf14ea1b9c45e81dd154a402c32687450f1a1e1c38f87ad0ffa24bc03181a9034e055c0aa8a9d0172174c33f867909061f347f580e10e2e009405140b9983602e47ef8bff06c63f2c54540b98cb2262c51f882f138d018e06d8a61154a02fc805864d14ea22f43a287850ef20b141148aa114160c642af8a270eaa3e64545400b817e29d455080db14c222f44c28fd70f0e1ff43c287790f1a1c7c39f81512486077443b8879026e2a943269015058609ac03180b902f2043407a82910ba619fc2eb8559001502e65248a0a80c702fc06d81370605002e3738feb18b6037405c80bb045e018c0054137817e29d455080db14c222f44c2815124861b9c2f98a0b149209ec9a78477151604dc3ec855709461d642c98a26826f2a84324813720fe41a451340db9416036c55088bd017e29d4373892f00ce3f844c282052092291a06dcaa1017e29d437388bd03ba271c41980db144e2a2c82d81f3082624ba05fc0bf14c20bc49a640bf925e22f41aa8a271416019c83a8a491542037438c8779130a06c405f9089154902fe05f901520d22a2a1aad075130a22f45509089154a02f42bf905d14150c8e81d864124ba128c48c4319917a3d5c50542fb8be6195c17b920f17c10b9637485f3089a058490742c1a322215214ec3d308c2116480642379f5e280a10fc0b100de01c41eb80e706aa12143518c4e840f0d5c6fe41fb8abe15ca0dbc93b05f60bc412689991d5628643278a2e83630b9485741ab89ba0b2a0b0c6530ca228fc4c540f39ff20c0a00acb851d49004e84480f3002a0ecc859801301e6005427191fd0af2151c0d883b526c903ce07990b28227217c5b740f3a50e1bcc2d784b5072242540db801307723bec2c28bb126960e5425e93a11afa1bf41468a9f051638940d58d4702c2388487a8d70802b42cc1c88015221a004c7f69272803b0d449394015802a13842928642802b0c9c0dc908f0de2004c00a85470a86) (ReplayFast.packedGroup 6 0x36c1bf8391076a0ee4847808f09da17e40a283390279051626e92f50296281209ec83907720c1424588f7124a24a2090c00f01d60ed40a183b9008e13b49b340eb801e191a073c0e709ba0e4c00783b909da456c5c540e781ce19b487540e78726003c07384dd04fe024c8ad8e5e81cf0ed4565800f1da1036e1c883b5001e039c06d813d01d604841578acb19f9050e11392c71da1048607580db07260ed400783b903c606940cf915b01e21afc0648143088e2b2c090874c82870e4c007900522b6078c07580db0722234c67e413d801e03ac1c880e701b6190c8228beb1ece0e3c1c9837f200a11cc7d08ec3268a45a2075c4e901d504ae081810703b63ac2083c463144a46fa081c9f9150a288c4138a5682030ee44e689bf11d627140ed929281d7036c0738391001e3b9c8408aed03e9023e28f8365011e1b0a06dc0db01d6039c1c7839306fe0e44007900501de040c08090ea8207115471141019c52137428f8491169e45a42b98fb71c4503be802840119f63e8206dd0eb067e0e4407781ab01b611aa077c44b1c4503ae28580e70772294c96f80eb1d120982075c0eb077227342cf87f10f420ed419d89c513920d141af40eb84263d6a073c3911bad02b623d8a70814b1b9c1ea89fc8143144c28a89ce812713740934083a1c63b8c51d407f8c46189431383c080e316ec0028ace80df1c0444e401d87ee0872007c01d01422e1401b898b2006423c04983b9076a003c1c884a307060e5494380a5043e3fb490c830323c9003e1da801d01422e1401b898b0c86423c049806f00e203ac07380d901de02b40418857159601fc007842f089e0f8c0808c3f24b248646f48d17025e41446ed41019342059416c838102561212056cb85006e0284077801d1316190c847809300de01c4075886b13420a2c7f180ad103d03be248849681070284847826f076a039c049801d170a028480182650c86423c075805f01b212646ea8d151bb2360c6eb808301de1ba450d929d0ce20e3c6e38dc911360a2c259905081df262c7698f2b14e6276433883a6815b12141c08c9b18d6113a052c093006e03ac07380ef10ce207462740a181d6024c07783b5015a028450c8499153e0c8484982810d562a540db8abc8143426c35e9093012600740758b8501b24134265845707c602842898d8f1c5e3754041810108423b848288df7071e105471380a5028904065c28dd5006e024c0378071072a0e0c713821f1d2e040c14f40a1803a2e14826909b0d7a00dc84983b5012601bc03880eb0772285c24c8103269202841c8839507064a1c74b8fed053e218a050c0a126c102b61dc8b8501d6024c05683b5003a04040718acb020641346ff8b951531040e081845482030ee45c280eb012602b400e91e70202132c28991431dc238bc6f3839105160e54140914c82032e140758093076a0ee405682af152a2b2c0808103953e3a22080c45510022ab2056c49915463752054c9f924e2117c50c40a18c4e3b8204fc9a90e85024e049837f071e016400e803700de01c45c290eb013e413432180a1238e108c14586a7015a2b1470f40a1813e0074050809321d60f8c54f837f00b203ac204824f1a4238947118e0b1ae2351c136847f1b7a0a0409740a1970a388204fc09321d60f8c2748a9f06fe0e3c1da8059003a00dc037807101d6039c0778b8501b242040508d0d167e12141a080a9175a133404f8d251c4e263470c409fa1d60f8c278809e815300740758e2b1a52384c5a18e1c813f2eb404f8d0f1a45027e04f8281034604ba04fc627099e48f43ff872b0e2a1f6c6b9826d1b7d024e1da80590452007401b806f00e2084c07580e701de2e1475680a90702055404f8dfb1bf237dc6f78a9f1b9213c46f980a1020237c41fc8092820337b43138d6b03ce021429c832f173616e43a487d70faa1c143d286fb122a07e41b591330a320a5c2bf902508b60eaa04fcb85013e388402c81550206027c00e8b851d5a03bc07380eb006e01c403780a907020404016833d0f2a1bec3cc87eb0f3a1c5c1da801d006e01bc1098b8501b22a7c82684f10a32388c705913b0abe12b2080c01d1c49027e00e8b8501de039c01b8071076a028404f8ce68143254c3de409f970a03bc07380eb006e01c4037801d0152027c1fc8155005a01647568103067a1e643f580a1097618843f182071c3102865c280ef01ce03ac01b807100de0074054809f07f2104402c8155005a3ab4081833d0f261ebc050862108aa10ac0808af1028a34ea080ce190c4e373a050cb8501de039c075803700e201bc00e80a9013e0fe424a805907023bf40aa802d1d5a040c19e87990fd6028422a81010642426c35f91b1027a48f41268e82820311e491e85dd0b6e16e42f082c71bc1028622587c10042040491e409f82aa00b400e8059170a3ab4081833d0f321fac3ce871701de039c075803700e201bc0548477076a0ee406c80a71542115c227913704a6188484787bd104201fc050809f02da20e467384ad0abe0bbc12a8a748207055407780e701d600dc038806f003a02a402c83e30206024c4f7891b21aa06540838143048e3ae2083ce3107d6386a049c03701ce03bc083839f01261c4a0a1c03707c6115c847844f003a01c407380ef170a27bc48d81830876050c13788ec82070f8c0aa8b8501de)))) (q (q (q (ReplayFast.packedGroup 6 0x16494383951af633746808303019a47b2023c9bf124601ac1da8a710afa145454289f912f2279400783b919be341418180470a620b8c324866123da04e2056c0ad261a0b6c84d86bf0db6003c0f18805049a0b7c19380b10772031406380c914d2247c5358a210abe15fc81c8a3501ca456c07882a7016e07cc74740e5877202b400781e3100a093416f80b1064e426c36d80c5261a0b6c06380c914d2157c06c86bf144215fc535891f207228d45b380e5073210740fd40d989320e646eb40c9816202b40f18327049a201400782df261a0b6c84d86db018a031c1dc809b0932360c1cc822b01b2375a04dc64d060e0b6c1dc80c9145a28bc289809b174601fa064c00f0772209c11589391572323c6c682b5028e115452691971a6d031e00783b9133628c449e8abb157a29b42bf842d03a6054411587f70fda323c6c1873f04b2051c7d88178818b0ee450b895713da275c50d857f0c9a0c1c50c8aa3085a0f043f686050c0e1de450889e3254a0b0a056c3b9015a2aec05888390192279450b8a810c161e1c3ad80c50452092a062c0b1107203244f280ad0772285c55d89971502182c3c68783053a2acc3c28779019a0c0c5349017145a20b44f98dc6815b0ed405889e5019220e40738979150a29c449186df0afa16843fb87ed0ff21eb479e80f3018e288c05680c5204a4ecc0f9822914f60aa451e830902a6033453f40f3924602c44f280c90772032c4168a3d20722a0c661803f001e37a469583031c5a388c023841a81cf00fc00786e7020e0c748df878b0af61fcc1198d2b0b3d0336079914e819303341dc83b5016227940648839007e003c0738acb020603bc2af857d133628c4542877f1872142c3c683350f5a0c0c9d991d1155d040e4f2895713ae147450183e50f1a142c3d6833527660c0c8e88a1081cf03341da80b113ca032441c80e712ae275c28e89f911fe278c50183e50f1a1eb4737835b1f5d039e06683b50abe040a066c3b9076a03240588a17145a2aec4cb8a9315023054327878d0f0a29a43d68f3d074a4ecc8128363155608a412291d1106a03345598fd9072e1262064c03f001e20b41da80c901ce480c01f800f008e4d9c9638976820702c401f800f0772266c4f280e701de2aec5428bb70242142c08140c9943603244fc4103811e4a9a064c0b112ae0ee450b83b5105a00fc00782ed019a280c9008bb6818f0ee406380c9025503662af8a2c819b039c13740c988ba0bac8e640c782062a02058c0b1001e3dbc06480c7200a077c09e814301b2065c86a80cd2692100447f833908ae023c7be82c904dd050e0ef800f07323dbc8028395018e03240cb40d9827a077c0b6803f001e02c448482f511c63c04145828d19324d840a381431bf23a4406c414389ee365206cc3b901b2000c1ae87251c5a1c2479284ed1aed04f6058800f1ede032c9a4813d09320ee450b88ff13ae15fc0a1803f001e0be41a183b9142e23fc4fc831b0f1a1eb41da82368287142c8a489f8827b077c007813d05be0bd40588908827b003c8914101807e003c90140eb807e332a04ccb110131023e047800f007e1a4a047d08f011600fc00782e1044e03ac0478399076a040416d890908e903ae4d383b9139a036e2af89d0811f34ac716408b801e17cc3749093011e03ac0458227010e262c22482db01b629cc89b40db8aae0ed40804093935e26fc40589f6811717cc0e8875102c2424c0cd86570caa023c374803f0126022c06d8557076a202c080409383a21d442f983b902c2424c0cd8839007e13bc06d8092825b0ed498a40eb83a20ee407584fd09be11f2075c03f001e0c2c053c44b2231023e10981d10be600fc00783b9011e029c17087510c66137c32b80db1f6a0e54423915b171604b452840db89261d4432a8a291e86004416840a783a217cc1dc84ed0dd20ca41198493047d023e37481d10be6036c22484a70cae195410980872126066c045c8390a160ee404580a71542490c047408b877206f401f815901d6101404540eba65627ba06dc21321261ba40e885f3007e0c0441c80931ec6021c4c58ed305c20a2c30683290fa6094c00b9267014d024e16d803f0772142c3a881bd0caa1a2c0ac80a71542023e4fb8a74807f024c0478ee709720e441c9837f1a1a00fc007900522b6036c8188f9303be0d9a06dc00f0726456c049839106fe023c686844f226e3b9c25a83b50e3618bc1a88f6f1dc5023e0478f5b01b6024c576908121d60e3c1c9837f07220ed4007900522b61004113846f258e03ac73591a88243157c2be893d150a2af40ed8513066d03be549855f152d036e0478f5b012642041c7839306fe0ed4007915b21e6089c96380db14b619a435f909b055d036e1c8838f0126003c1c9915b011e2bb41da8f5b044e4b1c07590eb08020dfc84090f301b6423c077824706f231a40a38d0a81df3d6c8478391071e024c007839322b6023c57683b5044e4b1c075908106fe43cc06d8d6705024cf4073408f89d23d6c0498aed071e0e44023808f08d503ae48c823f0cd1023e04780b28127024c6e840e793e6157c2b1409381d6003c04983b50285024e00780e700820e4c8ad838f06fe0ed41dc80ef024206ac0498a87055e069498690930d7a3a5c14584668243003c0758121008243641f18393071e03bc26e80470a16) (ReplayFast.packedGroup 6 0x287c373904905ba09c452a408f81de00d4007807500a2013403d82251df63c5454f888d114a04fc1d4808f04e212ec1df88b10135044670e8e2b1686384a077c00f012a00d403a805100f6089477d92730c8613a487580ef021f003c1bf84e9012a00d403a8051009a3bec78a8a9f0776066413e9241055e127a077c38f0722190c1dd81990d82217c5608f69079e03ba085c58b0b1e26c2083c00f012a0eec01a807500a201ec1128a9f09f20dc430c8e790a12115422b89c30991040e744864b08a904061a0814e81e34a340559141220e0d5c07840f39ba24a5471091051a8d03c66b68d411c0e09b46db40ef9c4203f470f40ed8c4e19bc16640bb817606ca075ca1911460ddc47f40e7856e3eaa072cdf90ce237ea06dc0492171014e1c18052819b35dc6bc866f1ae5032e7168e2f0cde389a064c6530cbe0c0a063c0070f3903167ec86d712e6417a060c9791132265c0ee80c68173021407b904f218502de00780388163370c68982451b0102561dc807b001201248c3803100920ee403d800921723c5401a8a9f023e21c403a8095269642548e7931b051606d405b80b1049d02de026927308aa46c42ec83a123862442058c049077201ec00490b9006a01d40268a9f247e13fc1bf838f09d243ac6af85fb053e387a04ac049077201ec00490b91e2a00d454f811f00ea01344388095003224b469084ff228102561dc807b0012012485c8035153e047c03a804d093e37442ec845709fe46c48e183ff07c60ac404a8d3a815b01248c3409b825e4792047c75f050204a2024c08f072201242d79272811f0e541c885af0092218c1dc809b02162f241ca839900ae0e442d7804911da0e442d780490032053c056808f228205cc4ab91431bce0a341409106815b2a7c056895702e64502056d16d1bb60a34140928d0155023e02485af0722138c54f8019029e00d42d883b909a20d5c8a08173062e15b46db808f05120a045eb934b1c69026e1c8809a814f1a04282409b80920302047cf15217501261d992c7009209d2045c009044d01261d9803700a20ee4893804880b3159c95a404799961d44752403f814e4a9a007c04700b24654023909300b217cc047803f001e0ee4298809b1f79016602c80ad011e011c17e81d1007e003c1dc8647011614c4058880901723352058c047011e003c323808b08ae0ee42988517092639d2056c08f008e016417e800f0772191c045853108aa02b41418f171012205a056c03f008e11dc047800f0c8e022c22b8455084e10cc023808f001e191c04583b90a6203aa04dc0db19c901660239093011e00fc00783b90c8e022c298845508ae026c02c83951f6a287414c82f902fa0ae204dc08f008e003c323808b0955023e04d80e5011e08a405880c5107202dc056809b008e0744065882d04ce3e7408040ad877202b42bf80c91506248c85f8513085a1fc43f688071e7a37448e2825708aa42ac51e40c987720c543c2845f01cd02de04d80cd01ca023c11480b1018a20e402381d107722a044cb8ab905d203241da80b681930ee449c80cb105a099c0f987dc8137039406280c901ca031404d882d055d026e047809b01ca08a405880c510721d94056857f01da2a0c21687ed1e7a0ed48128a7081db1b9c4fb831d0a261e14073cf3d076a3fea056ca2f14461f44486409b808e0394047805903a2039c065882d04ce08040568f9d013502b611a853b05ee115c056818917b9039e02382f701ca023c02c80e7232a12aa073c04701ca031404d827f13e20aba066c0cd01cb023c062804703a24344073826f00b2011c22682db0116039481e81d121a2031407680590be60d9423b81d121a212443dc811081db08a40588839008e27cc0878fd50f0a1ee43bc8fe50391039e023808b1ba1039637482fa81b70ed4565408f808e036c04586e90be6023c667803f001e04b475240db819a036c072804703a23f44062803f001e0ee40738a23150615fc85f842d0a2604043f89355100e374424c8977227e03b42188bcd09f60e1451e86d30be9039e05880c510720ee418a80e708be28ba073c3b90162031441c83150f161fcc41e850b0201039606d80cd008e07447e880b1018a20e401f800f0772327c6e48d831502265c55c8a2d24060d74174878f045609fc52689f114d1036e06280db01930ee40648a8081b7011c0e88fd1018a036c511890d057628ba06dc0cd008e02c4062803f001e036c41582ae81b7036c541857f085a1fb41578a571e7a08ac5898d8d03e6315206dc83901b6144c8dc89f681b73e244fb8eb72391033606291e7018a02c441c83b90152285a064c3b915720aec49c40c7a4ca167a062d089008d02de5168a931502409479f8314815b1a9c2088290811f023c04dc03f001e4a9a023c3b9008e285c55d80b1132e0bbc49c81d301362a0437080ad063a1e2439989cd056e003c03590a71556169c52691d10606331204dc3b9008e24e405689cd007e003c0f1832715720af45299202808f02b4058800f008e078c193824d261a426c16d82f10db60b7c06280c70abe036404d89bb123e0af45354047877227941da8047016e15f4064851512b61dd43bf88d88193036c4d340b781de280a023c3b513ca20e402386e7063a46fc3c5857d0fe646ec4e2404793ca003c1dc89bf12f2248c28a806b008e)) (q (ReplayFast.packedGroup 6 0x269c04e88b28127040c142920280ff012408981c1110d014e1c8815a80a3066c02480b900a201fc92a8bcd02420344077910d09fa12a40e382a70382300406a810f0ade47743f392d300a614a49aa83950722056404986150396049471a4093942e047c36a80a880ff001489780490172014c0a889310ade15dc829850716722bf4264807f094e024c699872f0796029e002814c812715bc2bb805302a2414c57e8b3903360e544988049017201fc25386ed108e141c028905707060e641c88829050e4e1c6b390f3248648ac0e5407f82a2016c829886902ad014602986e900a205442bb856f0492029c820405180a6012416781610a16066c1ca81370946084416d80b90b2601fc028811f07ca285a028c07f00a601241678161094602e42c98395026e084416d857b0a16066c02880490aae167c06087f701c63f9c38f804b01be288a028c07f00a601241678161094602e42c98395026e08440cd85571502265c5168051243a027405e86ad05ee29a203fc05300920b3c1ca813705fa0842029c19b009202e42bb839500a61ba46d3807f214a04dc2778ecb006e054c247934d0cae195402480b915e632240de8f310a1601241c8897702b204644e6920d012504662b892432656294203fc5e30d0205dc08c4053809215bc2bb80b90a6201fc17080530722082c8298507234901fe0248531017227344e7839107320e0c1d18395009202841058dd5177237dc7138e0f1a4a0eb404284811c5e1bdc3c9879f06d214f429f807e82ab05440aa90fc82b7001466541578b2648c20aac1510322414a0a9c4d900922bcc79881bd0172192c0e38112825f02e4068812e82a30014113414f809215aa0a2c37f0d5202e2075c16f0935003e00780ea8183003c060406f801e01ba070c00f01c10176007805c8287003c0f440bf801e02fa005c00f0015044e0078112827f003c1f4413d801e13e209cc00f094104be007834c825b003c0bf412b801e0f62094c00f02f504860078b6e823f003c0ea4117801e061a087c00f1e3d042e0078374820f003c3654101801e222a07ec00f22f103c6007818e81df003c84540e9801e486a071c00f098101f6007807c8173003c1dd409b801e0792047c00f112501ee00788a280eb003c4544071801e225a02bc00f117d014600788c4809f003c44f404d801e2242025c00f1169010e2dd874f135900e61388450806b25344e540058086003c0029045049e30b4576807b044a0dfc1c7839321d600e42738095006a01d40288efb1e2a2a7c1dd819904fa1b04364936b10be11b408b85e91c3e3da407e4043800a139c0078095006a01d4028804d00f6089477d8f15153e49cc02183fd0776012c22a810b0bca160497e84f880970bfc1b88eae8087003c03d8225006a01d402892730086218c002828f029e23b401c809504262a7c144804b035e2a84288828d07920d5c6db90a11bb9012e00780051df6170c9b6800509ce003c04a80350776217c1b784f880870014273800f012a00d403a8051009a012a01cc00509ce003c04a803500ea0144026807b044a00e4939804300970eec207808f04461c6a021c00f00f6089401a800500ea014401c828f1bee010c54f8e2700ae08947138df7009638b41c1804e809713546a58fcd0095015e147828d0732379c6a58e2d02ea1354025c3170095013e1128e0f1c4e37dc9398e03065a35d40f3800f22820e84016808500ae352c7e683f3093a012e1448dc0807300d4007807500a201ec1128e03065a2a7c6ba81e7000a010c1c88393071e0dfc8228c2d1a4a38b47138e0f1a9638640158539017100160258035001e01d4028807b044a00147018a9f1aea13d471780ef012a010c1dd845508ae0e8c21583490df21e4c0278df71e2200e46a584111c4d013e02580ef001e025401a807500a23bec2748071033100e678886f71a9600e4692404b806a003c03a805100f608940028e2f012a012c77d8f152006026c027808f10c637dc1dd852716de45047168ba909e6363a002c00f012a00d403a805100f6089477d80051c0e038c801809b011e218c007803500ea01446f6804f012a012c03d82251e2a0eec2938b6f01d1038e01a800f00ea01440028e07012a012c03d82251df63c54071804f011e38041dd81990a4e2dbc6f680e9a28238145d484f31b11038e00780ef00f607bc038c00f012a00d403a8051009a0eec9208454800b03bc0078095006a01d4028804d00f600141dd807108aa038c0f7924081c7001400780ef00f607bc0834071801e02541dd80ef006a01d4028807b044a3bec801809b0de24d3404784f91e560a2c1b782b2800b03bc0078095006a01d4028807b044a3bec54f80052006023c038809ba0060662038c22513160d5c6e48051044a084c0f7807101d20a2c14080f080e3218c1ab8dfb099e35ac3108ddb1d4619cc0388db5050e04049468175095a1fec3ff874b0e56245400182ad1509023e0078095006a01d40258051061e0eea002c35701de003c04a803500ea014403d8a9f021e37246fd8627011e001425d82ae800b089402680511b9237ec26786271ad6003c43180050cca066c03891791b6a4504140892d077e0ea2002cdfb099e37243138d6b001e026c09f8db501c61b5400280710ff6157c8638df900ae3f7204dc2811bb619cc5448943157e) (ReplayFast.packedGroup 6 0x387c3378e150b720f8c1bf8dd11c163b6429c8b5a80ff0e3c1bf9081022101d6425906680df002405c406b86724134321894280d3001463c405b872645d2027cdd31b8e34ec6d88dc901ea12c2026c3a30171008e1238c68802f347c63483590b82015468d4011802200146584015a0560b52008c011002a37e48858e22802b002402f8011067600a41ae89691c4638b400d805b1c62386c26b83eb0b720cf43cc87eb221e0e22008ce231a9a00146588dd7028e009c008908115da086470d8e311c520fbc22c837f1c2100460048d4d1bae00146958e2d003638c44b4843109f637e4658814709be13b430f8079171603dc6e181691c35002600a800500220024379934b002e040c7ad828101a2053c0118f1723ad00560048f5b07660024008801510122b2c00280231996012626f8126802b00240028011002a327a00bc0110012045a00ac01500d601a40264015939e01bc0278fd311d5004604a80ad002a00240568011002e4d3414080ba802f00247fe40118dde004400b80de8063007c9a24017978e00462d583e7170a004400ac2bf0045004615f80090a3618cc0d084c70a421d4444280150b9a022405d80311f3601fc07580310a3614843a88885001218cc0d084c7002a173404480bb1f3601fc00d8011002e2e14310804907c6104424a809b2146083c149896919b60144269923d0ff61ffc3b5879b135a1fd46da40158a3614843a888850c66131c0d080170dde00c400480490a9e15441d090c5085e113c24a80c9243221ac09f401180622e14290851b0dde002402485c710de004400a86330ea2153c01188850aa20e841fc830d218a05ac99e40158022005c00a401187ce1bbc2e3886f0a42146c3a883fb0aa243640088074802f148428d83b30dde3df498a92c7002e18442538885010e171c21983df0146101c3204087a58e2e140718022803337bc1ae8ca680130014045800900324e247684019800a022c9c480db000a002406880871996075c02080d30c6a0e3c8408019240a468c2368ac50c4e356a06dc005011600249ac837f1995034e00480db15f62bb48a3407580ea0f7a043c3b3010e002404a808b258e332c1c98d24810f00240a892c7012a0024768800923ee00248d48009199600241bf90812216383c2878d5880cb07ac2de874680c70a2c650404b81020a0465a401f815e012c1f1801f00c6019489b80a880cb018c1f1819b015e0bf441c82f700260b6c2f986e900ca285c4d38cd30a2a43ac0438f6302120f92043c0af0be618cc0de869702b1019603181a12051018e0cd80af05fa20e417b82db0dd21b2404389a700ca16240318f6303fd019650b811901723e640324087815e15ec367819b12ae0bf416d80d3010e285c285877f13f1007e02580af05ee004c2f980e106ca007c07d811324d504667b2810f2445044e00982190516088405c905b24460e5c085d0e919320fdc9b040fb80960f8c07085f302c21d4424b40e181c20f8c89b85f30dd203ec31f41098172043c76f8f4681f706f437480130be602bc66983e3226e03ec875815881f746b434b404b8096038603180ac809703ec0cd80af05fa20e417b801305b617cc37480b919a6002c225809b00b204d40258a17134e019628a83e4809702e42258059006e004c16d804b139a0194780810b0726418c01f813080cb01a4070404b806e20e400981090a2a042c02589f700c9042e65790631e01042602789cb137614cc4d740fb8be6004c1b28afb0926002a057c2e5015e17cc4c5900309463042057c4df0be603ec00987630d4e2df437480af0c66129c32b934d1e6249fc05c810f072e0e3c0978381203a0ec443581c70c9626949958109054102be2f986e9021603ec47980af2551042e2f9863c815f13640e640a9873a02ba03ac04901510196032807480973c8c02540a58b2e0292081c0050481038e071814a81f7012435240358a5200d2071c7bf0355037e02485b481ab01244a840d1809241f2062c04917e102062698080818314c408540af908e0e6a054c8850535024e809813a80ff0124158405b87fe241a019c03301f50076123801c80b30d3c7a34053817e27d2028cc79078a34fa01ac049109a216c02c8567015d004e0298051009200d41c8890f12a24a1c0a4910d072a267402d841f255a004a02dc0490015004e029804901720ebc0288399072a0e4401a8cc90a92254494381491c66243c21480130302306c091834b19a1004e024839500a200d4487839112a24a1c0a48429051601441c8804912a24a1c01a8149121e0e54214910d1992152492e8013050e0b4c173405380a2012401a80b90722243c4a89287029213648868113072a071c4ce807f255633440054035800a014401a804900b613848fe884d0c624664029874d20a64d74104405b80a6014402d804917e22874143815f02a1016e0288049072a4a1c02980350c860e4402d872f086605441a9800d245d016e9468427001500d6029805100924a1c01a83af246d00d60298051009200d402d80130dea0544024921309c621ec0aa405b872201241ca8053006a0544829843900a24a1c8d0872f00b6254418f866705120a1c892403580a201244a89287063e42cc028804900a63644170839907060e544e6839101724a1c01b91a10126028466a85c1006a013c0628fdb1b1e))) (q (q (ReplayFast.packedGroup 6 0x37646948dc5048e07ac6f58361051603d403f8dfb1a5200b426a8147008202743948115010e1c8a021c01f005613a47738290802f1884008801f002e4be48748dc91b6a0a2c69f90a301ea010c03a804d01561ffc54f872b023a328a021c28b1a7e372468c84d30c42007c5c2863b1946051c020809d009e3e9c17a928d015a01bc05a80f10269005e3108011003e010c5c2805d07e20fac1fb808b00aa0b6c1238017052101565c2806300aa03846a040558516378402a8ddc80c70d0c1ac806300a1022e058928c80bb134c00f804d0ffe1e6c5fe833d005231a2026c4d30099010e2698621003e01d402187990fd6013686384ad247a157c33780cb07f236fa021cbfd0109007e045801f00ba348200fc01f0516010a00fc08b170a0ce469080431c4a351c7d18013003e3a9c6f99295009a031c19e408b800a010c146806b254d010e75e80428113004c97c4085800a170203ac557010a0224042807507e202c404580a902860a2c01140b19a460a2c1238de4815302142ab835d227a0a2c6f3408b9a42091c1458de2810b01d4002808507ee27fa042c075071a091c9348281000a4a341c384cd1a7e328c6da81eb0b7603d41c0838d214637bc070832f0a72021479d8dec8047008c650408985164be2043d28d1bf60cac01680e10702381c89a8e1280ff00146594075800a3a2a038c001252a458c005405d95ce14a400882470831013e46f855f01110136000809d0082010e0098010808301c42af808a8057001400fc37f071e0044000828d00d61374875828105160f8c00f8339210202cc879847109d600ac1b08d491a86342c6a284d31a122c32015c04d028e32a200fd0eb07c60a341458281071e004400f802b253a376468a8b691b62134c7d18c46805700441c7828d00d60a2c7ad822121d60f8c00f8281005632b464e8cb3190a0a54021402b871e0dfc008828d051643ac1f1801f009a0a04013802b1c2e36fc71583fb09a6284c43a402b80220e3c1bf828d00d60a2c7ad822121d60f8c00f82810056157c066866f010e384c6e280411a5100ae1c7837f00220a34035828b1eb6088487583e3003e0134140800100fe210c2ae802b1c2637146948d790083021449a402b804e0f8c43a8dbb07f600aa00fc28100020d846a48d391a16134c337919300e21ffc04e87cb090d002e499855f0195000600f90eb0016004c5148013001600040198f0700264224005819b05ee195c81982a5098a3444457859c806721ac14682810065000600f800b002600440cd8107025a00042f985fd0bd64b2c144828d01d203bc02e9089009e40cc83580dd00ea0f7c0d782030395000600580130d4e066c00f812d020e03f40088041050203bc02e803b01ba0f6c00080a906a63c4c25a84fb0a0e089c0f84001a51a38746a78f0d1bf6384c6e285bd00020f1a054c01f0336041c0208013001604b407780dd07b60174353828100224a34065855d0cca34242ef87fb0ffe1ebc3cd80a91bea37bc69f87111be102a6788812b00a10106020800b0026066c56080ef020a01ba020c00b00261a9c17e819b01de010421d809b0da5010600580130d4e0a0478b8ac1033603bc5c390fd1232007c0969037216603cc0f782ca803f002c009801f000a20dc17b85ff158224641f1819b0cca0a2c14080bb00823d6c03580a904420e4c058810d15b6341c1e690228163004464c80b101c64d841188f00817710a4213806f08663d1c0498033020a03ba019cc99016243a4867807926c1007e0058033003e17fc05b8393085100ce019801f803e1152019c6650026002c1f185ff106e00ae0088e251a42387c145828109a6351c6de802b02e6311a005c49300de0e5c05d803301a624bc00584570516001419c40d38026004405784571d7902ee2f983810d1e1a0c12d838f232a07b406980bb254d00ce009819b01d63b8c1c7803301f602bc5f98457007a338c79740fb851603ae1c79295003e115a071d0cf1932051c0028f0081c312cc94a40df9f3201ba033c50b03e6054202bc06700ad036e6598c791e22328a050c0a10191034e26d848c8013002408c40538012014a068c009028902660048098817f002405f40cb80122a82005c0090015032600489cc8183002421b40bb801204f205cc009142d02d6004810e815b002427640a38012030204ac0091715023e004906c8117002404740898012236a043c009107d01fe0048940809b00241c8801100fe348c68e808715da34a438887b10f4a01348c540879a4201fe03f8027072200440448b4301162bb4043408b9c26134c05a408980fe38340428e1f21d62bb41f1806b001203dc19884ed1ba63f146b940879686382a03fc005195a31a45a18ca680d7022400283910022133487583e3011601ac885839307f601fc6948c691a3e0ccc685407f800a442c1c7808706fe0e44008807f0c4e025203fd10b00fe353a04acfa30cde02546a18d450a7216e48618eef1db1025633780b5095a070c65440879c5632b46a483331c2d01ae321904d000a0e4c6908e2521d60e44008838f010e387c509840900d60ce46a3819b02e62372045c38f21d6374c6e8910b07260dfc1fd8d3b1a2a0ef46e640899baa38848758391002213340028caf1c5e0f8c20a840d07f6352c0658e271c32051c0138875111237041408de6810f) (ReplayFast.packedGroup 6 0x29a005c15103e60abc00c8020800b0004007801102a2004c00d802100021b54006800503fa00b2002c0130042000436a800d02a2262c002800b21d62f6c014400b80021b54005803f003e03840234019800202e40528101001202f438f876103b2240a009c1510032004c2fc844f000a43ac14480231995004e00c806f1eda05444c5806b000a0004005803f008e03845054011800200c4008400d801a004a016c0df002500ae02c8012805303440094027816a004a012cf1d0025008e1298ae0804320b4009401d8f86004a00dc20100250066000800e802b00044d340138002275a008c0b900f623fc50d81ad13f1002e002800b2216332c00880b70039004614380b7000a004c008800b00020e3c2e08ccb00de0e041d1801b002a32bc6fb8dc11c32383c01481eb01f240fc03081ba802b002c002838f199601bc00d83a3070202dc2e082870026004400090df003200541978539226609a41ae87030a1a32a40328c9c80371044439401580de0e8c00990df016e00440008def1a323bac145828f01ca376a005c00b015a02d4208828709be00f40a18381072e01bc227845705163a140a0863b015e07c428f80830316435404c80150269002e0098005015a00f426f8fb7016e002c03783a106e20dcc01084550c42113c1ff801b050e0a2c2e4802312ee336c6518c8519521dcc64e4021828201cc07f802080470004094801b1365007e0678052803b004c0054017800227e2006d1e30581002e16b806e801315fc3b387f7101e019c2d140078002028a001c0b900030014000828b00020a3c001806b016e004c008800d048e45d2001c001016e004c0048011003e2e147db83890516008c0444001800600040038557018a0362003c005000e000c0058393002e25dc92983890c4237246ec801109aa31ec19e8799072e1fac94e84ac802f001400583930006480a005c011000a001c001800900160cec00b801d0b823a2c123824522ea00941ae8ad300950096008824517720204020401d800a000c1c489768017000c6e4802b1a21001e001828d000e344401d8011000a009400d86352405001e0018001072203546e48035000a327c1ae8dd48007004c002801d0726001c5f38007003a000c14682810022009c1cb800a804f00cc63c400b828e00a46a78d391e063522003c01d00060a341c9800b050200440168397251a009c26a802f067a1e7439680072306046c0b68c9d01ee03f4666835d1b76434c6e040279bf636d46518df509a6009c189402d851a004463c8d3f1a9e34e401485bb0dfe0e5c6a4400b803a000c146839300224a54000802d170a0ce473f800a805b000400e8003051a0e4c1408011209a190c07980c1153e0ce2001c01d0022000c012c0050c8e0ce40008393254e378c75284df071213ec5e588f506f209440ae930f00e1000e00e8025000a3e140028025003a004400d9063045a084c1c98051072e4a340468cdb0b92000c06d8ca51942328c64287930f3a05d4166874b064a001a001c14710fe05d400187270f8e05d43388486804b0094002801d00b6009469e80050022328400e801b045a137c1c4843109f637ac04a862109a618b414881691bc1009600e8025003608b426f8389086213ec04a80af07260a440b489ef072e17242138aa4804b00740088243000a00ec1c9802518f232bc6478ca31cba01f40b68397195a03b418b8cb305123272012c01d0022090c1c98005007600b46c7807d072e0092016c01d0022090c1c98005072e009407480c2804b066c4ff8cd5028e19d449e401d803a0094016800d803e0034042402d8022007c0028247001a45d2012c01d0012007c0088b850712009497c802380460d6468d82471bb9009600d8276803b00ac00480250092007c00d8005003a428c0168039042a0a046b2402d850200b201cc0090092010c14080388087007c00d828106b20e246db807919b500e60a38d191b6a35ac0c280450e0e1c8c036809d03ed0096002801d0012007c146806b004a0e1c4f78281005a00e4113835d06b61cbc6f6403984360282016c03319450096012802d050200ca016c02d004a00e400840418502370201cc06b04e60a040428bfd0f3a1cb48c1835d1b8100ce64e80791965009600884cd00d6328c6fb8d191bf6009414086271b6a431c3ff828b0e5634fc0a39182805b051c015800519460a0464e8079051a32ca00ec0690056002402f801793fe0e24028400d95da01aa004c009001a0a349a6400d800a002400f8011051a21ac1448d1109ce17cc00d80171eb64d6c006801d05c21ea4064855f055500762f3801f003612bc1a381fc802f007c004886b0036089c00b8091012e00747b6808e803b21ac00f800903fa141c1d8806e802f2e0c099823a8013000400f801d002e00b40028008805b005c145934c80134d3419381390012332c2809053069e054475a8032801301bc9a68327027206e400f8009017e112c02c802d012600ca016c01f07f2137c140803324f209e2004c06f01c24a340858009061d005e00f8017003b02cc0354017800a004400b828125f2008c1438359005a336c0288ddd003a346a016c011002e0a040118d11050e007c016844b01c2002c06581fb00ad00b6435801f069e320c1d0806f075e113c92c84890136498404f87810071005e0088043002e)) (q (ReplayFast.packedGroup 2 0x1dc10680150012002c002934d051a0bc43788ed3001d0026000800911fd003e015806e8013000c36f8009017a035a006c0011431002e0568026800b002c0028001002a23fc000801701ce01ea005c037000b00142858001001601bc01380251f39002e05c88ff13f21c8403d4005800a3744002800b0cda) (ReplayFast.packedGroup 1 0x100f6002c00380050002422450d80050012007400080030016003447f83b713c5002e00290890016000450d400b800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28757 : (runProg 6 (evenMask 217) (s28757,get4 s28757 0) p28757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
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
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h48 h76 h82 h86 h88 h90 h92 h100 h102 h104 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s28757 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3849,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z950,(R Z5390 u86 86),Z950,Z950⟩,⟨Z2167,Z6532,Z2167,Z2167⟩,⟨(R u90 Z3011 90),(R (R Z7535 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u1 Z195 1),Z4701,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z5747 u48 48) u112 112),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6746,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3208,Z7691,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4949 u76 76) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1545 90),Z6032,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2633 113),Z6878,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3325⟩,⟨⟨Z703,(R (R Z5168 u48 48) u112 112),Z703,Z703⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6312,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2826 63),(R (R Z7398 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3595⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3881,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 Z1000 82),(R (R Z5450 u48 48) u112 112),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2184,Z6579,Z2184,Z2184⟩,⟨Z3071,(R (R (R Z7558 u24 24) u44 44) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R Z270 u38 38),(R Z4788 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1388 u92 92),(R (R Z5847 u48 48) u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6795 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3225,(R Z7754 u44 44),Z3225,Z3225⟩⟩,⟨⟨(R u90 Z491 90),(R Z5001 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1653 u88 88) u92 92),Z6071,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2684,(R (R (R Z6954 u24 24) u44 44) u88 88),Z2684,Z2684⟩,Z3399⟩,⟨⟨(R u15 Z726 15),(R Z5195 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1975 102),(R (R Z6364 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7432 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3654⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4116 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1084,Z5606,Z1084,Z1084⟩,⟨Z2235,Z6659,Z2235,Z2235⟩,⟨(R Z3120 u92 92),Z7620,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4890 u48 48) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1452,(R Z5934 u44 44),Z1452,Z1452⟩,⟨(R u113 Z2532 113),Z6815,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3250 127),Z7841,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5055 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1762 u100 100),Z6135,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2719 49),(R (R Z7086 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3458⟩,⟨⟨(R u79 Z748 79),Z5266,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2104,(R (R Z6398 u24 24) u88 88),Z2104,Z2104⟩,⟨(R u113 Z2943 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4424,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R Z1176 u88 88),(R (R Z5689 u48 48) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2318,Z6712,Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R Z7649 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4921 u76 76) u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1504,(R Z5984 u92 92),Z1504,Z1504⟩,⟨(R u113 Z2572 113),Z6838,(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z656 79),Z5116,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z6248 u92 92),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R Z2774 u38 38),Z7298,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3536⟩,⟨⟨(R u79 Z787 79),(R Z5346 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2135,(R Z6472 u92 92),Z2135,Z2135⟩,⟨(R Z2991 u26 26),(R (R Z7516 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z964 u81 81),(R Z5398 u86 86),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2171,Z6540,Z2171,Z2171⟩,⟨(R u63 Z3036 63),(R (R Z7540 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4731,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5752,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u102 Z2379 102),Z6769,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3212,Z7695,Z3212,Z3212⟩⟩,⟨⟨(R u65 Z452 65),(R Z4954 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6046 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,Z6883,Z2645,Z2645⟩,Z3352⟩,⟨⟨Z709,Z5176,Z709,Z709⟩,⟨(R u102 Z1956 102),Z6336,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2841 127),(R (R Z7402 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z5493,Z1023,Z1023⟩,⟨Z2188,Z6588,Z2188,Z2188⟩,⟨(R Z3092 u44 44),(R (R Z7562 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4809 u48 48) u112 112),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1393,Z5856,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6800 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3229,(R Z7762 u44 44),Z3229,Z3229⟩⟩,⟨⟨Z503,(R Z5011 u76 76),Z503,Z503⟩,⟨Z1659,Z6087,Z1659,Z1659⟩,⟨(R Z2694 u100 100),(R (R Z6958 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3417⟩,⟨⟨(R u15 Z732 15),(R Z5205 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2004 104),(R (R Z6372 u24 24) u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2888 104),Z7476,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4140,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1097 u18 18) u24 24),Z5636,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2241,Z6672,Z2241,Z2241⟩,⟨Z3124,Z7630,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4900 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1481,Z5960,Z1481,Z1481⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6820 u92 92),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3254 127),(R Z7847 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z587 u44 44),Z5061,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1791,Z6147,Z1791,Z1791⟩,⟨(R u113 Z2733 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3467⟩,⟨⟨(R u79 Z753 79),(R (R Z5299 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2110,Z6408,Z2110,Z2110⟩,⟨(R u113 Z2953 113),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3746⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4460,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1181,(R (R Z5702 u48 48) u112 112),Z1181,Z1181⟩,⟨Z2338,(R (R Z6717 u24 24) u88 88),Z2338,Z2338⟩,⟨Z3183,(R Z7658 u92 92),Z3183,Z3183⟩⟩,⟨⟨Z390,(R Z4932 u76 76),Z390,Z390⟩,⟨Z1514,Z5996,Z1514,Z1514⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6851 u44 44),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z660 79),Z5125,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1894 u38 38),Z6264,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2779 u38 38),(R (R Z7309 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3543⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5352 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2143,(R Z6487 u92 92),Z2143,Z2143⟩,⟨Z2997,(R (R Z7520 u24 24) u88 88),Z2997,Z2997⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u81 81),(R (R (R Z5404 u48 48) u86 86) u112 112),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2175,(R Z6552 u44 44),Z2175,Z2175⟩,⟨(R u127 Z3050 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5831,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2384,Z6780,Z2384,Z2384⟩,⟨Z3216,(R Z7723 u44 44),Z3216,Z3216⟩⟩,⟨⟨Z470,(R Z4980 u76 76),Z470,Z470⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6052,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2659 36),(R (R Z6932 u24 24) u88 88),(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3375⟩,⟨⟨Z715,Z5182,Z715,Z715⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z6350 u24 24) u88 88),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2850 127),(R (R Z7409 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4000,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1048,(R (R Z5505 u48 48) u112 112),Z1048,Z1048⟩,⟨(R Z2214 u44 44),Z6607,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3100,(R (R Z7566 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u102 Z288 102),Z4838,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1402,Z5860,Z1402,Z1402⟩,⟨(R u49 Z2518 49),(R (R Z6804 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3238 63),Z7768,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z512,(R Z5040 u76 76),Z512,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6100,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2698 u100 100),Z7006,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3433⟩,⟨⟨(R u15 Z739 15),Z5236,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2029,(R (R (R Z6384 u24 24) u44 44) u88 88),Z2029,Z2029⟩,⟨(R u104 Z2899 104),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4256 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5649 u48 48) u112 112),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6683 u44 44),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u127 Z3151 127),(R Z7640 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4910 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1494,Z5972,Z1494,Z1494⟩,⟨(R u49 Z2544 49),(R Z6827 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z621 15),Z5071,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1814 u100 100),Z6155,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2744 113),(R Z7123 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3510⟩,⟨⟨Z758,(R (R Z5309 u48 48) u112 112),Z758,Z758⟩,⟨Z2119,Z6436,Z2119,Z2119⟩,⟨Z2961,(R (R (R (R Z7507 u24 24) u44 44) u88 88) u92 92),Z2961,Z2961⟩,Z3763⟩⟩,⟨⟨⟨Z179,(R (R Z4540 u48 48) u112 112),Z179,Z179⟩,⟨(R u90 Z1262 90),(R (R Z5728 u48 48) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2344,Z6727,Z2344,Z2344⟩,⟨Z3195,(R (R Z7679 u44 44) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4937 u76 76) u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1527 90),Z6008,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2597 49),Z6861,(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3297 127)⟩,⟨⟨Z688,Z5136,Z688,Z688⟩,⟨(R u102 Z1900 102),Z6287,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2790,(R (R (R Z7315 u24 24) u44 44) u88 88),Z2790,Z2790⟩,Z3560⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R Z5362 u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨Z2153,Z6496,Z2153,Z2153⟩,⟨Z3003,(R (R Z7525 u24 24) u88 88),Z3003,Z3003⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,(R (R (R Z5413 u48 48) u86 86) u112 112),Z980,Z980⟩,⟨Z2179,Z6563,Z2179,Z2179⟩,⟨(R u127 Z3061 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z244,(R (R Z4764 u48 48) u112 112),Z244,Z244⟩,⟨Z1362,Z5835,Z1362,Z1362⟩,⟨(R u102 Z2394 102),Z6790,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3220,Z7731,Z3220,Z3220⟩⟩,⟨⟨(R Z482 u26 26),(R Z4989 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1627 u24 24),Z6063,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2669,(R (R Z6949 u24 24) u88 88),Z2669,Z2669⟩,Z3392⟩,⟨⟨Z720,(R (R Z5188 u48 48) u112 112),Z720,Z720⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z6360 u24 24) u88 88),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2870,Z7420,Z2870,Z2870⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4072 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5597,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2223,Z6616,Z2223,Z2223⟩,⟨Z3111,Z7601,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z302 15),Z4858,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1412,(R (R Z5869 u48 48) u112 112),Z1412,Z1412⟩,⟨(R u113 Z2527 113),Z6809,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3244 63),(R Z7833 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6116 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),(R (R Z7082 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3452⟩,⟨⟨(R u79 Z744 79),Z5246,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z6389 u24 24) u88 88),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u49 Z2920 49),(R (R Z7493 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4320,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),Z5661,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2300,Z6695,Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R Z7644 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z353,(R (R (R Z4917 u48 48) u76 76) u112 112),Z353,Z353⟩,⟨Z1499,(R (R Z5976 u24 24) u88 88),Z1499,Z1499⟩,⟨(R u113 Z2568 113),(R Z6834 u44 44),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z645 79),(R Z5086 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1822 36),Z6164,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2755,(R Z7165 u44 44),Z2755,Z2755⟩,Z3527⟩,⟨⟨(R u15 Z763 15),(R Z5326 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2130,(R Z6455 u92 92),Z2130,Z2130⟩,⟨(R Z2987 u26 26),(R (R (R Z7511 u24 24) u88 88) u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3771⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4659 u48 48) u112 112),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u90 Z1268 90),Z5737,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2354,(R (R Z6734 u24 24) u88 88),Z2354,Z2354⟩,⟨Z3200,(R Z7684 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4944 u76 76) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1536,Z6023,Z1536,Z1536⟩,⟨(R u113 Z2622 113),Z6873,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3318⟩,⟨⟨Z692,(R (R Z5144 u48 48) u112 112),Z692,Z692⟩,⟨(R u102 Z1907 102),(R (R Z6295 u24 24) u88 88),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2801 u86 86),(R (R Z7319 u24 24) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3589⟩,⟨⟨Z940,(R (R (R Z5369 u48 48) u86 86) u112 112),Z940,Z940⟩,⟨Z2163,(R Z6515 u44 44),Z2163,Z2163⟩,⟨(R u90 Z3007 90),(R (R Z7529 u24 24) u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z951,(R (R (R Z5393 u48 48) u86 86) u112 112),Z951,Z951⟩,⟨Z2168,Z6535,Z2168,Z2168⟩,⟨Z3012,(R (R Z7536 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4712 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1320 90),(R (R Z5748 u48 48) u112 112),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6764,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3209,(R Z7692 u44 44),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4950 u76 76) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1550 u86 86),Z6039,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2634 113),Z6880,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3326⟩,⟨⟨Z704,Z5171,Z704,Z704⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6326,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2834 127),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3613⟩⟩,⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨Z1006,(R (R Z5460 u48 48) u112 112),Z1006,Z1006⟩,⟨Z2185,Z6580,Z2185,Z2185⟩,⟨Z3075,(R (R (R Z7559 u24 24) u44 44) u88 88),Z3075,Z3075⟩⟩,⟨⟨(R Z272 u38 38),(R (R (R Z4795 u48 48) u86 86) u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1389 u92 92),(R (R Z5848 u48 48) u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6796 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3226,(R Z7759 u44 44),Z3226,Z3226⟩⟩,⟨⟨Z492,(R (R (R Z5008 u48 48) u76 76) u112 112),Z492,Z492⟩,⟨(R (R Z1654 u88 88) u92 92),Z6079,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2686,(R (R Z6955 u24 24) u88 88),Z2686,Z2686⟩,Z3412⟩,⟨⟨(R u15 Z728 15),(R Z5197 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1977,(R (R Z6366 u24 24) u88 88),Z1977,Z1977⟩,⟨(R (R Z2884 u24 24) u40 40),Z7444,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3661⟩⟩,⟨⟨⟨Z88,(R Z4119 u76 76),Z88,Z88⟩,⟨Z1085,Z5607,Z1085,Z1085⟩,⟨Z2236,Z6660,Z2236,Z2236⟩,⟨(R Z3121 u92 92),(R Z7623 u44 44),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4894 u48 48) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1470,Z5955,Z1470,Z1470⟩,⟨(R u113 Z2534 113),Z6816,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3251 127),(R Z7844 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5056 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1765,Z6136,Z1765,Z1765⟩,⟨(R u113 Z2727 113),(R (R Z7087 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3460⟩,⟨⟨(R u79 Z749 79),Z5267,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2105,(R (R Z6399 u24 24) u88 88),Z2105,Z2105⟩,⟨(R u113 Z2946 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4428,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R Z1177 u88 88),Z5692,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2319,Z6713,Z2319,Z2319⟩,⟨Z3175,(R Z7650 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4924 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1508,Z5988,Z1508,Z1508⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6842,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z657 79),Z5120,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1871,Z6255,Z1871,Z1871⟩,⟨(R Z2776 u38 38),Z7304,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3538⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2136,(R (R Z6474 u44 44) u92 92),Z2136,Z2136⟩,⟨Z2992,(R (R (R Z7517 u24 24) u44 44) u88 88),Z2992,Z2992⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z965 u81 81),(R (R (R Z5399 u48 48) u86 86) u112 112),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2172,Z6547,Z2172,Z2172⟩,⟨(R u63 Z3037 63),(R (R (R Z7541 u24 24) u44 44) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4735 u76 76) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z5819 u48 48) u112 112),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2380,(R Z6774 u44 44),Z2380,Z2380⟩,⟨Z3213,Z7696,Z3213,Z3213⟩⟩,⟨⟨Z455,(R Z4955 u76 76),Z455,Z455⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6047 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,(R (R Z6887 u24 24) u88 88),Z2647,Z2647⟩,Z3355⟩,⟨⟨Z710,Z5177,Z710,Z710⟩,⟨(R u102 Z1957 102),Z6338,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2846 127),(R (R Z7405 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3958 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,(R (R Z5495 u48 48) u112 112),Z1025,Z1025⟩,⟨Z2189,Z6595,Z2189,Z2189⟩,⟨(R Z3094 u44 44),(R (R Z7563 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u102 Z282 102),Z4827,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1399,(R (R Z5857 u48 48) u112 112),Z1399,Z1399⟩,⟨(R u49 Z2510 49),(R (R (R Z6801 u24 24) u44 44) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3232 63),Z7765,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u90 Z504 90),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6091,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2695,(R Z6987 u44 44),Z2695,Z2695⟩,Z3418⟩,⟨⟨(R u15 Z734 15),(R Z5206 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 Z2006 104),(R (R Z6378 u24 24) u88 88),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 Z2891 104),(R Z7479 u44 44),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4144,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R Z5643 u48 48) u112 112),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2271,(R Z6675 u44 44),Z2271,Z2271⟩,⟨(R u63 Z3127 63),(R Z7633 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4905 u76 76) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1482,Z5967,Z1482,Z1482⟩,⟨Z2541,(R (R Z6824 u44 44) u92 92),Z2541,Z2541⟩,⟨(R u127 Z3255 127),(R Z7848 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z588 u44 44),Z5062,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1809,Z6148,Z1809,Z1809⟩,⟨(R u113 Z2738 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3498⟩,⟨⟨(R u79 Z754 79),(R (R Z5303 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2112,Z6412,Z2112,Z2112⟩,⟨(R u113 Z2955 113),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3747⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4464,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1235,(R (R Z5703 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2340,Z6718,Z2340,Z2340⟩,⟨Z3188,(R Z7665 u92 92),Z3188,Z3188⟩⟩,⟨⟨(R u104 Z392 104),(R (R (R Z4933 u48 48) u76 76) u112 112),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1515,Z5999,Z1515,Z1515⟩,⟨Z2594,Z6852,Z2594,Z2594⟩,(R u127 Z3292 127)⟩,⟨⟨Z669,Z5127,Z669,Z669⟩,⟨(R Z1896 u38 38),Z6272,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2781,(R (R Z7310 u24 24) u88 88),Z2781,Z2781⟩,Z3553⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5356 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2144,(R Z6488 u92 92),Z2144,Z2144⟩,⟨(R u90 Z2998 90),(R (R Z7521 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,(R Z5407 u86 86),Z970,Z970⟩,⟨Z2176,Z6555,Z2176,Z2176⟩,⟨(R u127 Z3051 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4748 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,(R (R Z5832 u48 48) u112 112),Z1341,Z1341⟩,⟨(R u102 Z2391 102),Z6783,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3217,(R Z7724 u44 44),Z3217,Z3217⟩⟩,⟨⟨Z472,(R Z4984 u76 76),Z472,Z472⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6056 u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2664 36),(R (R Z6946 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3376⟩,⟨⟨Z716,(R (R Z5183 u48 48) u112 112),Z716,Z716⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2852 127),(R (R Z7410 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4004,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1063,Z5587,Z1063,Z1063⟩,⟨Z2217,(R Z6611 u44 44),Z2217,Z2217⟩,⟨Z3105,(R Z7568 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u102 Z291 102),Z4848,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1403,(R (R Z5863 u48 48) u112 112),Z1403,Z1403⟩,⟨(R u49 Z2524 49),(R (R Z6805 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3239 63),(R Z7788 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5041 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6110,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2699 u100 100),(R Z7027 u44 44),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3434⟩,⟨⟨(R u15 Z741 15),Z5240,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z6386 u24 24) u88 88),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u104 Z2902 104),(R (R Z7490 u24 24) u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4264 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,Z5650,Z1129,Z1129⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6684 u44 44),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3152 127),(R Z7641 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4913 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1495,(R (R Z5973 u24 24) u88 88),Z1495,Z1495⟩,⟨(R u49 Z2546 49),Z6829,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z622 15),Z5072,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1815 u100 100),Z6156,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2745 113),(R Z7132 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3517⟩,⟨⟨(R u15 Z759 15),(R Z5316 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2121,Z6444,Z2121,Z2121⟩,⟨Z2965,(R (R (R Z7508 u24 24) u88 88) u92 92),Z2965,Z2965⟩,Z3765⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4548,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u90 Z1264 90),Z5729,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2345,Z6728,Z2345,Z2345⟩,⟨Z3196,(R (R Z7680 u44 44) u92 92),Z3196,Z3196⟩⟩,⟨⟨Z406,(R (R Z4939 u76 76) u86 86),Z406,Z406⟩,⟨Z1530,(R Z6012 u44 44),Z1530,Z1530⟩,⟨(R u49 Z2598 49),Z6862,(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3299 127)⟩,⟨⟨Z689,Z5137,Z689,Z689⟩,⟨(R u102 Z1901 102),Z6288,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2791 102),(R (R Z7316 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3561⟩,⟨⟨Z917,(R Z5365 u86 86),Z917,Z917⟩,⟨Z2154,Z6500,Z2154,Z2154⟩,⟨(R u90 Z3004 90),(R (R (R Z7526 u24 24) u44 44) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z990,(R (R (R Z5414 u48 48) u86 86) u112 112),Z990,Z990⟩,⟨Z2180,Z6564,Z2180,Z2180⟩,⟨(R u127 Z3062 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z247,(R Z4768 u86 86),Z247,Z247⟩,⟨Z1364,(R (R Z5839 u48 48) u112 112),Z1364,Z1364⟩,⟨(R Z2397 u112 112),Z6791,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3221,Z7733,Z3221,Z3221⟩⟩,⟨⟨(R Z483 u26 26),(R Z4990 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1629,Z6064,Z1629,Z1629⟩,⟨Z2678,(R (R Z6950 u24 24) u88 88),Z2678,Z2678⟩,Z3394⟩,⟨⟨Z721,(R (R Z5189 u48 48) u112 112),Z721,Z721⟩,⟨(R u102 Z1968 102),(R (R Z6361 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2880 u40 40),(R Z7424 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3639⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4080 u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5601,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2224,Z6619,Z2224,Z2224⟩,⟨Z3114,Z7602,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4879 u48 48) u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1413,(R (R Z5870 u48 48) u112 112),Z1413,Z1413⟩,⟨(R u113 Z2528 113),Z6812,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3247 63),(R Z7835 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1712,Z6127,Z1712,Z1712⟩,⟨(R u49 Z2707 49),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3454⟩,⟨⟨(R u79 Z745 79),(R (R Z5254 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R Z6390 u24 24) u88 88),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u49 Z2921 49),(R (R Z7495 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4324,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),Z5662,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2312,Z6696,Z2312,Z2312⟩,⟨(R u127 Z3163 127),(R Z7646 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4918 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1500,Z5979,Z1500,Z1500⟩,⟨(R u113 Z2569 113),Z6835,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3264⟩,⟨⟨(R u79 Z646 79),Z5094,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1828 36),Z6168,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2757,(R Z7166 u44 44),Z2757,Z2757⟩,Z3528⟩,⟨⟨(R u15 Z764 15),(R Z5340 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2131,(R Z6456 u92 92),Z2131,Z2131⟩,⟨(R Z2988 u26 26),(R (R Z7512 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4676,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1273,(R (R Z5739 u48 48) u112 112),Z1273,Z1273⟩,⟨Z2355,(R Z6736 u92 92),Z2355,Z2355⟩,⟨Z3201,(R Z7685 u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4945 u76 76) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1538 90),Z6024,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2623 113),(R Z6875 u44 44),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3320⟩,⟨⟨Z694,Z5146,Z694,Z694⟩,⟨Z1911,(R Z6302 u92 92),Z1911,Z1911⟩,⟨Z2806,(R (R Z7338 u44 44) u92 92),Z2806,Z2806⟩,Z3591⟩,⟨⟨Z941,(R Z5370 u86 86),Z941,Z941⟩,⟨Z2164,Z6519,Z2164,Z2164⟩,⟨Z3008,(R (R Z7530 u24 24) u88 88),Z3008,Z3008⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z952,(R Z5396 u86 86),Z952,Z952⟩,⟨Z2169,Z6536,Z2169,Z2169⟩,⟨(R u63 Z3024 63),(R (R Z7537 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4716 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1321 90),(R (R Z5749 u48 48) u112 112),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R (R Z2372 u38 38) u48 48),(R (R Z6765 u24 24) u88 88),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3210,Z7693,Z3210,Z3210⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4951 u76 76) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6040,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),Z6881,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3328⟩,⟨⟨Z705,(R (R Z5174 u48 48) u112 112),Z705,Z705⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6328,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2837 127),(R (R Z7400 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1012 82),(R (R Z5484 u48 48) u112 112),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2186,(R Z6584 u44 44),Z2186,Z2186⟩,⟨Z3084,(R (R (R Z7560 u24 24) u44 44) u88 88),Z3084,Z3084⟩⟩,⟨⟨(R Z273 u38 38),(R Z4797 u86 86),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1390 u92 92),(R (R Z5849 u48 48) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6797 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3227,(R Z7760 u44 44),Z3227,Z3227⟩⟩,⟨⟨(R u90 Z495 90),(R Z5009 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1656 u88 88),(R Z6083 u44 44),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2688,(R (R Z6956 u24 24) u88 88),Z2688,Z2688⟩,Z3413⟩,⟨⟨(R u15 Z730 15),(R Z5201 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2001 u40 40),(R (R Z6370 u24 24) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7450,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4128 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1086,(R (R Z5628 u48 48) u112 112),Z1086,Z1086⟩,⟨Z2238,Z6667,Z2238,Z2238⟩,⟨(R Z3122 u92 92),(R Z7624 u44 44),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4898 u48 48) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1471,Z5956,Z1471,Z1471⟩,⟨(R u113 Z2535 113),(R Z6818 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3252 127),(R Z7845 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z5057 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u36 Z1770 36),Z6139,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2731 113),(R (R Z7089 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3464⟩,⟨⟨(R u79 Z750 79),(R (R Z5288 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2107,(R (R Z6400 u24 24) u88 88),Z2107,Z2107⟩,⟨(R u113 Z2947 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3742⟩⟩,⟨⟨⟨Z158,Z4440,Z158,Z158⟩,⟨(R Z1179 u88 88),(R (R Z5694 u48 48) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2327,Z6715,Z2327,Z2327⟩,⟨Z3177,(R Z7656 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u104 Z383 104),(R Z4926 u76 76),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1509,Z5991,Z1509,Z1509⟩,⟨(R u113 Z2575 113),(R Z6843 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z658 79),Z5122,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1892 u38 38),Z6256,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2777 u38 38),(R (R Z7307 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3540⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5350 u86 86),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2141,(R (R Z6476 u44 44) u92 92),Z2141,Z2141⟩,⟨Z2994,(R (R Z7518 u24 24) u88 88),Z2994,Z2994⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u81 81),(R Z5401 u86 86),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2173,Z6548,Z2173,Z2173⟩,⟨(R u127 Z3045 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4738 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z5824 u48 48) u112 112),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u102 Z2382 102),Z6775,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3214,Z7702,Z3214,Z3214⟩⟩,⟨⟨Z459,(R (R (R Z4962 u48 48) u76 76) u112 112),Z459,Z459⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6048 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u36 Z2653 36),(R Z6896 u44 44),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3359⟩,⟨⟨Z711,Z5178,Z711,Z711⟩,⟨(R u102 Z1960 102),Z6343,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2847 127),(R (R (R Z7406 u24 24) u44 44) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3988 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1026,(R (R Z5503 u48 48) u112 112),Z1026,Z1026⟩,⟨(R Z2210 u44 44),Z6596,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3096 u44 44),(R (R Z7564 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z284,(R (R Z4834 u48 48) u112 112),Z284,Z284⟩,⟨Z1400,(R (R Z5858 u48 48) u112 112),Z1400,Z1400⟩,⟨(R u49 Z2511 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3234 63),Z7766,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u90 Z505 90),(R Z5035 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6092,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2696 u100 100),Z6992,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3420⟩,⟨⟨(R u15 Z735 15),(R Z5207 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2009 104),(R (R Z6380 u24 24) u88 88),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2896,(R Z7480 u44 44),Z2896,Z2896⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4176 u48 48) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1100 u24 24),(R (R Z5647 u48 48) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6676 u44 44),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u63 Z3128 63),(R Z7634 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4908 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1490,Z5968,Z1490,Z1490⟩,⟨(R u49 Z2542 49),(R Z6825 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3256 127),Z7850,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5069 u48 48) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1812 u100 100),(R Z6151 u44 44),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2739 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3500⟩,⟨⟨(R u79 Z755 79),(R (R Z5307 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2113,Z6416,Z2113,Z2113⟩,⟨(R u113 Z2956 113),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3749⟩⟩,⟨⟨⟨Z162,Z4468,Z162,Z162⟩,⟨(R Z1259 u26 26),(R (R Z5704 u48 48) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2342,Z6721,Z2342,Z2342⟩,⟨Z3189,(R Z7666 u92 92),Z3189,Z3189⟩⟩,⟨⟨(R u104 Z394 104),(R Z4935 u76 76),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1516,Z6000,Z1516,Z1516⟩,⟨(R u49 Z2595 49),Z6855,(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u127 Z3294 127)⟩,⟨⟨Z671,Z5131,Z671,Z671⟩,⟨Z1897,(R Z6276 u44 44),Z1897,Z1897⟩,⟨(R u102 Z2782 102),(R (R Z7311 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3555⟩,⟨⟨(R u90 (R u82 Z904 82) 90),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2145,(R Z6492 u92 92),Z2145,Z2145⟩,⟨(R u90 Z3001 90),(R (R Z7522 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z978,(R (R (R Z5408 u48 48) u86 86) u112 112),Z978,Z978⟩,⟨Z2177,Z6556,Z2177,Z2177⟩,⟨(R u127 Z3056 127),(R (R (R Z7552 u24 24) u44 44) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4749 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1343,(R (R Z5833 u48 48) u112 112),Z1343,Z1343⟩,⟨(R u102 Z2392 102),Z6784,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3218,Z7727,Z3218,Z3218⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R Z4987 u48 48) u76 76) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1606,Z6059,Z1606,Z1606⟩,⟨(R u36 Z2666 36),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3378⟩,⟨⟨Z718,Z5185,Z718,Z718⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2855,Z7413,Z2855,Z2855⟩,Z3633⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4036 u48 48) u112 112),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1064,(R (R Z5594 u48 48) u112 112),Z1064,Z1064⟩,⟨Z2218,(R Z6612 u44 44),Z2218,Z2218⟩,⟨Z3108,(R Z7576 u92 92),Z3108,Z3108⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4855 u48 48) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1404,(R (R Z5864 u48 48) u112 112),Z1404,Z1404⟩,⟨(R u113 Z2525 113),(R Z6806 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3241 63),(R Z7789 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z5046 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6114 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,(R (R Z7054 u24 24) u88 88),Z2700,Z2700⟩,Z3436⟩,⟨⟨(R u79 Z742 79),(R (R Z5243 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z6387 u24 24) u88 88),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z2907 u88 88),(R (R Z7491 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4268 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1141,Z5652,Z1141,Z1141⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6688 u44 44),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3153 127),(R Z7642 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4914 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1496,(R (R Z5974 u24 24) u88 88),Z1496,Z1496⟩,⟨(R u49 Z2547 49),Z6830,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z632 15),(R Z5081 u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1817,Z6159,Z1817,Z1817⟩,⟨Z2750,(R Z7158 u44 44),Z2750,Z2750⟩,Z3521⟩,⟨⟨(R u15 Z760 15),(R Z5320 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2122,Z6448,Z2122,Z2122⟩,⟨Z2977,(R (R (R Z7509 u24 24) u88 88) u92 92),Z2977,Z2977⟩,Z3767⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4636 u48 48) u112 112),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u90 Z1265 90),(R (R Z5734 u48 48) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2347,Z6729,Z2347,Z2347⟩,⟨Z3197,(R Z7682 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4940 u76 76) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1532 90),Z6015,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2610 49),Z6870,(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R Z3316 u112 112)⟩,⟨⟨Z690,Z5141,Z690,Z690⟩,⟨(R u102 Z1905 102),Z6292,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2793 102),(R (R Z7317 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3572⟩,⟨⟨Z922,(R Z5366 u86 86),Z922,Z922⟩,⟨Z2155,Z6503,Z2155,Z2155⟩,⟨Z3005,(R (R Z7527 u24 24) u88 88),Z3005,Z3005⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z995 u24 24),(R Z5415 u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2182,Z6568,Z2182,Z2182⟩,⟨(R u127 Z3063 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z261,Z4773,Z261,Z261⟩,⟨Z1366,(R (R Z5843 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2401,(R (R Z6793 u24 24) u88 88),Z2401,Z2401⟩,⟨Z3222,(R Z7736 u44 44),Z3222,Z3222⟩⟩,⟨⟨(R Z484 u26 26),(R Z4991 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1630 u24 24),Z6067,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2680,(R (R Z6951 u24 24) u88 88),Z2680,Z2680⟩,Z3395⟩,⟨⟨Z722,Z5190,Z722,Z722⟩,⟨(R u102 Z1969 102),(R (R Z6362 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2881 u24 24),(R Z7426 u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3641⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R Z4108 u48 48) u76 76) u112 112),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5604 u48 48) u112 112),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2229,Z6623,Z2229,Z2229⟩,⟨Z3118,(R Z7618 u44 44),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4885 u48 48) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1414,(R (R Z5871 u48 48) u112 112),Z1414,Z1414⟩,⟨(R u113 Z2530 113),(R Z6813 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3248 127),(R Z7836 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1737 u38 38),Z6131,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2712 49),(R (R Z7084 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3455⟩,⟨⟨(R u79 Z746 79),Z5261,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2083,(R (R Z6394 u24 24) u88 88),Z2083,Z2083⟩,⟨(R u49 Z2932 49),(R (R (R Z7496 u24 24) u44 44) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3719⟩⟩,⟨⟨⟨Z139,Z4340,Z139,Z139⟩,⟨Z1168,(R (R Z5683 u48 48) u112 112),Z1168,Z1168⟩,⟨Z2313,Z6700,Z2313,Z2313⟩,⟨(R u127 Z3164 127),(R (R Z7647 u44 44) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4919 u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1502,Z5980,Z1502,Z1502⟩,⟨(R u113 Z2570 113),Z6836,(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z647 79),Z5095,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u36 Z1834 36),(R (R Z6238 u24 24) u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2766,Z7171,Z2766,Z2766⟩,Z3531⟩,⟨⟨(R u15 Z766 15),(R Z5341 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2133,(R Z6460 u92 92),Z2133,Z2133⟩,⟨(R Z2989 u26 26),(R (R Z7513 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3774⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4680 u48 48) u112 112),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1280,Z5740,Z1280,Z1280⟩,⟨Z2358,Z6742,Z2358,Z2358⟩,⟨Z3202,(R Z7687 u92 92),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4946 u76 76) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1539 90),Z6028,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2624 113),(R Z6876 u44 44),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3321⟩,⟨⟨Z695,Z5147,Z695,Z695⟩,⟨Z1923,Z6306,Z1923,Z1923⟩,⟨(R u63 Z2814 63),Z7350,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3593⟩,⟨⟨Z948,(R Z5371 u86 86),Z948,Z948⟩,⟨Z2165,Z6520,Z2165,Z2165⟩,⟨(R u90 Z3009 90),(R (R Z7533 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z960,(R Z5397 u86 86),Z960,Z960⟩,⟨Z2170,Z6539,Z2170,Z2170⟩,⟨(R u63 Z3025 63),(R (R Z7538 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4720 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5750,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R (R Z2374 u38 38) u48 48),Z6768,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3211,Z7694,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z450 65),(R Z4953 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6043,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),Z6882,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3351⟩,⟨⟨Z708,Z5175,Z708,Z708⟩,⟨(R u102 Z1955 102),(R Z6332 u44 44),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2840 127),(R (R Z7401 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z5490 u48 48) u112 112),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2187,Z6587,Z2187,Z2187⟩,⟨Z3086,(R (R Z7561 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z275,(R Z4798 u86 86),Z275,Z275⟩,⟨(R Z1392 u92 92),(R (R Z5853 u48 48) u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6798 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3228,(R Z7761 u44 44),Z3228,Z3228⟩⟩,⟨⟨(R u90 Z502 90),(R Z5010 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z6084 u44 44),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2691,(R (R Z6957 u24 24) u88 88),Z2691,Z2691⟩,Z3415⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5204 u48 48) u86 86) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2002 u40 40),(R (R Z6371 u24 24) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2886,Z7458,Z2886,Z2886⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4132,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1096,(R (R Z5634 u48 48) u112 112),Z1096,Z1096⟩,⟨Z2240,Z6668,Z2240,Z2240⟩,⟨(R Z3123 u92 92),Z7627,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4899 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1478,Z5959,Z1478,Z1478⟩,⟨(R u113 Z2537 113),(R Z6819 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3253 127),(R Z7846 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z579,Z5058,Z579,Z579⟩,⟨(R u36 Z1771 36),Z6140,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2732 113),(R (R (R Z7090 u24 24) u44 44) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3465⟩,⟨⟨(R u79 Z751 79),(R (R Z5294 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2108,(R Z6404 u92 92),Z2108,Z2108⟩,⟨(R u113 Z2952 113),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3745⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4456 u48 48) u112 112),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1180 u88 88),(R (R Z5698 u48 48) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2328,Z6716,Z2328,Z2328⟩,⟨Z3182,(R Z7657 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u104 Z386 104),(R Z4930 u76 76),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1510,Z5992,Z1510,Z1510⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6847,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z659 79),(R (R Z5123 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1893 u38 38),Z6260,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2778 u38 38),(R (R (R Z7308 u24 24) u88 88) u92 92),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3542⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5351 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2142,(R Z6486 u92 92),Z2142,Z2142⟩,⟨(R u90 Z2995 90),(R (R Z7519 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u81 81),(R Z5402 u86 86),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2174,(R Z6551 u44 44),Z2174,Z2174⟩,⟨(R u127 Z3049 127),(R (R Z7543 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4740 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z5828 u48 48) u112 112),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u102 Z2383 102),(R (R Z6779 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3215,Z7720,Z3215,Z3215⟩⟩,⟨⟨Z460,(R Z4964 u76 76),Z460,Z460⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6051,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2655 36),(R (R Z6918 u24 24) u88 88),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3372⟩,⟨⟨Z713,(R (R Z5179 u48 48) u112 112),Z713,Z713⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6348,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2849 127),(R (R Z7408 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3992,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,(R (R Z5504 u48 48) u112 112),Z1046,Z1046⟩,⟨(R Z2212 u44 44),Z6600,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3099,(R (R Z7565 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u102 Z286 102),Z4836,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1401,(R (R Z5859 u48 48) u112 112),Z1401,Z1401⟩,⟨(R u49 Z2515 49),(R (R Z6803 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3235 63),Z7767,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5038 u48 48) u76 76) u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6095,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2697 u100 100),Z6998,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3432⟩,⟨⟨(R u15 Z737 15),(R (R Z5218 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z2010 104),(R (R (R Z6382 u24 24) u44 44) u88 88),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2897 104),Z7487,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4240 u48 48) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1101 u18 18),(R (R Z5648 u48 48) u112 112),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6680 u44 44),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3140 63),(R Z7639 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4909 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1491,Z5970,Z1491,Z1491⟩,⟨(R u49 Z2543 49),(R Z6826 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3257 127),Z7852,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,Z5070,Z618,Z618⟩,⟨(R Z1813 u100 100),(R Z6152 u44 44),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2743 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3506⟩,⟨⟨(R u79 Z757 79),(R (R Z5308 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2115,(R Z6432 u44 44),Z2115,Z2115⟩,⟨(R u113 Z2958 113),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3756⟩⟩,⟨⟨⟨Z173,(R (R Z4500 u48 48) u112 112),Z173,Z173⟩,⟨(R Z1260 u26 26),Z5707,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2343,Z6722,Z2343,Z2343⟩,⟨Z3194,(R Z7676 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u104 Z397 104),(R Z4936 u76 76),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1520,Z6007,Z1520,Z1520⟩,⟨(R u49 Z2596 49),Z6859,(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u127 Z3295 127)⟩,⟨⟨Z676,(R (R Z5134 u48 48) u112 112),Z676,Z676⟩,⟨(R u102 Z1899 102),Z6280,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2787 102),(R (R Z7312 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3557⟩,⟨⟨(R u90 (R u82 Z905 82) 90),(R Z5361 u86 86),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2146,Z6495,Z2146,Z2146⟩,⟨Z3002,(R (R Z7523 u24 24) u88 88),Z3002,Z3002⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,(R (R (R Z5412 u48 48) u86 86) u112 112),Z979,Z979⟩,⟨Z2178,Z6559,Z2178,Z2178⟩,⟨(R u127 Z3057 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4750 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1350,(R (R Z5834 u48 48) u112 112),Z1350,Z1350⟩,⟨Z2393,Z6787,Z2393,Z2393⟩,⟨Z3219,Z7730,Z3219,Z3219⟩⟩,⟨⟨Z481,(R Z4988 u76 76),Z481,Z481⟩,⟨Z1618,Z6060,Z1618,Z1618⟩,⟨(R u36 Z2667 36),(R (R Z6948 u24 24) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3380⟩,⟨⟨Z719,(R (R Z5187 u48 48) u112 112),Z719,Z719⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z6358 u24 24) u88 88),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2859,Z7414,Z2859,Z2859⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4056 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5596,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2219,Z6615,Z2219,Z2219⟩,⟨Z3109,Z7594,Z3109,Z3109⟩⟩,⟨⟨Z300,Z4857,Z300,Z300⟩,⟨Z1411,(R (R Z5865 u48 48) u112 112),Z1411,Z1411⟩,⟨(R u113 Z2526 113),Z6808,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3242 63),Z7795,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6115 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2701 49),(R (R Z7068 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3437⟩,⟨⟨(R u79 Z743 79),Z5245,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2066 104),(R (R Z6388 u24 24) u88 88),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2912,(R (R Z7492 u24 24) u88 88),Z2912,Z2912⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4300 u48 48) u86 86) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1151 u24 24),(R (R Z5659 u48 48) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6691,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3154 127),(R Z7643 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4915 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1497,(R (R Z5975 u24 24) u88 88),Z1497,Z1497⟩,⟨(R u49 Z2549 49),Z6833,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1821 36),Z6163,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2753,(R Z7163 u44 44),Z2753,Z2753⟩,Z3524⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5323 u48 48) u86 86) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2125,(R Z6452 u92 92),Z2125,Z2125⟩,⟨Z2986,(R (R (R Z7510 u24 24) u88 88) u92 92),Z2986,Z2986⟩,Z3769⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4657 u48 48) u112 112),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u90 Z1267 90),Z5736,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2348,Z6730,Z2348,Z2348⟩,⟨Z3199,(R Z7683 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4941 u76 76) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1533 90),Z6016,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2621 113),Z6872,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3317⟩,⟨⟨Z691,Z5143,Z691,Z691⟩,⟨(R u102 Z1906 102),(R (R Z6294 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2796 102),(R (R Z7318 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3575⟩,⟨⟨Z937,(R Z5367 u86 86),Z937,Z937⟩,⟨Z2156,Z6511,Z2156,Z2156⟩,⟨(R u90 Z3006 90),(R (R Z7528 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z999 82),(R Z5417 u86 86),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2183,Z6571,Z2183,Z2183⟩,⟨Z3068,(R (R (R Z7557 u24 24) u44 44) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4780 u48 48) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1382,Z5846,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3224,Z7740,Z3224,Z3224⟩⟩,⟨⟨(R Z485 u26 26),(R (R (R Z4998 u48 48) u76 76) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1631 u24 24),Z6068,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2682,(R (R Z6953 u24 24) u88 88),Z2682,Z2682⟩,Z3397⟩,⟨⟨Z723,Z5192,Z723,Z723⟩,⟨(R u102 Z1970 102),(R (R Z6363 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7431 u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4111 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1075 u81 81),Z5605,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2230,(R Z6656 u44 44),Z2230,Z2230⟩,⟨(R Z3119 u92 92),Z7619,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z309 15),Z4888,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1447,Z5872,Z1447,Z1447⟩,⟨(R u113 Z2531 113),Z6814,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3249 127),Z7840,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5054 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u102 Z1756 102),Z6132,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2717 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3456⟩,⟨⟨(R u79 Z747 79),(R (R Z5264 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2084,(R (R Z6395 u24 24) u88 88),Z2084,Z2084⟩,⟨(R u113 Z2940 113),(R (R Z7497 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3724⟩⟩,⟨⟨⟨Z141,(R (R Z4356 u48 48) u112 112),Z141,Z141⟩,⟨Z1171,Z5688,Z1171,Z1171⟩,⟨Z2314,Z6703,Z2314,Z2314⟩,⟨(R u127 Z3165 127),(R Z7648 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4920 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1503,(R Z5982 u92 92),Z1503,Z1503⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6837,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z648 79),Z5115,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),Z6244,(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨Z2768,Z7297,Z2768,Z2768⟩,Z3534⟩,⟨⟨(R u79 Z786 79),(R Z5345 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2134,(R Z6464 u92 92),Z2134,Z2134⟩,⟨(R Z2990 u26 26),(R (R Z7514 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3794⟩⟩,⟨⟨⟨Z194,(R (R Z4696 u48 48) u112 112),Z194,Z194⟩,⟨(R Z1287 u81 81),(R (R Z5743 u48 48) u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2367,Z6744,Z2367,Z2367⟩,⟨Z3203,Z7688,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1542,Z6031,Z1542,Z1542⟩,⟨(R u113 Z2632 113),(R Z6877 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3324⟩,⟨⟨Z702,Z5167,Z702,Z702⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6311,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2815 63),(R Z7389 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3594⟩,⟨⟨Z949,(R Z5372 u86 86),Z949,Z949⟩,⟨Z2166,Z6528,Z2166,Z2166⟩,⟨(R u90 Z3010 90),(R (R (R Z7534 u24 24) u44 44) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z3848⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28757 ok28757)
