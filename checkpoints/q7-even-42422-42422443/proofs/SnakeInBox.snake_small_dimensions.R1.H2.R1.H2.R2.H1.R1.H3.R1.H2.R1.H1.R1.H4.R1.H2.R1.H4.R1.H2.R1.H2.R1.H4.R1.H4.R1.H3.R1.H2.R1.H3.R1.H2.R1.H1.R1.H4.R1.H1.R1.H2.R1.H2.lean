import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s36942 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473689) (lf 990910674673303564) (lf 90117)) (node (lf 303139) (lf 123158389325896) (lf 8560280150977884684358) (lf 303139)) (node (lf 57729259986953) (lf 8855274919476792344620) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 134155384815652) (lf 15906726091) (lf 15906726091))) (node (node (lf 4899151881) (lf 3162451) (lf 882796790993436708) (lf 4899151881)) (node (lf 7315234859) (lf 6862891436130552741904) (lf 7315234859) (lf 7315234859)) (node (lf 133605361377491) (lf 1135006070465953844) (lf 133605361377491) (lf 133605361377491)) (node (lf 17248952557) (lf 1044942878508122180) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224988445433233416) (lf 13086916643) (lf 8707628905994274553894) (lf 1224988445433233416)) (node (lf 3825639461) (lf 95663149137944) (lf 3825639461) (lf 3825639461)) (node (lf 1810525) (lf 1135030259721961544) (lf 1810525) (lf 1810525)) (node (lf 66528306077753) (lf 9002677715489687502856) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269787) (lf 783720904101576748) (lf 9003056040948131495986) (lf 1269787)) (node (lf 102816351084699) (lf 783712102706954268) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 1004384090159480844) (lf 1925283) (lf 1925283)) (node (lf 1153060609606910172) (lf 8117477194329896861704) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1597575) (lf 3424553) (lf 6789149498030877360148) (lf 1597575)) (node (lf 100617059360903) (lf 1135020366734786638) (lf 8560280157574954451026) (lf 100617059360903)) (node (lf 1810635) (lf 8265105209906579554348) (lf 1810635) (lf 1810635)) (node (lf 16175177963) (lf 1044940128051331110) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476787339) (lf 3277149) (lf 1062942977795899428) (lf 11476787339)) (node (lf 11745452175) (lf 810727103401459728) (lf 11745452175) (lf 11745452175)) (node (lf 64327135043605) (lf 8855446060660679245876) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315731) (lf 1099000918181838922) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570256915) (lf 963877532305375248) (lf 8707773021182350671910) (lf 5570256915)) (node (lf 134152566751380) (lf 1008906378532012056) (lf 134152566751380) (lf 134152566751380)) (node (lf 139103322218715) (lf 1008926169741606996) (lf 139103322218715) (lf 139103322218715)) (node (lf 136905641238713) (lf 7305658325498614562824) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6241361941) (lf 107214061240366) (lf 8117477220718175928376) (lf 6241361941)) (node (lf 8389091373) (lf 837755298235498524) (lf 8389091373) (lf 8389091373)) (node (lf 15906709733) (lf 1062954524816015372) (lf 15906709733) (lf 15906709733)) (node (lf 2056383) (lf 9003056017858387312648) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 7748461254658811691028) (lf 4630683653)) (node (lf 7046897701) (lf 1117010368419266646) (lf 7046897701) (lf 7046897701)) (node (lf 15906414733) (lf 7600896323561772761134) (lf 15906414733) (lf 15906414733)) (node (lf 7584211047) (lf 1098983323848310826) (lf 7584211047) (lf 7584211047))) (node (node (lf 95118293049483) (lf 3244397) (lf 945863679390810148) (lf 95118293049483)) (node (lf 16107536528) (lf 1080943082922999824) (lf 16107536528) (lf 16107536528)) (node (lf 8191327264458147414166) (lf 1135007169977679926) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 112434676543674628493180980) (lf 134155385634932) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46732801187861) (lf 13086818328) (lf 8707691958588081111082) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 981897974504865816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827035) (lf 105012756471820) (lf 1827035) (lf 1827035)) (node (lf 8255135803) (lf 7305712368694143107080) (lf 8255135803) (lf 8255135803))) (node (node (lf 188431) (lf 1135006070465912884) (lf 7748524331441874059332) (lf 188431)) (node (lf 565315) (lf 1080949679992766492) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 1004418175557320724) (lf 15638257863) (lf 15638257863)) (node (lf 8657969249) (lf 118756651335692) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 9002902902068126203924) (lf 11208302727)) (node (lf 129204361732267) (lf 1135043458626453624) (lf 129204361732267) (lf 129204361732267)) (node (lf 16175079631) (lf 819754093060210740) (lf 16175079631) (lf 16175079631)) (node (lf 8855513644349823500462) (lf 118760075100216) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154255887) (lf 3252619) (lf 120960775323684) (lf 3154255887)) (node (lf 6863008549520194945170) (lf 981870486713761816) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357961290) (lf 9298276008120105762874) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121147495) (lf 8117197971152999383048) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838675991) (lf 819744752848519196) (lf 7305739413381651562546) (lf 5838675991)) (node (lf 8120639541) (lf 1135039055815114776) (lf 8120639541) (lf 8120639541)) (node (lf 876647) (lf 1004403881100640264) (lf 876647) (lf 876647)) (node (lf 70926889558109) (lf 7453367386077380771848) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8191210140627507527822) (lf 107214866645050) (lf 1062968272469459012) (lf 8191210140627507527822)) (node (lf 47834058006599) (lf 7600869300864496861228) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803301) (lf 122607894986788) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178765) (lf 9002812825677532119052) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155655) (lf 3440927) (lf 9003001976861882023948) (lf 155655)) (node (lf 1368227) (lf 136352529055816) (lf 9003074066341757288518) (lf 1368227)) (node (lf 1663051) (lf 1008900880974020652) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 860288695038050342) (lf 16846250187) (lf 16846250187))) (node (node (lf 9195012228) (lf 3391829) (lf 1044926379994693668) (lf 9195012228)) (node (lf 59926403915789) (lf 8264843985735028801552) (lf 59926403915789) (lf 59926403915789)) (node (lf 1089988771729391762) (lf 9150512901047276126260) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1974505) (lf 1004413780866187334) (lf 1974505) (lf 1974505))) (node (node (lf 9731956877) (lf 734172510832263184) (lf 7231952430489609371686) (lf 9731956877)) (node (lf 64325255864357) (lf 98960878764056) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718605909) (lf 1008919572671791182) (lf 68725718605909) (lf 68725718605909)) (node (lf 13872528070710259417144) (lf 828737101985251336) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537361547) (lf 94568939323436) (lf 972885284000137272) (lf 10537361547)) (node (lf 855786745484361882) (lf 810733699665920028) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8929278100447367282850) (lf 860280996711710732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056879) (lf 972892977360420872) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1335443) (lf 3260715) (lf 972868788909555732) (lf 1335443)) (node (lf 819750800901554310) (lf 119859854393428) (lf 1098999269853921372) (lf 819750800901554310)) (node (lf 15906463941) (lf 9298140892434703007788) (lf 15906463941) (lf 15906463941)) (node (lf 139104396091621) (lf 1099000915765919782) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 118759201587236) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 9150395787665754980368) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426781003847) (lf 9298239976024551850036) (lf 65426781003847) (lf 65426781003847)) (node (lf 2007157) (lf 1044950575089516626) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 1080971122617221136) (lf 1044953871946678310) (lf 12013707411)) (node (lf 65424633258023) (lf 102259413696536) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103053766813) (lf 1135030259721961556) (lf 139103053766813) (lf 139103053766813)) (node (lf 141303956054201) (lf 8707610875103090622472) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 88521223348365) (lf 1135002774548742190) (lf 9002956965054864048184) (lf 88521223348365)) (node (lf 1024053) (lf 9150422815860589019164) (lf 1024053) (lf 1024053)) (node (lf 15906676933) (lf 122605478903828) (lf 15906676933) (lf 15906676933)) (node (lf 1958111) (lf 6789068428839538032652) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 8707691946493453205524) (lf 13221568645)) (node (lf 1333122668064718884) (lf 1080983770423492698) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 61028197556295) (lf 95663149350958) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960495) (lf 1004410480989077554) (lf 7449960495) (lf 7449960495))) (node (node (lf 95117487743109) (lf 3285391) (lf 1062957271447273508) (lf 95117487743109)) (node (lf 63225878437907) (lf 9298140877041540218896) (lf 63225878437907) (lf 63225878437907)) (node (lf 136904298930391) (lf 1008908577555415098) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104664576181) (lf 1099005865245966440) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 83418980840616371656237060) (lf 117658683621400) (lf 8560172049193664806954) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 123151745450008) (lf 1515577) (lf 1515577)) (node (lf 1585337444088922204) (lf 1004379691844468744) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 16980598971) (lf 8560090965708674318344) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319055) (lf 107214598209590) (lf 8707755023276515573828) (lf 1319055)) (node (lf 1614019) (lf 9298140883638609985564) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 1044940126843371540) (lf 16577781959) (lf 16577781959)) (node (lf 17249050865) (lf 6272640659568023879692) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 8560235087493820203028) (lf 11208417415)) (node (lf 129205167055019) (lf 819734300642705424) (lf 129205167055019) (lf 129205167055019)) (node (lf 1843345) (lf 9297978767246163886132) (lf 1843345) (lf 1843345)) (node (lf 13577380161132323242088) (lf 1062954527768805432) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301985295) (lf 3539321) (lf 1044956066809085988) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 1134992876326060056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439179) (lf 1080977167783411784) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130803) (lf 666607514057605128) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642899) (lf 107212853280796) (lf 7305793456577180106802) (lf 14429642899)) (node (lf 8120639513) (lf 774704902646890524) (lf 8120639513) (lf 8120639513)) (node (lf 106994141370981130044981282) (lf 909832137216704520) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389501021) (lf 8560172030501967134728) (lf 8389501021) (lf 8389501021))) (node (node (lf 270365) (lf 1008913531397734458) (lf 8707908145663846449220) (lf 270365)) (node (lf 98531217821732469624815622) (lf 8855247897879028072492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136355080093924) (lf 111063492804644) (lf 136355080093924) (lf 136355080093924)) (node (lf 3293453) (lf 8117396131735627300876) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 828743699055018004) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 113262784577614) (lf 1098997069891141706) (lf 88255274414894044026257412)) (node (lf 12175328519691862294538) (lf 927836086876094508) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941613) (lf 891817740720455718) (lf 1941613) (lf 1941613))) (node (node (lf 2885787659) (lf 3424599) (lf 828755793682972708) (lf 2885787659)) (node (lf 130303739125901) (lf 8264916043329066860560) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327672045651) (lf 1008905279020630068) (lf 64327672045651) (lf 64327672045651)) (node (lf 7852679219) (lf 1062972120894373958) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805715085) (lf 878304191582781456) (lf 8707691956389057855526) (lf 10805715085)) (node (lf 7852171285) (lf 1008905279020367896) (lf 7852171285) (lf 7852171285)) (node (lf 53332555767837) (lf 8265123242996786741326) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905775554745) (lf 118756382900232) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698111123) (lf 963864889196724268) (lf 9002893914660080746552) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 8855247889082935050268) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 1004410478438940684) (lf 7047258181) (lf 7047258181)) (node (lf 2105595) (lf 9002956938666584981512) (lf 2105595) (lf 2105595)))) (node (node (node (lf 872488965) (lf 3457327) (lf 6789167512429386874900) (lf 872488965)) (node (lf 8486322024707295297670) (lf 131952334995540) (lf 9003056064037875679324) (lf 8486322024707295297670)) (node (lf 1810629) (lf 9150666019036560490540) (lf 1810629) (lf 1810629)) (node (lf 16175177901) (lf 909832139498405930) (lf 16175177901) (lf 16175177901))) (node (node (lf 80999653353768227677749252) (lf 3539297) (lf 882806686598234148) (lf 80999653353768227677749252)) (node (lf 16174669997) (lf 9297996761853464100880) (lf 16174669997) (lf 16174669997)) (node (lf 12618104422856248573974) (lf 9150422830154240180278) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727597867093) (lf 1099000918718709842) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013756563) (lf 107212852920344) (lf 9003001991155533185062) (lf 12013756563)) (node (lf 101717107957927) (lf 1135009369000722456) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353181) (lf 9150666042126304673878) (lf 16980353181) (lf 16980353181)) (node (lf 9445854497302812229816) (lf 7305676339897124077576) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8117288054694580748428) (lf 107214463893556) (lf 1098997068683182136) (lf 8117288054694580748428)) (node (lf 8389042205) (lf 981870486714122268) (lf 8389042205) (lf 8389042205)) (node (lf 7449944167) (lf 1004396185324437524) (lf 7449944167) (lf 7449944167)) (node (lf 2105473) (lf 8117234002149041668108) (lf 2105473) (lf 2105473)))) (node (node (node (lf 882786900221427845) (lf 3522881) (lf 972885281584218132) (lf 882786900221427845)) (node (lf 1400875) (lf 1080987068958376032) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 9298086850338686091310) (lf 13893198023) (lf 13893198023)) (node (lf 16175194343) (lf 990896933328093234) (lf 16175194343) (lf 16175194343))) (node (node (lf 95118293049477) (lf 3482023) (lf 1062958370958917668) (lf 95118293049477)) (node (lf 92487031319405306755432466) (lf 9298275985030361579536) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16644776150) (lf 1080966172667183162) (lf 16644776150) (lf 16644776150)) (node (lf 139104664461493) (lf 630578717038575624) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85771907383428) (lf 131952334995480) (lf 972888581595545642) (lf 85771907383428)) (node (lf 3825655833) (lf 1080981565829988376) (lf 3825655833) (lf 3825655833)) (node (lf 15101305049) (lf 122604673597448) (lf 15101305049) (lf 15101305049)) (node (lf 16846250171) (lf 7305739390291907379208) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269903) (lf 1116999922186387510) (lf 8707773037675025088580) (lf 1269903)) (node (lf 1613893) (lf 9298239962830412316700) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1099000914557960212) (lf 1908841) (lf 1908841)) (node (lf 1157563659344281824) (lf 8560036924712169029644) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1122313) (lf 3260747) (lf 1062968269248233492) (lf 1122313)) (node (lf 8633859947400709554314) (lf 963849490866044944) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 8855274923874838855732) (lf 1728595) (lf 1728595)) (node (lf 1657395039200706664) (lf 909834889686761540) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13892722831) (lf 3391869) (lf 1099005860212703268) (lf 13892722831)) (node (lf 31339638579221) (lf 927836086473162776) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733373595) (lf 131948912214088) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577880279) (lf 7231790284410349322248) (lf 16577880279) (lf 16577880279))) (node (node (lf 963870385950048390) (lf 107212853379100) (lf 9002893911361545863218) (lf 963870385950048390)) (node (lf 136351858475188) (lf 8043555121041219354652) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876163) (lf 122610043125768) (lf 1876163) (lf 1876163)) (node (lf 139105067180253) (lf 7748524298456525225992) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6509830169) (lf 1116999922454822970) (lf 972892981521170502) (lf 6509830169)) (node (lf 127008023044231) (lf 819749695013699628) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449976939) (lf 14497079332) (lf 7449976939) (lf 7449976939)) (node (lf 3490065) (lf 972885281047347212) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 118757188206612) (lf 1597573)) (node (lf 30239724199943) (lf 1080977171206242382) (lf 9003074068540780544074) (lf 30239724199943)) (node (lf 14698504331) (lf 981879282807242796) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314407980) (lf 1004418176765280294) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9597722763) (lf 3473755) (lf 945849385739436068) (lf 9597722763)) (node (lf 1360112928808026126) (lf 783705505637187600) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 64327135158293) (lf 9298122882434240004148) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 1004423676739420234) (lf 16443662547) (lf 16443662547))) (node (node (lf 1319057) (lf 927848735286345744) (lf 8560172046994641551398) (lf 1319057)) (node (lf 134702322573461) (lf 837769590141796376) (lf 134702322573461) (lf 134702322573461)) (node (lf 12839492374438441861148) (lf 981902372551442516) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141303956283625) (lf 1098953083654012936) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8043618171440365453450) (lf 1135001675037114412) (lf 8707755016679445807160) (lf 8043618171440365453450)) (node (lf 1024059) (lf 9150404801462079504412) (lf 1024059) (lf 1024059)) (node (lf 7315693605) (lf 118760074739724) (lf 7315693605) (lf 7315693605)) (node (lf 2105535) (lf 1098997065461956616) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409392645) (lf 3227955) (lf 9002812830075578630164) (lf 1409392645)) (node (lf 3825524745) (lf 138551552344148) (lf 3825524745) (lf 3825524745)) (node (lf 1810573) (lf 810743596075876398) (lf 1810573) (lf 1810573)) (node (lf 16980484269) (lf 990896932791222314) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887652997285959254020) (lf 3211625) (lf 1044936275599491108) (lf 9887652997285959254020)) (node (lf 16107552940) (lf 1116971880478736400) (lf 16107552940) (lf 16107552940)) (node (lf 135804250415303) (lf 1080963973643829302) (lf 135804250415303) (lf 135804250415303)) (node (lf 112434676557187077582389332) (lf 127558315868264) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 46731190509587) (lf 100066497314840) (lf 9002812842170206535722) (lf 46731190509587)) (node (lf 135802102669479) (lf 131948912115736) (lf 135802102669479) (lf 135802102669479)) (node (lf 778331) (lf 9150666047623862812768) (lf 778331) (lf 778331)) (node (lf 2056315) (lf 8560054936911655288840) (lf 2056315) (lf 2056315))) (node (node (lf 990879889489035404) (lf 981883685752750132) (lf 8707908139066776682552) (lf 990879889489035404)) (node (lf 1564855) (lf 1134992876326420508) (lf 1564855) (lf 1564855)) (node (lf 7449927719) (lf 882810540257738772) (lf 7449927719) (lf 7449927719)) (node (lf 1056893) (lf 801717702841630732) (lf 1056893) (lf 1056893)))) (node (node (node (lf 4764917767) (lf 3227973) (lf 7748524305053594992660) (lf 4764917767)) (node (lf 90068884478223274941366282) (lf 1117024659922944112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 1116988373153251374) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 1099000916571226162) (lf 16040943791) (lf 16040943791))) (node (node (lf 6346382602072256233604) (lf 3228021) (lf 1062960569982205988) (lf 6346382602072256233604)) (node (lf 102816485367955) (lf 819740897712504856) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133398278219) (lf 9150593969139103825978) (lf 51133398278219) (lf 51133398278219)) (node (lf 1117027414004498612) (lf 7231754255613330292744) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 98966516703364) (lf 138551552344088) (lf 1062968270724628522) (lf 98966516703364)) (node (lf 466997) (lf 1080987063388209176) (lf 466997) (lf 466997)) (node (lf 9445746397716005191840) (lf 1004396184519131144) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 68727732084829) (lf 8117396129536604045320) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1564823) (lf 107214866546746) (lf 8560235113882099269700) (lf 1564823)) (node (lf 11953940565910645915652) (lf 783720898799976492) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584161865) (lf 122606955348004) (lf 7584161865) (lf 7584161865)) (node (lf 3252619) (lf 7231889365801174908940) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1677795333) (lf 3440975) (lf 9003056024455457079316) (lf 1677795333)) (node (lf 3020251173) (lf 1116971880478343184) (lf 3020251173) (lf 3020251173)) (node (lf 50033618214931) (lf 98961684234292) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194345) (lf 118760410701892) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892968591) (lf 3441023) (lf 7453250308979743342630) (lf 13892968591)) (node (lf 7852171315) (lf 1116987273641295896) (lf 7852171315) (lf 7852171315)) (node (lf 8191345281055680184474) (lf 1008926169741606984) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577650871) (lf 972858892499451912) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428900450345598996) (lf 1116982328255512604) (lf 972892980178993202) (lf 10330428900450345598996)) (node (lf 16644513972) (lf 9297933718055750565916) (lf 16644513972) (lf 16644513972)) (node (lf 1892547) (lf 1062972116733624328) (lf 1892547) (lf 1892547)) (node (lf 139104664527069) (lf 8707754990291166740488) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10805813393) (lf 113262784528456) (lf 990910678565617734) (lf 10805813393)) (node (lf 1035945575395639430) (lf 7600896322462261133356) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181262891) (lf 127556167467044) (lf 7181262891) (lf 7181262891)) (node (lf 3293461) (lf 8707754992490189996044) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3490073) (lf 1044953870201847820) (lf 155653)) (node (lf 319523) (lf 131952334995528) (lf 9003002008747719229510) (lf 319523)) (node (lf 57729259970569) (lf 9150422824656682041388) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 860280998456541222) (lf 15906726059) (lf 15906726059))) (node (node (lf 79174032212100) (lf 3227987) (lf 909818389160312868) (lf 79174032212100)) (node (lf 59926403964941) (lf 702640711539064848) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410953375891) (lf 927840484922605620) (lf 120410953375891) (lf 120410953375891)) (node (lf 1974509) (lf 1062957277017636932) (lf 1974509) (lf 1974509))) (node (node (lf 1224996691971784716) (lf 138551552344099) (lf 7453286337776762372134) (lf 1224996691971784716)) (node (lf 3825639445) (lf 1135002771930857496) (lf 3825639445) (lf 3825639445)) (node (lf 53332555817045) (lf 1117024657037197384) (lf 53332555817045) (lf 53332555817045)) (node (lf 13872528070710259515496) (lf 747672307484622856) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6107144219) (lf 878301994438541356) (lf 9003074055346641010738) (lf 6107144219)) (node (lf 138001260109995) (lf 9297942725255005323292) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 105012755988492) (lf 1990851) (lf 1990851)) (node (lf 1139548161054703836) (lf 8560199052099731406856) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1204363) (lf 3457321) (lf 7231871355800711905300) (lf 1204363)) (node (lf 127005875364007) (lf 1135020368882270286) (lf 9003002015344788996178) (lf 127005875364007)) (node (lf 1941707) (lf 8855401020266358947884) (lf 1941707) (lf 1941707)) (node (lf 16980484331) (lf 1062954526560845862) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476885643) (lf 3318163) (lf 828760191729549348) (lf 11476885643)) (node (lf 16040452267) (lf 7896017190651223769104) (lf 16040452267) (lf 16040452267)) (node (lf 12544308438262509879316) (lf 9150593965840568942644) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16846315699) (lf 118761350226002) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570453523) (lf 981891930814890000) (lf 8560235097389424853030) (lf 5570453523)) (node (lf 134152768102548) (lf 1080963973643681816) (lf 134152768102548) (lf 134152768102548)) (node (lf 123709890977949) (lf 1080983764853276756) (lf 123709890977949) (lf 123709890977949)) (node (lf 136905641107641) (lf 972868788104249352) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6241361933) (lf 107214061338670) (lf 8560199078488010473528) (lf 6241361933)) (node (lf 8389091357) (lf 8043618171436002656284) (lf 8389091357) (lf 8389091357)) (node (lf 16443580645) (lf 1098983321835044876) (lf 16443580645) (lf 16443580645)) (node (lf 2023663) (lf 9003074032256896827400) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630814725) (lf 3178813) (lf 972878684514353172) (lf 4630814725)) (node (lf 7046733833) (lf 1135024766928781398) (lf 7046733833) (lf 7046733833)) (node (lf 15906611341) (lf 837765193840148526) (lf 15906611341) (lf 15906611341)) (node (lf 7584211023) (lf 860288695843356722) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246859) (lf 3260781) (lf 118760409694244) (lf 10537246859)) (node (lf 1466419) (lf 1134986279256752144) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 9298167919530025418806) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 112434676557187076642734132) (lf 1044956072647655516) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 83417800140907063963435012) (lf 113260637044760) (lf 7305793452179133595690) (lf 83417800140907063963435012)) (node (lf 9076653869361651925142) (lf 1117005965339246616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827031) (lf 14497079391) (lf 1827031) (lf 1827031)) (node (lf 16980599027) (lf 7748434226463977652232) (lf 16980599027) (lf 16980599027))) (node (node (lf 10551960966120767406094) (lf 837769597188259894) (lf 972886384317087812) (lf 10551960966120767406094)) (node (lf 581699) (lf 1134992876326518812) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 118760074805268) (lf 15638257831) (lf 15638257831)) (node (lf 1056881) (lf 990868890009763852) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 972888580119150612) (lf 13355786375)) (node (lf 102815948431499) (lf 702640708586242064) (lf 102815948431499) (lf 102815948431499)) (node (lf 15101190289) (lf 819754093865517108) (lf 15101190289) (lf 15101190289)) (node (lf 1974385) (lf 118759604609080) (lf 1974385) (lf 1974385))) (node (node (lf 5301739535) (lf 3424633) (lf 127557845188644) (lf 5301739535)) (node (lf 8929061901273753084066) (lf 1008892084880637976) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357961242) (lf 113255335444552) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147479) (lf 8559919828922833928200) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838659603) (lf 837759151358033948) (lf 972878686527619122) (lf 5838659603)) (node (lf 66524279119897) (lf 6641602571436743295004) (lf 66524279119897) (lf 66524279119897)) (node (lf 942187) (lf 882810539452432392) (lf 942187) (lf 942187)) (node (lf 68727329366109) (lf 7748515291257270468616) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1318945) (lf 963872585778118714) (lf 1098997069488488516) (lf 1318945)) (node (lf 56630151028807) (lf 810742496564248620) (lf 56630151028807) (lf 56630151028807)) (node (lf 1117024664621465828) (lf 107764957872164) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195149) (lf 7231952416195958210572) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155659) (lf 3473695) (lf 8707908114877520871436) (lf 155659)) (node (lf 1400995) (lf 138546787188803) (lf 8117513259410799607882) (lf 1400995)) (node (lf 58829979639883) (lf 1080958476085690412) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250155) (lf 1004403883113906214) (lf 16846250155) (lf 16846250155))) (node (node (lf 9664798854) (lf 3424597) (lf 1062940778772611108) (lf 9664798854)) (node (lf 7315234829) (lf 9297861653864642740240) (lf 7315234829) (lf 7315234829)) (node (lf 1089990970752647314) (lf 9298086853637220974644) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2105585) (lf 1004418178912763974) (lf 2105585) (lf 2105585))) (node (node (lf 1187983) (lf 878287698908119056) (lf 972878685722312742) (lf 1187983)) (node (lf 64325255864341) (lf 927840484519739416) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398294557) (lf 1080977167783460942) (lf 51133398294557) (lf 51133398294557)) (node (lf 13872528070710125199416) (lf 882780298319003656) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12550643867) (lf 107213927022636) (lf 8117450199120411656248) (lf 12550643867)) (node (lf 1126004372998078634) (lf 810733700471226396) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876069) (lf 860285394758287372) (lf 1876069) (lf 1876069)) (node (lf 1007727) (lf 8117513223126915891208) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597587) (lf 3309867) (lf 8117315071340380995604) (lf 1597587)) (node (lf 1035927981531652258) (lf 123151745450019) (lf 1062977069904658536) (lf 1035927981531652258)) (node (lf 15906611403) (lf 8855446056262632734764) (lf 15906611403) (lf 15906611403)) (node (lf 16175177957) (lf 860288695306485802) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155085) (lf 3473761) (lf 990889780730806308) (lf 1155085)) (node (lf 131403384971431) (lf 9297969740255699828752) (lf 131403384971431) (lf 131403384971431)) (node (lf 47834326425623) (lf 9298276004821570879540) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727597867123) (lf 1062964973599031378) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161191059) (lf 1116982327450206224) (lf 1098997067475222566) (lf 14161191059)) (node (lf 11437233557518980268054) (lf 102260219002904) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 16980386013) (lf 1117024657037197396) (lf 16980386013) (lf 16980386013)) (node (lf 136904835801273) (lf 9002758780282980319240) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121506840682645) (lf 1135014320159031342) (lf 990910677626093624) (lf 121506840682645)) (node (lf 368669) (lf 9297996768450533867548) (lf 368669) (lf 368669)) (node (lf 16443547845) (lf 860278798225293332) (lf 16443547845) (lf 16443547845)) (node (lf 1958079) (lf 7231790286609372577804) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 9002839851673342902292) (lf 10000375941)) (node (lf 1333122666856742920) (lf 1117012567442522202) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 12322848423038629232654) (lf 1008901980485648430) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7449927759) (lf 1004413779524010034) (lf 7449927759) (lf 7449927759))) (node (node (lf 95118293082253) (lf 3375473) (lf 1098986069003108388) (lf 95118293082253)) (node (lf 92484965266054652776169490) (lf 9150593946049359642640) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 136354476007638) (lf 1080966172667084858) (lf 136354476007638) (lf 136354476007638)) (node (lf 139104933028069) (lf 1099008064269221996) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 99516339626131) (lf 117660831105048) (lf 8707746001783609655338) (lf 99516339626131)) (node (lf 3825655861) (lf 131948912214040) (lf 3825655861) (lf 3825655861)) (node (lf 12987084341976450695200) (lf 860268901815189512) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16846315739) (lf 8707664918298619166728) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564833) (lf 981891933365026870) (lf 9002902928456405270596) (lf 1564833)) (node (lf 1630403) (lf 8855446047466539712540) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 1062954525352886292) (lf 16577781927) (lf 16577781927)) (node (lf 17249050849) (lf 6567788564747913576460) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355901063) (lf 3539273) (lf 9002956945263654748180) (lf 13355901063)) (node (lf 129204361715851) (lf 837748699420622864) (lf 129204361715851) (lf 129204361715851)) (node (lf 1974417) (lf 837768491569725492) (lf 1974417) (lf 1974417)) (node (lf 1657386792662171752) (lf 1062972119954849848) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956875) (lf 3187075) (lf 1062970465587003428) (lf 9731956875)) (node (lf 1482805) (lf 810742494416699416) (lf 1482805) (lf 1482805)) (node (lf 138003542139091) (lf 1135020364117164104) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130791) (lf 6124985639985762959368) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159239) (lf 927831143905607708) (lf 972885283597484082) (lf 12282159239)) (node (lf 8120639513) (lf 7600833263271384809500) (lf 8120639513) (lf 8120639513)) (node (lf 1892581) (lf 1004413776705437704) (lf 1892581) (lf 1892581)) (node (lf 114852675792889672658419804) (lf 8707745983091911983112) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6509830173) (lf 1080966176089964602) (lf 9003056050843736145988) (lf 6509830173)) (node (lf 98531217821735768159698950) (lf 9150395803058917769260) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355549880550) (lf 122609103093796) (lf 136355549880550) (lf 136355549880550)) (node (lf 3326221) (lf 8560117989505461846028) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 882786895388770324) (lf 1138821)) (node (lf 1368103) (lf 963883583041880142) (lf 9003002010946742485066) (lf 1368103)) (node (lf 14698537163) (lf 8265069181109560524844) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930605) (lf 909832139229970470) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033271307) (lf 3490135) (lf 882798990016725028) (lf 5033271307)) (node (lf 15906218125) (lf 8855211853688846254096) (lf 15906218125) (lf 15906218125)) (node (lf 51132995624981) (lf 1080962874132299828) (lf 51132995624981) (lf 51132995624981)) (node (lf 7718199347) (lf 1004418179181199434) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187981) (lf 89619861930000) (lf 9002839861568947552294) (lf 1187981)) (node (lf 64324987297813) (lf 1080962874132037656) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725987057693) (lf 9298140911126400680014) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905775456473) (lf 990866690986508296) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12550627467) (lf 981879287706239020) (lf 972886383511781432) (lf 12550627467)) (node (lf 483381) (lf 9150395794262824747036) (lf 483381) (lf 483381)) (node (lf 7047258149) (lf 909832137485139980) (lf 7047258149) (lf 7047258149)) (node (lf 2105591) (lf 990910674404868104) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 7305712375291212873748) (lf 1409359877)) (node (lf 3825524773) (lf 131954482479188) (lf 9003074078436385194076) (lf 3825524773)) (node (lf 1941701) (lf 9298239971626505338924) (lf 1941701) (lf 1941701)) (node (lf 16980484325) (lf 945860936517435434) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887580933094851559428) (lf 3162467) (lf 891813885987192868) (lf 9887580933094851559428)) (node (lf 16174669969) (lf 79170474934288) (lf 16174669969) (lf 16174669969)) (node (lf 119311441748167) (lf 9297996782744185028662) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306045013) (lf 120960776134748) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14161240211) (lf 94568939094040) (lf 8707908129171172032550) (lf 14161240211)) (node (lf 101717107957911) (lf 5637734424) (lf 101717107957911) (lf 101717107957911)) (node (lf 1135030266232520860) (lf 8855446081551400173658) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9187586568371679461560) (lf 7453250292487068925960) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 990879889489084564) (lf 98966985932852) (lf 8560280143281303289912) (lf 990879889489084564)) (node (lf 8388976669) (lf 1008892084880998428) (lf 8388976669) (lf 8388976669)) (node (lf 7986815079) (lf 860285395295158292) (lf 7986815079) (lf 7986815079)) (node (lf 8658067577) (lf 8559955859918876213260) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1105927) (lf 3547567) (lf 8117450179329202356244) (lf 1105927)) (node (lf 32438747504683) (lf 1117015865977405536) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714439) (lf 963865983540953134) (lf 16040714439) (lf 16040714439)) (node (lf 16175194319) (lf 1044940128856637490) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537246853) (lf 3506545) (lf 1098987168514752548) (lf 10537246853)) (node (lf 102816619602099) (lf 774704900767711256) (lf 102816619602099) (lf 102816619602099)) (node (lf 136354476007638) (lf 1135009369000935482) (lf 136354476007638) (lf 136354476007638)) (node (lf 1135043461982863588) (lf 6124949611188743929864) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 98966516703378) (lf 131954482479128) (lf 8560199070791429079082) (lf 98966516703378)) (node (lf 8120639543) (lf 1008926169741606936) (lf 8120639543) (lf 8120639543)) (node (lf 123709890961569) (lf 860278797419986952) (lf 123709890961569) (lf 123709890961569)) (node (lf 16846119099) (lf 7453313342881852227592) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564827) (lf 1135007172595253302) (lf 9002920942854914785348) (lf 1564827)) (node (lf 11953940565910847266882) (lf 9298275991627431346204) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7047258185) (lf 105014500835364) (lf 7047258185) (lf 7047258185)) (node (lf 3162371) (lf 8707610877302113878028) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1140924423) (lf 3293515) (lf 1098997066267262996) (lf 1140924423)) (node (lf 8633913990596238000266) (lf 981863889643962384) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033618231379) (lf 9150422829054728552500) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192107241) (lf 1004413780731969604) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745222795) (lf 3416479) (lf 1099008059235991588) (lf 11745222795)) (node (lf 64325255864371) (lf 94563637493784) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003407855819) (lf 136347495596104) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577880247) (lf 7305577260705321746440) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 981874339434151964) (lf 972886383109128242) (lf 31337759285257)) (node (lf 136351858475188) (lf 8264916049926136627228) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876131) (lf 990896930509520904) (lf 1876131) (lf 1876131)) (node (lf 141304224719085) (lf 972886380290555912) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270353) (lf 1135009371618508858) (lf 8117513257211776352326) (lf 270353)) (node (lf 1035945575865442498) (lf 8264961094718503436332) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315742795) (lf 14967046180) (lf 7315742795) (lf 7315742795)) (node (lf 3522833) (lf 8560172032700990390284) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 990873288056274964) (lf 1138823)) (node (lf 56628540203047) (lf 1080977173353726030) (lf 990910679370924114) (lf 56628540203047)) (node (lf 120410416439435) (lf 1008900880974118956) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788191944845590572) (lf 118760074952742) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10403029131) (lf 3490139) (lf 118758664650788) (lf 10403029131)) (node (lf 1360147563759878158) (lf 6715425569931664982032) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 64327672045637) (lf 8265123228703135580212) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662515) (lf 1044946177043005514) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 89619862028304) (lf 8707745999584586399782) (lf 1204243)) (node (lf 134702591025301) (lf 100060390408216) (lf 134702591025301) (lf 134702591025301)) (node (lf 12839492372788973043740) (lf 1008923970718318676) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141303956283609) (lf 6272640657369000624136) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1286173) (lf 1135014320024813612) (lf 9002902921859335503928) (lf 1286173)) (node (lf 3959857181) (lf 9297978754052024352796) (lf 3959857181) (lf 3959857181)) (node (lf 7852564549) (lf 122610043158540) (lf 7852564549) (lf 7852564549)) (node (lf 2056439) (lf 8560280116893024223240) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483134469) (lf 3277107) (lf 7231952420594004721684) (lf 2483134469)) (node (lf 7046897703) (lf 981902379597906006) (lf 7046897703) (lf 7046897703)) (node (lf 1941645) (lf 9297969756748374245422) (lf 1941645) (lf 1941645)) (node (lf 9298240007368016167084) (lf 1044940128319766570) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887652997286160605188) (lf 3309929) (lf 1062950674377408548) (lf 9887652997286160605188)) (node (lf 131953073684624) (lf 1134986279256653840) (lf 131953073684624) (lf 131953073684624)) (node (lf 119311441649815) (lf 1135007169977581622) (lf 119311441649815) (lf 119311441649815)) (node (lf 112434676557187077582389300) (lf 129756869156972) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 29139004497941) (lf 107214597963800) (lf 7453313361573549899818) (lf 29139004497941)) (node (lf 100617327796375) (lf 136347495497752) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 9298240000213807661152) (lf 778327) (lf 778327)) (node (lf 8389615707) (lf 8707628889501600137224) (lf 8389615707) (lf 8389615707))) (node (node (lf 270359) (lf 1008913530995081268) (lf 9003056044246666379320) (lf 270359)) (node (lf 1564847) (lf 7896134290838605381660) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 1004410478975811604) (lf 6912794663) (lf 6912794663)) (node (lf 8658034801) (lf 828739301008506892) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 972886381095862292) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 1117024662070427760) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1843407) (lf 1135002771931168814) (lf 1843407) (lf 1843407)) (node (lf 16040911055) (lf 882810542673657912) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 3277173) (lf 118761349333028) (lf 1171471)) (node (lf 133603213615283) (lf 837755296490422296) (lf 133603213615283) (lf 133603213615283)) (node (lf 67626206978131) (lf 9298167921729048674362) (lf 67626206978131) (lf 67626206978131)) (node (lf 1135041812513980596) (lf 7305541231908302716936) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 774708756574732316) (lf 8707854088174666743850) (lf 1237015)) (node (lf 3825639449) (lf 1117015860944044056) (lf 3825639449) (lf 3825639449)) (node (lf 876645) (lf 860285394489851912) (lf 876645) (lf 876645)) (node (lf 68727732019293) (lf 8560117987306438590472) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1826967) (lf 927843788759089210) (lf 9002956971651933814852) (lf 1826967)) (node (lf 15369543813) (lf 6715425585324827770924) (lf 15369543813) (lf 15369543813)) (node (lf 8121032777) (lf 105015306240036) (lf 8121032777) (lf 8121032777)) (node (lf 3285391) (lf 7305676342096147333132) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1677860873) (lf 3457359) (lf 765703198936973348) (lf 1677860873)) (node (lf 24741897609229) (lf 1134986279256260624) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020456222141603906) (lf 1008905279020531764) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974511) (lf 122610043617348) (lf 1974511) (lf 1974511))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 7748398214159633039398) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 1135001672419213336) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675162) (lf 1135026961187029064) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2039929) (lf 8117233999950018412552) (lf 2039929) (lf 2039929))) (node (node (lf 10330428896601853558792) (lf 1116999920441557020) (lf 8117513246216660074546) (lf 10330428896601853558792)) (node (lf 1531963) (lf 6641611578635998052380) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 1098983321566609416) (lf 1892515) (lf 1892515)) (node (lf 9445872513900345131228) (lf 9002902895471056437256) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15100813469) (lf 13086916680) (lf 1044953874094161990) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 837764094328520748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 109412288176133265261412394) (lf 129755190755364) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3326229) (lf 972892977628856332) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 286725) (lf 3522841) (lf 1062968268711362572) (lf 286725)) (node (lf 352291) (lf 131954482479176) (lf 8707908146763358076998) (lf 352291)) (node (lf 1477237857281687560) (lf 9297996777246626889772) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040943819) (lf 1004396186532397094) (lf 16040943819) (lf 16040943819))) (node (node (lf 79174032212100) (lf 3277139) (lf 118758396182564) (lf 79174032212100)) (node (lf 3020201997) (lf 702640712344371216) (lf 3020201997) (lf 3020201997)) (node (lf 1089990970954113218) (lf 8265069185507607035956) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 17248952553) (lf 1098986074036666436) (lf 17248952553) (lf 17248952553))) (node (node (lf 1224996691971784712) (lf 89619861536784) (lf 8117369124431514189862) (lf 1224996691971784712)) (node (lf 7852204085) (lf 819754091852234776) (lf 7852204085) (lf 7852204085)) (node (lf 68725987057755) (lf 1135039055815114824) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872528070710259515448) (lf 765686706262540296) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6107389979) (lf 837764099630121004) (lf 7305793459875714990136) (lf 6107389979)) (node (lf 138001260109979) (lf 6715425576528734748700) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 122604942032908) (lf 1990819) (lf 1990819)) (node (lf 1153060609204256988) (lf 8707773004689676255240) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1335435) (lf 3162411) (lf 7453232284685629177876) (lf 1335435)) (node (lf 127005338427527) (lf 117660831105108) (lf 9003056058540317540434) (lf 127005338427527)) (node (lf 1663117) (lf 8265123224305089069100) (lf 1663117) (lf 1663117)) (node (lf 139104127639725) (lf 1062972118746890278) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624369291) (lf 3375457) (lf 882803388063301668) (lf 13624369291)) (node (lf 11745419407) (lf 8264952072126085890064) (lf 11745419407) (lf 11745419407)) (node (lf 12544308438262509764628) (lf 9298167918430513791028) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16309182643) (lf 122610043732050) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 1008913528579162128) (lf 9002956955159259398182) (lf 10134659219)) (node (lf 1499191) (lf 1116992771199516696) (lf 1499191) (lf 1499191)) (node (lf 16980353243) (lf 1135026961187029076) (lf 16980353243) (lf 16980353243)) (node (lf 141303956185305) (lf 8117315064743311228936) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 86322065875085) (lf 1008913530592428078) (lf 972892980581646392) (lf 86322065875085)) (node (lf 434221) (lf 8264979100320919928860) (lf 434221) (lf 434221)) (node (lf 15638241477) (lf 1099000914021089292) (lf 15638241477) (lf 15638241477)) (node (lf 2023647) (lf 666609713080860684) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9463472261) (lf 3277117) (lf 8117396136133673811988) (lf 9463472261)) (node (lf 7046897673) (lf 1008926174237950042) (lf 7046897673) (lf 7046897673)) (node (lf 1062970471896088716) (lf 9150422825756193669166) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7584210991) (lf 1004403883919212594) (lf 7584210991) (lf 7584210991))) (node (node (lf 11610988683) (lf 3309933) (lf 990899676335603748) (lf 11610988683)) (node (lf 63225878454323) (lf 9150548910053085855760) (lf 63225878454323) (lf 63225878454323)) (node (lf 9076798002144061472918) (lf 9298239977124063477814) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104933028083) (lf 1098999268176199772) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83418980840614172431630340) (lf 113262784528408) (lf 972885283060613162) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 117653516222488) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827023) (lf 127556167467103) (lf 1827023) (lf 1827023)) (node (lf 16980599019) (lf 972875385174114312) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319067) (lf 107214598111286) (lf 8117459212916736180292) (lf 1319067)) (node (lf 614467) (lf 8265123215508996046876) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 122610043224084) (lf 16040911047) (lf 16040911047)) (node (lf 1056865) (lf 1044912086343516172) (lf 1056865) (lf 1056865)))) (node (node (node (lf 11208351879) (lf 3375433) (lf 972892978165727252) (lf 11208351879)) (node (lf 129205167038635) (lf 774698303697911824) (lf 129205167038635) (lf 129205167038635)) (node (lf 16174932113) (lf 8264961099116549947444) (lf 16174932113) (lf 16174932113)) (node (lf 70926084186217) (lf 122610043519032) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301723147) (lf 3449251) (lf 129756868476964) (lf 5301723147)) (node (lf 8929043885775664726162) (lf 1080949679992307736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608357357895706) (lf 981897974504865864) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147447) (lf 8707493781512778776584) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 878304192388087836) (lf 8560118010396182773810) (lf 5838921751)) (node (lf 466969) (lf 6715389547731715719196) (lf 466969) (lf 466969)) (node (lf 876579) (lf 1004410478170505224) (lf 876579) (lf 876579)) (node (lf 8389566573) (lf 972885280778911752) (lf 8389566573) (lf 8389566573))) (node (node (lf 2214830105) (lf 981886984287633466) (lf 8560280149878373056580) (lf 2214830105)) (node (lf 47834057990151) (lf 7896017206044386557996) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117024664621465828) (lf 122608700391460) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244301) (lf 7305739392490930634764) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286739) (lf 3490079) (lf 747678904554389524) (lf 286739)) (node (lf 1466531) (lf 138551552344136) (lf 990910678834053194) (lf 1466531)) (node (lf 50033081278475) (lf 1116987273641525292) (lf 50033081278475) (lf 50033081278475)) (node (lf 15772246187) (lf 882810541465698342) (lf 15772246187) (lf 15772246187))) (node (node (lf 9664798852) (lf 3359063) (lf 1098969576328445988) (lf 9664798852)) (node (lf 11611234445) (lf 6641602564839673528336) (lf 11611234445) (lf 11611234445)) (node (lf 8929206034056095482002) (lf 963869282075836468) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1990771) (lf 122610043633734) (lf 1990771) (lf 1990771))) (node (node (lf 9731940489) (lf 878301992559493136) (lf 8117396146029278461990) (lf 9731940489)) (node (lf 3557072917) (lf 98961684070424) (lf 3557072917) (lf 3557072917)) (node (lf 68725718605853) (lf 1135020364117213262) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775554793) (lf 891787497707962376) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698127515) (lf 927836092177694764) (lf 8560172056890246201400) (lf 14698127515)) (node (lf 1126004372998078618) (lf 8043591149838238384156) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315726437) (lf 860288693293219852) (lf 7315726437) (lf 7315726437)) (node (lf 974959) (lf 8560235080896750436360) (lf 974959) (lf 974959)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 8560036929110215540756) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 123156241842260) (lf 1099005866923688040) (lf 1035923583015338118)) (node (lf 14832722061) (lf 9150593961442522431532) (lf 14832722061) (lf 14832722061)) (node (lf 16980517101) (lf 882810541734133802) (lf 16980517101) (lf 16980517101))) (node (node (lf 15944059559947) (lf 3490145) (lf 1044932977064558628) (lf 15944059559947)) (node (lf 8781505959233624260750) (lf 9150404794865009737744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672326) (lf 837769591081353270) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329415221) (lf 1062972121699680338) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12013723795) (lf 1116999919636250640) (lf 8560280133385698639910) (lf 12013723795)) (node (lf 11437512781245968695318) (lf 1008908577555300376) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 15101304989) (lf 1135039055815114836) (lf 15101304989) (lf 15101304989)) (node (lf 9445854497302812360920) (lf 6789167505832317108232) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 121506572181645) (lf 837768497676632116) (lf 1044953873154637880) (lf 121506572181645)) (node (lf 1024045) (lf 85767544700956) (lf 1024045) (lf 1024045)) (node (lf 1099008067021611204) (lf 1004393986301149204) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 1827007) (lf 7748299120674179547148) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 7305793440084505690132) (lf 13221601413)) (node (lf 1333122668064718856) (lf 1135026963804553306) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 12322920488879339945998) (lf 927837186387722286) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449731119) (lf 118760075051058) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537279629) (lf 3441009) (lf 118760543928356) (lf 10537279629)) (node (lf 92487031319406406334308386) (lf 9298167898639304491024) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 15034163414) (lf 1135009369000837178) (lf 15034163414) (lf 15034163414)) (node (lf 139104933028021) (lf 1099008066416705644) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99516339626117) (lf 119859854393368) (lf 8560181056392919564330) (lf 99516339626117)) (node (lf 66524279136309) (lf 136347495596056) (lf 66524279136309) (lf 66524279136309)) (node (lf 12987084341976450695200) (lf 1004384089891045384) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16846315707) (lf 9002812823478508863496) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826977) (lf 1008913531129298998) (lf 972888583340376132) (lf 1826977)) (node (lf 1663171) (lf 9298167905236374257692) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 1062972117538930708) (lf 15503777959) (lf 15503777959)) (node (lf 17249018097) (lf 6789149493632830849036) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13356032135) (lf 3162443) (lf 990910675210174484) (lf 13356032135)) (node (lf 6862972516324592599178) (lf 79169669234704) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16175079569) (lf 837768492375031860) (lf 16175079569) (lf 16175079569)) (node (lf 1657395039200723052) (lf 1098983324787834936) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731956871) (lf 3219847) (lf 1098999263142838308) (lf 9731956871)) (node (lf 3825639475) (lf 819749693805658136) (lf 3825639475) (lf 3825639475)) (node (lf 121510733439131) (lf 119852807913544) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130775) (lf 6567707497755597504520) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642887) (lf 927848736091652124) (lf 8117450195821876772914) (lf 14429642887)) (node (lf 136901614297269) (lf 774704903452196892) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925349) (lf 945860934235734024) (lf 1925349) (lf 1925349)) (node (lf 139105067245805) (lf 9002893888271801679880) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2214797329) (lf 1080971125435793466) (lf 9003074065242245660740) (lf 2214797329)) (node (lf 127008023109831) (lf 9297969755648862617644) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355549880548) (lf 115461539381284) (lf 136355549880548) (lf 136355549880548)) (node (lf 3375377) (lf 8707691942095406694412) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 891794094777729044) (lf 1204357)) (node (lf 3691372583) (lf 981897981551394894) (lf 8707908148962381332554) (lf 3691372583)) (node (lf 13893197963) (lf 8855364991469339918380) (lf 13893197963) (lf 13893197963)) (node (lf 110016824881924623630630956) (lf 1004413778718703654) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5033287691) (lf 3359067) (lf 891806189405683748) (lf 5033287691)) (node (lf 129753983303820) (lf 9150359758868735950864) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327135158341) (lf 1116991671688134708) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 118760813355082) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805715081) (lf 107212047974416) (lf 7748515307749944885286) (lf 10805715081)) (node (lf 101716973740181) (lf 1116991671687872536) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725718556701) (lf 9150593980134220103758) (lf 68725718556701) (lf 68725718556701)) (node (lf 136905775456441) (lf 1044909887320260616) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698111115) (lf 1008900885470511148) (lf 8117459206319666413624) (lf 14698111115)) (node (lf 483373) (lf 9297969746852769595420) (lf 483373) (lf 483373)) (node (lf 7852630117) (lf 945860934504169484) (lf 7852630117) (lf 7852630117)) (node (lf 2105583) (lf 1044953869933412360) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483101701) (lf 3522863) (lf 972875385979420692) (lf 2483101701)) (node (lf 2617548809) (lf 136352529055828) (lf 9003074085033454960744) (lf 2617548809)) (node (lf 1613965) (lf 6715425586424339398702) (lf 1613965) (lf 1613965)) (node (lf 139104127590573) (lf 1004418177033715754) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887652990688889487364) (lf 3309923) (lf 118759604289572) (lf 9887652990688889487364)) (node (lf 16174653585) (lf 1008885487811231760) (lf 16174653585) (lf 16174653585)) (node (lf 135804250415315) (lf 100061195862070) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528305913909) (lf 122610312216668) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161436819) (lf 107213926793240) (lf 9003056034351061729318) (lf 14161436819)) (node (lf 135802102669491) (lf 117653516124184) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826911) (lf 9298167939321234718810) (lf 1826911) (lf 1826911)) (node (lf 9445854497302006923448) (lf 972870987127537672) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 990879889489084556) (lf 107214463991860) (lf 8707854095871248138296) (lf 990879889489084556)) (node (lf 11658900732827557789724) (lf 1080949679992668188) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 7047274567) (lf 1004400583371014164) (lf 7047274567) (lf 7047274567)) (node (lf 8658067569) (lf 747674506507878412) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 8560172037099036901396) (lf 2617319431)) (node (lf 90067113590792198824411146) (lf 1135030262339436640) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893165199) (lf 1008901980485746734) (lf 13893165199) (lf 13893165199)) (node (lf 16175194287) (lf 1062972119552196658) (lf 16175194287) (lf 16175194287))) (node (node (lf 11610988677) (lf 3539313) (lf 118760812396580) (lf 11610988677)) (node (lf 100617462112403) (lf 783712100156669976) (lf 100617462112403) (lf 100617462112403)) (node (lf 16644833497) (lf 8265123232001670463546) (lf 16644833497) (lf 16644833497)) (node (lf 9298276040563618513076) (lf 6272523563778688778248) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 98966046916740) (lf 136350381572120) (lf 990910676686569514) (lf 98966046916740)) (node (lf 8120639543) (lf 1080983764853276696) (lf 8120639543) (lf 8120639543)) (node (lf 17248821465) (lf 1004393985495842824) (lf 17248821465) (lf 17248821465)) (node (lf 9298289549712696230074) (lf 7748461248061741924360) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826971) (lf 1135014320695902262) (lf 972892981386952772) (lf 1826971)) (node (lf 11953940559313576148996) (lf 6862972516317008347180) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 122606686879780) (lf 66528037642313) (lf 66528037642313)) (node (lf 3187075) (lf 9002758782482003574796) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133315338247) (lf 3342667) (lf 8560280123490093989908) (lf 40133315338247)) (node (lf 8633913991695749628042) (lf 1008885487810838544) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026200147) (lf 9297996781644673400884) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194349) (lf 945863686705791044) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892706443) (lf 3359103) (lf 6567806593440074252326) (lf 13892706443)) (node (lf 3557187621) (lf 1008900880973791256) (lf 3557187621) (lf 3557187621)) (node (lf 138003407855771) (lf 138546787287112) (lf 138003407855771) (lf 138003407855771)) (node (lf 16577781975) (lf 7453151213295266594824) (lf 16577781975) (lf 16577781975))) (node (node (lf 84626873552489231146975240) (lf 1008895937198424092) (lf 8560181060790966075442) (lf 84626873552489231146975240)) (node (lf 136351858475188) (lf 8855211860285916020764) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925351) (lf 1044940126038065160) (lf 1925351) (lf 1925351)) (node (lf 141304224719069) (lf 8117459179931387346952) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6509830161) (lf 1135014320964337722) (lf 8560235114981610897478) (lf 6509830161)) (node (lf 963883583311200390) (lf 8855256905078282829868) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742763) (lf 120959097602084) (lf 7315742763) (lf 7315742763)) (node (lf 3178773) (lf 8707745985290935238668) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1044916484390027284) (lf 1204359)) (node (lf 56628540137479) (lf 1117005968225271886) (lf 1062968273408983122) (lf 56628540137479)) (node (lf 8634058124478159274122) (lf 1080958476085788716) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314358828) (lf 122610043371558) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11476770955) (lf 3539291) (lf 990885382684229668) (lf 11476770955)) (node (lf 1360147563759845390) (lf 6862999522521609830416) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 51132995510293) (lf 9150566944242804670516) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 1062972121162809418) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 107212048072720) (lf 9002893904764476096550) (lf 3422724115)) (node (lf 101167217918100) (lf 927841584031383576) (lf 101167217918100) (lf 101167217918100)) (node (lf 12839492374438441811996) (lf 1080981565829988436) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141303956283577) (lf 6789149491433807593480) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1946329101) (lf 878301994572759086) (lf 7748542339243313807416) (lf 1946329101)) (node (lf 8389091381) (lf 837755297430192156) (lf 8389091381) (lf 8389091381)) (node (lf 7852564517) (lf 990896930777956364) (lf 7852564517) (lf 7852564517)) (node (lf 2056431) (lf 9003001974662858768392) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630618117) (lf 3309875) (lf 7305739396888977145876) (lf 4630618117)) (node (lf 7046750217) (lf 1008923977362178134) (lf 7046750217) (lf 7046750217)) (node (lf 15906611397) (lf 819750795330633774) (lf 15906611397) (lf 15906611397)) (node (lf 1957999) (lf 1062954526829281322) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720907) (lf 3506539) (lf 1098979471933243428) (lf 86321394720907)) (node (lf 131953073684624) (lf 981863889644453904) (lf 131953073684624) (lf 131953073684624)) (node (lf 118211661586583) (lf 1008906378532257846) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434676557187077582258228) (lf 129757339123820) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 46731190542357) (lf 107214866432024) (lf 972878685990748202) (lf 46731190542357)) (node (lf 135801968418983) (lf 138546787188760) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 9298276037806919712880) (lf 778319) (lf 778319)) (node (lf 8389615675) (lf 6789203534629336137736) (lf 8389615675) (lf 8389615675))) (node (node (lf 270351) (lf 1080971125033140276) (lf 9003074058645175894072) (lf 270351)) (node (lf 175930450837536) (lf 981870486714220572) (lf 175930450837536) (lf 175930450837536)) (node (lf 16040927463) (lf 1004411578487455764) (lf 16040927463) (lf 16040927463)) (node (lf 8658034785) (lf 882782497342259212) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 8117459186528457113620) (lf 9597689991)) (node (lf 102816082665643) (lf 1135039058432458864) (lf 102816082665643) (lf 102816082665643)) (node (lf 1974479) (lf 9298167915131978907694) (lf 1974479) (lf 1974479)) (node (lf 16040911023) (lf 1004410481391730744) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973579) (lf 3309941) (lf 990907372917112868) (lf 1140973579)) (node (lf 102816619585683) (lf 85766739034136) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626206978123) (lf 9150666026733141884986) (lf 67626206978123) (lf 67626206978123)) (node (lf 1135043461982748852) (lf 7748263089678137262088) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1677910023) (lf 783715955829489692) (lf 8707908131370195288106) (lf 1677910023)) (node (lf 8120639541) (lf 1135030259721961496) (lf 8120639541) (lf 8120639541)) (node (lf 942181) (lf 1004400582565707784) (lf 942181) (lf 942181)) (node (lf 8389615725) (lf 8707691939896383438856) (lf 8389615725) (lf 8389615725))) (node (node (lf 1564815) (lf 927848738104918074) (lf 990910678431400004) (lf 1564815)) (node (lf 125357547602052) (lf 6862999537914772619308) (lf 125357547602052) (lf 125357547602052)) (node (lf 108807751488355205487820872) (lf 122607492284452) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293443) (lf 972870987395973132) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40133852274697) (lf 3490127) (lf 801731996492808228) (lf 40133852274697)) (node (lf 59926403964965) (lf 6346382602065745772560) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438002440724053245970) (lf 1080962874132201524) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175177961) (lf 990899682979577924) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187857) (lf 3539327) (lf 8117333095634495160358) (lf 1187857)) (node (lf 64324987412517) (lf 810743593928343576) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029609626) (lf 1080987063388209224) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528440393833) (lf 8559955857719852957704) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330428900450345598984) (lf 1134996726765027356) (lf 1098997068280528946) (lf 10330428900450345598984)) (node (lf 3959840811) (lf 6862972507520915324956) (lf 3959840811) (lf 3959840811)) (node (lf 1990891) (lf 1099000913752653832) (lf 1990891) (lf 1990891)) (node (lf 1153060609606975724) (lf 7748542312855034740744) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 15100813457) (lf 117660831105096) (lf 1062968272603676742) (lf 15100813457)) (node (lf 57729259987013) (lf 8043618180232095678508) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 129757338239012) (lf 16040960235) (lf 16040960235)) (node (lf 3375385) (lf 8117513225325939146764) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90119) (lf 3359007) (lf 1098997065730392076) (lf 90119)) (node (lf 417827) (lf 136350381572168) (lf 9003056051943247773766) (lf 417827)) (node (lf 1477237857281671176) (lf 94563637723180) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16040943787) (lf 860285396503117862) (lf 16040943787) (lf 16040943787))) (node (node (lf 79174032212100) (lf 3293523) (lf 990883183660941348) (lf 79174032212100)) (node (lf 7315234853) (lf 8043483056850111528976) (lf 7315234853) (lf 7315234853)) (node (lf 981902380672499858) (lf 8855364995867386429492) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17248952553) (lf 1099000917779185732) (lf 17248952553) (lf 17248952553))) (node (node (lf 1224996691971768328) (lf 107212047581200) (lf 9002812839971183280166) (lf 1224996691971768328)) (node (lf 31339638464533) (lf 837768490630152216) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555816989) (lf 1135043453861691464) (lf 53332555816989) (lf 53332555816989)) (node (lf 13872496543863466164280) (lf 801715503818375176) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10537361555) (lf 837764093187670060) (lf 7748515317645549535288) (lf 10537361555)) (node (lf 138001260044443) (lf 6862999529118679597084) (lf 138001260044443) (lf 138001260044443)) (node (lf 1597603) (lf 860278797688422412) (lf 1597603) (lf 1597603)) (node (lf 1056887) (lf 9002920909869565952008) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1597579) (lf 3244331) (lf 7748380189865518874644) (lf 1597579)) (node (lf 127005875298439) (lf 119857706909780) (lf 1044956074325377116) (lf 127005875298439)) (node (lf 14832722117) (lf 9150566939844758159404) (lf 14832722117) (lf 14832722117)) (node (lf 15906726061) (lf 1098983323579875366) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624500363) (lf 3408225) (lf 891810587452260388) (lf 13624500363)) (node (lf 16040452263) (lf 8855247882485865283600) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 9150666023434607001652) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 990907379560972370) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403094675) (lf 1080953530431176720) (lf 990910676418134054) (lf 10403094675)) (node (lf 31339772796967) (lf 1135007169977434136) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853149) (lf 1080987063388209236) (lf 14832853149) (lf 14832853149)) (node (lf 141303956185273) (lf 8560036922513145774088) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506572230805) (lf 1116999921649516590) (lf 8117513249515194957880) (lf 121506572230805)) (node (lf 434205) (lf 8855274910680699322396) (lf 434205) (lf 434205)) (node (lf 16443613413) (lf 105013292859412) (lf 16443613413) (lf 16443613413)) (node (lf 2023615) (lf 6124985642184786214924) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 8560117993903508357140) (lf 10000343173)) (node (lf 1333096278577676296) (lf 1008926176385433690) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 1695823) (lf 9297996778346138517550) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 882810542271004722) (lf 7449960527) (lf 7449960527))) (node (node (lf 86321394720901) (lf 3342701) (lf 1044942872669356068) (lf 86321394720901)) (node (lf 32439284424723) (lf 8265123208911926280208) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798001593970114710) (lf 927843783054786618) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641320629) (lf 1062977068226936936) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 83418980840616371454885892) (lf 13086916632) (lf 8117450191423830261802) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 119852807913496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 860264503768612872) (lf 1843297) (lf 1843297)) (node (lf 16980599003) (lf 8117369107938839773192) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319063) (lf 927848737836482614) (lf 8560181070686570725444) (lf 1319063)) (node (lf 680003) (lf 8855419025868775440412) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 1004423673115541524) (lf 16040911015) (lf 16040911015)) (node (lf 17249050873) (lf 1062926485121433612) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355835527) (lf 3424585) (lf 8117513229723985657876) (lf 13355835527)) (node (lf 102816082649227) (lf 810727101253746704) (lf 102816082649227) (lf 102816082649227)) (node (lf 1974497) (lf 9150404814656219037748) (lf 1974497) (lf 1974497)) (node (lf 13577380161132323242088) (lf 1044940129259290680) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301723143) (lf 3506553) (lf 134154915053604) (lf 5301723143)) (node (lf 8929061900174174208146) (lf 1116978477548142616) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825607806998102042) (lf 1008919572671742024) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7986667575) (lf 9002641686692668473352) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 89620667236380) (lf 9002839868166017318962) (lf 12282159251)) (node (lf 991289) (lf 6862963500321660567580) (lf 991289) (lf 991289)) (node (lf 942147) (lf 891817738707189768) (lf 942147) (lf 942147)) (node (lf 8389566557) (lf 8117450172732132589576) (lf 8389566557) (lf 8389566557))) (node (node (lf 2214830097) (lf 1008908582051905594) (lf 9003002007648207601732) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 8264952087519248678956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957033582820) (lf 108864469516324) (lf 131957033582820) (lf 131957033582820)) (node (lf 3260685) (lf 972878683977482252) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 801722100888141844) (lf 77978150488493595035746308)) (node (lf 3557138469) (lf 113260637093966) (lf 1044953874362597450) (lf 3557138469)) (node (lf 12175328513094792527882) (lf 1135001672419442732) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224444023324234301610) (lf 1004410480183771174) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 3408215) (lf 801734195516096548) (lf 1138699)) (node (lf 15906218155) (lf 774698305577123856) (lf 15906218155) (lf 15906218155)) (node (lf 51132995625029) (lf 981883680853753908) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679251) (lf 1044943978019749958) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940489) (lf 837759150552727568) (lf 8560118003799113007142) (lf 9731940489)) (node (lf 7852171301) (lf 963869282075574296) (lf 7852171301) (lf 7852171301)) (node (lf 68725987057749) (lf 8265105228598277226574) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775554777) (lf 909801896485879816) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12550627475) (lf 107213927120940) (lf 8707746009480191049784) (lf 12550627475)) (node (lf 1126004372998013082) (lf 8264952078723155656732) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852597349) (lf 882810539720867852) (lf 7852597349) (lf 7852597349)) (node (lf 14093889000144529899614) (lf 8707809033486695284744) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 1089541) (lf 3440943) (lf 9002758786880050085908) (lf 1089541)) (node (lf 1035927981061849222) (lf 123158389325908) (lf 1099008065946943596) (lf 1035927981061849222)) (node (lf 15906463885) (lf 9298167914032467279916) (lf 15906463885) (lf 15906463885)) (node (lf 139104396091565) (lf 1004410480452206634) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 24740957921293) (lf 3514795) (lf 1098976173398310948) (lf 24740957921293)) (node (lf 11745468561) (lf 837748700360425488) (lf 11745468561) (lf 11745468561)) (node (lf 12618104422856248672278) (lf 837769591886659638) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727597867109) (lf 1098993770618060882) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161207443) (lf 1135014318145765392) (lf 8707854085975643488294) (lf 14161207443)) (node (lf 11437512781245968597014) (lf 1080966172666970136) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 139103322218653) (lf 9298167937122211463254) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445854497302812360888) (lf 7231889363602151653384) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 720662262378037388) (lf 98966985834548) (lf 1062968271664152632) (lf 720662262378037388)) (node (lf 1024029) (lf 963856087936204828) (lf 1024029) (lf 1024029)) (node (lf 1892455) (lf 860280997248581652) (lf 1892455) (lf 1892455)) (node (lf 9445859000902036996286) (lf 972858892767887372) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 7748515297854340235284) (lf 13221666949)) (node (lf 1333122668064702472) (lf 1135026965952036954) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 12322920488879339913230) (lf 8265069182209072152622) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194347) (lf 122610043469874) (lf 16175194347) (lf 16175194347))) (node (node (lf 11611021453) (lf 3457393) (lf 1044943972181000228) (lf 11611021453)) (node (lf 92487031301390908245950482) (lf 9298239956233342550032) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 136354476007638) (lf 1008908577555513402) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905641205941) (lf 5460866824533992112136) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 810733704834072708) (lf 123158389325848) (lf 8707755008982864412714) (lf 810733704834072708)) (node (lf 466999) (lf 138546787287064) (lf 466999) (lf 466999)) (node (lf 1585337444088922144) (lf 105012487553032) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16846250203) (lf 7231952413996934955016) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269911) (lf 1080971125167358006) (lf 8117477227315245695044) (lf 1269911)) (node (lf 1728707) (lf 9150666010240467468316) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 1098983322371915796) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249018081) (lf 7453232280287582666764) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 7305658333200028598407) (lf 3244363) (lf 1044953870738718740) (lf 7305658333200028598407)) (node (lf 8633913991695816810658) (lf 79170474541072) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131956429406352) (lf 8264979113515059462196) (lf 131956429406352) (lf 131956429406352)) (node (lf 1657395039200723048) (lf 1099000916973879352) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11745239183) (lf 3375485) (lf 1062977062656868388) (lf 11745239183)) (node (lf 31339638579237) (lf 94562832187416) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003542139083) (lf 123151745450056) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130743) (lf 6789068426640514777096) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429905047) (lf 89620667334684) (lf 8560172053591711318066) (lf 14429905047)) (node (lf 12416630964) (lf 7895981168451274506268) (lf 12416630964) (lf 12416630964)) (node (lf 1990885) (lf 1004418174752014344) (lf 1990885) (lf 1990885)) (node (lf 139105067245789) (lf 7453376393276635529224) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270361) (lf 1116994973108994106) (lf 8560199086184591867974) (lf 270361)) (node (lf 127007486173319) (lf 6863008545114027376684) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925227) (lf 122609640030244) (lf 1925227) (lf 1925227)) (node (lf 3457297) (lf 7305793435686459179020) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 945837291111481364) (lf 1335429)) (node (lf 6912663591) (lf 1008919579315667022) (lf 9003056054142271029322) (lf 6912663591)) (node (lf 15772377291) (lf 9150512896649229615148) (lf 15772377291) (lf 15772377291)) (node (lf 13429734148749317144620) (lf 945860936248999974) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5033517067) (lf 3391835) (lf 909820588183601188) (lf 5033517067)) (node (lf 1433647) (lf 6641611572038928285712) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 1135006070466052148) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 122610043666506) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187977) (lf 927831143100301328) (lf 972885282792177702) (lf 1187977)) (node (lf 134702591025331) (lf 1135006070465789976) (lf 134702591025331) (lf 134702591025331)) (node (lf 12839366271999406669852) (lf 9298167932724164952142) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 136905775325369) (lf 1062924286098178056) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698373275) (lf 1080958479508570156) (lf 8560181064089500958776) (lf 14698373275)) (node (lf 483357) (lf 6863008536317934354460) (lf 483357) (lf 483357)) (node (lf 7315693637) (lf 1004418175020449804) (lf 7315693637) (lf 7315693637)) (node (lf 2105567) (lf 1062968268442927112) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 8560090972305744085012) (lf 4630585349)) (node (lf 7046750245) (lf 138549404860500) (lf 7046750245) (lf 7046750245)) (node (lf 1941725) (lf 6862999539014284247086) (lf 1941725) (lf 1941725)) (node (lf 15906676909) (lf 118760074985514) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887652997286160605194) (lf 3342691) (lf 990893079265738788) (lf 9887652997286160605194)) (node (lf 11678351504) (lf 1080943082922901520) (lf 11678351504) (lf 11678351504)) (node (lf 119311441748119) (lf 963870381587365942) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329169461) (lf 127557845901416) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 107214463729688) (lf 9003074048749571244070) (lf 1220629)) (node (lf 101717107859607) (lf 123151745351704) (lf 101717107859607) (lf 101717107859607)) (node (lf 794719) (lf 9298239996915272777818) (lf 794719) (lf 794719)) (node (lf 9445854496202495295672) (lf 8117333079141820743688) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 990878240020267148) (lf 963877534721294388) (lf 9003002001051137835064) (lf 990878240020267148)) (node (lf 1564859) (lf 1116978477548503068) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 1004403881905946644) (lf 7047274535) (lf 7047274535)) (node (lf 8658067553) (lf 765688905285795852) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 9002893894868871446548) (lf 4764803079)) (node (lf 90068884532267570048622626) (lf 1135030264486920288) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16040714383) (lf 1080959575597416494) (lf 16040714383) (lf 16040714383)) (node (lf 16040943823) (lf 1098983324385181746) (lf 16040943823) (lf 16040943823))) (node (node (lf 11611119757) (lf 3178869) (lf 1044946171204288548) (lf 11611119757)) (node (lf 133602945179827) (lf 810733698323546136) (lf 133602945179827) (lf 133602945179827)) (node (lf 1794139) (lf 9298140900131284402234) (lf 1794139) (lf 1794139)) (node (lf 1135043461982863540) (lf 6789032397843495747592) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 810733704834072708) (lf 136352529055768) (lf 1044953872215113770) (lf 810733704834072708)) (node (lf 66524279136281) (lf 1135026961187029016) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272225) (lf 860280996443275272) (lf 15101272225) (lf 15101272225)) (node (lf 2072701) (lf 972878683709046792) (lf 2072701) (lf 2072701))) (node (node (lf 1237135) (lf 102265520717882) (lf 8117513256112264724548) (lf 1237135)) (node (lf 97926681115941660810297348) (lf 783720897994670124) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121098345) (lf 105014769303588) (lf 8121098345) (lf 8121098345)) (node (lf 3219847) (lf 6789167508031340363788) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1677795335) (lf 3359055) (lf 9003001981259928535060) (lf 1677795335)) (node (lf 1417261) (lf 1080943082922508304) (lf 1417261) (lf 1417261)) (node (lf 63228026216531) (lf 927840484519903284) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194345) (lf 1004418178778546244) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745222791) (lf 3383707) (lf 7231889380094826070054) (lf 11745222791)) (node (lf 3557187605) (lf 1080958476085461016) (lf 3557187605) (lf 3557187605)) (node (lf 9224371956933029675210) (lf 1080981565829988424) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781943) (lf 7748299118475156291592) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330320810210796666888) (lf 1080953531236483100) (lf 9002902918560800620594) (lf 10330320810210796666888)) (node (lf 16644513974) (lf 9150359765465805717532) (lf 16644513974) (lf 16644513974)) (node (lf 1990887) (lf 1062954524547579912) (lf 1990887) (lf 1990887)) (node (lf 141304224653533) (lf 8560181037701221892104) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 794657) (lf 113260637044808) (lf 9002956972751445442630) (lf 794657)) (node (lf 1035941177349128326) (lf 837764093523214380) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960523) (lf 122610311200804) (lf 7449960523) (lf 7449960523)) (node (lf 3277077) (lf 8560181039900245147660) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 1098959680723779604) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 1117005970372755534) (lf 1098997070428012626) (lf 88859811120685952352403462)) (node (lf 1663173) (lf 1135001672419541036) (lf 1663173) (lf 1663173)) (node (lf 139104396091627) (lf 990896932522786854) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624254603) (lf 3244381) (lf 1044928579017981988) (lf 13624254603)) (node (lf 11745452199) (lf 810727102596153360) (lf 11745452199) (lf 11745452199)) (node (lf 64327672045589) (lf 9298140896832749518900) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880243) (lf 1098989372571549770) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 963859940119330832) (lf 7748542329347709157414) (lf 5570207763)) (node (lf 134152768102578) (lf 100061195714584) (lf 134152768102578) (lf 134152768102578)) (node (lf 15101305051) (lf 1135024762163740756) (lf 15101305051) (lf 15101305051)) (node (lf 136905641238745) (lf 7231871349203642138632) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 51129237020685) (lf 837765199141748782) (lf 972888582535069752) (lf 51129237020685)) (node (lf 3959791645) (lf 7600896313666168111132) (lf 3959791645) (lf 3959791645)) (node (lf 6778560549) (lf 1044940126306500620) (lf 6778560549) (lf 6778560549)) (node (lf 2056415) (lf 8707908112678497615880) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 7453313349478921994260) (lf 2483200005)) (node (lf 3825508361) (lf 1080981571400237142) (lf 3825508361) (lf 3825508361)) (node (lf 14832672909) (lf 837765193034842158) (lf 14832672909) (lf 14832672909)) (node (lf 7584211051) (lf 1062972119015325738) (lf 7584211051) (lf 7584211051))) (node (node (lf 95117487743115) (lf 3178861) (lf 891820483057057828) (lf 95117487743115)) (node (lf 16107552912) (lf 1008885487811330064) (lf 16107552912) (lf 16107552912)) (node (lf 9076798002144061571270) (lf 1116992771199762486) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 112434528969722038816768052) (lf 134154915668084) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801155093) (lf 10939334680) (lf 8560118005998136262698) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 113255335444504) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843423) (lf 105012488036360) (lf 1843423) (lf 1843423)) (node (lf 8255266907) (lf 7231925392399170682888) (lf 8255266907) (lf 8255266907))) (node (node (lf 221199) (lf 1135006073083625524) (lf 7453376426261984362564) (lf 221199)) (node (lf 1597507) (lf 1008892084881096732) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 1004413777510744084) (lf 16577798375) (lf 16577798375)) (node (lf 1056889) (lf 891789696731217932) (lf 1056889) (lf 1056889)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 8560181044298291658772) (lf 10134560903)) (node (lf 96218878664843) (lf 1135039060579942512) (lf 96218878664843) (lf 96218878664843)) (node (lf 1695889) (lf 6863008549512073887796) (lf 1695889) (lf 1695889)) (node (lf 16040714415) (lf 909832140437930040) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973575) (lf 3342709) (lf 1098993765584617508) (lf 1140973575)) (node (lf 133603213631667) (lf 85767544340504) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626072694859) (lf 9298239979323086733370) (lf 67626072694859) (lf 67626072694859)) (node (lf 2023543) (lf 972854494452875272) (lf 2023543) (lf 2023543))) (node (node (lf 3691192343) (lf 810737553593761820) (lf 7231952437086679138354) (lf 3691192343)) (node (lf 3825639449) (lf 1117024657037197336) (lf 3825639449) (lf 3825639449)) (node (lf 827459) (lf 860288693024784392) (lf 827459) (lf 827459)) (node (lf 70926889558125) (lf 9002839845076273135624) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1826959) (lf 102265520816186) (lf 1044953873959944260) (lf 1826959)) (node (lf 1630279) (lf 810742495758942252) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 105015708942372) (lf 136905372803303) (lf 136905372803303)) (node (lf 3318163) (lf 8707628891700623392780) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899086345) (lf 3539279) (lf 828753594659684388) (lf 4899086345)) (node (lf 3020251149) (lf 6641530507245635469328) (lf 3020251149) (lf 3020251149)) (node (lf 102158438020455122562727954) (lf 1116991671688036404) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175177961) (lf 1004423676336767044) (lf 16175177961) (lf 16175177961))) (node (node (lf 10035172900632860393480) (lf 13086818339) (lf 8560054953404329705510) (lf 10035172900632860393480)) (node (lf 64324987412501) (lf 927837185984806936) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956382669815962) (lf 1117015860944044104) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926621122665) (lf 8707529810309797806088) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10330428900450345582600) (lf 1135014318951071772) (lf 9003001997752602951730) (lf 10330428900450345582600)) (node (lf 8254873643) (lf 7600842270470639566876) (lf 8254873643) (lf 8254873643)) (node (lf 1925315) (lf 860268902083624972) (lf 1925315) (lf 1925315)) (node (lf 1153060609606975708) (lf 972888579313844232) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 123156108116112) (lf 119859854393416) (lf 1098997069622706246) (lf 123156108116112)) (node (lf 40136939708425) (lf 8264979109117012951084) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 134153237332004) (lf 16846266603) (lf 16846266603)) (node (lf 3424537) (lf 9002956940865608237068) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p36942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c011801b24e246c42c585710ad639941f192a510aa1f5443688b30fb63f9c04f809d233e44f42fc85690822103c2db84d7088e442c2da919307f615cc2b8856f0ad608bc24592988fb7162c93891b1022a16a48c483e3254a21743ef881910b21f643f290b52596006c95f919f256621543ea8825216a0804047801b0ae615ac13d85f9046e09643ed910aa57f080404780230026029c89e827b01724a6c108819b24ea410a8b1d0b50c22045493885d10b5a4aac8b152b1917e23ac4595163a4e2045495691b10d5b467c04f8fe7007608dc8859163104a1f5440886aca2c704548cf80a7227a17d49568201011e006c2b9856b04b21f6e14b822c822b4b0493891b1257e15cc2b890b525a64b3c8c48049005a458c08a9043007e16a48d782010b1615ac958822d227a0a5c2fa827d0422204440b87d50fb6209446d825925b6025c96c91aaa2c71a3c34891a5026a458a96dc763093e1b0296cc427233d045685a92bf0ae615ac7308e65046e442c11682a502294b5e100803b0512084296ac5f30c2d4b4e2b9857106260bf48219163008e04a401652cfa16a010c1e08201257e49c48d892cf008a011c7f39043254221743ef8819253609ec95952cfa16a010c95f92712362162c2b98571005a4b3c42e87df10324acc02192d184020c3c13c8210a59f0f0495083d92086125409591a4a59b1d9430c52cb8b5242d40219188a5834b0488552c981b206940d481e0a57f4afc85a52c787aa186c962c8592587238446052c1846e42d295fc061046e442a95ec30f252b1d9436052718b1616ac85a91890782010c94a927110321f7c42e83d4a4e349c485a85ab2312010c100858b0ae615ac7308e65257a084411b824322163d5c030822d054a04541869042a56b4ad441241158ae615c4023802d2502045404152bda16a169c95dc287235d4a5685a85ab23120f042d391af0b1615c42b583fd0806464c7ab806307ee111c228919f252a4ace89e92b18ae615ac11b92b2a52b17cc04b827d252949c685a85ab2312010c1e0858b24e20f8c1ea5271a16a169c8d792ad011e006c10085730ad621543ea8825046e442c116829f052e49c489e52af808a043a953c7db11b61b02356c2010b160c3c10844bd8df205bc1a143e387c6467c053809f227a3f9c25e827b216912f61f1919f256221643ec87e5013e3f9c953808f255e02d21f1d2a70782162c2b5808f004e006c25e885510b221743ea87d90fbe21b445988c110324aec8d685a10b4642d48d791b104024ab42f9861b0422103c35684470ad20fdc1f19192a577006c00984031eae4aa608b8086a54f00f401b92a6897b0f042c5856b011e009c00d84bd2362169c2d191af235a42d42f983fd255a464c1fb8447252b103c43687d5117e176430b44bd8782162c1ec856f004e008c950849b092a410c8d591a5091612f48c983ff252a4a9e7ab92a71fcd12f6013856f0046122c0ca84890ad6006c0098e611cca0fdc25e80f503c206ac0a8529589ae0f0404783fd07fe46b47ab92a90b4203f485a91af255a17cc05a929508214ac61e0858b0ade009c011809f1fce00f41ec92b123260ff48d685a32362126c24a91ab25734694274848aa56315ac013801b25614ade43692b591d62152959d10b053e08b2958c45107ed4abe07e801b002601fc0438f56a55b09f4144913d013a3f9a955c5a9235e17cc1e290b50b5646c42c5856f011e009c01184351fce0a2421891ab0ec64a2c45f87d510da104426b84d909164692954c01b0026021a953c01b0026043e0878084a54b0f0495090430046004c1e983d5093600f48d58fe7254706b40a852a18b36010425083d8a53f1a8c3a982e6a53b126408f8146a53716741898210a5331be40b784c2a52f051c3fbc81711921fda94ac86d11d61f82949c70d0e321eba948c1610dc605f4947c70902b3200c45788e682a7056400a8152811b027406c408b811a0044045461d8e261c943d746198c3a156c30c528da502053a945c5f30c354a263a8838aa50f162433086970f5d4a1604e829f04e14a0e0a780232502044406c5281824e04940f0527f8a8a197c22c4785850242723c1c7830f221e12924c20d06324922476c8ed104949f63c7866f11ea49ee47b88caa4f323ac43648618faa2182934c12902a90016002800305f249a293bc8eb104949d61758156a4e7008c0ab52718bea0962442c7db110922e62da83e68faf1f5c45c526f82560542936c7650c3549ae0118150a4d30df434882d090771f6c41d48638fae218a437c86f11c2220a933c3c907b9499630d886d11db23ac45f481f91da207a931c6890bcd4986094815690e71f7c439481d91d6207292fc839104f2384413525d8256055a92dc8ab0fdf23443f7525982d205b4016525782d6059c01652558e8e063427d525381c20412928c06d045d493e05082a104e91b7618a812905c91b5e36e856f0dad49361ae834b06b62c925fec3a507262ff45ff850317f5492e8c4848f23494926094869b05c9491e0e381cf036949160c582df0711490e3cc8797034e06ac0f05241839207440da523f8936123c8d4523d87fa100c7b9523ba4760c141768301215d48ee91d82f9061e428a91dd0bd05ea459a91cc04b02ad48de91b9239006200d47d25239a46e3ba401d8ecea46f00cc01c803f1da1) (ReplayFast.packedGroup 6 0x201e40481c28fbb201c0e1400f8fba003a3e9c7d3001d1f56228841c8a7708042ca87d489cf14e427344e38a72138a256c53b095912be29d84ae896314ec258444b8a7a112a227c53d089d10461e2841088ff0f1c23f536b8a6e152a2a4c5370a914d76105935ca6d307dc9a75347876e4d1a1eec3c907b94c5e1db9316a61703349855329879e4ca296dc5cd25b54d9e0fa854ca2c71f148b152f98bf24be296fc6a525bd4a861e092a0a5af166496b529f841a4a7a9aac5a524cd4a261db9288a4ab14a492a42ad87760ab222cc54508b109b6105826c84e3082c138426f841609ba27bc54109ed10761e6841c8dbb083436e434187720d021a2c3b906890d1e1dc8346890b0f3c2424391876e0e421c5c3b707150e261db8388845f0824117422b841208aa118c209046109ce1058272a49f082c92742e1841a0b82172c20d05c912361e7848c890f0f3c2434229841208a21fcc3cb07f1131e2a184c6898b150c26244c38a86130a19fc3b9067d0d0e1dc834285d3083417442e3841a0b8a173c20d05cd09d6105827487f70f2c1fd43f787960fda1f9c3cb07e50fd61e583f489170f3c24544bf8a8612fa260c5430981156629f855889ff150427f44fb8a8213ea27cc54109f113f62a084fca6570f2c9aa5321879e4c82982c20b2609161e2c3932aa533150c94c47db841a1f6a25ec3b909794d9645487ff91ca1ffa9b1d0b1094242f2895c5cd0459409e813912a904323944104893915e224a420c8e510814d8612e8388a6bf062c0d7502f8d7e0f5c42e88dca047408c817535d85420284138535b8ff223729acc5cb0b861cba9abc61f0c5216229aac06d0b9a0fea9a9c0f701e600b21ebc3c107ad4d462bc802125814d3e29b87c50a954c4e9898499092a4142989d0650942475288ac365262540a61b2834f15b112261e78488a04f445c2509028a047408c81384a12229408e24c849520454d3624c91d6a693128424c91d8911f1ef429d934908e6225444b88f711e62294447854b037612ba9a5c5a10bd14d260c2874108e6138a9a3c7490715153e29b854e87bb01241ee53458b8617a29a1d1df20de127491353418ca2193c2c4533f9152238e47288e2a67b032c0db4ecfa67a06840d18ecea67b3bec0ce8ee0a677170c2f2533980c24cde0238082a66b0a9c33c82b8a66741dc8f3849724454cc63c9879b0ef512263528488964b0d945924c0398062ea41ca8b76a65f062406081aea24b1f24317877ca05f40bc89284972239122609a848895732cec03d8ab8a65b0d944ab4c0387560e5c601408d80960a34046532b8af20084117438d876e0e32592c34f16494ca6095848aa64f00640108082a64b007404153238a8614fc26753218a82150c242531f8b96171c3d7531d84ba0e2a167c207059d4c6e24b8f64a6330f3c0958488a62f1d241c648258f92209298ac3cf09114c4e1a78b1aa623011c044530f879617041fb527b8412170c115482d8cde49ec416530d81c20a72985c1f90a624c1a1c7c3b7071d4c261db8749071d4c1e0c581b4a60b18340538272a607197432c8588a6030814048825aa3f747ec8ef840123854ad614192b4a3f7100c1ff91faa49b49dc3f04c67a49a4c041a8836918cd4c069268b1506a62c1297fc79b0f221cd297ec03d25ed4bee1db86970d360e2a97cc205012e096a97bc59707b14ad62cb85f507820814048803d04b64ad41ec485d9146217297ac11f007e0c4c24c929b0fee05123fcc8a30ff14bce34386790f5d1fee42387faa5e33e2c7ce84951ecd4bbe2ba85770ea949462e69250a5db16842e192caa5d71e843ce879b04460d1c0eb82ac8a9b14dc3e0854ca4db165493652e98b3217d4102809125ae0964973d27710214b9696587c70f5d4b8e38a87270f5d20de4758836a5c34b8411f823921014b868848235216147b6970859d0b3247b2970d0c90b2a432a96fc13509194b7601b83d4845b082403682a704594b6e1989250a5b3150c92c802d030e0782956c7c124e24ab4969c849259f23dc41652cb8e8a1d0c2c452c1841208b2928c20924a14afe2d187210bc94ae63a385290f014ace0c184e4a563191433752ad8c8a085414e52ab8a6e07dc8b1854d254b213c456c8af115949c61a7916383ee0ef2460c04b250200b2436c3b70ea2209632787ae8fbf15041db87530f5d1f6e352813505c906e634a85890dd61b620dbc1b7038a06e23ecc5692562186a2b3c2ff094204740a3409f8b16027c8d690b50b4246bc2d191b10b4a4624021856704021f5618782870421159e40c87df10ba20543ec88c1013e46b42d29189078242d402185a3236216848d7858b0eca0a1c1ec861b0ace17cc8cf43e3a16a0c3c8d8409f813e0f8c7ab47378e921eba399c7370f261cca356d2c31029159e250849b092a410c8d591a50256458a1f1c243216904563b1861a813f49c48d88115013e46242d490b5235e4ab43568115013e4aac8c4409fa4e246c4412868f234a159c2b18115011e008c2c585710ade4a948d5849b07c60f4c42a87d510da1f6c7f3809f2566467a952d2a50842467a952c11524e246c4412868f234a159c2b1808f0046162c2b8856f07c64a9442a87d510da4ace20884d709151f6e1e892710ba21f6c2d651638ae215bc24a92b8904b458c8d785a923120f0485a8201022a)) (q (ReplayFast.packedGroup 6 0x2ba2a18c6e30e0950be0c381ae825f04cc09781e0a85b1764202542b836a4c1c0c48272a78307c49e054298a1a1042a13c3b703160782a12c18b071d329e03e8ca6882b062407a8414a8470baca03923aa843013c0aa541f813a50763018270a837062c98b54198d361b6263fc52f03f64c1a2f6c8b318fd17ae2f5856b0bd9505e92d81029947062c651541584ba0e3a405c80b0205504e0fa93bba7760412a08c5a70da9503e03e817ca56707ac959540d8f364a7c1a1540b889a21ee43d88aaa813035c983540782520b82a02c16f0989500e1e783cd09f150060c581b2a79710640ca84fc90ff4f2c43c4809901221fa9ffc19103c14dd69ba8104900f1ffc40353fd80960362431c8630fc54fee109824ca7f31fac42f400f801e20aa9fbc7a10f014e9e9da83bca5eb011c041d2f501054e663ff884b07794e460c6852303694e262b6857d0db12c561318b14a703168c36c4897912e229a976c12325d94df60718102a6db198c15f52d9a77e0f5a58ac2dd00592aa6554846b155211a458a4ca384ba4c22063c0c725b12e4e0c3818900592c566518b9303e22c525c9cb931945329e0af817c9727329c55487c127024df2554cb9308ce2aa2644c6992631202e3f7880a98ff232c3364aa9994e1f0c5548c7f03da2c5263fcaa91726116c64480e3194e190c63f92ab8bb201fc9b64cab83164c225c9cb931552328c0fa87c527764e425c9cb93058132562a7936502fd31ce2d586d89727328c6538c7319561f0455481f5172614c49d383bd2556213c43e8c95031a4e643a39388a7eb1e4c3cd8780a7e71fac46353f181ae18e498381b50f0206249edc745193b09d414a4c739946329c3e08b9301ae0afc9ed81b7073231cc0c588fd04ba04a41c78b15253e0d9464e850525554f6e28093daa7df4ac49b353ed8e921e029f5c12b02a94fa63168780a7cf1bc43d753e58c9a113234fc69f0f5d4f8e326829aa71b4e3442753e1807a02e29efc60b04e94f763a385210f014f4e433840497d703840814b9397262fac5c98aa903ce328c1d78cab27ba1a2c341939127a61fbc455934ea7bb328c1d78cab194e1f0416082bf072e31cc12e9309032e327428393dba74e4aaa9ecc7a305594ac645588cf0fde229496780e10c8a4ac4986823d02092fae1d58397075e2fac6398cab27af18e43a487cb27ab14ac3c053d38a02141c3c0874719394f46301826ea79f16ac933486990d222aa9e6c8b52797224425853c980fa041264acc9d0a0632529ccc747031a4e629e3c13702ed4f169c0866ca78707d403e93c18a9e4d940be53bf9036217a9dec07d020e4eee92d854ea7734b3c3f653b784c2183a9dac80302f94ece92b8344a76303a422753af8ea613fa05fc0c9017e00b29c4c4fd191210243219388a75b038c22784010cdd4eae7ee828922b14ea60c284e4a74f0d9458a53a58b86018496053a38b864b029d0c18d09f94e7e03f8104a73b17341fc539b8e7613929ccc41309f94e5e2cc939585124b5c356861aa7174e2c2264415882a02a29c9c1970ea613f2338c7a3098919ae33887890cd54e4663f807f020a038c22e8c88a6fb117c9be8c7ea71f1fc4427538d915a153a9c5c40908894e26071844ca70f168c2f45385919e19ba9c1c64307c2113a46ac85111a94e069bb854e9007200c427537f87c210129becc8926f71764321866ea6f34dac9bbc8ad11a51fce3f98104a6eb21dc3f65373822e022a9b8c5d925614dbe326829ca6db04143f9866ea6c3221442d532da6ce4c7692d8104a5ef22cc45252f580ba017c0f052ed801e2032974c5c125bb16842f252d1838622da964c1030cda1fce3f988d4a05f166c81752c78b424cea95ec0e302094ace3db851326d54a6e09a86a505cd4a163ff817ca507012c941527180964b22929c3c1258d223e371888ea48b4c4c8f1454b8f7a152a592c59d257904562ca811491fb0edc9b048258e8a209247dc367265923e61dd931c91ef0d9c59248f584124bb2479c20125e923c61e092f691d70a2497448e587824b72470c539256522e61e188b891b700fc94d48d18b3a4b42457c7c524e1159e02085669147082c94242cb840e0b2a12bc20504ad096e102825a84b3081412c489b83e6494a429c3b924890fa61e183e8843f080c10f440f878a103a12ac20504a90846100821085a3081c16842cd840e0b321eac3c107a90f4e1e083d287b30f041ec447d878e11f21f3c3c307cd0fae1e183ea88f70f1c23d44e58a721392226c53d0899138629c84e09013214c404485190a6214241ac8531069201642988048fe7214c3f941c3915e070a43ec8af10f9211e457889a8fe322bc3f84803915e200a40dc84710351fae42387ea801f228c00747e991461fa2443c8a3110d233e46888ce90f7234443d486991a221a2418c8d11061208e468882291172394445489191ca2242433c8e510cd232647988f0912f23cc44b488991e62222459c8f711651f7647b87dc912b23dc44a488d91ee223243bc8f710ed20fe47b883e917b232446d48a191922282422c8c91089227e470889e8fcb23843f2456991d615a23e9c8eb0fa5220647588808f1f23f43c748b791f61e3a45ac8f90f1d22ce47a878e8bf722f42fd4569916615a2407c8b70ad1203645a8568838720340e1480b9016070a404c80f0385) (q (ReplayFast.packedGroup 6 0x1beca6054e387760ae415f827701fa033ca498d82a9c338841ee8e1108060ffc74754df8d324c52a6ec5a324cd39b63b488f29c870ee473692491c85536e02180371a9d53662be8274a9af1c7c2f14d87823e0edc1dc94ab05d21a6c7574d6787fa100c6b3426f876e0ee41dd826f1b0e09b2a6ac34f1631534ea6985930b22378aa69ce810b3e37e2a68d45707b9533e1db83b9299b04a417454cb82c250c4a64c15902f1531e1a78cbea98b169c3bc86d2a9830ee447b83771bbd52fe2be86d4a97b0044a5ac01d02a9517e1dc945ea9630edc1dc83bb045200741748577045552b617182e10aee0074118548f876e0ee4742948f1c8d51b61fe840328d9529e04e8274a927024405a5487a8ae358aa36d4571acd519ea2b8d56a853044c15f4eb7876e0eec713c60d014e09d2711c893116d38866e983dc9c3f1fe40a34e1b85d60dba709c35314d138461dc83bb0b9a01b41184e0d9cc23afc3808eb69ba70ee41dd927a9b0f15d400d823091e7166410886ad25150f761ee8e0d1c42387c6e98e111b0e00ec47988111032205493c87e9258610cc20f8e231c261664a4382892516385e0499429017123ce6e98e111b0e0f7470688f305d64b5ca364e1187ba10d47064dab84ee0ada630c3bb0d060a4c08982bc87bb374c021859f1c42387c1ee8dab11e60baca53848f0936386c70b8e270d325174a498e110422206442e83d518c20ffca3354a79ba6010c2cf88f305d60f6442f881b297d3886a498dd311e60bac2188437087210847068e231b0e384c2cf8043290e4b5c0498819102a1fa496194c30171381e25984cc9c0720643f480b89aa71b3426a4c6187ba36ac1fe84031c22354ca2e857729790f7670183dd1c4e1284706849f0862387a1eece03295a374c01f88f305d631847038e1f093a38342d583dd298220643fc8143033e10d46c34e0798c252b46e9803f11e60baca4994b51022206441b87f90286386c71094a7062e1c8c7038397075e0b442ae868d29621b4a710ce1b1c0615ac2c585a30b56388470684971c2e531420194bd1aa55316a5a881910ba374c01f83d4a97b0ff470884b300c60fe2a53ce03026e23cc21894a698c3318470d4e09812602e2630cc6107721c8c1bb4c619c0604dc4798e0902e6354c63094a79c1a125c70b94ab063951ce2a884cc9c0752b47018e1f296a205c45e88f305d6374c01f88190ff2051ca3994a71c4e52f47119487102a4b0ca4994c3875e186aa53c8f305d6529c1d786c0a97b374c01f94ad11e60bac7018e1f296a20643fc8147076e1de4a5dc397075e334aa39cdd31c0651cc70f54b5a926374c01f88f305d60844a39c59f0b32383421e8e229c07374c10083bb297a389ca5d88db04ee51cc701827d04f60adc15c8e231b0e19fc08694b51c4152ee6e994ad007e23cc17594baa97b52b46e9803f11e60baca5e94c1297752ec40c54c19aa6374c01f83b92982164c710823f1c121c841bb54c19ba623cc17594bfa9260842a5ecdd3007e23cc17583bb18c238342cf94bd1032084413b94731c0609ec15b810d1b0d52f66e994ad007e23cc17594bb8ff206840a3410f80c6043aa5cc817296f22f435d54b58486354aa39c2771ba651dca489472a96706bc21f81b2a963374c47982eb007e084440a92c30342387c3bc8e23290e186aa57c6990da5529e34894a71c0d52b608f811d1c2e381ca55c3b7077252a609a86a505d1529e1db83b90d1a1a3c17481351c2d52962a884d4a947013c9aa54878bea521c70154a1a5861852a4fc7e501695276000800304b6497c16854939ba609dc14382792925526e1479490a9334b5c40a92c30b32185aa4bc3bb28c9525608682b6a8ef0edc1dd9476a927388c7019491876e0eec9e8535b86a60d440a2935b0d7d523e34d82e2a91b0e5c63a548ba7e602e2a44c0910171521e1db83bb0bde17cc13a80a71c2552163ab86daa9070df42fa93008fcb1f9440a5481877251fe3918372a8fb06b491c547b8d321de436d5479970e0e645ca5477813a09b2a3ac6fb06e551c620085b500ae0fa2a2ec4b32631516e25994598b820fe2630c5ab07b930d66308351161123ce1db83b91ba6517470382e30fb6501ca2c869b1c2e36ac61a8e2704ee23cc1b2945aa8d7084435f88bd102d51766e983b928ba51c461ac3b9077651ac61a83b718be374c5ed82531c0609bc1368603013a51ce71182891b0d51c6a3583b9076e317c3d0879906fa0e641cb8e0318d22e14147946f8a621e02a2fd45f06e151b62198e22a8d70ee41b7834f1c1151a62d283dca8cf38846a983bb022e519634482bea8c71a64994546187720dbaa2fc79907721e9c1b7872ea8bb0bbca2dc36f1c1151661db83b905c6501c34d8dab1c4e0c4c6e9545787720eec03082288e7b1cf4459545587520e64635469f8d461a7a9f2c0e927c9502e0fa80e32816153aa29c0cd03f206d2a28c1970ea613eaa27c7cf0e6103ae07580ed005951363e79444a8974e3c1de54498c721e02a23c6f7068d51160fd8558a8871f14a20537d83ea4df2a20c1f50a9d0cbe3738165065d50fe0b086e3095d50f692b802d05aa0d0a460c09d04162302a1dc50d0a1634a27d7c1a103463ebaa1cc6e32862239c45688930a9e06ec2575437a86e30a42838b78a86f14142898b70a86b05bc26354338a0a) (ReplayFast.packedGroup 6 0xbac00188d910b622f43608767088637d246ccded092a0f62423c57d1c42375c2fa94ab1bda125434782eb0eca0a043fac6c111b24b0c936458ba9560edc1dc82e1280e0b8c08d869b1bfe37b46f18da70396074c18887f50b1637ec2218df503661d9c0d08b948feb1e843cc877d08861dfa2c5c4a100820edc18887651c7631d446e83971c3d157e6e488dc830702540c1859b1bc5060e04a94ab076e0ee46f18dff0d360ba41718319023637b46d38497008216442cb858b0aba157c1648203076e0ee434d82e905c600741758df91b0637ec6638dd703061fd4440847d094e10bc6f480970fa6016ca2c8de68307051c0d08df11a9637d204ac2c3059202542cf859d1c2d02560c188df1ae6211c02194ab0592080c1dd8d63292e35147548dab062608cc04a8d7a9b9321749504dab85923b246a38d878466399a6bdcdab11b535de2fa86168bd315dc2b785e89adb0f6496286169ac7525c6e4467d8cfa17aa423c2c90466211a6abc11b1b0d211e0c188df1ae6211a6a5c7790e3e1b4a6a0c3b91a7f1cac1bb4847859208d44238d7f021a352a423c2c9008652ac10188471b3e35046ca8d8d1a7e351c6d18313012a236a6a3c3b70772351a69fc3bb04ee0ae433f82871b41211e16482351a7e0c4c4234d3f821a34fa6a3c69b062e0b8a69fc3b91abe35ec6ba8721062e0dc2423c2c9046a010ca5581c30422043469f80951ad9070e13b9477059208d41dd810d057235d46ab867f04fa35da0c1c8df1ae60b0c1648e811b1e36e47218d47046a358a04ac68f0932047c1e382c90406204440c881711021fe445e847d08fe4a740a286bf0d821b8c0b0873b0a1a060c0f287b30e124a444738055108e070c3e9809509c9385ea478e85062e385a6b1c10d1ac5390e1758313291d351e6a38e431d05351e1dd867f1a8d390e01f94ab1cea0b0c1db83b9050e08444088819102e205493b87f9117a4b0c71d948f1d0a1a6c18b82e91cb60054011801d1c86066c0d08e7d085a39c472980d9051a38b2729c5f50c360e8c97c4e43823e050c0b980851ac538ee24c868f2529237e16483b70772501c18a88df1c2f08cc72d4d93856a179a46fc3b9076e501c18a82eb05920eec0218e1711be206c10882331b2609dca4a8d8c9c2f0ee41db9407062a0b2470b82331b19385e1dc83b7280e0c5417594cf0afa1a34094924929560b0c0258e171c4238ec3608e430ece4a8c71c4e438086356c4684e3b859208cc7214e21876e0eeca534e178096385c025849509364a8c7534e179d5e123c9518ec49b270b2411982351abd35ce11b82c8821f01140874d6980c602126b3c28d28ed356e40c885d07b1351e14982bc998f0edc1dd8603294d20b61dd82be822b17d408a43dd89b21042164ccc7105a0b241ee824328ae52c46ad46ad8d5a185a663ccc7086a0f74a2b8e211b26359c164882d0b26090c6a38e8f102a4b0c40c87e9102249e46638431083e364c6b382c9105a164c6b98d69251617cc70b4e219c420b2441683dd28ae090c6bb4e218866331a6c9ccc705920f7413b826f1b26388413d8289086638f2710c3dd04ee09bc1648d8904fa10cc6d04d93886a331e1ee8e211c76364c66383dd04ee09bc164827b28cd38ee164882d0486359c164882d0b263a3c6b382c9105a164c1ee8e111032217471d948707b938861ee8e211b26521a710ce211ace0b2441685931ca63a3e17a82109ca70b24416859307ba384440c885d1c7751b41ea4e2187ba515c1ee827704de0b246c98d5704fa10ec6bb4d938592090c4164d6787ba515c16480350076010c6b184351a8d331ea2b8d46905b0f74a2b8e21105a331c21d8ec6998f0b2471083dd198e09dc13e8e3a998f38846ba882d1ace364c7408cc710b24b0c61f83bb0c2e198ca144d93886a20b26b3c2c91c42534c2cc84411d8d20b6710882d1d8e364c7108d9f1ace0b2471083dd04ee09ec71dc26f1c75364e710843329a5359e710882d1d8e0b246ba803507ba359c10894b105ea394a6b3ce211032217466384331d01331e16480351acd20b67108d9f059235d401a8599051230fc4168e9b0126331c4088819102a49e43f4885d2586104405c861b0a1a3b0c2188e811acf53841ea4cc79c4230fc164859907ba38447478057006a0f0c10081d907721e9c1dd92d7047e0bac11594b11cce15dc2d78e5305fa0bec7648dc92902131498c8ea90d264bb2416ce211b3e3adc71d8e21059235d401a82890b3230fc41683b9047e399c70d92d6905b02444088819102a49dc3f492c304b202d430b861b0c8a1ed4416930c987f17d42f98e3b1d6e3a6a164c3dd28ae30fc1648d4f0062360a656c37d293930fea6882c929b610d46f148579b123adc6c942c990ae378c21983b707760f741dc822b0aea08a400d827510ae375c0298e211bf238446f38de328ae353c20084351b060244a588ddb040e0f0c2d787ab03ba37ec2c685f50506107c22c82c90cc611ac2338617195a30fa164c20707760afca7184690fc20b246b34cad859222fa61fc3b707720eec5578cad187e3324663864d261a4b4c45742c98fa60b242b44d67876e0ee41dd8cad187e33246658cc701d24ab242bce211bf20edc1dd83dd077208ac2ba8229003609d42d785911c22515c6b383d510ae1f5c42f87eb1bae538c33185dd2983)))) (q (q (ReplayFast.packedGroup 6 0xcc41174cc78aa248ca660c79b0f2632fe368877c99671be4a1a4cb1812209ec12d92e718bf010c1084c45812617cc932840e986f39743918e7a97df00ec01a8ed897ab098c0c98388901f048c17a82d1101e08424c3c03f06fa047412d882924ee20ec40882d10aba084242bc3192831207e9b083d89027207c40948398d3213a4994480f906e20422b3c2c9046608dc72d8d411d010b2e42d83d88433048c349847e8293169c36d400f812a000c16481cb03a6003c6c78d8b1afe06bc021859f05ea04740a482111022206440b8815106e1fe442e88452586159c18e8321101e0b4434682191b420b2c39082371b3d0b2e2d394c50da636743ab81a10769086641b811d05a21a342b182cb24ee0f041648203076e0eec41c8d8910ae4a2c1ea86170eae366439186d30ada168c13a8d9f011e17543e982191889203e08e837d10ae0e5c0a38497093a36546ce8d990d321c8ca628da107324a2a3fac2c904060edc1dd880e8acf0b2446f83271b1a159c1cb82c9076e1fd2407c21b0432203c3e985ef011e09d22b3c3b90ace368ca3f8d9890df0edc12acbdd072e2d8a0a4c27704f20a1c6c494911b41003e04a8003029236e401f8e4705ea003c7418599050e070c4089277106e095441cc11d05920df42fa8cb10595003e08e803f0592080c1db83b90776331c716827906fa0a4c217898717de2f547388219012e003c97c42559ace38b20a4c0430b3e052417581c31032217412a8db3186e0f6212ac0430b3e0bac0e18811106e49dc41c8c5f04aa09dc13c94771b5d095612a8d671b5d09561be886f04ae09542b18c6180160b42437c37d18c2372c2fa886f04b6002c1654c5f8086167c17581c3102220dc93b82c9023a317c13c837d05960b442b18cb1842a095a62fcd67093a10e471c41c385920eec0e1483985d6167c02182c90776356c0e1c211046e09dc0e182b68307356c1084149876e060c0a48db305ea31b41be88388293167c02183b70396074c1868c6d072a0e5c1cc821117c62e2c64b88190366032c29787f910ba2a84648814907ae07cc3e293bc8307060c6d98c37893a10e472848e98bea186a0c1c2c905ea060c41c8497094212741198cb10b3e010c1db8c5f186e0a1c2f98211102a4b0c474861b07322f72658ccc71c8238cc71c85a728f530de7658e691d563aec71e86990e4630dc71048e98be623a262fcc5f1d6e388474f8e951cbe15b42be87230db1317e71c842d1c6130de2b686d891d3186c3ab828d1c8238ac71b883d8e461b5a41cc59f008636bca3b8cc71c4209dc6e585ef0ada15f41088815258649b430d94851b9d060e17a82c9076e0ee41dd8182904f2144474418386fa30dc10a8c5e812b000c6f18d83012a060c6ef8ddb104e0be46ff94811be1209e1db80031bb6378c6c180950306359c6eb837d0772317c16487f58776085461b41839bbe376c17581831b4e0c6c6ff859b0d2232c44138dd728ee331c71082771bf617bc3b287f4904f377c18d8dff1962166c02582eb0f420edc3cc837d104e046c41c8151035a1dfc6694839876e1d9c6fa81ad075e2e82413c37d0d220b4441c8837104e235c41e4cb18096125424d8ded1bea04ac951483d8d821d5c3b287671bf637d40d6883d25f210bc6f441839bbe376c0e581d3026e0c840c18cb10365060e6ef8183093a37d4658cdf10e4652925cbc215172d2e663df870511b323a442883bc90df085416448478f7e0ef22afcbef042a2f520c1c3b7030651dc6eb837d0abe0eac5d0483d876e0eac2c5c3ad1755157e1db8bfa88870ebc6024183823a0bac0c185630aba110c13b855e83070bac08e82770306375c1be804105a220f441c87f9104e051c97c81a11bd210b46fa4183998e38846fd85ef0b2e157a04acd83012a060c6ed82c9064e0d241db83b9108e0c746b38dd706fa32cc58c83ad035a2fbc6fa82930ed237ea0c1c1831bb60b241938349076e0ee4423831d063e162c3668ded1962123c1cb8df5035a2e62423c2ed05920c9c1db83b918be0df41ca8dd7051a2f6a2c5cddb076e0ee418e831f0d9a32c446c837d198e375a0c1cddb05da0da437d886f0096162c6ed82c9064e0d244238dfb11b237b43498123091e0b3c6fa8839035a4b0c0c18b1906fa375c7108caf8ada2e162be86d296330edc1dc8cb3075e2e5a0c1c3b707721d5c58c81831bad2c662cb94771c4209dc2f7861a91bf0edc1dc8c5f072e2e1246ccdfb0f421e640e9812b0d32122c21c8df509fa3adc6eb8781076e0ee43b4837d196521be6ed82c9064e0d241db83b91b4e125c2508ded1bfe1a6418e8c5f0db20df42b68e211bad162e1b4858b1bb5211e6ff8495093637b46fa81ad063e49722c5c2c9064e331c6eb83b70772060e1be8b18812b376c1648327076e0ee4176809518c632bc1b48cbf03061b341cc8cc08307376c17683b905920c9c6318349063d0256164832707722c7a001d4ab012a060c6f18d831bda162c17580031bfe0c646d38d57092e31846d38d671bae37ec2fa82810abf01041ec885f10b21fec96194c3028d000e04a94ab0306360c2c582eb1bc6000ca678da71bda1254347855f29821afa221c2931bf5000ea558ded092a1a3c2be8e211bae211c6fd8003088610bc6fa8de9012e17e426c847f10de1042001c8471bf652ac6f684950d1e) (ReplayFast.packedGroup 6 0x10dc004444d8c0609ca205c1f70f8a0ef41f3d2a526d1081e9fc83d4801b00246df800d086236ec01e8e5b0b220ff41ea84371b9a024c42c92c30a7e15041f3819b0a661d5c10343e7886e37346dd803d1cb616441fe83d510be1fac14580b8801b002400680091b7e36f472d80ab0a7e07340ea85410b2200f402c83d5086e37341f38757035e14ca1f3c85925861644103c28b251501662a1854508060fd40318d4c801b10c46dd40099cb6150c2a284770012371c6df800d00b236f49958daf1b5a08f46a640599ba2371c6dd80ab039a07540d880591ba2371c6dd849b07fa1504676405988f6126c2c7803d07b2216c45e885510c20f142a185350a82136426e8dc1079e4b7c6da82070d22113437e86ff0ad217dc20588b7112611fc25684af07fa01641f3447f8a7e150c2a28d0f0a0e2eea23dc5430a8a16dc2da8dad265636f2226c6911d3500366e88e5b0b1e0f746e0868f092211346de85b5001911362a1854507e616bc006c00d086617cc6e643dd8a86150499084870ade00549334009945611dc00481631bae039c760879f0f2e1504752849109b210cc3bd8e511d79058e0738e96801328ac23b8e5b1c3a375c2d883c10b2200f400481631d263a84247868f07b221541ee8569040237aa1eec5430a8a16dc2da8e1526563a220b1ce5b0b22375c1ee8e8302c50f7601e848f07ba4adc1ec41639bae4dcc6b74009945611dc70e85b1007a396c2c883c11bae00247498eb1012617cc2fc849b1d5a38d41ec885510be216c3f588bd1142058c6b78daf1d160ff4226805b1bce3862226cdd71b5e3a2c4308e9301263ac42b285630fa622e408d840b0a2d058e6eb816301fa1a0c147823d05760a7c70c4163893600f42c883d910be1fac0a7c1a30165002672d8761001235ac1218dea81cb2024226400988ee1d847508a2b1c3a16c401e8e5b0b22123c1ec8855110221842b28563078202ac0a7873f1b5e3a241fe8163001211e41f280e50122191c22286110bf500262b1856100110f9623c83e50fa5058e6d78e890b76379c70a414f80e200f42c8848f07b2216c45088bd10be1fac42a88810a7e15042a2847b08fe002c08d8163029e34445a081f102ee1ff43ff8ce5111a22a41fe854f0f0e12c23b0ca2b08ee38742d8803d1cb6164424783d910aa22042b180ab0f2e14fc2a181cd03aa1e9426c8e7508fe046c3b08e591c02090c6be804709a63a6439747618ac611dc5158e1d0b62123c01e8e5b0b220f6442d88bd1b9e3a6a28bc093029f14fc2a18071008e36e435c86bf0ec20bac0a7819b0166145c438c0e3282516c629f85431ce636e42d8400d89b20f141ee887110e62214406800d08fd16c67438dd71cee396c2c785351d3e39246f282010b6217e47178237048609047078d651cba1d6603083310b670a7c11445b189221364347858f078a0f744388873117a221440686b908f611fc2d885b30b6a1d643b0816327993a7e248868f1cea220446b8e9b8ece1ae274cc315036a053a70ece5b1c3a08dc6f94e1d9cb638746f38e859ae2090c6f94e8180c2022268dc12905cd30de08b846e88ef396c7408e4708ee28ae0738eb488ef11dc515848f1cf637941208c37264528ae6e5853f0a861334752447788ee024c6e58a2b09b239dc2c8803d07b2217c3f58d1b1c97068c05c4d1b850a37ba5dec6030c7528ae2a080ab039a07540d181b5177911de6e58e931d3239cc2c8803d091e0f6442a88811d0a3a742d384770432392c34d83190db6068c74d44779d32372c749848f1d3a00f42c883d910aa0f1c29f85430a8a136c74f8d1b1a1228ac23b847901ca3a9c74485b507ca15a43e98647012217ee226887d0bf53a9e29f85430a8a0fd46778063080635aa74fce99015607340ea85050a0e3a6c0da8bc29d3702ac0e681d50c7206d46f5828516d93a16055861108893a0e1218dee9d03039c6e24e7d8b2600ec1084e7589b20862738c69b02520c641734e698662492262fc59f18bd399ea4493f911e1397e38188e31169396e0738eb88b77016c2dd83e69ca74cfc3844e518ec63492723c5ab1c87013c9334daf8a8615146d7411585060452720c53f0a822f0c69285071a5138f62a085451c73029c306841c9c671a6c1734e318eae14ca716c01b01b1039e29f85430999039607280e70fa52b7e29f854115bd38ae2a185411b652d5e3cf87970f012b865708e2b16a6144c5ab4e2b8a0e14345ae4adf968e2d242838ade9c431a6c36d4e1f81d24f8a70bc62d08dd37fe21d87809bf737b49b54df58f86190c0f98de99bd20ef26f6d3770cdd37a69c2884c9bcf01849884ddb86620dba45dc8bb10ba0f526ebc5430a8237226e7c6fb2645372e34c93209b9304ac2434db98df6133a6d9c3cf25bd36be03183f49b571f2c29794449b4f2f0c6d1c505177936863a98197071d35b62cb8d6c9b3f01b49ce4ae195c250cc5714d9d8f9a1cd239bc7c90e6d36562e18d4087bb024c1ee4d8f84f63cea6c4cd8905fa0bfc7744d899dda0c4c7834d4b850a36221f4c5951a95002623e800907d1363618782850421362e3a384f69b130c340ce92970421360e04980b49aff063427f4d7b8d161ebc6b1c4d50dda1332207c093081d356e2da840100ae0f9a207c5f3081d352e1888e3b033a23743fc929c9a8b17d414193009a83)) (q (ReplayFast.packedGroup 6 0x3a0647188cc85570aac3304c0587520e4c6024e7f83f206ba735c147001602e2734c11d059d397600d8270901f1a4c407498785ee261a64ac1f1192939562cb92529107123c44140578122015a162c595058938ee1888e3a9a9700ec6a54ca783da329a6dcc5bd1b71252e0f5894a977707d45dd41838b3e060a39bc3b70e6d394618d94609c9700f41ec4e3f8b2e4a2a718c28129053896283943a97d707cc5f5454b8a6e152a2b2c59f0ac92fbe0218bee9c3b07ec9c84e1987824bf246dc20111b5228e14688a285230a44a0f4e158a824952707ce0f13e60e5c4be4e0f87320ebc4b14e05a11a403425090808b5f16442d74dfd8b3e12740c14df7808e05526f5c0632621379e37c94049bb316f42df87ae9b9f1a6c18b86d89b9b09746d04dc7831a13ea185c30706163c626dfc5790ae2178a6dec06b07e906c60e781c703611816302841c9b7317f42d085889b6b149c2454db18b8a0fda6d7c06703c136b66d6903505ea40626d6c30d05ee42a26c3c1550361360624d84a120e935e61b6822a9ad735ac17e82fb20c135ae819831322ed35766ae9181062640da6aec2fd05f641e26acc3150365353616482371b0d351634f82e69a83151407881e082f307bc0bc4d2184120f2c2e692ca9297141c9b549499292252c2c4489f83d207cc0f78a629107136473a851b113e220a688c1ef16b5343e78882f51e8933961c98397171d32c632180e3109e21343f8887d119e4eb408246578cae16225ddc0e1282e4d9a5a0c0e30c86113a472c69b0da5060e02181829173027413948b78f2a1e743bd48938f8e1cb2442c54127fd21ce3a482d3071a073c19f48098f7a50c2167c691059d1d869b980e71d091b5634d86d48eb3369c5df46fd869e318a35cc29f071d16de3be85328b630184957451786620b9400e8d4088ff0124740447b835a054a23bc31524d10f1e18a81290096055210cc09d04e101660048d8100b210ec6e6416386620b8a02cc0091b020f1c72d80091b02058c02c847682c736a41008517043237440b18e5b08f6164c1e2880d10ba11fc6dd856580860f5223fc009086a360210cc0091b02396c10c805908fe16ac6dd42198432145e2f985f51b7e38f46d8447f80b236ec1d8c04d24cd086610c8da90012360472d83b108ef10d46dd43b187620f1e2128dbe876310e4100859308f60f1c02183d510aa15a43498db524f2371c26c8411012e36c41208237048636dc6d687591a99058e2a185410d1e1a446e08db31b69045674e84d91d5900361d88bd080130024211800c80af09fc725400d8012396c0b18057022a38f46d8858d084e36ec01e8059001a0f5208ace5b02c6015c0048e3d1b62371c23f85f50506163401e8059022908666e58dc0822b1da4929405782c6015c0048e3d1cb637642108df7022a107c6f241158bea0a0c048858d078200f408a8e011bae37bc24792fd256a215442f885906f622043f592c31ce202e430d8ddd0a1a08621cec50d0737144c690400d8bea0a0c048803d00190b163b186b8822b0f0424d8115258a4bf20b1cdfd00af002472d805708ee0b146e6839b02c6375c756439b8a8615142db85b50a2d058e0b182431af1058e2a085450402164c71e8163073a0e6c2f7841d0046004c01d82371c4a4ce407e94930fd2206473e82eb02a90e7671e816300761f8412182371af2389499c80fd29250e6e1e392770ad24c04349868f06f639547388ecc858b11dc0048e3d00ae058c72d839b058a11ec6e082371b5a17d40488593040209041218db71a9a01842b28421073915961e392770ad2096434982971b6a0cc4114453581560a521cecdc70bea00ec2c9853f0a821f8445f839d29110b161cd84770012396c1e685430a824b7c6da82c508ff107c6dd42c588f600ec2c983c1058a0f5402cc05907fa36f2162c5f50402215442f92770ad2206c6a282c525ad0e6e23b85f5001238f402b81630076396c2c9839b033652243f5885f118e185c12182370bb20f5420f85b08737002402b839b08ed0ec669b85071a750e7630d850d0a261454690439b8bea38f40b18e5b0b2602ac3cf879703aa0a541c7841f08421e041ce81a3073639fc30d83b1074632c21cec03b29122d9c5bc87e9073a206496b439b917e231c93b881b1a8a0e6c96b4477801238f472d8db11c7a090c11b8d591bce38120b1c28904f638fa02bc423001101561ec93f90171003629f85410ac9002637e8009001a11dc23f805502c617cc04980571cb6163429a873f25ae0bac2fd82430a7635f237ec009001a11dc23f80551cb6163402b8163012617cc29a86fd0e7f039c6f945358a7e150440c88150fd214d237ece5b00aa090c96b8241046e0bac2fd8d611aaa0bd47348d5c8bf7045c2d9c047264a05522d8cd651bce383a2d7c40311c9159642f88590fd614d696180b90c3612b60cd8e3080af00ec01e84311bc9015602a8d791cb6090c6fe40559d3a011c02a94b52621015604983c51bae3ab472d82eb095a0c546fe8e55040200ec73e812310221f4c0298055262235e202ac5430a8a015c02a85179d224cac71244ad85d6375c7568e5b03b61e9473584ad063237f41a18e550402164c01d8e7d02461a4c40788110fa60df441b80531c7e0b3c19385b31c4912b63cb87a50e5e4c8c75e447f88ee0a2c1428dfc88ef) (q (ReplayFast.packedGroup 6 0x544190510b9eae42d411a910a9bf71f046fd5545a21646b411e8f56aa871b344495541854e0ae287fd0ff047a090c83d50ffa13e08d487f553f9daa09f4768515d84f645726c7cee51b1e3c5a9d5c27d275554f62cc858d21c554ee8f0922f092a4872a91cdb12a46007424554fb8d4a53eaa9cc03f1de154de2cb91ecaa6b1b442d655318f3a1e543be817f2a6154ce3ce87950f0154c63648656aa5f1f046f6487b90f64f92a96d52d07560e5c5fb552d96d20e545ce552b8f8207c49e248278f7e209c1de5529825e121aa88d51116ea0e545d35527a56a17546f655258baa19baa91c7a30b8a4f4ca6d552183ee07bc59b551fa0ce1254829551d8f860ef2a76c36929d94dde3e1866ca55b4ab49bb866aa71b4e348b1551b825205427fbc3ff1fed54663e093c4aa2f1dfc18d81b697ff2ffc5d2839516e55456366872eaa271b34398551187560e5c6004bff87560e5c5ff550f83320782a1dd34728764c5aa86caef027a301aa85c1f703de07a45715509aa120e641d78ba4aa13336c1cb8bcca9ff0974a124ce185d20c825e9c65d17a61b24a7f4bd38f3a1e543be817f0d924c0a5d4cbd307320ebc5d44bd397a60e5c67055078b4e1b52434c7ab0f52181c13a886901420782413c8270e0d541694d8cb2aa071e743ca94498a625122432c07d0baa1b8c0b0886495030e641d78a80998f331c9174e138c72384aa80c1f70a9d53fe2fe94fd8c6a1622464c8c90ed553ee09a848aa9f33d7c1ff9190a90f521c1ad835d14f1521e554836914cd47ee8fd84c6a7ab0b4ca43838c9c271e743ca93d4955b2ab41b48e12955b29e41a88aaca9ef07d472954f5a9ea0ea41d78a7ea9eb2a2c1d38aaaa9e7181c94354f187fe47faa77c14b035d53b61a9893aa9d70b4c5ea54e584c602a2434c0a329c910164348404a9d3057c19554e787322e728fcc3ff23f153963038274a9c7141c2888ceca9c3008c17354db8b8a0fcaa69c1fd0ab103b6076816b00dd53162b594c4996f05840af8cb6a3df4f348f754d187260e9c1d48baaa9931efc3e18d02a98b15b43304b9199520ebc5c854c396f60ebc61d4c71a9862e441cb8c70a9870e9c1c98ba6a9830e9c1d48bd0a3cf479c91883fd240552d62ea8f9b294348041ff91e4a93b25a41d389b08137026c04c81e0a92f004400980faa3f7019c1fb44b18dc60f848fd84b084e3181c138549595c60504588548f85a64c5ca43c1cf068552162018edea9073a04383548186920d02a3fc98b13121622a3dc5bd0bcd51b600f83f6a8cf15dc2be8660a5a3057c968532582be1b94992546186b62aa212ac255074e0e4c5b3545786860d040b592c0a877064c1385433a8660d1aa1ac4c91bcd50ce0e78390a86317f431d54298316507e169838ca83308241068340a82f1e743ca877ca36346c42a891b6a80b410c2a890448caf196c32b53ff96ea0ebc61953658f661ac438241778a2204f49a7936502ed416e828905b07fe3be29fcc53308894f8e0258150a7a7130c25f816d07ed2fc61a88bf0a79b0f3c1e584bea78308341e786a50b1124ce49989350b114ef616b8342a75b0c44873539d85fe42a29c8c06b068d433e86783ff218d21fe071887e9d073a0c5758af302822b4a8f7d25909891c2e34c86d88e0f1c2c3c387069edf3dbc8f78403237d4e2e0c6848aa70b149427e52fd898a4bf425f537f814209c29b4c1cf098d21fe0b283e10dce21fa9b0c36906ba2baa99cc3af16e54cae29493a0a64b532438250158046007407d4d6b85a612f26aec16f068d06ee6ae8d6b080206ea257c165095d3b3680a8ecd1721405609d813d19253b3609f8bc09d073b347418b629d9b04ec09e8be29abb357480a932521e106ee0dd8ecc8ccf1754333532585fe0c4c85653218f6e143c9b5531185a60c8243fc87f089d35060fc8d40a5fb05a42454d87804606246c352ed85a64c5a973c2d3262e4b7e0e78346a5a713f427b819126294b464018178a56f1b8c25852b58f82153a956c7c10a9140566ae901c9ad735ac80a51fb8382113a765d1fb1d9542fe2018401217d4a8e3d587a90f460d1c1c081e0a53b1b941ab8708a52f1f149e0529582620782947c7690eca46da932c197031e122a0acc17d02b21c1292ec16f068949562648734a40b3e7c8f483ff2409494ea508814a47b22b443e85490a9e14040de938aa3fb04bc2454eab8e563aaa6c4cf9723c20ffc8fe4cbf8e5617aa0ddcd891e020bec7a6417f8f3a1e5465f417b82fe06ec0bd5233862612840c1517780d208ba869d1b91eba100c8c75015a1a6405417f90a6a0c34a6c1a3404980920212729c7bd1ca540ce292877a9ef701b49604f3b8dca4a3c6534ecd9b123c62765cf95247a3d92762cf7b1f420ff47b64ec380d612ec1fc4ec180fa4bc275cd0551b0241e275ac48b098d3abe009801b01113ab6372815f25a13aae39185ac9d531ef40f8854e9c5b00447164e9da1623a747844ea7a58a23c243cd3d310f13a8678c83ff21a53a7e78890c307fe4332432c3e126fe12c444688649d3b0ffc859486990d2153a333c7bb0ccd3a6e0198f0a9d331b9c749c3e109613a4609482e49d17100420191c89d131c049174e8580460362246c12f0919394e729854e9d0704fc5b640bb8e46135205bc0bb000202da031c063261d199e37286670e12) (ReplayFast.packedGroup 6 0x512c08255e780f64a5aa1fc1610dc61efc1de884b0ffe22444718179287e126438252b782c24adaa07c1ed281d5796401951cabc71f04a2048d98f7a0d7446c88088837106c22c55e18f76510445488ab11c6233c38195df8f1a19baaeec36922c5576e30c93f3016d57661dc837711ee35346ef55d78dda1312aeac64501c24aaa026c04d26a9574e0a680d3036d4f4e2b5856f27a64bf4245801d07ed57461f994db2b9f17243d755cd9bb2178a90bd455242d53e62d49266a9e3478ca788f98a33753e48cd5225891e126c91255cb8bb237d2ae4c2090559520e2ea94830fed4f669ec8346ab8f15ac93355c5893a41caae1c469057d570603383f4aa4b1f94a44521787263332466d2172462136491247f78f765492258c6430f76175433788cd11a6224425841438fee050a258c87d09612e162d38b850c752feeae08be307262feaae0c3a5072a31b29d5d3ab23d551b62bd946cab7f56fc5ef83a9181d56fe1d283ad190156f63718e92931326244c5802cab77338c6798ab319e256e62eb8df4ab6f15ac2ba863a90ff190c43f55b583a206ca5eecbdd07322fb2ad9c6390f0556c62ff863aaa4f1eeca93506182de379c94c8f7b20c156be1bc84bcab5b1b343c155ab8f7e4e360fb938cab5317842ef92ca8ec31d8472d55a799262a846fa8c82ab4b17042f355a38b4215d42ff92e30bc9568624e84971ff9535e2de94d6ab3f0d941a78b20ab370e645e84d339a6634ec2868bcaab2334041d78bb2ab1717643354e3b8b2a38ea1f4c03907d1223e281888e8557181c155555d8b3e5572aaac1ad2aa954de3089536a77b1bcc9de53b18c9a4ec2995c7472655497637c925c9ef717347bd535b86964d6a072c53d01c90f961e183e4a7e314c49f84fe39fd63f941fe8fe2ab03197c32982b8aa5f54bc95a445388a636c2aa5c6732a9555e61b2836716994efe9df92d6aaef0a248485093a58a0f4a7eccfd905120a0c8494fd99fb209f47de424d849a2084425515da1de45748054fb785160a041438fb6aad7028c1c08131033155962de8660aaaf4ca4294926e82ff045c0bf553198860e5c5c055179f6a09fc83d512da25a55da9d5d225092e41e2896c279050a3f62888d1112aae407a888c4950942405a0bfc67b02fd3c969d595648f530d9c5ad417f88d205fa116cf252ad6090c11a912c82ff4444089879d0f2a545c0bf877d0f0251ec3668d532a6210c478185c7045a3b2c3d488fb141228142eb91ac8f531e743ca877d0d9205fc157955b29e601a43d455318f3a1e5488895170efa1b346a9817f28f61e0408987a306ee0a541058607055e10c4ac78ecb2af254c4013935125ce09d2abcc3490a02181c36683770f460aac29892e708162ecc1cb8cc8aa435484aa754f38b8e08aa3d4c7ab0f521e543d19419068a195c2e394f3052953a610a94e8a6f31f049bc866caa9f55e4a8e55178c724442155c5c705554446a8b879d0f2a566c88855418be617d489d5111a22217acac05111aa2e1e743ca959b08d24442a87d54f2a7d444615c865f02160464aa085eb2a2e54cc21885310a4a444426a87a306ee4b9ca878ecaa22344442f5958b2a2e54cc28083492b2256762058c08ab17545c3ce87952b16566e366877cab1717acac55599850a3f7aa87cdb10036543aacbc5010f01444615182b89e533ca485d95971e2d3ca6888959704663ca2888cf5d046a4442acbc23f0472422aacad0bb1fda09ec8a055939f2a3c8c11b8f10ab23044ca9f95412a9f43fcaa782832ad9562ea8b9541226554feac5953ea7574eac84d82831f81562e14182891e0955968ac900504f64392899d565226643bc11a8f9eaacb559478b82371e5155961219564aa2f545caa59581aa823c0aa8bc7a32a965604aa181132b1610dc3ce87952a2d563e2e284530cc1562eac0954b2b16300ca9685db2a823e54ac6d129046a438aac5c7a32a824b9c1bb55898aa21dfaac3ced708063f8aac2c46909a9560e040817cab031e743ca8469086e354c3bf557f89360f6276dcedb07fa3b8a903c40307fe481aabec5db0bb234aaabdc5db0bb22d7aabcc8d526ed2d9e1be8b66aaef424c13f8fbcaaeb0a1413c8fc89dab09e476a55738936123c7c84f259e4a3c4c11b8f9a9fa33f1411a8fd0a22708fc11a9112aae308e4846556faade3b4413f8f04aadf3b4c13d8f1a9da73b4c11b8ee2aadb3f1411e8fb4aad743a411e9086aa9f553c87f501ba1ba406c24c90ecaa9f08d4121827b1fa1408e81182352a9d4b6662f859f00864b62ab4c22106ed559e2cd90f0a1af435c11e9082aacb422c11e90eea08340ec82584952081558e62f93bf0ac95586191951b063d557e1918331064142262c992349e07422478e8f151e0608ec7844f1d9e3a09041198f269e3b3c747ad5089aabe091411c823f2111557e887907f047a42e2887c243046a443aaaec5970b2243ba8f4c5930b32167c8f4555b8b8e4b0278ec2371e3940be01b902eaa1f1eac3d4801d00d6543a8d4d55b0942125c8d4555ba32212648c34f438d1e1a447a15559aab23bc477b84951e015566aac84a1092e3e42aaccf6d09323d8aaabc49721bd5556025926eaaa7431c840823d1e153c6e79c82371e35554634786c0aa9f408c11e90f126924072aa6d0c120261264865554b8b7a55262d085e6aa8f))))) (q (q (q (ReplayFast.packedGroup 6 0x3aec007832707ca0bd41428211102220dc93b809106fa096c40792f90ac63a8c74a82d10d3213a408d848a801f070c6f880031c9a051475d821b0b4e010c2cf83d1059207640ee81cb03a60eec6cc800f052238dc1be8279101e08cc7518e610d320c6c36d41c39be2000c72682f50436010c2cf81451d760f4416481d903ba072c0e983bb0eae1de41938d99001e0a440e18e37102e0df413c8845101e08cc1da8ea31cc2066c095831b24710c9e7598df10006393417a821b0086167c3d081d3050a0844b078dfd10323a8c6e187e928c6015c27e8eb71c6d086e6f88ebf0436051475d832707cb526c71b43278b3e010c6c6881910ba0c9c759881124ee0a140018e4d028a3aec1be92f908563a52193c49b1c95086e6f88d99028a3aec1dd82911c6e000c726804304f223441be881124ee4be42178e9480070edc1dc821b1d7e000c1758313280e370a001d4ab1d46086c75f868f092a0f4400180430b3e07641db81dd0396074c1dc83bb064e501c17182e11b8615f408d802318c609d49ad8e371cc209ec6f14327a9563a8c10d8ebf0d1e12541e880030086051475d87990f4e0c9ca6783150aee1cc4142946b26963832193d4ab1d46086c75f849507a2000c2cf8dc3023e352a10dd4ab1d460f44001859f076e1aa47388dc31aae125c6a5414587a20edc1dc81451d7e086c72694ab000639c434d8df11d46370c1718289092e0bac0c1421b9be20c9c93b8811043638dc2cb804304fa3a3a193cdf1043638dc13e859700860bd4108881525860c9c05583d1001e051475f88e904fa0df43b4880f25f23acc75188391d290c9e10d8e371b3237c4167ce3105ea49dc40892d68437086c0218df084370eec1db8e271d2a051475f85970436359c6cc8df1059b024c14585f305ea4b5c9ca8811103249e43f484110172135c1d19463101e3a8a10dc3bb076e389c74a83d11b860bdc10d80ab001d086e2cb8d990516024c0ce80b90fd220641088df0828b37c40218145092a3a8ca558e4d05f21a4435485970c220f0416482030f420edc3cc83bb0eca0a1c29d877d1022205441b92c31c7e3a5475b8e370bea0df416685690436311a10ec327163105162cb83c1076e0eecb368e371c4e3a542f9966f1b3200f470c809310aa217c42d92790ff622f4208840f2cd6370c18888810be60b241018d43043a3934a558ea30d1e047c23e955109be0f942b486bf028a1b8c95b875f0b72388a10ec83704061a4408e85690fa60874167566b903637c41db83b925ae0bac17e966aacdf51dc13b961f1be159b66f883b7077209f40c182eb06260bf46e1966ba80e39329f3c54327cd59a634f82e8accf170cb09c2a5258136362ce8d8cabbf07e40d941bd8b3e392a083c0472c25040608081bd020d4dd63dd884b109a238c46795df0e1122260e7838c894b4dac2528889114d31fe3a487cb1bfe31fa5a0c1f301c64dd45a056658de60d141a382d706f1225e9b5889709c9598e36687490efe10dc3be56618ad615dc36d4e5d845608a42ba8e5c8a5306349958529257210bc0da51fd81f21a748fe565f8a621e0ab2ec531036d596e1b39162859b1a441be82ccacb31b3439951a98dde1cd26f6c7c11bda578a820d1a92081595ea7d8cb2acab05ec9ccc1ef27313f7e7e382791fbd594e1058294aca30a2c7dd5567a9f6518c18f47e58b22559a058c03b04221f9405851f186ca2d7a8e1d1f1238557262bd85730bc951d62ba856d0bc54a5610595c8a297379c7bd925c9feb0ee40b392951fb31bbc1a14e799fb2452c864827b1fe9378e24c947528d5159e6f185671cf1593e15c846b056d2e5e16483b707722e5ab26c039033a02e2b25c3b707720c5417053878e3e4e1a90ed07123c2125c90e564983de07cc53a5647a9fa1df2b22d3f32911081610280910fa5590e08b82baac83168433f863aa3e347fc24a91f0ac7f3dec07c9148a54b578c952951cac7b1bb425f563b877619743d7563983f2032c0da56378b820fca0c8c195032158d609d8c90ac671a5c34c8dc6ac63065c3a9838cac5f168c3694191832200b2627cc4f055e304a79dc3571e7558b6ad487aea75f065c9d7562b8e961d3c2c456298b3a12443b3830f2aa1589e00b802902a149ae009926aac4b16fc3788588ac470a7c7bd5621855e3dea300c5ff0c0213dab0fc30f030519d633a87aeac3b1f34b0dc6ed0e59586600e8150a59b0a2c96646b7988a1adc96b56178d220bf41665615803a4c52b09c12b0059584629895b2ac1f123c0c1560d8eca165430a56098d8a1b2c32b560787721bbc3d755d58f8657528a4c06d2c1117862f085df0b11450e376872ea19f450c8a484011e5d42feb0390bf219d582e584807b153d58262e683f6ac0f3c5478583fd1e195816040807f14cd580e37a84c4ac031a7c171546b8b3a51aaaffc07b15b91a76350869d0f5d57f637887af0d42131a860c4912181437624a90dcabf7170c11755f98d2e1a543d7476b8e7614243b555f786ca57d63e195e8a73f07cc9cf536f829605349a94e6581d24dba730ce651cc207829c6c7c5271957ce3e1938cabe31bac3748588abdf0ef40e0884b0ffe503aaf6c1f306a24e6465355e786ca579aa7ec62529f94d5e3e693570dd21b14397544b83e6512a740ce810fed57ae1a48501081557a60f9807b2897) (ReplayFast.packedGroup 6 0x25026c5c3cd079e362a992c6432a3125a603d8ece921725c44858968a593148c75152b78dda13249e6527f89b23e328f4c3cd079e1d1c29284f6a2b7149c75150758cbe0f2c1e680f908b141760e781c70365414e1e483cf1ff6475c24c90529ff70f2c1e78ffb07fa47cc24b905c9ff7488424b90748ca70f2c1e6865308b13bde90d91dd092a48a23c2cef70f0a43aa77bc279050e456a75fccb30999242e498802107920064485808500fa3acc75f8f67092e3bea75fc493091e3bc2759c3c9079e3bdc7c5849d1ec53a8e0c69402936b0f241e591e51ece263e20091c490173a8c4c7880b136a062c1e483cd088a18e451c839913c13a8e4da818b072a278274ad37d2772387a744c6112591202e08989b5123a202c75f8946901706040f981d11d12063451485390156202a744c3cb079a03840718e94936b3acc4da8a3901ae0eb44c749b59d1226d44a38ffb145e07ec0d981371d6647a4751843b0f053a8e0f783cb079e3a8a8f4cffb145e1f0c2338a32a1934c5c3a483190efd3fee4a38ebf28a6579c48e4ebf87960f3c0af816114493ade07c927e9d673a244da94031452491c0db81b503c607e40fd8947123a28bc75989e11d6e28e4282840b06920da41a88a3513923aee1698fd89d6f28bc4a392ed262e1d244e4831906a21dfc3e492a514653ace0da81fb145e1f1474489b5036e251c0f1813707960f3c1ca8399131e28e4b088ea38d521b3451a8369264a532c512c9c91966289274aca1124fe268a744ce89075228e2747c30f21513a26175858300563a24172941b07262782744c2eb07960f3c6598a25005600644a38155036605840fc81fb123a579c5174e4d8d42121271bc3af028938c60a294d129191dde3a3848a859b1ddc18782cc8eef1ddc80f82f9201d1dde17b8311215d13ce3d784f309d11dc63bb87710f5d388e36787329c1b0b4c1bc487990f24ec26fec19329c910162ed84049be31f1c2668734814b029420e4de38bfa17fc3d74dc38b4e1a6436d4d99a0e6406417e90349acf18dc31385889abb3b3457281411625355e5e083af1a59352e18d83789a8f1f1c39a4cdf8d9e16b25d3cd47174e0ebc66f4d47872e566a6a1c56d297d32660c6875498d3430c86d84972031318634c848a988f1e8c3ca8734987747a4aae90c90b1a431a5cbc6c50d961622380d0e30e02439a5bece8924552c660b484c2951f1bb437c8374938341c4250922e91db3fec24a900691cb172437683fa91bf1bb426148dd91ca0c72437c37d18c2096a0cfcfc5033e407241cc25d05591fee95a88a910ce50b23fac7f500fe020453247f5951e01ec57746778df23572333c0652ccd157e228914889d31a7424544df8aee15bc2f143e58d1217aa193c5c324c50b3e2d586da859b0c3417a903885231444205421da71e040210dc3570ccd07661a8954e83870a0430d88ed25f1055ea8284bc823f1f1c33b962c801f15b42be86da8007000c2b381cb03a6047c6e194b3001e06740d08d99087e3aca007c00f02ae237c16483bb042a2dea0abc11f1b860c346f84145a9a251e208fcdf1076e003c1dc94071c9a000c2b3811f028a3acc21e843f084e3aec6cc8e950b3200ec16641458006159c08f85ab076e003c1dc94071c9a0bd43d087990396074c2808559028a1b6c0ab86990ed23a8c27d8ebb088210a46cc81b51d2a068c26c8b8c828b000c2b383b7001e0ee4a038e4d05ea1e843cc81cb03a61e0431c8441028a06d443741578a021b6c64b8ca50d32140c27d8c9e823f0edc00783b9280e393417a80030ace013c3d087990396074c75f811f1d4604ac0ab81c31d661dfc0da876718ea0e5406b8bec8387000c2b3811f1d4604ac75f859d076e003c1dc94071c9a1a4417a87a10f320eec21e947d1d761df46cc876518ea00ec6c682cf138231a461d82c71022206c3fa8e36823f3afc1db800f0772501c72682f50006159c16481d90f421e643d383bb08e2130c08f8eb3087a3aec3be8765050e31d464b8c9917da0e5c239821d172a327c7138d7e823f14043b3877f18d2085461d400f859207640ee81cb03a6003c726811f1b860c5410d8df0823f37c40078e4d29563a8c0e18eb30926068408f82eb059207640ee81cb03a600fc0a387f911ba58a475f8d47043708cc73041c3800610c42b3400f9be2070c10d800f043b000c2b3843d087e0a52007c00f0522087401d8d98801f3acc0e5821b1c6e0df41db81d30776370c0d981a1001d087610d8e3706fa070c0018567059207643d081dd0f32072c0e9832708820c6c3c08e6101ae0872193c291006a04dc75981cb0f32156410d8e3706fa0b0c3d083b71d7e0c7c3bf87670692336c59887c52ca90a4675981cb0f32156410d8e3706fa070c13b82eb059207643d083b703ba074c1198e6106363afc3bf869111a216743b3881719b622f442286c10a220ed210dc1c3043600ec1468d9884370eec1db8e271d2a0a4475d85f304350a4614781c28437070c13b82eb0b3239b41088eb3103220543f492c3043649b475f421b8b32000c2b3843f1b32024cb2682cd1b85070e17580030ace0edc1dd8145038638dca488e2728ee3aec74a8d99007639b42188eb28387051416483b707720eec1be855e828b0a1c13c8ebb292238da007cb9716f9000e10d8df100063934021859f028a)) (q (ReplayFast.packedGroup 6 0x52341ab8a0d281e24ba0c2c80713aa0e5c4bf89f101ca497c51c85370f7a289452781850a062824452889511664ea42718353144641d44e8435388ea17dc2818a091152238c48183bf07920f2c321864b0892297c1ca835313364d6c31886b3092a1f648e44a2581ca1ef4403839712fe3a8c280854911622144b2d4a1f8c9a1914511846114bd27464e889aa94131ef42a449f1879a0f3c39c87411afe293a4e8c64d0c8a288c22e8a5e934f1544222492388b628ba403d1e910ca11a4403891980420064268949c900f219449187411232119c6df852b030a14e407283cb079e32cc4d389d1100e2726072891d14664e3c4e449d1940a24544e287bb0c86038c75648078042006404284471d02038c0f6807d138e273c0af8357100e329a4e3c3c907960f3c2ea94b51ed2123c7c649a78a7203944a991f512821eec4b6c6430baa49f248cc86508d2269c22d80e512da24646d5846709a225144fc8a1b094e1eec2ea8f3b138d269e491886501ca00841e483cb134e2844285852b08ce286c6df89f90baa52d48f293371ff5269e22d886492af07bca8e494d81ca0f2c1e78956924703944d38a490f7628a443283cb079e11a4295845b124636fc4ff8a150baa471c1f08a3b1966272c79d894c934f119c432497baaea545a257c473095d255e37186e5144924b61a9916291930f2c1e786e30dca2322072c0e510cb13542c340e588ce28d42c18571141236fc07286d314c224b452592c912f61454432802b079200641e591e702a2414a496c0e514c2160c2b886d31b7e282451a802107920f2c1e7850912ae21948f3905308d24cdc760892c81cb116c50f80e510cb15442c340e58a4236fc5048a5b134e008400c83cb079e11a4072808513a232cc43240e592ae282401083c900320f2c234892d010a01f407287dd9ece3dd41fe8f9a81cb11a449681ed01c6057c2908a4b0a7228d4285897b18fe27c40c280e50fba13643fe93c71d6553962ed835529ed23660fb88d89123229443b88a9112256f41f081c108955276042805aa4bf0f2c1e786e324bd49fe4e285d5139d1cf61e683cf11661cf439d9116a40305840bc51f58b0615c42bf857907960f3c37186e5129232cc49d4f7186be3dbe1b58aa894a707d498e4a4185a60c720acca531426253c94e83cb079e11ac4928a0109a607b403e8cb302b20d5c4e64a1387960f3c37186e5240124864a28161142521961e483cb079e3dbc49083e110ca29048fa807d12523dc449651f587920f2c1e7895712a63dc62ea94b509b247d2520c3cb079e3dd426c8f7090cb248c524894d10ca292a490c5830ae215fc1e4857907960f3c4a48a41124228fc51d807d0baa49fca5a4f6f8b0615c42bf8579079a3dbc1f089491482248451f807d0baa3e0a7b7c3c907960f347b75403879a0f3ca0149c787960f3c4e38cb3142552361e583cf02c2057ca46535b8f7a0f2c1e787051012497e372948ca2f3035c0db48c9947632cc4e548a79192229a091c693024503c6078845885371ee4a2542518536094414a5117948e4ebc4f450358f8619ba7b9c6430c8a285c83a89a49ceb07543d7481f8086167c40f48ed91da3fc240fc81f1ce938de34182c085a31bbc1a0412382460df4168925f25f138c60c583889b274754249905093170c3c186907291ff38dc71848898cc6111c23745878b0e16ee08b805a8b0f4c9c02dc571079215e41e5805b24c63b2a23cc2d306820cfc3cd888880b715c42bc805b0b0e11e493184abab1a090c11e908488f312acac9405b88f2016c2558f9504823c42255c5710af2498a02dc3cb1ee60f3c65989fd1f1212ac02d8f5706da250450481ef0f7e4e9a23cc3cb079e32cc4fe805b08f216ec1b68941141207bca1f89fa8b7711e42b88579216a090c93191ac88f315c42bc823f048a498c871440da22e08d4861405b879226c402d8f6521860f241078243131616ec8ef405b80b626c4206835f128110361e790db079a43544d88393081a13649e6440d93620ea4205949d141a36ac500405b9362016c17a847880b7016c20689b1041e090c11f8235131616ec8d68331225116ee2b885791b264d6c48a447988f200ac00c8154881b160c015801905ca10340aa8479879e45e481a849713f5103617a89b080b726c42c1802b00b60b94687405b9e2254147ab859f29ca26c468783cb079e32cc4fe83cd1efe3e247b988ff0b0600ac1df833105ce3c8c1bd805b279a11e423983d710aa21843e9840d0b7554161e78f891362160c01583cb05de3d1417282e719660dec4fe93cd08e627eaa72c03700863c42a68c1ef104d269e3228643143e41d44d354cf8f361e4439854cb8f8e544aa5fc7c31232241c32181ef1bd152ce0f783652a3952ae8398497243d526e3cd877ca91b27546598a42820707d40814d8b8c8a4de2290c5211b1551e62668d63098d50b619c822ea80725349d7893ca79b0f341e789d9275e27fa7e8d56d04863f4294ec3cb079e057c0b09201939a32cc51e4e81925224542ea89190c860f2c1e791c707c22484659890d122a17543dd89071d024a728e3c3c907960f3c90091c7091e47d29dcd1330ed208b29d8d24105594e56506938f8f76175c79d537d94be27d45118a4f14c225644ea86430f76061429e80e30e823ab60f68eac9dab3b54768535b80f6) (q (ReplayFast.packedGroup 6 0xf2c1e78cb30afe160c04085bb80fe241a2c1c47507920f2c7a785bb1ea115fe4a089fd02c217da29cd32707960f3c65984750b0615c42bf857902b6075c32985f71292241c4a2894100fe14e22fbc1ef0bee191e040807b122917de23a83c907963d3c7a8817d10021fbc2dd89f9257a24522ddc3fd0d123d6a2c3c0850dde1f342c385bb0d121cba2ddc01900420224042871f05664d44781453d88ea4a5a29cc3e11ea114867a883fd1eb5138e1ff8403232d11d62c3836507960f3c1a7893b1966133423384e306ca161c4a38475003200840448571079215e41e785e712a617642a88f691f1a123c7cd44e386ca161c4a3857f0af215c42c183cb079e0d3c49d8cb3129211d4122807f120e118c4a283e109c6179c2a891c689c70ad41b285830ae215fc2bc893307560e941ca834f09c60d9449e8749126224dca14893a89c70d9427183ad12b1138e1b285830ae215fc2bc893289c311a416044cb88b211ba1e9c91503e61f142a783d3115627e43f790751136268223ac3651281112e38f8f028893450c266873287b31f1ca8a43d381c64eea1abc6891e050d56a9f8d8e86a71e743bf421b880645320c2d25b113505660fc80cd260d048623484cc81cb1bbc1a2408581ca021426a85ba81cb0214010801909aa5272042c121030a00ac0108571003203944a3893d28060564234852b08ce05444988dbf0a1602144a08ffb1369039623481210a5604840c280e5005600842b88027079200641e6821b122a276423393d707a607b40ac8a0501b2262432180e306aa1eec22280af1d11086e233835300420064042821b07960f3c65981210a42039401585711b7e27241ab815902a20d5409e83d9149224a4285807d1df50f661e483cb0baa52d4247905486af061407289ed06ae244210dc121030a0394010801908d214ac2338dbf010a086c63f89e113b227b4488893d06af01f44e3421b86a6008400c812108d202142338dbf0a560f2c1e78cb3030a039401583c902a20d5410d89472806254c4a0850b29690d56015801902a2242a10dc18509c60f241e583cf1d6604f482c904f20ce0ffc28593cc82b31d243e5852f283607ec0c5877f10ae06ca090c3550242295c07283cb079e0d4c2338cb312b211a452f89d5272a24ba090c121030a112c22485150a720d5c225846702b20f640c280e507960f3c52483530c8632cca0189cb04364f32224c3570896048407286b109c10d5e07283d90a7a1ecc39d85830ae21b4c09086b1089614240ac876b11de0d5c2fb844911661b94323922908ea132a323c0e50b0615c436981210d62112c2848159086e331a225c1590242039435887b306aa0f6429e85830ae21b4c0c283cb079a0f3c4f48a13275e291c284876b089623bc39e84490fb210dc90c415986aa04840c283cd079e0564284911702b20484284875b0a2a039435887b307b214f40c28467279a14e44648a490c86175472f4539879a0f3c9d792c912c913862c185710da6061401083c900320f2c9e6846708d236fc04291e70aa2016a265c0e5079a0f3c23385511b7e49fc466435787920f2c1e791c30aa2480a0acc12101ca1ac43d9835507b214f43ae858708ea132c4e6835702b22942265c58708ea048407286b10b0615c436994ed06ee46c223ac3cb079e32cc268444ba40610dc904435582420d5428788fb08150d5622580e502420f3c1e6818513ea4ebc5278503141222a4471935b0a8e160c2b886d307960d544ea8cb3148611cc267921e8897039409086b1079e151c1e58a0d089611ac49784cb196611d44ea44cb941a0f6409085830ae21b4c1e483cb079e290c26583e1238511d692f94e4889728340728121079e0f340c289f5275e293c2818a091156233c1ec8a5f0c861fda1ecc86507a604842c185710da6061407283cd079e119c22d8a1b1b7e288c4ee85d50d624ebc9168a150aa223321e9c45b13f104860c280e5079a0f3c4a689e114724ebc3d98a290a721cec0908a1108ea248a090ca39079e0f340c289e1275e28a439d80e50f6604841e783cd030a27849d78a290a7225340728467146625b44fd412194720f342c185710da60f24403897110160f6409091d3086e1d948e8412187b2039451c83cf079a06144f093af145228bc2828a09114a21dc44a939b037e112c39d84e1024214e43d9894d1166192c32388a911c624041df87030d5e1aac2b4880d10aa221c1e9889108f91c0e0728a390f66253438183fd13f50f66517880712e2039451c83cf079a06144f093af1452141450485390f66229439d894d1166202c32586470b0615c436983cb0892223c1ec84d523fd0f660fb80e50f6624041df86af0d5615a442a83d307b200dc202488f87920f2c8e584370eca4722403c3af147120161e583cf100a126c24a91f2900b0f2c1e791f7091e480a3ecc3c9079a0f3c8e7920b092a484a2fbc3cd0bee484a3c7c74922491ace3cd877e8bef154490844e3939227ea0c2c39903090d5e50987b31ee622d4471936506ae253a23ad07508be11744d1891d1466578c32292f6830b0e5c40380e507960f3c51c897f030a32cc521835314ae223c8ad8a4e86a711a448c418581ca201c1cb897f13e227540c28a572592293c1a9837b08ce11a49be892e86a714e492f907508c226ac52f8a1f0f761e3c402895908c6) (ReplayFast.packedGroup 6 0x243c1cb89088a17190caa740878a16291404389748a17142c4b9850312dd142e2838511144d036e1cc8984810f142c516401f88d215fc23385e5003e005c04392a90ca6036c48b89271226241432187518bb215c60f783650109036e2b9857b0bce17943a885e504123c0c1a480db12a2572c4a140db869217940f6857101b6038c94a8a190c7a1d6e2ec80848ae301fc0f681050fde21341a4852d0c8e54742b887b10f722964a228a5d0e4658423a8c9f7140624fc07195f68ca7119c16043918722256c1cb898487230e541d58962810f15fc23385e5010e1f3c2bf85e508ce194c04382c10ae615ec2f38391086e10e4b2943918ab207241c8875d252a1e8c623836f2a86383a043c20d0412021c33b87508ca71544329875a810f15cc2bd85e7002e007c04382091e060d243b587b3143a24acae58a588f67176c3d98927143201fc07185708f674dd43d989170f7707cca8e47b3896237d448f476b93ee244c50195b9140d1d6e10682090ea21c0e33b84d08ca715cc2bd85e7002e007c04392670bca161401484c92c4e4c54381875b13ee244c501893f222a194a3adc2091e061d6c1a487232ab228c448d95cb141d1c0eb1385730af6179c2f2946d041a082438182d10dde0db4391834703ae4a543ce84fb0ed606ec4af89b91366142c116476b92ce0e9c4d7475d841a082410581c703924f623adc07f010224123a8c5730af6179c00b801f010e08241bb8f028e070834104820b039e07449ec4391841a082c0e281c90e060e4239ec52d24811cee106820b07120e2c0e887038f3a4a52373c0170ae6499a35fc2090d5f3f447698ed08d573f347dd82351dad194e07195f48c9b075c156464786ca57a22f2c0f90cbe4a522bfc5e513020e541d6899f0afe26a22f2c5e512ba191c4d4857f072e267a323c6470bcb1794325c0d70c62594a323c3af12b917de06b8e1c8bcb17944d483af073225744cf820d041638c22f2c20b057e033c2ddc6390529161e06b82948b071a242f24217832e085a2bfc20d04164d1a2bcc659055915c63df944a823f006408f444f87c221dc446844f0f1a3a4a0c2c185288515a62598d9e84330e341c4860b043114f632180848a730a7c15c44af9626184c58b44758e1e1c6c3d7446d9a022ecc2868cf888cb127424b91a688971e8c3ca872c87a71bac2e743cfa62652ac92243cd839256d21e5c51308150f2600c874d0ea217821dfc90f065f01fc4eb42c59e863d343498f90856700dc72a429d8a1614542888d34842f083410587530721022604483a9074e2f0a044cc97075e2e2a042c7c31bd10066042857f003211a45004019803211a40424019803215fc23a894f03de4a74a8e884b0ffe560a042c0190f8611d410b9075010a24544fc80e30112512a042c21720ea00643e1857f08ea02144928a1703e632c4a8e4085842e41d400c8475010a1764a5f4085810a4adc00c87c308ea07cca8e884b19621ffc490940f1289085e9b680188407131c266405b8f865952015c1ef2bca05e2013c7c32bd90086200918480330b1401585390042009c2bc822f010a0f2400c83cb053a0acc486808700b6160c391872b0afe3b1449282170aa2080c402891c85671194159846d065e15fc4e6432f877e085419743bf8afe2692197c57f134a11d404283cb079e285c732882f0ffe21041978a3d0dda131c4a7815b03de05f214ec475010a271448a8465056627e44d080e90c9a085414e882f259e2104424832f115e27f495b8a00858b28140158929004e273c29c8475010a254c0af853d03de29440be92b708c61ff451f8a1b111a3a62015c0fd0a7200840138019010e016c01589c5139e160c34182c5133a038423a80850afe512c4e687b90aa22754ad6836e858b0f241e5805b010a160c3958683004215e411782b1130642fc14391328057006401080fd010e016c29c80270af208bc04282c5077e112c01543bf8032008407e808700b60214391802b8032008407e808708ea021401583c9079e0f4c0f98a01256e25044fe89fb196e05f437395590ffa054444692c9095e27fa162c019004203f4043805b0a72009c2bc822f010a0f241e585710e461cac762821704063ddc79082371e19085e02d80850e560f247b48f1f046e3c2a101c5390042009c2bc822f079e0ff47938f8d0406085c24a82c51f3e1a0c51942c5879e3e3424a868f079a3e0c2cd80850df600ac1df85f30ad2215446b92a11c961afc1628efd1dc60baca3e8f9a8ae314e400c802101fa021c2bc84750ae20f241e58f4f1ea20ff49318f5a8aff11d49c64539811214e42358a048a7311ac04089528113191c2dd8940804f021429c801906da0f2c1e78cb30042022402d87230e56161c01389bd0c962812013c0190042022423a8027136e26c40b08081252e119c4dd40278bee0ad42bf8081004e00ac01080190ca515fe0158021004e00642bf8653874a26222fbc1ef08ea0f241e585f710961ffc323817d02f605844fe90bf06263b122fbc47522c617dc325c0810afd17de2338a008aff0f241e5857f217d161e29c808500320084044805b0e561c8c1b683c90796254c4a08937217e083c49a82b5120e01fc2bfc30f1d8914e629c895308ea00842b883c90af200641e58a050112179c04085211e9d14e62c380850a7203949a89075264e)))) (q (q (ReplayFast.packedGroup 6 0x94c308866d0bda234c36f887d27063ad44c84253810e00142988573002e499c22241818652007c12980db010e082410580cd1f6e25ec0c08423086644b41c88285022e08d476a4391810e00142989453031a066c3ab8585041a00a4105908f212e4274441848b21310ca600f837f0c8a036c043820d041600149a38209019a11a429894531f6e25ec4f3818d08be14dc3e089e513b6275c33680e911a6232c43e92cf27ca4e0c70f89e304f209fc33b8fb91f86270c26e83290bd90dfe06d8113056e036c2b9857b022e11ac4cb85e70d7d0ade04380db0196001410585ba856b07cc3f687ef259e213498687890779036e06d801f052e0adc325808683871f2c9ee40db803e0a5c15f408783860e4410580050b7608341058005268e1d7415a80870722007c055837f072e0e9c4f589ad0c8a033c2f2829301b62eec49685012b5a27ba1bfc113041a082c002934712c60e4c4af801f056a25dc32283910eba02ac04385e50526036c5dd892d0a0256b44bc42b5810e0e44106820b000a4d1c31782b5052a1794055875d003e22bc07fc84f0fe22faa043c0ff041a082c0029347003e08243ae853703ee1f1404383bf12c625844bb837f0c8a4ad445288b11166214436f948122c50efe106820b000a4d1c3ae80870f8a07dc00f8397138627ac32283bf0c224f121dfc20d041600149a383970eba0e4414a83bf0a22277a1dfc0ab003e27ac10682091776102c2f28349021a0b44ae48f02810f0e44002862f0f92083410483bf12c2021c205834906ce0b444bc43bf8722082c002862f041a4d1c3e483971386021c1f38534810f001428087810e8e021a197c1eb0a990a6628388e081ff0e4407f820d041600149a3801f072e25d414c82b50c5e179414a80ab1d2a11744b542b9909a0ef214cc3910572001207fc43f041a082c0029347130a279c272801f052e0afc106820b000a4d1c00f890f01c2258c0f5862f052a02ac1df8299042a270c29a884f0fe20cbc07f4535841a08248b1965b06920b444f743bf803e243c07088330fe20efc07f44e5800a0ad415cc639057110fe13b8391841a082c0029347072106061059599214100160c083ad00090606002820d04160e541d5873b13e5036e42688cf109e1fc400f820b26ee14d45f54005800a036c0cd8e0e81b7139406d899912fa0ad40c0842d038629743088a4d14aa28dc0fb801f0c8a140c9bc40db89ca001470780db085a070c15a81810c220e644f289e70a0a10fa15cc01f052e060415c44e5800a007c14b82b709ca0afa273c113052913963258e0e887f07dc00f8d8b13d510b60c685272c71085e00f82970571070e233801f052e570a0c0c01f052e082c05ac295019e0afa002c01f041a082c10b838b07121ecc39c81810316139c4e98a4d12fa0d3c0f48215000a070c05a84e48387007c44c889d1062214473291632a3a288452a846114b9001600f84e70f66274c10a820d04160e240c5897d042e29344cc837b041210240028295074e02d421681c3210e221c93b88bf1c7e10fc84041c3885a0dec40685990bf2070a05ac01f052e141c52a809788d2119c15f400589ce26643d989d3041a082c1c4818b12fa0a4c204801f042a08241d3800520f63f240d1864921fa1fa421e881918be43da002c4e7041a082c1c4818b12fa0e9c4df899906f61ecc4e982930812007c10a834f04124be42fc809710561fa400280b50c923f2c7e68fd5130e0c6c7d3464990ee266205ac2091f6a41fc846819d06364032002c37b25f249dc4088829107620ac3f484e7041a26643d989d30526102400f82150412192483e8fb5000a02d2324c20d04122344002803b1f95139e106820b0712062c3d9801f101608541d7895b069e139c3248293041a082c1c4818b0752257c10b87d908720834104820b220a43f4843910d085a17d404b8765130e44c418d902a8c930ea400f895b042a0a4c212821706f6161410680290412082c890908321f2440c2cc85f50d26122c88f44e7841a082c1c4818b0f66202c1d7834f003e085c4ad821503020e2c39c837b052a108c1d4895f041a082410584e71f6a3f2c7e48fcf105e3f342fc8097105249dc4c3883b10223e9c18d8fd5000a2342273c3a9003e25cc106820904162194443803b111a43e488180912602156c324880f0162139c98688351139223601d820904164be404987d921fa10f487b8e0318bd1f663ec8972910f0824105907b25f2420a432c97312b6082441587e910ca10f444387d9210d221e43b895a90cb20ac3f4886510ef00ec05a48658412082c83d9081007a5222417c20904163f2497c8fce816b007c14b8209041618c415f80fd292602d404990f8885b0dec104820b21164404897842d22424be493b8811087e317c88d480d842e0dec2c2820d00520824105907b21ea43f42cc843f21ee010c407848b21f51a4e3498cad101d202e1d789608fb314244b747b3841a0824105838b07121e6c96f45358c2214d239dce3112f915fe23382ba803f1f6400f857f0e76279c1ca8399072e265452a87b312e9201e11c90848fb307dc3e2854f116221443ec91628d7f082410586be900b19dc26746bf8d7e55bc13f90fe8fb30834104834906ca0d9c1a7893905a225523d9c209041614c4a8180d727611dae071944a8ebb25d41cb89e68bcb) (q (ReplayFast.packedGroup 6 0x38a2360c30d00b239646e8812905d6040c515800928fa36922a1c05905d6040c515830f062237746d481290a860024a3e8d848a870c3c1b8853f0a86245c6f946b9866249ec35c940686e30d641b88e6f061e378223dc02304e50dc63b086c10b460d6402c8e4503be076c0e681d510ae1c7c730405986b20bac17c82f705ea38046f080590b461c841b893451ba90dc616187a503b6084c1a3872106e101660818a2b00b2002423d8d849233040c2188a2a8b07168c9c085770b05244e1418e66922309f447446c18d820c341808db68d8337841818da88d1f35c41ff8e7a8b030a7c14682ba8a8b00eca3544d98a7e150c48b442f8a861514b1b43dd8d1e1a441ee8dee88531b042b1926c87bb38ac6ee439d95162a1c2828a8882e7539c5dc41038ec20f742d1839d02061c846e7842f07ba372c29f8543099e108c2c0410387ba077c0ed81cd03aa040c38f81731cc1040e214810304261e940ed834509b21eb46b082351bc11eb61b394c6873b24441ce410382061366344853f0a8a30da081c3dd073a14043d6879f0f2e040c6aa88c109b24fa495f44d987ba168c6b0934502e710a41ee839d0d9a246c1af84d8820710a41ee839d03be076c0e681d51226040c366871f123613641af8e608207244c1ee85a302061eb43cf81db0f2e1e940b9885706862464460822f123b0044b0c49199c1608fc6ea417387ba077c0ed81cd03aa246426c8dc502e63982489c3dd0e420e743cf87970a021e0431685ea89b310a40818ade885f0e74280879f0f2e10cc3c044298f3e0e743cb85010f020f746e58429123e0e741ee8dcb085218e42d381030a021e7c3cb81d5093a3704752842f09b243241c6923910ae244c6cb44d98a7e15045ff85030a222dc41ca8ba2885f0e741ee8dcb085212746e086391bde188c081879f0a7e07542a0802302520e341398bff1c6a140c288827916e110a62198493091e10a41ce86390206150473984d91bca10bc21d8d90885f0a140d18b7088530e7431c83dd02061e7c0ea8e3d085e10a41c78e2f1b763644738827f03462d9c72443dd8f2e1e7c280839d07ba1dea1cec103123a0e74720491d8a7e150414e891d0a0614245e6491d8a8214fc14e8bc90a1e2f121eec91d124a24846eb8923093e0f72491cdd1093a248a492c491091e248e2198e8692433ac424d891f886639da48ec1030a021e7c3cb839d0efe39021cec1030a7e15041ce8da3177d0e7629f85410739246e081853f0a823244647850717150f766e88491093637041ee8dba92331c7c99149178e56133a489c71f001104563958378820714040e681d50a8206d406b8913022a040c239854f983e141460c44738a1e140c614410383aa14040e681b51226045405594530a821514239850f0a06344c48a81f501c61f14081854e88e707542808913022a514c23985051586151468680e303aa07340da80ab0722040e45587ef020511ce2a083ad1a4904560ea8501039a06d406b8115122e14fc2a18541184230942398c1a922f244c08a83ad122d04564898501039a07540d98dd7036a035c29f8919084a10ec08a8769185e0a1c6f749198a7e150461283ad1a69245e29f85430a8234bc69a84731a51245655e850f1591244e28081cd03aa06d43cf87971bfd24462808b568b0337cc73d8e4f1d4a160474b490f8a5a5132486c65f0a8a0eec8fe45ed9a9a17b2340c7b7278519d61d7839915b518ae34086748c4318843158588921718e4ad649098a8205fc36687c70e8e1dec3d789078c4618cc4174083808a020a482c6cf0d8e1622481cf7b1bcd2406094831902a9235e34885950eca17d436088d724ee20dc437489d9b420ba20b4c89d02d2130247dc645010923d6293818d2bbd23be2d186da91c3168431d48d180d636ba466c1970ea6507a465c45f08ba0b02464c8b110a25772460d31f0b861d8245ac1f52659227625f8de70de20b9244dd3050562389a2bdc57b0b861704037802c91331d1c3be415782ae452492e47f78f461e5439747f383da01f43f987f69123013c9f5488f8b86179a2e2c5c52b9d006600c8b96911b00646b34887803253f2441c01917a5041e00c810690ef0064b234865803258aa41dc0192c49064600c8190818f0064063483580322e4a419c0192b5120c600c9356905f0064af8482b80324dba414c0192765207e00c96088bc300642f0480d80322c5232bc0190cad202e00c8db881d7006407547e5803250f23ecc01911811ece00c9302817f006405f478980324d023aec01911e91d0600c92e4837300640dc473b80324b2a39cc019250d1b7e00c92568d7f006492c402d803200b22c4c0190b111a4e0b09296805300a400b81548cdb411c11b90108c973ed4141907a8c9343fc78d8f048bdb0b246fc823b1bbd17960e98e748b7707cc1de4581891e207a29bc645206914d637294e489cb07dc95244dd83e6575221fc0e3273d0f9e2d194d6810f021c78e43bf86da3aea1c8c7c52a010dfe3a39384865300ec6c642b78b3e1f92129c1f72c910796094964a8303006414b801f26a505de0f2817681b71ef4a1c4087847e443a012c18729dd001615b837f030208341058005268e261404380db0a62514c0c689930e8211a44ca87c10a6e0334923801f0c8a16140148573004a16042bd845f131a51b420e947f01d2) (ReplayFast.packedGroup 6 0x438c1228f10946f565451b82832aed28de7dd827d1fad28d6899828705163f447684a3387060c7a518c16f0df20b4c1a3458b872a162a517c67515d128b6037883494571f243be4a298d460c7a513cb3d144b0ebc56e4a238de60d0a510c04f29f117fe2ff8754943f127c7b34a1d8de60d1a50dc60f0b1128660518272942f1684118459f8b36167ca9b90f2942b126c81d400d801a144c2828bc694271e8c3ca873094231704b0149e9876e136439cc73913d128263cd8a08941f463c7ae83ff23312836417872c846324bc31d40c7a6b21cbc3778230817b02f40634a098c1e1bca503c92f0ea928162d38d430c75280e31986230de5272600d89c894031a7498a49ff9d9a35745a549fd80120fe24fdc943045127e6969848493ef1bcc26c47db8fb63b6c2018ff693eb3e5c8f08403245527ce3e3891693e3230411747db9fde3fcc2008ed882d31f6c0b449ef893a24e24f6c93909424cca4f5c5ff13d31d342c449e7a7ce1bd42c442fb9b320bec9ce90e693cb299c1a88a9a93c713548a184cc93c32a141d78ac293bf100c20091c1239612448e24915922a140c2828ac293bb00643fb49db8d3a2766097931493af275c24e849f2321275e8c584a1236d275624d904493a7128424f91dc93a317141fb46f78dee415477e83ff20bd1bde37b840307fa3bca37bcef108024132379c6f70de616224e0c9c123c1273e388871d09b1273685890b907fa42ca4e5cf1121c6100c86149c9804605c24e3d0c32032127487049c58d3e1b724e1c7170e5213624dfc0050e76268a4dec17f286126a6497863b02fe26a24ddc0a101f526e69028e8b1ed60ff47bc421ba19e26e410d8f3093730ff41ff8f38936f20bc39749b5a00652147f849b3ab0e3faa4d8c5cf0e7526be4d1879b07b108663a489a2813b027410c826c935b1bbc39749ab8b9650b24d4c9970c75269610982c90d3e0cf4497858893471b344d0c7c70ef9267e3cd87910e5d2676112802c93370eb41d58bb893330eb41d58bc28f3f02743cf93fc8f5f0eac5da479f813a1e7c0d480690f5d265e4178740932b1dcc48f499389760fd24c8c8c1046126366ce87330b4e20ba4c4c1290059261e088810903c1261671982e302ce25da4c1c73b0ef5260635f84c692ff05fc3a0497d90ca13da4bdc0390ff21fa47354979825a05c24bbc0e5068a16fc2f149758076360a081c28902050816a4982050fc125ce1c0829492e31a7c172495b92b625c47fc827b229d25c613e82891fb525be33c947a92db182420e44f589ea17924b5c24d0779085610a843e92cf219427e4387870e09d21e4c3b7079213624b2c0930205258e94d93931b652586143895f850a401217dcd9906260bec8be495d883213e24adcfbf21a20a0c84a49598a2614145d8487b831e00b215ac87b256508561a78215056923264648ea892ab3684a7d495383e202043fd44058f7a07d403f840492a301ec0f68365276a1eea4a7c5a12b49253626c800908a525263e5852b0ab1251e3d9894583020ab24a1c06900ca07824a0c2af045124fe92e848885ff0bfc734493d8046055249dc1a503c124e649c893b20d6126c827493b891e124482b4939aa3e41da49bc0a303c124d60718643255524ce2d0875d2b6123462d38149001e1a5434b862b0c75002600488d08107002404145c580121712315c0090c55047e004811e88eb002423a493180125802497c0091bc513ce00484f289d30024274477180121dc230ec0090c3924b6004966892570024b1d492980123fd2493c0092a51249600495fc924700246a249218012573204dc00901351a76004869c923f0024afc491b8012574248cc0092b45245e004960690db00246ec485780124bca39bc0090e6d20960048d7a8d3f002434f47d98012509a3d7c0090fb104be004812e8f4b002497a479f801249c23cbc00910491d8600492e28e8300243a0473f80124a4a39cc00910d91b0600487388d1f002494645b780124a0229fc0092505136600487ae83c300240f0448d80121a7424643dd86ce102a1b8c00911a20fda0efc00904121db43b98623263e16220edc7cf0992586a0e6c03b00724042004d373001106f6a4f8e7c8163067414280b082074b5c01d949e81cf15dc2b785e6801300240738d708013002411f873e80b32d3c1cc8b2a8013076c9918103039a076c02c8de509b216dc6c28009026e077c391853e80b316dc0818d851aa2076c0e68059037a1bec39587231cb60024700840307ba128481741bda646076a081c10303b6073426c86c08207040c51581bd0d1d077e081843d145506f61b885b71a9201640ef81bd10be206c1428c5e86e316dc6a481db039a136400441df8942125c6be8dcb1add076e0ed8d711be600d402c81031456077c2cf8439086e0f546cd93bf1d79077e08181df1455076e6b881031456076c72d840303bf10c473d41db92320dc20eac29f052907360e681db03be07540738e608d83090c72d46b98c720b02347c4311ac916de08184391455150699d83468a7f07340ea81af020628ac3cf87970a7e15042db442f95022aea1b8c42f06e1150e2bb86d886e31a3c74640598ec2150c2d1837109b21c8402c8dcf1c9d150e02c82eb0a86380472c830d1ba204a46fb8d7d0a863804360830d1ba2016472c837105d61e7c0ea82350d72))) (q (ReplayFast.packedGroup 6 0x2eb666483991a01258667a83af1759257e4af828b12c13c365d385d717512f0ea5d8bc29e0b4444aa649b18c7218b416048b7916e26c277dc40b1835296e7db8a5a9de719143218b7e9de33ac43a04edb8eaa273a76aced5061e0bd48b84ed5a1960be48524b6da2d647548e68123228926664cc8c1f075e2db2769c7c10f6a34a268fce49042134663b9876d13ed323668f85051a311e7e0e7879e8d273234648869316193b363d387990e5928263d18a089d830b9ca3389229b9704b46e549ef8ca2173a4f6c5b702a924e64f68939093e27ba75ec7cf0f961b5a75dc7cf23513ae61bc836f0f9e1bbc3964eb58f4e1e643974eb38c0a111231dc5a7125e1db431d4eb184460f4a756d38d18f53aa63b7874712da1112752cdd719653a8e27a8d9a9d330d945754e97a7264a6a54dc131025a2a6c1714e959552176c2eb8c7c9c1b1f1c3974d819d7236047064e9386ca2c3209dcb3318f204ec5d64e8d8db6519c48f460592da181448b4e8b83f24d7a744cc912be6324a6eec3591bb93a1e1a3836e9d031dbc71e49f1922e27c273dc60b0c0e273a73bc91706dd24961dc86ef125d19c633889249c93010c7244d819d72360424e92309ceb1f1c4db4e73905e532a737ccf1166631240ec8cb49cd71f1c3bf49f7877227da734c365069e2c9a733d001033a41b23b8c17f0ee10e061c094d905d1399637787e49cc31da40d195da9cbf0d9c8f84e5b8aea15b42f34e59a3be41bc250922c9c9f14442878bb895bf00f456f4e49807600fc7d54e4582fe173c3a04e418316369271ec79b0f221cb271ace351c4d25ee0ce897a9c6b58c471c46bb891e487a346c68d0d7538beab1849b21cd35fe3e38d7e97872e841cc8bc29c571914a954e298ade18ea70fd1dd2ac64382707c5d90bb62f3a706d1eb093e4792705c79b150d380e97788c09c03144c5b04dff861a0bd481b4df78f721daa6a8c30f2ac51e7e0e381ae801b151c006426f84de1e7a1e4c7cd0791077e31981de81630c3405848d785f2235a3bbc7430eed07660f781d8937b07bca1f4255937a09525c3c3a51aa126f61d28b8692bb11ac4de49118b322442441c0051105244e3e1937a8e9b00f448942db8e9a0b6a0cac19512b91886002862097771a8c5dd4df3800a1622460c213118137be08b84aa83b319140ec49198df241822fec5fd12312036106880c8fcb50643f24de9897a088c9e04de5861a0c3c8254a1ba3ba478c24f90509047001450d42b990460ae26eccdd90752378e1d78b8e9bc30c3c17c90aa9bbf0d641b28b109bbb0d945844a238686506436f433f9446082419f49ef892627bc8ed47a986ca1ea26eccbcd074e32926ebc6a524ca4a6a6eac33f068a08343794829a83220a26e8c35d06b62d3230ad2c50c2931968c5919507fe3d62590c69d09850d2e6328b1106962c82632c35106b6319261acc3506960d6c58d4dcb82620782672c3650cea33926e2c0811ead0b6e16d838a9b83360c9f992d4963f0d941a78b1e9b7f00140754d9987060c72672c36518df36645984ba5974a33941d38c6e974b33945d24dbb85b20e226dccca5073231ba6dbcd290732333a6d9c6bf098536be91390e104863e4a6d4c3971999286e3c48a1a945720cc5154da5814609d24f6d33313da4d3449c4da397120ebc6404d9b825e13a26ccc397145d229e3db88a726d5365e3768d4695f34d84a308af89b231a6ca2b49e793ce13625b1cb6317d92f766028bdc9b1f2da41d78c0e9b1b1f243c04d8ba17e0c3437b4d85a71a30226bfc82f141a1db426c4d7d93d20ba26bdc699064135c63b2919a940f063450340bd82da02f2576c365069e2bb2221c39708852d8e1d78b629adf0d949c64d67a71a30b26b2d38d15e9358699c8c2e9abf052c0a6802c895712acac94d5d82c24e9a6aacafb075e2b4a503c1d30bca062c5034d5187520e9c5bc4d4d8122040a6a2c2c91a8a08e41198d4e9a93165c84986169a8b0b246af82351bbd350e9708f4e9a6b42d48d682431ead06f601d81bc9a5f595c2664d13a4a60842663c23f04663c8a656c2130456230616488c0984336f46104c7f9ef617049c883f8986f4e345f34c298cee3dec6594c219ef6511c1f94903920619da60cc50918492fae1b28367167506460c884f897a70e941d68b94979355bc87f827f1fa12f1e1908489079d2eee1c2813105d12e1e1ca83ab170d2ec61c7818f12e20e2a5d1cba31fba09e47e04ba384fe0a1484d4b979fce09fc89e4b93939207825b8c51317592d9e7ac91b3048642da5abce25075e349245dc591117617725a3cb47169214145a741518b6e054258ac91f0da5249649296030b112b7e0208fa4957b0d641b38aa88deb1bd42e74a9b876e07824acc00500321df2236c46d12b2538c5dc4a898a062f22543c3451c1a0d1a530c2eb0dad297e36f837694bb435c7874a5b9fbe09fc14290a092c325847e04a598ad615dc3694a579ed63e8c24a8f8e94ab09e48ac4a5184f245022c5c3ab0b15192e51b8355047e08e43258f28949f182c26c4a4d9f2e08fc872495f92be4392525ced71e120a247ae4a49850a3fb251fc7cd0e5a1e9c51f4a479f6e4572522c245047e45747e28283213d264e004899303c1290e4cf9143123528fe3e6872d2c3a1e6c48d4a3da2920fcc6de9446947719dc8a48de69473) (q (ReplayFast.packedGroup 6 0x464283dc3ff2325368e78e8da293ab275c81d89d52095293ea3b8a4f117141de9c68a90804346340108f4e9adb17d46b6420f89aa083a2ddd2c507a903fe07f85baa0d7245455f4b5ba0d60d6c5ad50758b9e27a2835caa906d22c425adc35d16b5419e3cd85ce9feb00dc0218f0894a33fd45285061a31a3d3c12190b0a0bf0ac47bd4b1985d252a458c505981a203044144b2185a22be241dca110b1220ec59046ad8b321ab410850579ebe0c4c77750538d3a1212827ca63075e29ea826d0a505e6432a81bd03706120bcc78350379e9a0bbc78c4c6fa2be42c417e91908c2b0c7ca66832287af165c30a83d6904700141db89e90f36208c34f838a8ceb19d46374ff9803a3fe2817c5ab076140161428ee49f1f182c3aa4f79841e11a47bc4d35a29234d27bcc653041d3c8e110964e9ce71e6c374882293fb17044fe423b84763b5a5cbd0e721c2124486d426b84d60ab211dcfeb04863eea107cfc90476083c33f8b9684771a2411d8d4d8b4a2bc62f385c31ff508ee791845f1e46044c344823b0ba2083c57880fd05d63fec7398a371f2e3b7c7888d4d1e6939ce175808106ca39ca791c68905812bc657a8af715e21f04321866f247a234a739d0b52ac646222c0cea303c109fe4368588847708ec802820f0b0239cc3998e230d9a2ef421d827e9ce7083c8028581172f168473948078de60d1211dc23b146e201c7c7827f9ef22e5c122900304fe455a69ad25d07e636f42e4834495d750745d1423b9f1e08ea403c43b100d08eeaa2823b205e3c8a403cf8f15d634d44038fcda4563e5c12190e4900f3f3414388069f1f40142f5458192be044c8028f8f0b022952806c65f201916062c086aaa06b1bb41fc423b847608e47ca502f848a08e48944fc99a6a28e651c82411f914016341900515d728dc52acaeb050e2952575caeb21c940ae78884012199403607c82aca00b1a242554ffb8d56442a51bc29f2c9d228e4518a369cbb0a7c72e4ff9803606644a143418de60d027fbd45724f539ce0028e729feb0a0414390909fe716442cb91b89ce717ac72d8e7311c13fbe9c994fa96772ce42eb8b3a9f573c949f1926b024e04944c393fc94a3294485d4a499f56292485d4fdf83a20ab27eec1130b013f6e13f90909fab372c1744fbf85823efcb274fd19f3e08fc8774fbf82160ab27d5c2872ca13dde7ae8f29848642ea361c11314b51af62d2888f1e511576361855d0d7914fe084853e9b8b346c91d4cc79c5205225bec2ad05752c16151827095f30d641b2834f16092bae140909a8d57331c3554a4da04208d47774a459ebe23be88990bc914729141aa483392864e8a1f1d25122ee575a1afc50d158d083e1078af9041e0d7c5758bdf1d3237121afc20f07c611ac3fa8f5716fa0d7c4198aee87c7083c74c809f1fa234d2107c20f157a3eac107cf770e66284ca6788ef041e0f8c7df8a4d16221a242e885011626228c956823f047212bc84289f30862494474f4a4d81021a24451cf11198e170c72d85e70b422934144827d1dbe228c79a4fbf86b2083a7bbc8ef1066083a477cddd041f23bc85a809f1eae442c69a820f0b86581423585e691df42d404f8f57221634d410785c31612179c03d846b153d0f8e47783e315f32be47d543e391de2af47bb83e31f7d3dde4778f771f733dc459d836116113dde4778faa8b074a6492884bf0982172c8bb43e391de160c1f148ef91de34d47bb8fb911de34d27dcc8ef1f720f8a7bbc8ef1faa11ac7bb4fd587c6168c4778fd18bce170c8854fbf813e3d5c85a91ad080646241d882851fcd3ee638687190b46000c85a896f0e7e0a1c8d7867f0c753c961dd964e91df0f8c6ee88339f723efc41987f51e2209043448f9490673ee43e688331e06311c97f88c1122e49441158ecb053e1a0c2d583b11e4920ce7dc80051fa21a5c41988ee9fa31c346a288569f7f11ac7dccfbf198e08fc1208fb91f293efe78882450472438c8428fb98b46223a7dad14b04523dec115816d2c053eae04f8d35268a442a74ac5d91eb52df67cc83091e2127967ac87631eb91c062d295a48d57201c78845df81de4dfa1f1c7010bbe1aac7bb83e31f723ed21f1c3e30e03177c35587011f7e3eaa380c9e515523a543448701050e1a0c5be4e95955217ac74a8701050e0a145be843b200527967b8820f06c229e459d807f060a3c622efc6ab13ca3ddc16087330f9a177c39886e90c423e3a7e7cf09050e3d724f2c6ab1f7e1ccc50994cf1d32377416087cd0bbe1cc448b86e913ca188403f8f971f9b0a1c7884fcb8f9a0b02355c46b0d562af41f18fb49f9308fc7ca4fbf86020c1487346ab82263efc3558f5707c63f0e575808117bd1aae7df846b0e66396ca678e6b11c2296c29c86ab05163ca27dfc1131d3211ac3998e5b299e39ac470895e9f7342d41438683235d3ed62f58e9523593eae7b88aea9f23372c1734e9986b23a627c7d2bb21693de676f827f1e693dde3fa8f569eeb14e49734f73977e0e5c6674a89853a143c5444f67a9d621ec1c44ef18dde3bc27a8c3a91a513b6e38e891f1db53d0e8289065091e41b26c9ce1f18d2558c6c94ef18f663bc279dc2a31f6d3cc615383469c5315f47144f21a3be060c8714f1d87520e9c5dc4f1b881633ba787c46d1c3d33eea2a921719013326281850f19f5) (ReplayFast.packedGroup 6 0x3a242058f729d131d241698e6b06ed378e1a4828f08162efc1cb8ccf268e34a61d78d2894230a3c0ec8ef7100a0d2431c8a11221a37842058db89a5f2c1c1cc8b1694230a4c6f181d91dee4dcc697836d14220a4c0db812b2632121c35084232741284692395d724a212ac2d08a110bcd34be9b98f9321c236bc11a85a11a5d19c61099251059213143c986709bc70a3c0ec8ef7100a4dcc3088de30c722e9c7c990e104864ab26f1c28f03b23bdc40286392a1120166d094fb100934be99d912697372e6c288850f0c722e525cdcb8f0a2a18e4652480587160e24350926483b318e40ec846d86924e320ecc1d904260b241498805248e06dc3138637000a34bc379846d055e07e47bd84d5099a131c394836d220911b631b8d2f100a0a3c14981b703b222bc7188213059204dc23682bf04460a9c26a800506920db44e188651bc62e6c6f08db89bc72d7469d8acd00b701ec02d4d2f900a0a4c0ec821305920dbc1bb872920d6494492082bf054e132a66ac18d09f122be18a8dda83b30a4c4029241248e06dc313863708da4dcc002828f0c220d240ec86f3068e0c548868379022a1ca41168cd5271a22ba66ac3b9055e10b40fc912d1a5d22be15f82ad0c7a1e74a7f8dc704a62e6caa78d3a83b30a4c40281b708da4dcc147834906de0ddc8908d3f2ba6052c38b938d045a0a3c71886370526184445782af085a2e6c6618b5d1a76076462e4b9b8732142466a48afa482491c00282bf201a25143ce87b30d4e421c0378e88900b11b49b9828f22060abc40284d504260b2439488af06da046489448af86920dbc0a98331059a22bc20585110a1e2e52457cde3194920168859131064204dc457880506ed22be1a4836d0e5608b48a085110a1e2ba45cd92d1115d4506a848da1053a2f165e68509178944c68989120a2170de40a9872b127208b48868dd90a22143c1668b94a20711b415f9103221644c61b684d4a2170afc149828f26e611b431b910322160a9415392510997108c265510b800a442c1b684cf02de19dcb32831505aa1ecc0288944a2170d248908fdf271a54227efc00505b60e243d98fdea2070eec002828f06de0de40a986ef0e5224e4886910304460a9c34e888ca2070d1c0e788fd11fd4406a5891029da700145e1894785b60b644a3446d88da1352744c835005a108c0544925a6222f0a236c925121611b265ec15f12a111b63958729124a0db49b9828f069232f409b831508da084c1648ed31d1241ae15781f922513a269c68e889da704dc6ab8ed3055e24741144ed393c21394744446d845a11b47188da7a71a36da236c1371aae2f0c7698da1168e5954040846c997b1cac394892506da4dcc002828f05260d240288321036e0b0c6ab8cbd2962369c15782a7054a07fc4e18dcb177624b40f0894302e21afc2118dfc9b4f52c41b682bf0232440a65ec1b7045a2f0c6d08b472202255c157884b108232f45abcb571b4d249649283789d1334a455f8b490f72325603d9654924b1ca41b7892526e60a3c14983490c7218dc7448c95271a324264ac2af0e561c5c1a4906b045a442c04481c5038e07240db8347055a04dc87d879d09f60e3c64a506b877200141a48331054e088c1668de1138604dc4328b4720d601ec0bd87ff10960ea48b18d28a21708b404481b7260e06d40c68137192b36dc02c906b0f8a01ec64a4e8986923a2415f910b03f20222885c2bf06de0ee439484cd221619dc8868cb3011244b699e93072b1e429288ed0cb1eda08d488e440d881a3d92894c22b13f608a4a7985cb220615dc5038011003a551a892c79b0f46279a890c31512aa24e2751cf7b045627eca7985cb039e074475184c6a22f054c49c510da21a53ea888c1b7260e346a887c0e7265144366d0929aa2173dec1988cb3059a4416095815302aa06d40c692410022556c6cd5101a20208b2881c22b13f62eec4605101836e41ac03d8ecf0eb1423678c90f1047a423287fc49b091e437a46acf1905f23c1a335c8d50cd543f608b82bea1f753ec6e6929aa153407418890f0a137436c84d90d5024642a287cd0cb0622404a6f0cde121da0bd48bf4e8fa1f20be474750f9a2fa0bd487347a78f361e8c3d389e695372a6c17250f7884643d680692511d6d439671791e321af12448ea495592aa52a2867c5c50b1135eea7d8d7b091532f665e94e918a9433676882451f8941a65548369161516ee2dd8616876708fc12290e8873f0e7c1d98ccca0ab4eac9a49069092a4152762cec5240e472c20091ea88f7182c1c1847b125935866b083ad07562f32864d64f0cf60ab285bd4a90ea653ea85ac73b0ef90dc600481e106e203d401650ab97aa0e240e8857a9d4f3a9c30c4937814224da742c0151d0942960948922a1431bb492a508f8756423a5a6cb4d06ba2c324cdc69b05a123961fa88e524a914864cd8d8e804300842718520a13f12d4279507b9eae41ec8c4509d899a274426350359372086c13e90be8ca31bac81a464f8e6e0014327865113b942661f684cc96cb2b4c1a88b64a12b4e346175093a51e46f43b391b4a11f0eb4574508b86ca5352739c3831f1d2fc65f88aee97ef1bac73943a396d20e8c5fb43c98f9a00141e48922a10f12cca6d48c3a96e230a514ca290c29421692e84cca10717d435650819df212847cc507f861e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58c08a807726e60a3c14982c5062a014422580050f9e1cb437486eb1119112e1bb854506620b543e5877f29a61e743ae42c5864201dc0b1828f123a0b143e78e3d1d9a112c2ac94d313e207245ab42c5851e01dc0b182d9022a0ddc1628bc285b30e2c1c48791038a1562162c005051e18d43e5877f29a61cec97582be82c732fc162811500ee0b640448005051e18d43e5877f0f361e743d087430e761d2449181630b9e007441d8379124b13241fa483b88c6203e80682be8ebb251415f42d980ee18e41499373058a0c540288115000a0a3c5e182db05b211a415f81810c6e108c4468ed31bfa267235dccb519e22ccc65e8ab28a8b0c544928376858b045431c8089197e0c8448e82eb0c72045403b9373051e0a4c13b86bb100a1d7426486fb12c211a422d880f07ea0b143ed90bf0a8a3b123aec28f0d760e2c1c481cf0f36201416d800506ee2a1c26884c70b9a223235dc639022a2f0a2a0c69d2631048e7c58f471e6e048c7c042c7a44a1d720a2d16d228e475c09191ce822b0a3c31c8115028a0b1c88684878d763bda163c31522420b4c5e3836d090e4ba46f34145828a443488b4145862a4484169836d197e3c346c041158c7201dc9b9828f05260b1c08a83790f9e1564a698153038a0afc47e81450cea25a4a7a411582a624e440281151b0231c42ec8cfa890f121c786883a890f3c3491342c7864218e403b8005051e0b1c24386bb100a150478685eb107748b424d91de890f001477b8805090e15063e78559038e072c41d86ed0a82443c396483b8f9e04ac98c8a010aee15bc2f3844a8a831bb4240872d125e202c2d0883a890f3c342f59226858f0c8448e82eb0c7201dc9b9828f04ee0b1c2a0848709921cac6e481d908b60fd45088ec513be126c3ae4a1194221d741218a2fa182432a508d56321fd1d768ec849123d5121e190891d06ee121c3ae838b07121e6c0e7834714221342407c08100fe413a2a0c2c70642247431c807726e60a3c6d0880f06ee34fc264854126321d760ec867501021d722a0c57707f211a45d3842f0eba3b142ec8540901f01dc1b6880f09a219dc508ccb31417116c8a4480f86da134400286770902223411180968ebb05cc28a8da88a83126c7b442c7864201dc9b982c70a820ddc69f84c91b9219ae9788601048613ea2a0c2c706422474175863900ee00141478277064a0db42438cbf09f63c341bd8f67005e18042c982110a82204441b961722da12548bd4601a1da43748624541a2fe203c9114487877204ac99484870aee19dc96082a70aaa13a2163c321123a18e403b9373051e368416383771a7e13242a08577263211a421792f08a8308bc11642c7851e368431c807726e60db433592f11e1a0b1c27d92dd25d6570a27dd23123ca125491042c7851e368433a80810c02001413b84fb039e18dc16386f30a8110be33a808100f610ba335c28f00ee0014335874b111a4bac04b466b86da01dc26880050cee1204446855511810b1e786923123ca354487441d9aae63d8c2488f6c80ef0a3c14981d9142201dc335875d221a282c0db8137025228bc5d58bad06920dbc5a39299058d2eb694f8dc697573d446484a2f852606dc0f28129051e28bc1bc4a0b80ee19ac31c80888a0b325c2828c8e8ebb0a3c5058e310526491c335807703b20dbc1bc86ef068e1d745cdcb9b07520e4c6694b9b98da0e6464b475d9cd61d744494a0b8cd601dc5088a0b02a60b32505cc911716144c31c8c968d771aec24d90d68d771aec8f148538a06143c64f466b83b2284403b828f06920dbc1bc83b90cd6443419883cf02a604a451788530a06143c5058da1031634dcb1c84e51591282e28785031a361a8c6e38a0b0726335a429c29324820dbc9b98005051e200c255818b10a6202c8354b57855a0afa517c7c71cd632ac3ce89228cd70a3c31c866b1c62200c281850f1d1e282e6548c9f085a139455548039b720ea41c98cda8cd7054c1668b9a80f319aca8e407794220a3c149807700f20c540db863910062f0c6d08b56900706dc694407980ee0a3c31c80791c62200a503c50519d9200e1a48da6858f32348b18803240101e61a48078840b2ccc03d8ab280f3355caf98d2880ef28440ec8077062a286c24d95c480ef0bac50881d9051e09dc1a48321026e18e4517814b029a2eac1b6834904ee0a3c0ec8a11026e28bc7188bab175a1f14287829324824dcc503828f1c6204dc9b9829304ee0d2492880770b42223a03bcecb167a33347178a0b1976595403c807700f645147f8916b058e08125d6cbad052649040ec9373051e281e25585a10e2a1c9c073896f140e41ae156906a975b49440ec93730c6e223c7658bac97570a4c1a48277051e07645088137145e490400283770fa22eac1bb828f069209dc0ec8a11026e28bc149924726e6421ca23934b0955421e1bb83b90fa20764508937304ee4b1c84390e51b3e3b2a843ca01090e0a9c21682be97570ee494c86f91bce19dc036912b005a20d427980a8945f450454485110a1e1f146d08a2f175659540408e2f228a0df48b5506bac720afa6f1c7932249284650881d926e60d246f1836f1d1237841988f9321c208d48934e89881632426f1ca11051e0a4c1a48de3036e0c547188639081636da6f1ca110692378c744840b1a5334a45df4e898692) (ReplayFast.packedGroup 6 0x26ea318c631151513ee81282351de90b1e16384fa91bb23741914c9ba6e63c0a5b3c1d128290ece5b383b31f360904789498d8cfe2632429ceb51fe248ec1db869e8a0b14144298ca50a12326a835c04f2ac14156180907e9b8b37141824eb5a8460c12669c00519a50e0605183809d6319747584e6586da39924b2c28912c9235e14088d6993f1f049b849bd86d226f2602c3a51809105606184148cb7196c64f4e8b8d1232fa135c7cf214103ce079826a9bd3032c7454989841a26224d4c46b13512f163e092b0930b1a6c4c24a439d6a290a4d2c20d13492426292890890ef001443b4a899bd249724acc7c712b11d663ac8a89178914162828c90984b30bc612850d16e5413e5828ef6a013497430a4ffda7261d1c9e5844c9fe30c14748923a9fdf27aca124fdb8a26306a7d8c2291e0528be0e781d7145d0d4e1a994309f17068c0d08fa889333ec480484991ff909660489489249a09627b3d38d18553d8e41a81b49ea3004c9394f479d0a48e27a0c125098d3cde91f91909e6312f42674f0f8a5a06da783c0d500a119ae1428fda8897074c335844b058d3c16301943b27a13bde23d84d89de756bc1b94ee7a0aa3c1412195589dbb0b941718131261128b69209247145a06d26f2d38d1a710c166f28301060a0c0c80f4de59bca42f418890108f4f1e4c3d341d983b24bc2769cf5f1e9e12547aa4eb99db23b7424a8ee695630da456b498b93164eb480c4a8b886601da540ca8115620e5c5454e8996c20ebc5724e6f802a013c67040a9831202a2563cfef253501260308048925b494475b892c922b41b4914849924351c0e48a8ac6856f1c0c1b9416382c60adc865858f218d160625b84b50b01393600a82e89c5f0edc1704cf399e2175c6794e0b9e8a45ac1ff91729c070b4c705838a9bfb0ff47a04c218cee308269fcd3f036d31061cb8c4092431db43b989209b8f3e6424a8f889b7b053435f8bac99a720ac6694da98f164de2563cabf159a14245634da7890a0f3a382c7bd0e09364e0fd852d2811353e29691789a7f055409381b49a6f00dc0208ee8940f281c67a4d29975a2472676c0c101a200b2635cc6b072e2e2266dc4b30911335e04488ff100a24e2669c1d1039206ba666c93d02aa1b7c0948346870b0ee41f98c21123636f41fa857700ce0e12646c333066a0e142f281e097532ea4646417382e60ebc6d44cbd9a0a0ebc5da4c518c86191477983af18a132361878bab9f4208d489a4ba9861e2db612182371e552cc61c983a916612c5611b8eea925b3dec11494f300ca1162443c389039e42aa41dcbab09b1203e1c98b9c86a71e541a946d39b9624b2360c7950b9d1ace3c986b285b3071c64641cba136558c5b6407780ee169c14786d305b218e40a4843708461a6cb30800f0e461c4438e86c1101e156404b81c703960dbc798891e901f003c38e800508de203c34b883b1d6e0afa360c005055e117c00186c08ebb1d7464842d980ee1b4c391871d0e42169c9b98005051e0a4c18b831b0d8e1b341b68887055e1ecc21b842322f243d423782d90ab2072415692511d9610bc7678172910f1b4c1b680770d9a0c6c17587230e424dcc147829304ee221c505c4ab24a23b2a443c2bf023210dc3088e6f057e1c8c38e8721036e534c443822d1c9e4502443c7230e3a084c11482c9003a3a8ca6f8d928da701dc65d85eb00ee10dc2d38dcf051e0a4c18d81b70da6221c16c863917863c349a14887800a01dc44386d380ee0c6c505834909aa000c21b8293036e169c354828f0c721b4c3e88b1525f618f45d49483174d282e03b8a0b197718e436b4a0b80ee0d2418d8a0b19760bac2d382770c7252bc21b846908b6364cadd4cbb941601dc18d82eb0b4e00141498277086e06dc31c84231e1e52bc52c897c995734641bb4a0b800a01dc26a888786ee169c6e784d10cee282c4434c9f87da1bd2443c5a70cee32cc34c94af110e18942e38d18991f3b1418790be991b1e9c2614c71a1b612548734bc7a15a41f411e8f06975b06ac0d381e0927b004c49e4bab91821982543cf1f046e3da203bc43700ed28be05486be942308f46a749f79efa08d488f499d8b3a52e41084969864225541e748afa3be090c7b2483ba4a244ac4fb475d8a0a3a22351c6a328490e160f083851f211aee36f83468c031d1c72642c5a6ea255a0b1c2b70b3a164c8f54115a6d213e203bc28f00ee058c1628eb900ee04540b194450f26513414981fb036a491c0db8005062a053441a8377068e088404b4163997e058a2a2ce032581074e30090ff145d058e1498115036e01dc0fd81b5024e4c1c0cd9373051e09dc31c8163062a22bc1bc815510760044492854482c718e41498115036e01dc0fd81b5260e491c0cd9373000a0a3c13b81630e2e13240e9836f068e367c2a2c54519f5112e12181d883a701dc26487cf0c72045414981fb036a074c9839241248e38740db9373000a0a3c0a68835089620ec037891b25de0fca225c36d05d60a4c08a81b700ee38742648dc90f9e18e40fd81b503a6066c9b9828f04ee494489482af0a8a112c35d45458fb642fc762821b17de5494194444b8cd628440ec416386f20ddc0a6883509a219dc11095c2822b01dc1478163022a0b162d085eb0f9e1564a6981c9057e25bc2f385c30559045603b81631d72)) (q (ReplayFast.packedGroup 6 0x3dbc49e8d1b1446034450a50598dde416492380e49edf4cf479082be9ba31f1ca244b4d969a37447b743ef8a6245e406b86390a621e0c18c829528361b44364814b029a44a41f782af1137389c22243ef8c720a54a9993f50d260014294889b057e097c14f8261005a16242e783ef08dd226e31c82952252226c222512981ae597472396108efb1e0c5d692430ef9369e12983bc96af0a345ab4ccf8f26526a349c0d70d25328e1bc92ed06ed1a4e34985a32c211a4e34485eb0c721f1c34981f9055e4fc2349c689105a1f1c95c82952cba369c0028529057e328c130829f054620bc3a085770b824ca4b0886cd0e421c7c4c2827f2c7a2c844988ccf0d26581463c4ccf92624e341c98cce9b4f169406b8e432cb909fe3ba876f123e09fa2bdd2fd1b4d061e0e881870af53c8633d853105621e649fa87970e6e035c50ac1b7052a24f413a452988ce14a2297c5a5111d14a650a852f0a5245e41604a158a5214bc08981b693af275ca028a15209514a679084230a51449e59a81e09b57116c71c45299e4236ac2ab87cb0a5e14a43c084250e8a06d422d80a4945b00145164f218ca614bc89380d71e41449e31c865284db09cc13685750c0e0eec3a040bd800a02f4923510d9a6a32ca165c8a1005e0b2a329c4690ca53d9e21987829e431e0c723844496eb52249f988e88bc3178471e49df9c6e254e2d085a90d062dd408b8633087614844ef8ecb08d20f7c6aa8d6112a64ffa5bbc6af179208b40d182c496eb38dc6468e370d0618cc2348b75086e07e42d485a70b4215bc1a48b7705d606d40c68187022e122c2438b7313be3d9c2ec8f2096ef38dc22f842316ea10dc2d485a70b4215bc5bb81f906f20dbc0da8e3d274207e40e8818b1f2228ec2428ecd890e2fea646c1171ef12dde2d385a11d9a57625bac1131c6d2dce78d8a0719dd2dbe0a6805096d707440c5910c96d3323454d45178ade15ac28b4995836e394c16246738f92168c3b6861f0ce6265413f4b658caa50c2569c4eb1b3529f6235808a92a33f143dd42c5858a2b4a3dbc5d72bc11a063db89510d010b161628d6f16e525460e094128dc70d941de443f83de1b8c1b48b98858b2d9453e82c516de05841b28b69281e25444008b750fde10fc8944b6583de0b145b7846b16ea0d944ab884b0ffe2da45a0c1612b050b165b49127058a2ddc233807d08b62dd45b58b412b960f7ca1a8b64858b2da416287ed14f944a62308b6a858b11ac5ba85d506d20b123f6c1ed00fa1efc1b495ef2895113e07192bd089e1fb2893c46914f92bae2058cfc91c32bac4af45fd8bfa2382590cb211579081e01e820727c12b7e7248adea24b13344c0c6ed130124c692591aa8d0b1c9c34285ea8a47148ca2242a989b20cd4498426f855209ba49fc93f12a91bd625986f4a2470ce411549df936a0a144e542c783b2277c16351218d0601da88bc37708d2445a88fd3050889445e26a955f0955443e6f28c6aa1c313547ca50018bb234f2610cf7b18413ebe0fb81ef1621264626c83391321399e0fc81b5029605346df4a0994120d1a5cfd511173e4c945ff4e539f5e399a3c6c78d1ca539ce00288931c7a241c4d04c6ba45631ac8014bf9a1c240044b2920c973f2fe41d58395173d32de49c8551079d2cd625b89d896371a7c73984d8916f38e41c4477b8ef64cc445b4165996e2cd40b28b1a8907120c9774dbf9b7e2eb2638cc712185443650c82ac941b16b45064d478e66351c36d4c6b98d6438a885c2431f1144162e283f887f719dca2383fa98d72594907480f98d60e9c40750b5800a16b485a5103802606620e9c1d9047e074a0a2d18b22da0bb40a250ff848208fc7b446fd86b21bf287ad38d194917963a489a0870f028c2f2860b070d43c61fa83f30022571a707ce0f176e175c5da50e5a05a448c24b911899e755f46794f87acae12f25bcd0e50a22143c5bc4f7d9f0e12547be459f8b3e47b286ed0dd074143b6104806d00594396617851516e543769a38254a1b711ac2f550d7a98a51ea867d18b08ca41125fccb6b072e2fe2860c4310f05150e2b5854289ff1d4c27f4f058e8e4b4a752c0050e7639aa73ccea509792f4e61585d5185913fea28842109fd2e7622f8e38970f16ac6e74b638f4e131a16dd28905b51e663cc93f691ab235417a830f1e990e865c383a087473c145de43a197a62d8a1cfc3a3073e2ee41d08b9c87470e8c607495b86aa39e41ff895a8fb742fc10d827b0fb542b601090bf06123b12855cd9f055a4034a6d50a18ade25ba31dc79b0f2218ea2c9d1b31eb210048ca458d8b1a43bc2ca90f08b1b164c2c7858d21e53d2e7a58f1705fa3e8a843c7610bd537969c68de49f8b17549ba42db85b616226f2cfc5210e37927e2c5db0bae33f251ac28b1f891e8652d8e5d14691df63d0877ca13707846e58380984b50dc61250878bb233fa83fc9e9214941f63ef83352c61419e2058bf28c9b15d4111944704e61932812c77d20ce42d20b4cde702d12f4e1d58bd29c5f07bc0f98a6e92e338bc4b842319e4a08c2811c92f219d026604c80fa8787408caac43c187820f0c8df4f418926461a41dc92f10753bd68c882fd22bd006600c882f12551b063c986c097ab089c3f2487b87122f5443d4b9384ea36940508b9295632ac45544eb582aa4fac7a049bb8552) (q (ReplayFast.packedGroup 6 0x12347664807ac9e5244301820b05460a7c403834706f21f1c4f98749089a008c49149e7851e2f744f3861108d2542c22f8b9e97bb2f942e4874917ba1f2cac44bdd97ba0eec151829f17ca045c3a48bed18320ddc1bc8a31099d30665ee83bb05460a7c5f281170e922fb42f58f0297db18744e18f0297cb045c234828f0c0659045ee829f13ce3c0c1a4938d1ac12f76147964e97b73e2c7f4819d2089279e0fc8603051e033421b942a8b93045c2d3860304160a3c5de85c913ce2f6c1518caa97b70a3c4f385a7177a17246e783a293cf2f6c14785a7177a17243b9876d2922180c10589e709a23de25edc28f16f30a8cb2745c98416169c3e386030eda0064b2744c1898613042e483f696eb388c9334b69858a2de47ed8c1e96c71efc3e28cfe966b41cc80f93731e02090c83c823f1d16412a022c0451ad12cc6aa48294942f0bac1bc49c98c3a1d847bc497188423ada177c2ef059524865988d2e833f067c87448b3897a269492e44b98b4e01b42e683f909720fdc70882090e3624bc2c4869727ce197c7bd483d863602ec0a985291079228634c8b34905b367c80695c12155144e35f8b62801b0034699435f8a260d7a063c7cd018d125624a8f37236d125641691a7092a462a416d23f0922461a12bc37d04ad1eae32c8dd08bdb1f343984567a7ea54cc3a041dd8f261e6c3d18106812b044c41686890cc607740558f2504ee0a4c21a8567012a17b4a2f82eb18be20549618d731d922284b068ec683bb4dcc7928e5111660b2410987ab03ba0d5c5ab48b3819e3c92450cc3f1d8d220686482c088e711cc60c8c2e8f3358c447f8527036d015601e80548ce7169c33989208bc71684adb87990bc507f60fe8ad329a521fe5ef8be1151a2f6c5f4887f17c9216e602885b17da0e5463a485b8eae0eb45ee4855a5aa024ca4547998e4a1c4c50b474dacc24d62385c2a32ac91bce7af82fd1e79186e34f8b688a3f311c6bf42678a3e099c16987a30f3a50ca2f8ccc10de516ce4e489368b5f1e6c3c988c12245135e3c9833512e112b689b823521e5093604081ef0f86176412686e288230a3451b40b9a5ae20643f4881124f200ec2f9809308224e5c05c84d7095914fe6f184be8a3f008c00982671289136e2bb85751292156428f87548953425c26d823f048644ec25491528a3b067416244db822e3cca254c46b197e454223ec7670ab90c1e2f5934506ad0b2e1659107215e08d428e42cb89b614fc8c082cb05620c1c7a684a9197e45f2183c4db05960abc04542cb8a7e460416585eb0a7e1a248c042cb8a7e4604165830709523d32183c3070b623f82183d16709b60a7c89c829708fa3d3403085af23060c1c95445af8a7e460408b867f058111f629f918109b60a9c72b80711ef20f9430e847d230619fc499447d8a7e460426d829f22720a5c85788eb05d611f2183d0af008a011c7f09039060e23aa29fd0af0486147226dc4db0a3b4dcc7a644db89b6460412190ae8a3714fc7a3451986da3f6226dd3a51e9a12a4745917c895312a4857447da15e11f4254c23f22cd11f61bc82cb8e5645f213fc5c30cfe55220f1cf9923c6100c91641b98b461c7c13f962e820f136423a93890371001e06b91290c7228540038fed0d2646e41f782770336041c85d8531048606dc2d98f5c820f463c01e8ff301fa02dc3f5885f022e434c1ea4007800e285489480d70d2618e414a8107022e4182083c63907de285400386932252463479090b1046e4424005c29f057d001e06b8a150d2618e47f982770eae066c0038feb007a44c48d18b75227e58440058531036e491c31c93f5014e1834349852909aa1f1c95c847c800f18e414a8a150d2618e47f982770eae066c003861b118a21742d7810722624dcc76b4107800e14c40059611142a0fbc31c8693000a14a49fa95330f32491c0db893d020e518c26a86cb0e8215d4254847d0596123c8ce4107ac22002c1f794bd127a28548948693000a09dc3ab8e152c664fac083945d005e008472a40078be217cc2f78561142a1a4c31c8ff3001658441f79129000a09dc29487570336136c29893f5248e06dc254893d297a123c28d847d09ae38540c692b92c6632249f58107036a1ec4a2e84a7005e00840f183d510aa217c42d885910c21fac45092c30a32186495a88ab0fde001c7f294711dad001e10380b7000e0374082940b07d6090c859451ba656518c8ce44db8be617bc16585310953002cb088a1507de18e434980050a524fd492381b72342029c23e94bd1c2a041c1d942cb942a1a4c31c8ff3001658441f791290a5214049fa9247036e24f4165847d08890b2e3ab819b09ae385428d82cb27d511f6a3187d509aa131c6f8400bac2228541f78639225209dc3ab819b1cc646bc8c485970e16035c7f3803d226214c48cf91ab036e322470a91a5126238643a6885510be216c42c913d11021fac45092c31c7202e405b851b0a3a186c30c84510016578c26d87c10ac618fc8c988a508fa12a4459470b8d26027c0028d97226a1a4c6cb809f0a624fd4923870b098544d606880c127121b640dc86991b65087610e87baa263024c71f93f327c144b649e932e9edf4dcc1ab4a15942a0fbc57c4dd18e8a4eda50ac3ef157a0fbc31c8693000a1f1c377872f0d961b146e887490e8a1dbc39d90590446) (ReplayFast.packedGroup 6 0x31f2249c493122a2cd424890649bf318cc29585ab0f05378e22d83f697db3e9c7d282371f65000e0018bec95bf000c56f46ff80061bfa6e9c0031fa907f600181fc9143000c45041dd800607724f6c00313d9054600181508b67000c2d9451f8006147a2f1c0030bc5159e00185668ce7000c3394937800624da083c003020d2b4e0018ad28bfb000c2fe41b9800606e229fc0030a7d02f600180bc9ba3000c73342a980060aa26e7c0032209186e001861a9077000c41d4991800626426dfc0031b7d2c6e0018b1a9b97000c8114dbd800641fa6ddc003210d366e001904e9b2f000c77b4b9380062e4a2c0c0030b0135fe0018dbc8a83000c2a04d29800634a26bac0031d452eb60018bac8da7000c3694bb180062ec26b9c003214935a6001905297bb000c5ee437180060dc26aac0031db528060018a009a8b000c7c849fd800627f26a0c0031ff134ce0018dca8c77000c31d4d2f800639ea4ecc00313b134960018ec092ff000c4bf4d19800639124f8c00313e133360018d9a9327000c4c949d1800627424e7c003139d270e00189c293f7000c4fd49978006265a4a1c00312852536001894c9353000c4d449878006261a468c00311a1077e00181de9213000c484400980060022041c0030105171600185c48c57000c315411f8006047a23ac00308e924be001892e89e7000c27944e9800613a230ec0030c39249e00189269247000c491409b8006026a34ec0030d39247e001891e9237000c48d488580062212436c00310d9215e0018856904b000c412469f80061a7a097c003025d1e9600187a48f2f000c3cb476180061d823a0c0030e811cfe001873e8d1f000c34745b7800616da26cc00309b1078600181e093b7000c4ed4bd58006449a5dec4131d6d1d6627584448737000c0d28d5f0352002214ec7591c4a0a741cd8d248cd312743344b918006519c34e4b799172447a4e4c1d723f525e6001893704e91e360f693c88b17088cb2744438b16110c16247398b962f5207dc003297a03ec4f64457800627221e4c79b0e710e8e15183a282d32e445de8b7900062e445de8129062a135c1e4870b0e4e1e340b481c5038e0afc6a0815282d3000c5c88bbd02520c5426b83c90e16181c393878d0e56563c22b81691882426c18a94bd12f12ef60018727062a1d848528749177931061998331254621a25dec003062a04a426b81e5214a41f458d4b91862a0de21e4c0030cf20f223c6c00304ba0a8c85245d5aa4e17543c64b7f8d921b442c44b31802a0b74511484380063a32104c5a704121a6ca8385890eda1dcc46040e181c603846208b7e86fb128477e425b851649b2000c37d05ea16643b485f5076a210c4229277102e096c000821094230a3c5de484980063b6c36b466989362cd2181c71f1ef10bb618082ed0606403a128c7d306ca0e842358b910fa61f0c0f782af2986547442587ff10924b3c42688cf1b460e8406786450bb202040be86690382184412847d3962e0ebc56b438f83da5794a07418f90161fda037c06f11fe0e843e985bd166101be1d080cf057e0a9c47f879d0fa60e3c0c780050326035401681d1039e07141c58da101ce17ac54d80e526e632fca91806e8fa7097413295648e0b001414680d510f505e69cc8178815b02b43e942c98dca1c12001c00326e628446ba82c9046a37e2508d373059208dc50843bb8eca4e5a001c0030592084c7b783bb1a89000e745800287770eec87e4cc18d325172655c4b32c6d126694d8499295120ce6e98832931b417c7b748c38b863fda37fc5a7131a1e2423a466d8cda4082332c46b0bd6445a2c7c58f0cca1bfc461861899470a2c2f9809324da4fccb264033807200ca63acf990eca3e5a61fc44508ba38e2019c03300823b6260cc19d1dbd124e48a849f0926487a0f4c1e9108d274e50d89d3093a48a2214c7650b2a10a2443c3c5110d23a6aff8a8290df1d942ca85f511d222fc93b88370d2221ba5f6c33713f52f5e5eb828720092f5e768828b1e2d2bbe2358c0915de302c7158bd697cb0db40724b25a662224a56fc5890e7624bc3c049c5917a2c920f2c1e513891c2e303870a942b07bc37144d78f46135a4ddc0652c2524ee1a48a1488370f4456f40f581ea106a1e2c18f1b750f062a38252870301944dd413182620e02079c3c50781036632c80f2814711ac0514095809603640d480951275146e04a851a97bb358c84e4bc583ea2f121dcc3b91de126162d18984928f08344a34671841219c2014c02919992ec684f8a0091cb4c3c47245bb8b2e16ea1dbc3b717612e7e3b68ea893cf00147b14953a11e3552403c28b1cc11dc62d38d188c0714acad9449986da452a246cd351bcd11ee24c847b166a124c7ff447b8922127c7d64353a0360d4c80f849321bd0d4e248849f202d028e2348117051e279c4a98437051e2ef42e486b306a6028ca29828f177a1724359835313ce11ec739848d0146328c22f86112a162e7a1a9c9e70b920a3c5de847b1ce612341a9844d1eea0dda23dc28f292217242468bbd06a62574301820b0bd60db441787610f8e1dc43a4847b14321134a2980130046551a246c28f13ce3de21a9c28f06a6279c1b78f7886a7082c2e4828f17ca18cc50188070846180c9ae81c7086e3ff41a9843302de073ca4889e71ef20de419987c7262e)))) (q (q (ReplayFast.packedGroup 6 0x1b343e380d713121ecc26c874106de1dbc11189189313035c3668989127a0a5469782749313035cb2e4919836e491c73883468eef1ddc390876f0d9a593c48c82bf01f606dc49e93da92331b340fc80cb225a4f6a3bbc7c728dd1cde4c48a228cd311ac5ee8b912651146e22a81e08a2b2e0436b44c19436274c334906c870b0e146808bb30a2a33ba1c2ce4f16e233d207dc6830f9a11ac00286c50d9a1b2c3c4898d0e461c444e78e810e8e0e14260804b0a3624f4a3194bd035236cc22e80fb13da0fd41528e2a898311ac36580050d8a1e244c68711070a1b344e787231d021cdc0eb83cd1c5a3a1422e8777123213041fa47378d961b144c68711070a1b3423580050f121f343a08737149e24642e688809233310c3a043858d9600143628789131a1c4439b87230d9a4dcc1d883851d96035c407438588ce11ac36686cb0f9a0014362898d0e461c443c4836f0e6e0ac448c80d703fe11741c2498d8d061b343318c4d0e9210d46298277051a26349b9800702a6203c10d90bf0dee362c4dc85f5007e1ab2629cc4d08d60014365873b0d8a1e2462985b1008a0f4a629c6cb000a313439d83570b161b3436587cd0d0600143628789189a10d43a4879b149e1cec1ab85cd18a614a457c8c55804229446c24c538e920952626c6cb0d8a1f34002878909b21a0c21c93f48dff1db437f4c4984863bba621d64f1d620dba61eccfb1c62368a0d9c31d0e7242dc4c09473099a155c0d94c3986de307e00283211f56030c6af4bd989660fc40c8802d05ba4bba30dc61b05992e162d1891f0b110dc6035801d009606940d48370970314a426a4b4f8e3e0f92183c71f060d2bfe2d387730c4617142c444f38dda1c6c27984c695333af470886d7124a51140a9495ba86211d45c246b7838a13522cac40f10ea206c2ca82890d6d1f6e1ff95628e27206c29d466f89da2f522a0c69d0a824ca425a84eb09b1192e24d961e87ab00f42cb83d489530c84191836d1ba5120657c8fd91579063e08b8481109244542ec818f0902212449d8e690f6a0abc22f8469222a567c58f850f0a9222ac4678c9f0cde190c1b28afe831f0d240c78f03022612045768e5d24a2063c1a487db2229063e240811308d62bb488a818f0a72223c928852f0b42256a0c7c46b06923de4073848111ee1c7c00284a90146063c7df44a986923de4089848111ee1c9438f87132c9e2bb457c864b0546365c18f4481969e2a641578f7b02260d2408584690952120451c44a988d6170caa4829503f211ac4198e5b1c810246048809309512d3e54c810b06923de422f8469229212060fc84cd1f0e32cc240818d17a92c062938b4e8fb7228c21987da953311a41a4925d099a3fea48dc365167921262358365069e2c8a3c6cea1219518be30a88fe835f0a3472081ae801300241f9891b03164bba0a1c03f02860842230c00f1091002600483f482eb2c041b28174880b01f40f688a911561ffc3f7817d03821e320bac405109e1fc442587ff08c62a6458081ed08c2315c9c68c551886312403e8105043a07040558175026e06745c081fb26bd1186230938d18a91186202884f0fe2118c54c8b0103da312403e92bd08c23132202c46315322c040f6840512ae0ef48b18c570f72315462d8529183e310c5c08bd90e920e9c31789a3187117b607386e90bd92c363759548880b101462c87bf08c62a6462680e318920d9c03f944a8a6b00249874405961a312462c8c5508c62a6420283df0a6a30f42ed807f03ea1ef458084d506d64a446f38c52961b2c342308c569887310ca9883990a52316a60fc3ad0756316c2948b80961b118c54c8c4918b20d9c4a84463961a307c62a846b161a2c041b28c5712ae21344678c4908c6244c6264c1f88d62c34580836518ae255c42788ad07212d3e7c384cc96570d647494b0d855e2642579cb492c6a2efa4c8c46b08d226445a58d6f1a4d26462348c1113222bcc1a48359163e55e41b28b0d16560eb45a74b2b8dde523c1ca8b2a982307dc0f78b4895e711a4579938d19dd2bcea8e884d119e213c45684690722244c22f8d08942b375c0f0499188d630743e18af3142a2134467884f115a301c48983911822118c60d48e591ca0e941d68c9691cb307c1d48be28e6b0abc7bc45cf8d120dfe39085ea838b388c0e2837f0e42119c2f5437f86fe388c0e284350ca65374009871f27ae18e43e593870bd621b415893da86ff071423394691a990b6600993da838b10d40e286530c7214ac3e587810e8a070c7098e230d924f5c6fc80050a520a54927845b24ce004c00a819927b6318414f8e2b21e20dfc16c855886ff155c4c941c58ca6388c6fc8e250762499c0e2837f083e11a400281dd04d6005400980110d8a4f5c31c85290a561f2c782845b0aae066447287350f561ecc1dc858902e2173c14a838103c11cd600280151c66004c008949727b6078408381712ab60b421bfce25038a194c31c852b0f964fd439a41c59c46194c9eb8e251bf2499c00a8e33002600441d886c50c72001429587cb0e461c442ac845b083e07140e3837f18c2237c878836f07720d1c9ed955b132138967118df90f96389436cc91f0db138ae9fa85cf15bd389629586530c7254ca711c52b1ecd3846294815298c726c43c140279542324c586802718c5245654f8c771bea) (q (ReplayFast.packedGroup 6 0x1a0c21a802d0b5a1094022843908ce11ac33d964f053e2fdc39684d9054a00141b7809503ca1a7c5dd80c703c218ac06980c312aa4492063c783069204b4034905d02e2227425b829d12721e1477d4095983e0c8400d8069012902661108e6480c71c8c765402d8f9a1a2403186ef005a1cb46ce80c726e60cda016c43900c6026406a80c5000a1b7c3e6867b122e1bbc34480d708ce06cc3918829005a16c400e822707e21b3c432839e87e350341cfc29d076506ce21c806301321bbc33d868901ae10d402286830f9a00142d6872f06da031c83a88fe818f018c377828d0cf61a2406b8467084a10e421a8045018e00b2031c2b1051a1a2406280d501ae119c2128435008a1a0c3e6846b000a06cc2d68bf70e5e1cb40ff84cd130235d4937895500c506ce344846b0366022c19bc35704071c8c25541b38cf61a2421a84670872011401682b1045615ac2d887cd123e03ec06b827708d607fc88081b30db6247418e41b38e460dbc76582eb070a387a063c7cd09b20184341846b06da089c0ff8099018e3aac08fcecb1b45031e002882310ca350204cc683000a047a016c46b08ba1a0c1588099018a035406b846708721f34002802d018e08a419b833103fe1c144428545023f047c3c140c78562031c07d80c501aa1f3433d89f104524b043cd87e52cc102660328098822b16c4344867b0d16119c3418045086a10e4212844901f63de408a80d3018616c47bc841107e2593c152870f000a06cc10195672249080e82e831d29f6080a0d9c6cf08ea1c3c48f8cd510ca13d45ea81a90365045622484750e1e104407d846b1c5a3eac95784cd022a08a47c3875307660e7c81a8b68822b133423582a503fe16046598115053a31543c28bf1058a1bdc4cc813d12a50fc662a95bf206a3a621e6c72f133e0dc63778cac84af17d412b4191803a248a031c3210d760dba022c371008a018c38b87230e5610d421c845d084a119c0c8801d22920f341f8836f0d061f3400286770cf6248c2d689e8879b018c23384cc86e3011403187170e461cac21a843908ba10942338191003a001426683f1079a0dc448e43cd8d06337c3e6836d06420f3433d869e879b00143c48d7c80c71c8422e914900c6043c2554191821e452498784ab0d061f349878db107ee15dc4e883f51016043c8a4800509661c8c406836d0322593c3c18c1f0dba365c5dd82ad09f20f3414e822c83230a3406a8783018a064401683c525dd20361fb86830f9a4c3c08789d107ea12cc3919149000a203406a80c506de1e0c5ec8676901b1c8c341844b0f062392022c45d229211ac02283568e43117440640638e42018c1ab480d8d1228fa405c79b0dda373a3d9cfb51e0503fe62580ff15691e9680c84a121cd1de640b8563254d0e7601a953886bf0d7c1ce4777976228042748967096a13d21afc35f1592141c5664417882e25f2339c04b01ae546a0dcc71f07ce51d426f81b88b37166cabf45c58d961b143d989f281db4b144884077862e0de418b80ed0d361b2c38887770ce611ac03b84e681db0c5c34d86cb0e221ddc1b78331055e04240a987c70ce64dcc1068d2f051a162402882dd1c661d2440685c501d90b7601182dd04e91dde3e3820d0eee0cc4b27856701de245c156874929c209b23bbc2e51dba008c6cd4673862e2e1c3e3867306dd1a564af89948ce70cd418b85ab0d36083493380151c661d2426c87b32c9e18e421895328cd3590c7bc462b8aae07fa2c5cae706ba2b5a08fc0fb0dde047a1d1c5a310da179a1b9c345000e162a15dc7790ee61db42d3830309b218ac31c843b036e0aec34d8e710ace4c2c15e42bb8a5204241818779087606dc92383a306e60aea1d1c0050b4e1db43b987790d32135498c8dcb2c062b7a1b9c1090eda1dcc18184d90c72169c294895d06f24dcc10742bb8eda0c0c31c862b05761db43b9830309b2169c31c862b0746506c3bc843b2482491c08485290ace0a9c36493d906e6319c21984d512622fea181c3030ef210ec92081b70d061a543d180050c72280c0ef9249283619a49828b7c8cd31de421d9241000a1a543b68aff0f4611642948e1706071de421d9241036e1a543d180050b4e1db430881090a5207e40518639036a06243118aff03be1e9c15686731c8e134c47081171d962bba084c6cb02121db400283030c3e20bc3154303821200143b687c70606241c26c4145828a431413c914686070424002876d0ef21b1436586cd0f8e159c40f83030c720aea181c7a30ace20ec0028dcb101614a40fc8639019a5974a2992471a7e444418194bd031a0d1c02780470cd23b2c61a88e11b09193600287888acf0a5c00f87b28607004c6c341098f8e042429893ec82130424b2e830302121f1c366893d0a621e0472388cb173d0c0e326800682131934181800703520694084810d0f4904260d4804b0d9a3de438f80fb058204244f643038ace16c4326800702260c0a2b3c5670c9a001436286cb0eee001c181846b2c9e1ecc7df4303860603ec16047778ace1934003810d0a620f344404567800a1b2c14688b90aea14c42b3464d8e421c443e380050d8a1b2c36689190c9a03ec3bb87b30e82293c4c4c36f04463efa326c9192c9e1c4400286c50d961b343e387b309b21d043b781b71ce224f4326836e92331c4400286c50d96) (ReplayFast.packedGroup 6 0x1d2421c8d8c90db0e9c1d282c48ee7121c5108492814b029445b40198f8e006202dc36500b5077e3b981de8007073c001441b8f2221b2126c3650499061e0e78186817b071c05e4039883600e2172c7c305c90e76021839c90f7008c59845c988d617223d5c6250f5521de002902484db2d5c160420d841a36f2105c20b04d913fe0cb84fe8be300142f8487385de3bd226dc79109b521b63ce8ad2830f06240c3483b86922c8205ec1d7017920d66e88e7e85b7001416d4831800a3fba411c00510f520361758ff08b0316044ed480b83ae22823f2c93913211e5631c800701964cf492092471a961df21c7c07d053607041c74789aaf62cea3c2d6052c151dee0c582d311f901d603a80df28951dd603d876a8e43013c0a8471f9ee22c4c1ae8b5e8e270d6c573470b923e0522303c6070c161d82159c5f305651c063e789ac8dff34d46cf83ed1165006636580188de7117c88646b791fe1a8e12e8294806f00dc5f78f0b00623ef2345c56b0aee1bac6a3467f82a607e44f640399c923ef401c90128cdb102c68044798dde0b4c23c93d5055e230c97f45bfa9961f1c366879b0b7e21da335c6ef10511976269809e8cb32e44245412fa02a04ba31ec27902e2292213cc66b04f1024607e8091016509e67eb82791f7501762a8809e808f011c02e92a88c530a1c51a462180da365230fc71f270e1adc52c461b8b823b0a0efc91f03bd0f263b683c88c272d1c5a9850916b904ee0e381d7248e054207dc153009203ec09d45bd89aa027a285cc850a1632822cdce830b13054c024454f8f261e6c3d194251245027e04f93731ead027e038854f235a027c3448af08a9f17440388fc88a8b3fec4478fc889eb158c4ce4465a19e11947a044bfa6e63de225bcbbd08dd12063798f0888e713244874041808634da01fc041007e3a6a227c869070d1126977886c85cb1efc3dc8d3c827311ac38040ad807204e4056410d82520c54a104083821a020a099c13327150b8617086a305c91046175861b06090ff619183211a660ccc17443f1861a0c3c59a4309807e0a1c1868e6c84fb09f484142ef86120bba1f3c2e709010f4e239854f18350eee4aa832084f7130c25f816d261d0736b228d768373090c85e4049809206e421b9048837301240dc84391f5106e61e9901107e201240dc8421207d06e634480050be6073402481b9208507368088b35060a0eea024c3d307fa40f40e6804907ce3ea413d901117b606dc1628235129e4084b118294839b40448239373189101261fe903d07ce3ea4024903b04f6073433186830d1241248238411080629f477744118b7619b42f9855f207d0ff68088049207641141f38fa904f6104433186830d12412482383fd0aca216496187690c3110461f38fa904f601241e9903b20220ffcab18243046a411c810888f0b460c12024d01100921a242084049a08e012462444118b4a223ca348a4c84f74044144827b20910fc6121904687cf10ec1f3901120862d3c8238c490b6219b21f3c43520764044021904520922cd42cd871310bd0f4e9b98eee87931dcc26c427b84f605c48184049822e0124336430ba2923b2a01bc03d006e010c768412d825a0c0482b412d9e120c2c77440fb81f604b456e439f9d962faa1b9c5c30b422692134c00506e638341348cce86e7001433f8a2a85530dcc4d883730c66188c31682a902120d2449d80a3000a39d4aa5888f1f7d0dce15483038a6204243c142a9869224ec47b8abd0a620014ae98303055220d43f294530186491c0db93bd06860dcc18c82c10c42597a181d3f506061aca19bc76f0eea1362154c01100363c8c414416182c207b403e844e84d320c430f86290aee1bfc73a41e584ba0b020d9c7bf2ca9007e32c865d052e007c3fb89dd0b4e2d920b8c28f014638da013c02718f104b609e81411611045677c931b1f1103ee09e813f1711017e4b28ee080bb017402f8d28818f25c4237406f88d216f4235806f0226031c3858ba3022a1e743ca81172a920f9472d83a31ef225641a48d851aca42540408c74818f0454ac0406f88be044c7458469018e4cd4235870b07ce16f4aa480e700de11ac07385bd2a920f9c2e8941714b604b43ce863d08d6421430a94251b42309407d93fe825b3a6461b406f8f3a11ac175923b282e0c1468d942500dd045622f80c681f7542c6fd8af517fe02141a8835b1ac20d245f9887317cd031e23582af21ad02565ef8c810c2631f2022d63d0d324bf2016c0450d061f34002843508ce00b4344809514fa04541a4872301f63b2c36786c70f12273c096841107a6031a096ca551b0904560168a7d022903ee0228435005a1a2404a8a7d01f61c8c76595be812b11ac045802d012a045608a8356812b1a24022843508721094016867b012a0f4c34187cd025a16b40b880c7138612aa0b8c6830f9a11ac00285ad06da593c5fb888120ea07440e480f7183e1a7c1748d591d0904b602284350872109401686892c9e19ec04a83d30d061f3400285ad0ef604b40b88bf720ea216a0b8c0050d3e16240638269055104b634180050b5a593c09681d7054203dc5048c38825b1a0c3e6846b0b5a0f4c4408e77018f00143cd83c9149d025602284350872109401686890cf61f3434180050b5a593c14f8bf7012a3ac41b6898313d2216a04ac7cd0d12))) (q (ReplayFast.packedGroup 6 0xab40e883070b9e2d3c7bc88fd249209742d18af9128e3c1c02685fd88660a522e1c5cf169e4dcc2d185e70b821cd444787190bfa261436684490b860c1e2e783068bfb173c5a793730b461cd444783070b46179c2e08719169e20ec36684490b87339429184b68b531664689457f817e0a522bec28d16f111962328048807f00fc8094553a7ea1e5a183c09f0b460c1a29bc5a10a6e15b42a993a300361a2413a80b48aa7168414f829508721e0a29bc5c30e9216842b689590f1e17aa013c2af004d137655e865c87c3154c0ff43958aee15f42b789970bd109361ca8303049a36da1cacf73049b33bc05787c3157e07cc26e893502ea34240f28213049a2d22057c17b015d07a60a989ff009105ee5a581ef03d20e54691817b1a5a11a469387c503fa2f044a588b110a21b8a0fec5312c2204243ca417b8f721d5c5a581ef03fa0ef442587ff1aae07a40678b4b19e202040bd813722f23c3c280840b1a4d0e561ca8d5707c2324c0f48b4b03de149448595b31a5655e43548cf3104d0f861ca83a717810e5621681e982c207a41d58bc083d305840f4839502b233420f4c1610a620eb469640af96960d942d483e1178207a41d780ae87c32b041b281f30a5234b43dc83bd109e1fc41f0807b03e64af21f0c45b1a1507a61b28ac103e60f843f7884d075e07a41de8d2d072e0e9c69587b119a2598c64943e18afe2b02057cac106ca34b42d480af183a4f5c1cb8cd083fb0d945a540e980de042c23186890ba20f845998b4b167e14dc07488d3115a21f41c89383169207f45a243e188c61a242e883e10bfa33c21f0c06f0216118c34485d10c36342c6b78d2703fa34741f0808110f1186e23185d10bfb19142b841fd8f9e1bb4264827b03fa13620f8c1f12a5d16a69c68d2688835434162443d888216a421e80a889af12cc26b45f98e521f422adcd811d8a1bdc250849f131e3b1450f86f688f703343bf4459a4623e742009202812318c40488e3684b30a942c041df8106054a054ce43036d02462358a8b086e11ac05180911f7e02a40ef83772c9e088c12c84690692542ca888bff2a5a1754601425986620014051838b13d611a426a89de83bf1164054846b014602447df937306da494423d81df1b7639ac4e1852108663b2a0efc46b012211ec0518fbf08b20db4054937308d624ccb278297000a118c2ad85772b6e24243a481df1cde53e20efd64f052e118c051825903bd156e3c8879b000a08bc4d4891d0b520c8485b893888f718ec4e7445988d6028c0488fbf06de0cc405490dc819b09543a483a0815307e40668437260e02a442d846b015217f4714964f26e610dca29818d019a06dc21982970636118c12cd329089502a6066964f01de10dc0db80a3084602a423580911f7e001415d863304b2357c11282211d4a0dda12cd64f06f22624752409188b211a4051879d284a066cb2782a72a960a5c9b98649019a108c21b843317921abc01b93a1012208b412c87e90ab617e440c8a5d17fa084222cd54b2c9e0a9c9b980a3022610dc5bb40e590a6203485087f6804f26c418189a10f061d2429594cf01ce10e406384310c3622d414a829f01ca28a4171880d02a620ec820802680331db400c430381a21ae4181435386a60a2423d41e583ca4032102c5d911f5029e102808100fe29ba050c0a1014e116224ccf7b24a2367c544929880730bac31c83d1224209dc14789c711ba00e4729831d18be20643f484991e86568424e948922a91266402848912aa2a2424c485789d6215a483c9071bfa3d22483c3ff080645d2472c42508b118b613d8b9281a318b418140c181a2030473245858dd216142b785771c1a1d04aa589be8d4f1ba435348298022006c110882891c3190c3e0940a9173169c42148b589665854a2d47e58e0e4cfc2a546b392be22e452a45f58b32422229acee909423c62171c61505c5146e1758dc489c31f1c39787f70dd600144cb44d787e60fd42bb961488ef17049a543d78d6610dc66743bba19a090411f8ee286a304a4a10416195ee0eec6058af706a2308c234845b1526058460a435195ee0d441ddcd6f18550d460f783510a5230cc60e83a907322fa460083bb18620da43588b990dca2fd41698a310a7238c21ddc47306a30b144368be909c230ac60e8291072e0d241a88c011ad62fd2137c5f507ad08365d5908c825f04bc32c41df88d605fc7df81df2abe0eec3f2417782ee070445a41a58dae0b2a0c0c07f0fde040207bd0011a0d030e47b8377013d027618a812909ae0832041c11301ae012c21d80f7035a030c0d481a50106066c23b8181013a09bc25540c3818603dc00281a50352012c1f2871511c247bc35f851b0a6923861f2802d01ee06b4a2681a5035211bc4fe80d7084a3adcb27457f80f604020c0ca550fea3e5c7888f931e8a000479a40f781ee060401684d08303044c06b82c081ef001402580f701861afa07bc0d7034a06a402581e101ee04ac0c0964e81ef012c0d4809b01ee00142bf898109a915fe02581a508ee06a404d800507360784b1f867706dd03de02584c908ee3bcc06b80c3000a06940d4804b0d7e357c0f0898701ee15fa465cdc71ec922de77c8243203122ce8908294914330ec01b86490d5e0734899486fa17e0c0401042f985f221ba44ec45108891476145851c910b) (q (ReplayFast.packedGroup 6 0x19fc07792c086534a6451d8e9727a506ee933856f0ad6024c08b93cf069210c420f845f08d2118c14b8def22924b0411585af1bce007419880b11c7a35e444992d302aa2dcc0dd875c8163024c1a48435083e10cc234846b01fa02c41bc4145828a483a0decedf1f82090c801414f886a107c219811701fa31ac0a78edf04863f020a7c433086a107c07e8c6b01260d2422f8469022e053c756902b03634524255414f8062107c08b80fd12ca05161218f7e816748448738965200d02c6175910e8127027c04981170e6a02cc0088229016102ce04988f715f24d545ba40b1822e3fea049c431083e117c235848d012602c42d2852f12ee073c0e381d70072533c27e80b3009e051407440b3a6aa02c608b8f7901261ccc72386ef08d2117c2468df125fe10c421a841f0866042c08c892929be13dc05881b1053a045c21883b2816324a43998e471fb2078434d897307ce2dd48bc9102812711ac2f58435083e10cc23580fd1cbe2fac55e85d905d631aa018c031069210cc08b846b0d7a00c421981171fa2045c21980310482091478b403188d211ac01886fb1bca11ac01886fb0bd610cc23484d5245500c62f3837f086a107c219811708d603f4058913300623e7c7728f171f0a024c05981bd05d6376c7a540b384ee14e41aa4031822e10cc058845f226645241bf8431086a107c07e84ad006202cc87790d921d643442c68093029e16d420084690fc21f8c43087d71ab617743219520816710cc21a80b1095a00c41bf841f01fa090c91a9215012617fc0cd8329016517fe219841f0162090c90a837f246a10d42568117226611a407e950b0bfe593c13b897506531fa440c83288bff0abc14f8a470bfd12b67e38243201502c621a8433022e11ac29780b11f8e3b9411a8fd281630dfc2d2841f0866045c07e84ad1f463c5c7c2859d0126390c0588efe895b02a4235852f086210cc25690eb046a44ba054c5a5086210d405444ad8ba211a4a8584ad0bfe11a4a8585d108d601e43d7846908d602049c68b588bff11ac03c8160895b10cc1bf846b0a5e12b4234950b08d60dfc2188433055e1e0c0d1876717062ee41028bd08bcf10cc08b846b0bce1af48dc45e7822e10cc7bb437f8866045c1bf8f5d00723ca48dc437f88d60dfc23480bb0866045c7e645c98c86191462745c39d1e3ab22d1c66f091515e675d86ef0072513a226d53b11da0a2463843d3a056438a0e9c1d30929048e3328378805711ac0b0802b1ac9007e329857903f2593c077812302260f4c8a489930312069c0c6844d00de135400f87f71c8e03d2226c57903f2593c08980ef07a6264c0c6818b034e06248a4846b1f7e2dac226856d1c8603d21e9c45f0af1048e2bc81f92c9e03bc329845f099a12ec0f0818d031220f4048877d175a12cc26a8083069216dc6f591490b160bac18a80f5083e390c2b6942b14b636146b283d30102048a07ac44501ea1f522c5c72901220dbca108eb28aff598439745798582593c33185791d16020c0488deb033615fc920963f054210c452d88a08aff194c33d88250af23a2c041809109aa3f2c26684b309760c0c6b18deb175a11748a488810c1615fc20f810d19aa19dc11687a107a515fe61f87df16f115e66f582c106ae11748a44523809e240226dc13b11bd06e68dd81b91ebd11266c2951d1f8a359a13fd3731e9e4b8413f9060877718ec2d3895a84770eec11d43a39b4a0ac450c43639912122418f4311873a084216cc60704e507c6ab888ee83a3020c91c4145924e124a09fc13f166a0c3c774413f861a0c4478c40f58c1a15e2067cab10b160d8c389403987ca1a2401c40c9903e1d0205fc52302a5025ea4a813d027e2e3a01cc1d1057e03d438687190b46174401c846912de0e8c073845f012e0f2406485fe812f168c0e880f5017e0afc01c85e701ce1c641d180cf012e07c42e793551c9a05120f8c2d926a90516723831d2cc1025e0e882bf0b4603d401c85e708be1c641d18469019e174404b84450ede1124064c42d03e1025e01c81d1057e03d4022c0cf1c4e0a5201cc7190b46179c1d187492cc21c641d187490b46179c2e0870d12de1f7c0e882bf022e02fc07a85cf169e00e42e4828d07060c74723846908be38e42228533008a445404f4045831e41ea01cc1d1057e117c38c870d0b4625bc3ef85e70b822d3c0228d6905d60e8c3a48e5b03a20afc08b80f504ee173c01c88871c6202940648295086610dc04b829d028a048c8fc8e1e8073168c5a787190e1a25bc3ef83a30e92396c0e882bf017e03d49248de902260a5421984690a660a74074803923b903d62e78b4f0cd102fe2e7870d28322d3c0e887190b4617449b9896f111e179c1d18e5b01ce3de416883450b82073c0b5816709b615fc36682d306321d5415f80bf1cfe014433580f5012e07c633a8ba718a207c4a84457f8b9e168c44785e705a21c641d189850e92598226dc70d0b9e168c447834502ce05ac1688b4f26e63de438c83a32832074426d898507060afc219857e89b7391c2e78b4f26e63de438c83a303a229049aa801308664f7c05a41d18e1a1c642e78b4f0b4607442e1873f123e4dcc44785e71cb63de439a82d1068a17040e381d7055a09744c286cd0eaa136c25b45c38ace0a9c4cd41d18b9e2d3c9b98f790b46223c4b785c304ba) (ReplayFast.packedGroup 6 0x52c07581f9006228b2014ce690732422a012c06b03fa02d46f48117001a063c012803300b200a408380208053032c03581fd016a39fc0c681f9022e0abc00680ee804b063c065806b036e07f405a8e7f031a14043cf811703f20094157800d08d23c6c01480ef9166040c0d78caf222d00a60c7810b03f20abc234809f005258845809479045615dc2d14033831e032c03581b7086e108405a8e7f031a045c0fc82af04ee066c006846908d603f404080ef0ba617640bd8de50206012486989b31ea600cc42a4103804a22cc6bd81af1a5e3b9a077c2eb1f3e3b8c7c189651e2902d6065806b0f3e37a405a403180622eb2035c00d0196045c077803908d617ac0818131027607e4157818b10664c1c280810b0fb2039c0c7806b027104ee45994cf284901ae002827705d6098c6af8d7f00d64c648e18c7111961f6c2064131820603bc34980cb03f20abc05a81cf248e20cc2938130827311a4235817b08c630441028f1a826311ac72d80e700de045c3aa8dbb1ff502d62358e5b022e00340658b6f03f20abc41a8979030e552405a410388d603bc72d80e70d2617ac03780050216032c0fc80310c3a20d43ec8c9881df001408580cb03f20abc234810301de04c426a80311ac61ca441a87d9089d04c60778103001a045c147810b03f20abc0988bad000612aa098c0cb03f204e2077c103026203ba09cd307113504c608b828f000a00340658b6f021607e401282af00621f646df889a8207001408b800d01962dbc23488b30206135401884cd106a06340c48005022e559c4c08107ac423c0a081c00d019622cc077c1171f9102a601082791b09024e0bf80b1138600340488eab01de3484054836d0e561f1c3668117021604642c08ee7026e04640898091069211a408b84cd28f235d40ad82af012503be0bf80b113861d243a3809101521c5c0068eab0e561f1c3668469022e042c08c80050b0225fc68c83c3213216dc4c9965f24d60662058c7c702fe1b34234846b07ae0f6426c80e70e8e13340858119199a1f1c0bf86cd07ae13643a486f30c2902a623580af08c619141a486cd08d21e0c28080a918220212054c5d91e35023e0c78a488063053423484cd0d7e023c0b784bb05d6066c09b846b006232fc048834902b60464089800d022e03f40548277055e000c61d91330d5e040c85f82072aa502a60898469022e024e3d0802a806311a40a684cd09aa044c018806f007218740b7813b145210845198a2e806311a4266816f029a044c08b813b084228bc78181cf02320a7c4fd4029822e3c0a006c46908be10cc21a843100520034723804f1c861354266810b02321c840ac965f027619fc2b9856f0ada11ac0f0818d031204cc3aa898122922f9400f8615055e53144e1401780de1fda006c029086a10cc08b800d012602a45a788a3001a024c0548017005211a426a871b279e004c2d58277006211d448f860b0db63664139403184ee2c1200bc4690052135438d8d63279e005c00985ab04ee00c421a8d530d8a3edc1058749020e159c13840a98126003413b8431086a10cc0db83230f060e82049c00d04ee593c08b8435086200c4014800d1d1611a405d80b10e520464077829708c60d4c2c082a3054e543a006c093055e024c00682eb005210d4219810b023202a409880b106de1ca4166829518821042098c0a9060a0032054c11902160034175802908be11a405d93cf0c3e004426680a9016734d40b78e7903c102a608b8fb0812711ac0b0800d05d60f442348e991b0a35942ec8081080e21ac4288956801b00340148431086a11a408b81b7058a3b3c7e1805f069208fc1228323169e067a02fcd6501023612006c433086a10c415781b7012600a4018841f08d2045c23580fd015202cc1a480bb0f0604c465e8ba71d124e4c040800d00bd04c621884330f0611a4a85845f271a56442e4875a816700a40188431086a10cc22f8469022e11ac07e83b31e0608ec3b488070556068c05b87e7108a0ed41bd80b30f064f3c00984d527be11d2059cbcd19ca57ca054c433086a10c40db802908d600e465f878306460942049c4350bf9017e789805f1f0100be2e487508053117c049802900de528c2e7813921b61d8438a802f04f6379c1b790b7064100be04984690052173c054950b0d0a4d5400a94a300de17441a4843108d62804249846311f605ea014c029009e10cc21a8431005e004408b8695128212aa017c029009e024c2188435083e10cc23580fd005e0bac1b681b71ca6383c635402f816600a41ed809308be11ac098802f0dae1c741578842805f09dc014802f006210d420f811701fa1d5ca9e8145251623143f48d83037904c6014804f086210d40988994828b051486a4131816600a41ed86e7012600c421a845f06f21c7409880770d8a28ec87883b92c9d04c623586db10863cec48f40b3812602cc1b78029009e053c17d83311bdd048e94c8a3b02de2852059c029009e10c421984350d2a00a40278433086a024c08c832101620db414a82af026227ec6f740b1822e048a014c0b10376499c2b58093022e4f3c218841f08be38f4014836d01660f8c25540b3822e117c20f843101264f3c93381bb1c7a00a4175856f006210d421980fd13f22e5c63580b317f2124488540298ade15ac1b786ef065227e424994bd0052))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2c03b85670f46005c003801f08d2042c08c8039011e2be4a0c881f00dd01de01986c50f8e005c003801f08d2042c08c803900ee13643a48d45011e2be425e8df0811f4e3404b40778dde1c3c57c809e806700cc00f8af9005e333c0198349003e11a403b87c70bca1cc4266845f02ad01de019801f157900ce01787830a02102c00f84690066025c234801f006600bc1bc85e5174900ceb088017802e11b4019802f003e01dc1548abd15f2593c3779419019a17144d04077a71a005e22f8033003e00342348077011e1f1c64684cd1ac6024c00b89e309b21d240ab834b012e07e4298810b01d2160424a409782a60254024409388d201dc64684cd003e023c22f803308d604240a98093012a01241a58d3502ae49747c382ab1b41025604b8af28127007c03b8c8d006611a404781091ac61f1c06684d8811f2d6c2de4077803e0de422f8033003e00342348117011e1c4405d80770b9e02540498ecb22923a1a04ac5cf0176042438887c7039e071c0498ecb019a2532049cc09074a31ea047c02f0066023c29889a1003e0332047c02f0f0600ca02fc0cd0f01016626a8eca806700cc0c7801f074100ce00f83a10232042c0898033003e216c9af87d9026e056c1d280588067044c00f846b0066017c2578095005e045c0408bd680bf007c2348faf08d6117c9c6850a8067007c2348c36805f0244017808f003e017c01988d1133e028c085811908d638a422f84690e6613340598a9b0716216a047c43708be017c01981190216044c048802f003e00342348117055e189c31b8005105e01bc57c8f03076658841148021002234fc1c2406f81661334399868b1b22351a035c0211d59017e2358639042e188c31c863308be00bc3e380330232042c08980910146007c0068469022e147c4db84cd0eda1b1457f80b315f202a2019c10b014611ac03785a1111e0ab401986392c9d00ce21b80390146007c006803302a6335a019c42300de04640858113005e11a4019861d2742017c0358ccd124e1e4c92384c480d701bc211805f01e200bc234810b023200cc30e80390ee603a202fc46b129d00ce01c809108d61e6c3c894cf099a160405e894f098d00be048801f08d200ae26a8025957a027a00fc469022e00940bf802b0d9a007c0488d53000a3de406186250ee1007e00f82af022600ac01984e70b9e009403b83490d9a117c71a808e803f00ac01985cf069200bc01286cd003e0034234811708d6354c6f2922b20de044c31484410a3a26d2019c025005611a46a9802500561b34006811708d617ac058402f804a00ac366811708d60c6c01785eb1f9100be01980248057009400f8469022e11ac017834901221e0c2808113012601ac2f58e8b06da02d41628d6520ce017c0af8c19005502d6012802f012211ac03585eb13461d241b680931d16396c002817f072a044c3c18ccf14b60b642ef8119002616cc254955708be09ea049c02f0122044c012811902160abc14a8ccf0f0605fc235806b0bd6396c6dd8cbf06da1d2420d845f0c5901ae0178091022600940358ccf0692023c0498892811f0bac234846b01fa1354887406b804a00bc04884210f0500be035802f001a045c23585eb011e02c604f88f717d63b2c22f8d34811f11a4035802f09a901ae01281171ef200ce0499584805f009404985850b7e00ba018c6352a6900be01280932cb1009601282af003e00cc1b2802f16060ebc56a402f806600c43228365003e11a4a85802f08be01ac6fd85d9144a246a035c365069e14045708ce52726233420490291cd20ad458e4033806257cc0174031805e007c019840b0062007c2348025069221242358ba708f235ac266403388d64e341b28e0115c900c6017846b003e397c0188033079623245e74033919234f2018c46b15ca0f2c5b0402f804a0abc234802f00622d7400f950b06ca31741028d00805f117c00f8033006252cc42688cf08d2009413b806b005e339a035c031003e11a44899590806711a41d78ae2806311ac00f846917960ebc69d4025804a007c2348d60804b00c41d680248063007c0188d6f15d100c61d58025804a35bc57d4025803e0ebc162401f804a007c089818f0062023c08b8f79031e07e4006846908d6058426a805f1b0a17640858f5b08be00e407380e91da604cc5ea4031822e3de4234846b0146135413c80b102c2017c6c285e31d29007e00f818f004a07e40068469022e044c73f942f031a593c6bd829708c600c474580bb1dcd00c604883cf18d2487408a85cf048618a402f401f812200940fc800d022e020c002814b029a03acb278031003e06d4516818d031203d200fc031003e0094b27814d000a052c07581370122063c2348bad02b600cc36f826701b21acc0154033829a00140a580eb175a056c00f8025022e020cb27829708c60c6c09b8091031e07e400683770066016422686c308360a8c22b405988d200aa019c031003e37ba018c01f004a593c14b8463029a00140a580eb026e02440c781f9001a11a451b86c300622eb40ad802a80630c6c0a68083036a279c243818d044208946e483e306ed007e2358025022e020cb27829708c60c6c0a6814b000a02440fc800d08d23a2c2d6801f054e00c43c189e7089617e4112877680630534002814b01d600c200fc025022e020c00f814d000a) (ReplayFast.packedGroup 6 0x42e00687850ed631da07dc0a701f61bec3df8beb08ce003455a8253166e369c03d810b0c8d041e95e845d19cd03ee053800d01f6119c55a40fb814e07cc07d846719fe2cdc068836500f6340414d87b9022103ee05380fb08ce33fa07dc107014e03ec3448467166e2ecc63d836507b20e141d7866c81f70bac1ac80fa820f1bbc5f586f909a2027a053d38d014e0d245f580d10d121bbc1ec864f101d029e0538beb2719029e00687c501fa151c37780a7069237743448d9d099a0e646b583651651029e00687c501fa102c287866308ba041c0538ce281fb046455d40a781fa1dac205850f014d04660f98b3d123601ec08bc64702230ef4085c1c1276903360668cf919de14246804107820611ac5594103820e341408582770205042e0b08107197a2ce41b281071a0a1ee4088846901ae2adc78781371929041e08581070d9a0444089c4690a56318a083c1110a522ce40838c7d06b607a2088c111271a33f2088c3651671042e68187bf02162ed408380af16722fac09e89bd03d205e467b815f197235ac088410b9a062ce41b58d03015e041c59c810b1a0a1ac404f84d103de2e643728399075232e46658d6b18f9042e15485290b79041e0838d05021614a45da83ab072e05849eb8cca82230e5c665410b88da33f2083c349015e041c67e850f15d5041e3dc845b19d22ce41a484690eea2ada081c3ad181503d6341845b099503c60488f0281df0a74299822c81db09d4011926b19c103ae49b93df10d2270a074d06b0645039614082f881b311d419140cd9992281a065c00d014d0236041808c80db165c43a88c700d9030e4d3846e817b03b447840bb957a2be497f8916817309cc44040b58a76024c40b8563138902ce3ee94a10806263a058c3c5090502a60488f7881470bb4024830d05ee428a04bc59d0be902560118013128a097c1604077950608745da406d801a103c44492d4808b0a2405c4033801a0afa00bc4b51401003e9b98017004a409c02282431cb201b4007803324f60a7c4b44033aabe003e03b8095067200cc153800f28c9025603b83cf24f657ec153801d00662a3c500406da4a2009402282431cb201b4aaf80778e4e0de2036c5cd1376588c895806d1356494496d8f7b008a0f3c26084d90836557c17d809113821e1408882af1f6e3f0a022d0811ec900ce1e784c10d3a1364275857a802f00cc11a8045002e01dc9b98f6481270a1c3b285a880ef08dc11a93731d163da200bc213002d01160198237046a084c00b804526e60df410640459d164dcc8404033808a00949b98033047a01dc74590c680ef00949b98033047a084c03b8e8b041901de0129373006608f42508e8b203901169b18048805f280427484b510ad00963d290c2802f005c0179373004a00cc1198f1f09423baa019c5351e1500960178025223900be11f82391c09009629a801f84663caa00bc049003e022c00b401f8092045c00bcd4309422912006c00f08d2135400f810b0232005c22f8025008a044c019802f001a11a403b8153052a10b45ce84450a02024c33683a91d59024e007802500ee042c00f8153001a044c0178017085a0a545ce8445175a12ec04a836f0232117c02281170042283c01c87251ae203940494077802e007c012810b0232117c022803308d201dc6f4938d100501de00f809506de0094085811908be011403b4095801e009400f810b0232117c0898033005e0034234846b02de02cc0f085f9012a025c47f8197032618149fc40978066003c2358469003e0464085802508be02cc2fc8017055e044c6f488f5285e349432c8c28812b078449e85b702a62eb40c6858a808b0d240598af8804b0484007c00f008a10b400b400f801e005c1578095004a00e408b87b2812b009401c800d022e025476580250066007cb30845f07e50256007801f1bba027a007c0250072005c1578033003e045c0079661297a4b04255400f88be005c00f8045004a0abc019846b1bd25984007866108c1023e6d488a680df22dc8374045804a00e400b8033003e003408b80452c42047a022c025007237ba012c08f0232042c00b82af004a000c00f9621022e00340378ecb008a00bc089803309ce368c3ec8bad1135023e0378dee804b007c012806f802e0abc00f846b0bd601bc047834915f220ec37788c2811f01bc00b801f055e023c481836f013d024e019801f08d211ac65295f31951023e037846b002e17ac37d81170226003400f8037055e09dc0178469013e0dbc38a8c7f0b86382ca788e9f1b121a4417e8765133901be235801701ce007c02281190216044c0178e911a8a25cc0f08333013e046400b801f022600bc23580e7021635144b982af1066045c3554045808a005c15781190216007c235806f013e009457c914b01ce2762037c0450232042c0898033003e0dbc22f8123124e12243cc40258e660092022c033002e007c00683cf008a37a45cd4045801a0f3c00f80890067007c0378379002e0abc3e38017005e00cc21087810e920112019c005006601bc38886c50d96023c19b86570066042400f815308d201bc1a4850101261c4419b87230d8a173c3ab801704ee00bc00681170a4a548c37b8ef920a241c415990628127102c04a408f805e0034089844480df007c0378abd002e001c00f807788d2023a037c0330d8a)) (q (ReplayFast.packedGroup 6 0x267c52183c313f2115c37e8c35196e17ec163446b8d0602a40488aa909a212f4633846b17be05844a881c088d710ec22bc09104f10dae054845f0aaa10dc1b543418152117c2aa8683086e0d042f1836b8a5211ea1a0c2d1086e10cc1b586270b421a0c048888f06822be21b5c5d101521a0c048836b092a0f6c4ea8cab0bf631948cd849b04fd09e60b88278868b2aa45f5871f04ce41a432180e309621fcc58742d1812248ec168809101450b460548b4f08be155421b8433012217eca5e8a9910de0b4415d815285a3169c3418cc70292210c34b88f919f507861fb81e081530b440548683067f253c01980f504650b4605482bd0d0602441688b0d289d0b4633e80a981520826341803281534dcc0488f79057a10cc04880a9051e082431c8c3c84131ccc765882d097a082215ec683022218e436b80390d0600cc16885a70d06284415e845685a3024462387cf0e150af60548091097a169c15e862706820cfc6cf81c703ae1b5c341809105a200e462383e685a31f3c23542bd81521a0c0488a051c5211e4168420998ce027a054c0a915f2024404f40a9815202442378ebb0906252431182bd08da071c1048344890702a4048846f1d76541c23644798d06044423482aa88db02442378ebb0866108c21b845b091a258c243846c88df02442bc867c88db2d3404f446b886e1562054c0a90d060244230863708d6223c4bb925d039e071c0eb89fd0cfa284c1f3446ba6e602447e444638122326a054d3730d0602442d380390d36118c50886d525fe311c48b80a9055611a492e86c1105a00ca234c2230065118e04886391ef1118604884be88bf1a0c1194457a1ee08ca227ca532bc50eee34183ba8883108c49642b38b9a15a4159829c885f07fcab581e081eb197c07c80f480330244319801909c10ff62b3803287b31f1c3c0439d87fa078208cc52722f1045659e807b031502e6a9983d8808331a405c8114807f01041ce803e80d70c5c366806b006502e6121823521c9003600680b8800b001408c400b801a002a035c00500d5034600680d081fb003407e40ff801a03fa07ac00d01e90236006808c818700340614077801a01da04ac00d0129032600280c8885b00343c2424d801a09320f2c00d03c90f8600683e08033001400c4303801a0c0a097c00d025d105e0028b7e8823001450640c7801a031a207c00d096d0d7e006835e881b001420b4401800a33b21fbc00d0c550f9e00684ca87c700145c243db801a24521ecc0051c550f5e0068fca879f00146af439b800a0e6a1e5c00514390f2600688e883bb00140ee43c5801a22021e1c00d10fd0f06002851284db003413643b9800a1aea1dac0050bc10e96002853e872b00144c0438b801a38ba129c00d04a50e0600683c086ff003471b437d800a28ba1a0c00506810dee006838086e30034381436b801a569a1aac0050f4d0d4e00689e0869700342174339801a53d2194c00d20ed0be600689b085ef003455c42ed801a2a0216cc00507710b060028db2857f001452f42bd800a280a15ac005136d0ace002897c855f001448242ab800a2232144c00d0fe909ee002886484eb00144174273800a20aa138c005103d099e006948684c700345564251800a195a122c00d113d08f6002873a8473001435f4237801a0af2119c00d08dd07fe00681fe842f0034537420b801a29da103c00d154108160068a9c83fb003455541f9801a2a7a0f8c00d154507a60068aa48397003453341c1801a2a320dec00d152106ee0068a64835f003454a419f801a2aba0ccc00d14d5064e0068a968323003453d418f801a2b2a0c5c00d157506260068a6c830f003455a417f801a2b120bdc00d150905e60068ac282b700345534159801a29fa0abc00d14e9053e0068a70829b00345344145801a29e209ec00d15a104ee0068a62827300345674131801a2b32091c00d14e5017e02f83a0824342f412191ba823f223c01c8536803f3c0c01c811f1ebe007c78c411fa22607c208cc5a72822195c1e44111801a0b02087c7cd1ef2367497f82b106e1041e6cf8f6e80b310e402c408b8b5a21da035c37906ee4bac5bf40598d061e0c235808b00b2043c08881070d0611ac6c6855327ea1d24a53803908ba00b4817846706ae046406a80c502a60d5c8a486830cc601aca5680a7217e26e410d886f023d01ae51180a318ce01aa08cce2d1d0a3de41148e331e61016653e8435021e1a2401683750f9211740838683023215aca998d8d08ce1d24053805907ee06446104119821e00b43e486832a661b62087c107000a1a0c17586cd0da21b240878689062e11742338d8d27ea593c14684250e8e09dc06a80c526e6297c08c8a0906ed047e1ce827c82330ec48a484d525fa3b2c24281ca821f1b441d880050d9a041c341964f01aa03146c693f50e761a2422e8467021e0d5c8a48739045201a426a96031d962fac32e410f821e16c44f74111820e035cb2741078d061f240838655086a00b448f800506f2221418b86d11b1a154c9fa8adf0afa4bac1bb41078562119c0168a7d041d03ee483916f22d2100479f40d19ace41dc3f68d64814f003405380fb0692034444f8467156a2cdc5d9807b020e1fbc42683bd074e2d8c1b68c7a81a303ec1a480a7001a119c55a8b3700f6117467380e30ed60a6c5b180d11a01) (q (ReplayFast.packedGroup 6 0x2be469a82d880331b3405082bd003209c423a40a181760f62009c01304a208ca009c08f01761b1436587c704e2004c387847501921d2408490990172028414f93de8213004c1388475011e09443658111052a00cc07c900d1a422392009c08f01761f1c3c082510d961d2408480130762044411b86cb0762023c0ea93730955004e00993ce82134bfc365823d0e8e05ec128937302ea1b3408487c703fe00cc1b7890d08d20102128c0bb0d061f1c3c087470e920164366810904a205b414a825484a302ec34187c70f021d243668109279e004c12a80bb0d061f1c3c0874900b20ac411b410f821e0d5a103c52b046502ee36286cb017619341fe40bb8ede1f1c39f8475139e1b3405d809e82f71b34084815282eb1b2c36681090f8e0aec1038175056a099443641758d9a1b2c362825100320aec3e395970d8a1b2c32680af0ace05d4103810904ea05ec0f982b50f8621b49f793d7177d09d61d3820785761b1436586cd02121f1c5c583ab072e2f8c636826504a200643c0850127ae081a132c91709b20edc1328274840f324410385670c9a05d40578bc5065d0aee36681090e920aec5c5839718d90aee3a48109056b0e4c1d38ba085670e4c1d3835b15b50abe1cb8b06820f0abc33d868908620cdc376870f0e22041c53e8eca855f151c04787832bd609a2002c0050031032636580c8814b58c405242ab81223aaa0a4c56d0291000e0e380028507071c405428184ee1e82135c6b7074108de3b693da839b0a0c0e6423189e6575a070c0e105d908be3af858e842b0efc7014209a06e12020d9c3690365079e2f685e880030a04000416d8d0630fa0b1c3651929052e03e8680829315d420641318b324b5c3bc939681eb1d9488e40f18262330c68b821518b9034e03f8190811f1a0c19f808f016309dc1bf408f811e4dcc078863701a602c417c8683012210dc211823307660acc07a8032811f034c17c8091011e0eec1eb89e2811f02c4162808f03d6079c0de408f85f202c45b4868302c218440a48c071812303460786b1011d052606982f9077602c45b486830c22052460d8bd3185a30bc3588437246105260b085d92559034e0b1868301a605bc230828f0c4e18dc0a580390292253c1d2414ba6e6058c069816f02da075c34180f1045e17342e383e681a7058c0699603098a1bc4155846081a74dcc04880d31ef2024431386370931034e069847708c5034e341809101a6253c399414985f225540a440d3a6e6082401c86c701e2452423c8440816308240b1809106fe0a3c149862726e610f40698231046e03c413580b10e66575c2e682ae8163058c1bf828f0526082421e937301a609ac11b80f10462052c05884b928f109ae1be842b248d02c61bf93730526082411b80f10c4e08c40a582af0b8e1c6c46084b90d8e0a3c17c81630d0602c46da924107cd052e1bf9373046e03c411886370c4e0a3c17c8683012205244cf942502964f0423494a882970dfc1478209087a4dcc069823701e20244191814b04d608c40b18683072a1054119426ba1da10548a44237846208241bf8293087a4dcc069809102c6189c31b8355051e0be43418039111e0c8c0a4893f046e0ad4215924704d50ad60b1837f051e0a4c10486270c6e0d5421e937301a608c4048803906460be40a48683111e24fc11b837d04d7253ca3c423789b6130c215837c84630dfc048820926e618dc313828f02c61a0c26a8231046e00e444784df201108de048937309aa3f22118c80510620e942e685c101e1082617c808881a7034c5b7416382c602449b984cd1ef1058e9b98637099a1a0c04885448293024418f808980320dfc044845b0d0602443e8828f0066052431b865f01ea1bfc87b408986fe0064054809101124dcc0b1899f0292082407a84370b9a15a422082ab0d4e0b7c118843d03a62e6a118c0890122058c4cf837f0032052410480f50b9a0aac05485690d4e110416f88fe82931a0c0a4416386fe1a0c00c8637111e0526019828f2019022600c86830112197c019408981521c6c3854017826a005a00cc01901521a0c0448149087638a421b845f0aae44441d041498d0608cc044801902921a6c2d386231be61a0c31d80a90b4e1f2c0ee892b046d052629487cb0152154423d4089852600640a48437036e108c21986370c7238840448ac71271052621b8019015204a434182330aae155431b862702e2054c34180912222491c98382e10d3e34941538dd480330b443418091087600640a4863d17be05840e095cb17c1052622f82d10866058c00c8cbb01522d3c2aa843b086e0244387826b029218e46e1966107e64dcc21680211eaa3d647a7848f18f105262d38683012208c431e82bb0b35006605481630d06117c2aa82b5003218e40a488b9123e0a9c41d401981521c3c4978b4f0b4e1a0c1188019046d0ad634182d101220dac1a241638152117c2aa809106820b1c31b8627056a058c268836b897a319a0b1c34101221a0c16386370152117c2aa8627056a10cc21b82d106d6058c26b8495015e081cae58c8282c70b4421982c704ee024422f80a90aaa0d0431b8627056a0dac0b1843b086e00844e68fe30bf6347c02489d712f620621b5caa90d06040c2eb83da858f0d043418433084602a422f8555087610dc168809106d638a4235870104d6) (ReplayFast.packedGroup 6 0x43a034c05d00e2164a011c7cd123e00b4341822b045215d4008801b003a01a41e082310eb2122a006cb1b0706182c927929f00460b74158800c80cf45241fa8a3d003a019c491838301f904ce3b28131a11a2db410640d38102034a096ca3714b504ae01686830cc63e5c76f8f7f1e2217cca4c411f8692006461b83a92129044e74c82890009042673b837881bf037c08240fd805a1a0c14a83c4805b29f401640b5866a2c6a016c6890059024e040807f02890196680802f8f8a03f2013c08324c2009a016c45d086a0194016802f06ee029c0d88eca80cb00b402cc46709a900be016802e806b1a0c0028a51051100be233820f086a00bc5f5802f0d121a0c1ab905f217e21bc4dc828d0436198c11f82411ed2010c13e402f886a0ac4146827706ae417c01a80590cf21a1c01c93a3021202d400e9041005e027a02cc03506ae417c146827702260d5c82f80210562016452c80a7045500d61ab82b100b21a2401a8a5900c900d61ab905f05620a3401a8065a582035c48e4035804209dc1ab800500b2198c2ba85770b8e172c08f801b00ca089c06b862f100a3684472841d0872125401a8092823f012c11480c50e6d044e0dc8049016a1284830410993aa02d2049c0050d06463c85d8a0f1aa2090c8de8039237100d6aa08d49232242c482a8035012502d601f80050d06198c1828109016a42f474e90b121221d9413740b58cc6044c05a919082274b6434484e28213463c85d8a0f25b1041e58b807b03f903b600c83a081930c6428c8f30818700cc08880bd853e161a05dc1111b9a00ca056d2d51b82215405688be81371d8c189809a80bb4dcc002c0051e9e01742198f5c80bb3c2430880051e9e3f3c05d8ed70076017405e80490a4610c420f8f3d1eb23d4c17a8e6c817b00147a780bd000a3d3c184841f1ea502f62188f5880bb01740968f5f01763b5c01d86111f9e00147a78431083e27944798f5280bb00147a7804f1ebe528c02e8f5b01763b5c3088fcf1cfa205496180051e9e16643b2841f25163d4a05dc005086a3d3a04dc49f0261017617592690411001604d8f5d086e00147af809b1eba3d6424d805d05d610ec78482790305017602e809b01123d7202ec09b05f23d72002c09b1eba10ec04d8f5d011e02f4002805d1eb1001600280bb01363d742d3808f093a123c024809f1eaa0d8c26494ae817b3b5c784809b1eba023c29484371eb2068c14286390589001605d809b1eba169c05481dd011210dc0098f59000a123c34c8f54817702ec7ac809b086e3d7205dc0bb013610ec7ae40bb81363d740b883071eb6164476b8e4b10be1fac01e80571e59026e1e8809b01863d643088f0914960324325801e8137030c7ac8f091fea0a1c3b4809b017a060c7538f2d061e198c7ee801e813702ec78482870096030c7ac83d10936123c04d8f5f013e3d541838cc10256008406b92752ac5030e21c810708423d4c1e8861101da3d7c04f8ed71e1203242ca8357088e030a083c43901da3d7c76b8e1910b210849618f530be6096a076c3d10d5210e4064801e81770f4478482871e1201247a780bb019248cc00f40bb9e123d3c02484391eb21274186818281373d3c08383071e0603b424e848f0092027c7aa804b1f561a6414181a927d6026c05d41079e9e3d7c76984a109360124aaa8f5881db10e47ac40c98c220324331800b01d30a5408840c98c223b5c5258f4f1e120324796803d0b2e588c07486190c2e4b343ab85611ebe0c1c7ad80211176558c37d8a6081d33d3c46288c710ba206c2b2853b20f600845a78f5e819300f42cb81cd1ada09f40cd82eb0282162205dc13312860f3a050c2432231022e158822880a30d24007404580322aa2020c0130f8e40ca013cf51077100660098019008209a417c89af0222009c0194041802602443c189a10e8a1d0c00c821926e6014417586fb0eae0c0c0458e3d076a00cc0888277023e0284927828d006e0104065852b084207fc20d8c7111da54ec9cb80450ac62674908404180a2024400c9373002626843c182190e861d1404583b5006638f4088811f01420a341038447249e09dc2cf83030a0202441a480130eae14ac21081ff08360104205824c81434034103408b80320c0c122801301221e0c28089a10e8a1d0c10c836d069214ac05080590172022c52d959d06523594202934f17fd022e009801901220db410c89a10e861d14181872b0142016405c87c708ba1e0c1f0941700a228dc92783a31326022a05cc2b101da0a52050c019002602443c1852b099a1f1c028872b216a0c0c1f089a10e86086401981110142196c10340a183aa0a9406a81510951014600c801300a20c0c07440518026024486040419d72295c6228f7d1ec10066009830305f226843c18ccf282e1d243a1874500324dcc02094cf1c7a0ed40ff836f022200cc08f8095086208cc21c80f91a8a054c02883b88083028405c8111008200ca05cc30300260be43c189a1133e0d2400c85010e92102c5d240a180260be4134836f014e1e0c181801913421d240838ba48083004c39580268033044c009c03902f609449b980bb02ea1b2c36687c70026006405092ff0ab2071c11e879b038a0444019836f04460d1c87d804081431b2c00c80bb002605ec12881750d8a1b3439184c9038a1804232845b0066)))) (q (q (ReplayFast.packedGroup 6 0x1d14a9981c5052a031406a80ef0e7219c404f406b8e8a01aa04fc4d11b3e4dcc1cf809e82832edc5d7843f15b904e61a4836a819f033c7b882b3055d04ce12e8032825f09dc01a412da3360bf48b040f7805e176c07b412b82f202bc6fa8d0c822f0a5c019402f967a246c0c581030f76213c3f881ed022a4af4675802f08b63402061c1ef022d000e00180c28177000c05d40e9800603a2035c00300d5047e00184688017000c00541038006040a03bc00300ed02560018094815f000c057411380060932088c00303c903de00180f6821f000c09741098006058207fc00305c903f600187d0818f000c06340fb8006103a079c00307b503c600194c881df000c13640ed80063a22073c0030f11038e0018f0c81c3000c07340d980065302069c003174d034600182328193000c10540b980062cba059c00319b902b60018c86814f000c5af40a58006056a04ec0031625024e0018ca08117000c5a8407180062c8a037c00315c901a6001813880cf000c6544065800634c2031c00316a901860018d3880bf000c5e7405980062d82029c003198900de0018d3c806b000c0884033800600ca000d0bf0dee02cc10d89b901f60684000402d847a183c6f9402b83f65002011c0031cbd00460ff868e801b0bd416540038d120034008800311ed0036006800308ce16f2008c46700560044006800308ce197422e848c80230034001846708ba004426a848c8023000c233937309a628e2006c003001a0dda007c1332265003600684670022029c1a48003005a1a0c9b9802317ae0344344845d05d6003a015c00309a9003e016868317ae12ac0958331001d008e040807f012656ac0ab401786f2497426e400f805a1a0c00740118006119c1bc802a801f0ac471a8294801b0164001c02d0d06000c14a8a5b002e003c00683490d0600b40018a5b052a0c0c22e846706da361484a83291aca052c030400d8d0600b40018a5b052a003c9b9868908ba1f342338f03021e452401a811315da2c044f181b7248e0322001c00f26e61a243e6867b08ba119c016800d22920a7c001810f079a11d4266801116023e1c25e81b70ea639c2008c229045600442b593cf0045000e34487cd0cf6003414f964f04ee11741bd9149001e4dcc1818467005a1a0c3318349000616bc26c860b00c630ec01b805f014e01941b7822904560bac029801b003a15dc9ef83830fbe02940b68b73091603cc5d69479243a31a49c687b900de0804ab180ff015a473202fc00d0d120a7c031845d22924dcc341805f1371018e3e6867b0b5e1364007845d22921a24233802d086206dc723804f1c7a390c266856b1af23ad202fc00f26e61a2422e800d229200b402f87650ed2018c21881b71c8e1162031c0631d89017e0079373001a0a7cb2782770606119c038836f0662034c1a490f511aa1c8c687400d801e4dcc18186890cf61f3422e8467005a1a0c78186af22660a2c034805f00e204241b7879b001a19dc1a38067038e075c25585811d7d01c6007834906061174233836d212a0ac49c680f080bf1a0c899805f1e0501a63448683001e4dcc8998f030606119c032805f8eca080c0984017a6e6119c08f8112801f005c00782b101d9003e22e805f001e1a2433d87cd005a1a0cb278069079a1c5c001829506f60e1c0f04069802e017c00786890cf611743e68013123e1c8c1678069014e1d341154069a292119c034937310de42fc19c8dd9298608fc0c24061837a304c5f98c2f00fe038c1a7829a802f022c00784670032017c344867b0f9a018400b80a71b1e0ac41e6870f03fe0272030c02d0d0609dc0964017802e1174344867b00be003c233801901161f34016868300c201c49b983b316d20a541bd81ff0b01018604584670032017c34487cd0cf611740168683053a0ecc757847f00c211144b689f080e300b4341819509fe052422182b11939005e00b807f08ba19ec00784670032022c3e685010a6601c427f950b08865424158934f01c24c72038c4eb0a82036200bc67b001e119c00c87cd00e214cc17684ff0fbe005cb1840718116119c00c805f0d1219ec17693730f9a00b411d83b306be068c3a98197058a245ca0a8cac80d34524233805d00e201fc01082ed083e10c4034939306bd022e00784670032017c344867b005a1a0c1a493730e2e0db41fb8281013a022c290409d8f9a00b434182b1052a0e1c4fd408b9ac2254c84a814b0651017e00c86890cf6017c9b9800f1e06270c045846701dd022e3418f030f9a00b444c87530e9e1d2c47f836d0172110a02fc00f0d121c8c64d400f8d124dcc255800f0d12022c9b9810f0692004c02f845d08ce4524765840b2b21003e34487cd0e5a1bac374808b26e6117451f8ecb0e660d24b0e805f0cf6119c0168683006e10442d68f1b0bde0d2401686830cc6003c04e93192a76113463885bb1daa1ab202fca7d0d061a242808141011600b4222867b08ba1f3407e9149147e0d5c4e7860902e2017c2218317014905c60168683088a1824158817108321d4c64e4171805a1a0c0b682948283004c59240fd8d12022c76584670709022e33d87cd0032050448f85ab0db60504723937301fa1a24218802d0d060db49e780110956022c34a414180324dcc344843108ce107c3e68e3d0e5a587437492d3053a36ba07ec68926e6) (q (ReplayFast.packedGroup 6 0x24d422d8b4281034dcc01183e5025e176c0408fa106ce00140488f9f1e2a00cc1bb8297010a1d9401e800112a20162042c3250f7e00140d981ef11b6211c408884b103a20dc3ff88e305fe05f43848f4902ba1b84198821f1e4d02061b386a90bb601e4175937307ca04bc002809106360c5c7cf8f151dfa3d242cc811d1f2a52947cd81a129a2050a03cd37300c22af41bc800480ab0fc485440238046176c02a806180fe020401e405587ca4dcc870402380660154030802327190156042829700f2048c02a809d06ca0d6404787a9042617641f292b5115222ac41087ef119e037cac5803d00fe03bc12588eb1e7101562ec812f185a06bc3e0952f256a03cc03f89350f1622a445288ab07be113c60b8867112a1fbc4678eb701f606fc06e840701de562c2048c270b2e0a6444b850300a901e6042807906920a7c1f28c9a810b07dc6884079853e0a8c15085d901b61f0c1de938d010a01e466c884b109e063c31f8399072620843f8807f049e4e5c07741238bb21f0c1de938d0a7a212c0c78d15104201fc9fd900c822f43fc830410f82120974069410b99a60a5419180a3054609740d586d2820f033c781410184420d0c16a840103a903ce03f87fa81df01fc08040e782ce05ac200879e81bf16c406740db806a20e4019405180a20102067c1d50065032663788732099030e2ad8e07127102b644e80d0814b1694721804081470c7c91d8016813f000426a409da01a0342045c06300d501b618e80a3002d019e190801680c7104c06840458bb23c52020c3050646005a01ec03d008a04ec1d78062807b019c0c8800102ae05141ee803d0246011409d85070a1a055c0008190807b00f40338190807b00040ab808f0e8e010410b8145008a04ec01e8291072e005c13188cd0331019e02283af0275018e00c8190808b018c022801704a6030c0c4806302ae032415483030baa0512022c035008a0fbc0c84045808a085a031c21700020644022c04502ae143c1cc8199075a06ec1d4801700661dec0a6834f081501161cc8199075a364c0dd403d8d6a1bec01e804500ce018c2388489013a027c052808b2bc622a4471806c814b1ad4022806700c611c437d803d0912027406d409f81b6053a04ec2eb05e20aa40d2406380ce1ef404e809f03ea02b4af1936b1c2a140c031409f808a1ad446c814e813b1bec02286b505d622a4471809d014a053c1338808813b011435a808b06c22022022c09f0089019e033813b014a01ba036c5d70e0d0116033804507522ba2022c6fb0d6a151c01e82eb0dae027406180ad1152238c022806d02de1be409b84d5098a034422880cf0a4e53ec17d40cf826e0bac56382fa81870ea40c8409d8df61ef42a386b5013a01b41a682c911ce22b405681910a1e1522056c1f52bc64c8402c406d829a0294038403d8d6a027c05683810a9622a444588e309460114238803d0a8e1bec1d4809d164d00f637d809f0a8e133c35a82eb0dae2cd40a980ad0702152c454888b094611c43de84a507a2121c047922f035a401c145806707a2023c91788ed007a1084908806d0fd63822056c6b5013e143c0c887b700b102961ae84e4813f019c35a809f00de1edc09d409f85524e3204ec4d52531019e37d80e70d6a14440f583610fc901161a682c8802f01140f9801700ce0d9404e87c308b602740228b09126a2c2a033c045013e0294056810300fe019a056c0450f86176408540a588b6005a04fc01708b601140f980f300fe019c3e187bb1962030c5854067808a005c00080671bee02b2022c1cb008a0d94216805c808b0d2400b800103fa01140e583af02b207bc05287b5085a357423981f0808b099c0e58aa9014a255c7e281f8802f011400b8b2b2719024e97f8039299d0116049812f002e027c02281c126ce22c44288e990f75011600b8045013e2af42054045808a027c08b8017011e006406f819303fa102c1cc80cf0409037e04f8017012607dc2a688b110a2045c06f94b315f9037e04f8017012607dc2a688b110a21eec0228019011e033c1b28920819f0d24a7f825d15f21e6c43d882908020a52022c09f002e024c0fb854d1162214402281590f762af400c94b30fa5027e01a80170a06143c08b80450126023c04f815916f62e545c684e50e8e01046e680ce813f005c0498391116221440fb808f013e07f428280d700d6102420988e11915027e00c8aa90552211a022c045002e024c288819b013e0ebc3e9810702ed027e1d781fc808b027c022407380e6037a04fc0170a220f72049c09d1ade005a035c527031a06dc27c88910889005e6ef8c7b012617640f4809f00d600cc3e181f30ed625ac6428213022236e400c801706e9027e0f4807b162101ae58881e91bbe01ec02e40018a56194c301809f0aae18e49fa95330f961e040e193d708b6071400c852909a203bc0a480c501aa08e40878033003213445a7874527ea54cc1569373000227242a1806b1e05000600c84d1169e54cc93786f509ae53ec20b8001101d043e8a484c704b2043a0a4c653038a18e40e180ef0529027e32986390386071404f80ef9b560a34222409f8f96194c31c87810e861d149fa953303864f5c301845b038a14a404f84171be60f8c40793d307e64dcc765409f8ca618e430187cb0f0200642a1806b07ca15ac2ac81c9038e) (ReplayFast.packedGroup 6 0x22f4026805106620db401192d9223a10a405d404d806e3a2c0104037825e01ac0199373006e3de4010803906460f940f38a1301260b8ca7f804d123a57ea035c2d300664dcc01b8f79004200e41f2801914261bbc2bc8829011e01bc05e806b17c900de01b802100720c8c00d82eb07ca038401a801905c601c488a802f2126558c13f40718066097400c937300c2001473483af2052364c3398070806f0b4c010803326e60f9400c803700df0d2c6728004806f0f9437788290e4a00d401c83230036030482c806f052a0a9c1b94021825e00d401b8021002e0244019937306de0cc41868ba9009204a473881d10d4501269b98078806f00d401b804900420c5418b805100664dcc0488c3b05d60c4440b88bd06920b0c1bb86fb00fa02bc1c5951d1096210403a92d90142084c2c18165065632d203ac1e301921572024c02126e6024461d82eb062a0c4401b8033102e22f418b834906ee012403e8ee7071602bc03a951d03b6212c0658b3302ca4a1203ec1351af63734a54407586920252024c377062a0c5c048834900664dcc030804903b6122477380af0bb23e8477e8f9f1c763e32024c095018602cc0634037a6e600840488c3b05d60c5418888152586206442e831706620db489980a10262003c01183d51c7e4b642508bed084a13ea010c035006600840248129000e02a401b8e7104ba0a5403a9238806f005c9b98359000a0c3c090402181b6033418c82eb00664dcc06f803712aa02e49b9808724a2029c03086f70042090403e8b1e81bf00cc9b98087019a029c175956306760cf411182a705a6008c03080190e361b3c00289a50202339206ec883066e10843d585f0819b033406dd3731f910336066832305d6037400d937301b61a940e940dd8646006c1759373014e021c1d98c5f25b2494440b80231d8a22f437d847c819b0b5c19182eb019a036e00d9373014e0ecc0e9849b28ba3b14ab140cd85d6060c05340c983c61d944fa40a1819208d405040c9a6e62a1a03cc07904862c5205dd3731ed608d488d40b9aac6029a024c01706020c3402440b399b65562053d373022d029612984490211025605795f3022501ce16983bf039e0e22038c08f052901ae073833b00d60f3a037c29f0646006c82c403d84a6129c1b28359069e005c01e959f1ad60e64596403d807a01843dc812f288221c41d788a911560e6401988670fde03bc082807301ba01bc2ec87fb1bda101c32093e110c60faa037c10900de01c43bd80b8810307ec29695d313cd01f624b8f8c80f3407481682351df90136019803516ce036a00ac0350072029403c94a300fa005c17d807d0122169401980e1009a499c00a86a305cd01f61f285a5086a0db40708091052a00cc12e8e6f24cd01e6a518e8b169e0102035c0950065011e59383af15b1006e2a8801b00d6008c00c80350066011c01c80e100f214cc05d808f000e028c30a8129210a4f8c0ea407980d6008c0238725007200cc01a801b0aa2023c00381ad04e62eb4266816f0215011e01980350aa2006c0478047087200dc14a406b806600d400d8551011e140409b84cd00d6497425e829f0ce60a52035c1030f8644542058b3702c6061a00dc55109aa00cc00c84cd01a203e432f89c30862031c15584bb07da09ec5d685328013175c17b4007801215440048153000e133425d8bad08aa0342004c06b000e00d4004808f015a035c0a94009800e00240a984d1096612eca5e84530aaa000436b8035011201ac6f580d7088a364c22d855f1ae60fec09c82b700361254065406b800e390c2b5806b297a378a035c431000e10cc1a8804f279e10d46f58035002e107c0a9961100d648ec46a8de1069203341b8807d271a184a03ac28d08020b842a78828800f054c003843511225084093812528f214b40fd81b4800f4dcc00b8081014e001c0488e8b191e1e0c04e4007814e02049b98035002e001c044807901c200cc05980751a3609742c340b3806a001c044802f1bba424a03cd373006a001c04480a70102005c8568ddd00f1029e9b98017007220f428a801310de02761d4802e810306b401a8017010200e40708e8b0a3600cc21b86a2810306b49b98035010220f428a8013013902060d69373006a0204003809d8112041a042c0370065020604081ad006a22cc0428bad054200ca042c33306dd02060408015010a154405184cd02de0dba042c1ad006a028c45981a703562eb4150852d09aa51e40758db50d420e32040d3eb02aa04942a8947880f31e0c00290930042045203ac20901920ffc03a82ef025901d63c68e9d05e6429a032c109065235946c2838f2129006e00281d90f59002626480650f9e01d403c8001003624740fd839b001101e63e78001297a51641fc86510afd01d603a87cf0002155c03c80099c3a116c0044079923a019203ac08d105a00ca032c45b1249017e278956a806f0a7c781402380c2020403c9373004600040198035010a0d940028377006e176407b83af0732017c3bd80b2806f4dcc0408023010a0d940028377064a01e404881ef000203fc019829705d60f944b58f9f1e2a084c032809d006e01d409e406586ca07bc1de884b0ffe2d040bf807500c902760488f9f0cee0c5c3b28fa080eb07bc1b2896b0ae201d410e85b925ae204c10f4085800203fc01e80a703e6))) (q (ReplayFast.packedGroup 6 0x20a401940318182005a016c111006500ae17581de804b00cc3bd8016800b0014638402185d63ee200ec0051d3d006e151803280270db400b400f800a42e2006c0052175002e0028f18800f001478b4001a6e6002c009800f001a00141758007025e0d2400084d506061c8c0328055027e45e4201843121f100062a8800105d6001c0158d4f1809003e002800d0026002c17589cb07a60074181801b131616ac007401d800a00344e58013025e002c1758349003a029489486d713160434747401d800a0bac4e5800103f61b5c4c58083009e1cf44f6400d80260034181802f0752002a00dc93d297a390c02788910ca215ac16083f88027003400c800b00260014030804501b1004e00680191e3a002a007c2eb1c4236b2006ca1700174dcc002800b025e005c1a4800d2266004c391836d0032003c098802f00c23c542ec805300b201a4653815f2bda1ff43c3883f065a1a44117401380260034005802309aa0004017852d2771004e0028017001a00d4019800b025e0d24009872306da0064007802f00c23c542ec810f00a603b40348295194e02ac0c088008027005c00680350066002c1bb8013013e0082009c2d304ba08540e788fc801b00d4019801703aa10d4001800504260d24122800d06da006492890bf02065474425882100250036011800d01e20ae2009c0050692091c03083c9075e0452006c0050206091c0048248801700d49b9800b000a005c006831b062a004c8998649178e03940984013801a005c14a808301560c6c18a83490066004c00c8e3d11f200b2009c033054a003400b82950096020c18a801b1046008400081ff02a10036006800b801612aa006c017001a0c5c009829501560d2401980d7003a006466f8025005b0d2c176821d01a5009638282db044a3f7a00ec29501aa035c0628033062e0ddc00e8021110603749fa83b9023e10940164021800a0d2c0718f14803b035406282bf06ee1c1400d8214801b00340028013004a032a009c435052900367888005801a02440098021003a0012010c00d011e00041758088800b00840068091086602c40479373000a029c0218c5f10321fa401a8293051e154411d83b300ae068cab18f3900fe02da010c00d012210cc058808f26e63c0c053845b0616558a00ec0390145006eab48032801b00d413b801326e6003414680c501aa006c03680a30d5200e4723801d05d6029c00f9563004600cc1758c5f102249dc0099373052e026492889071372095c10d401d8026005c01080368037003406a80d7051a09dc00e80310032006c017834901560ebc1e48076803710d4175801326e6018400d85cf1d160c8401f818324de232a01fc01326e63cfc7b58f2f01ca3db200dc06106da4dcc505937305d6004c3918321003649bc22581831e7e3dac79788d71ed900c6006801d04ee0bac011956307ca035c009937300660ddc21a80a104421c140b9800109aa22ba00ec00d003a035c00c8017061a036419c83a70752016c574401d801a005c06b83e502a60072006c01326e60034051829500720212010c005047e0082002d3730482090c002400d84ee4dcc14a800d00620bac0059563007e010400c802f014202ec2e780f4808309dc175956300160f94050403f852a002c0069373002a00fc00c8033005e09741518261001e4ee46aa852702e500fe00a82950062002c006801326e600cc12f82610d5e0ddc33b803f0d520c6c2d58049079606740738140807f005400993730642003c027802f199e0ee2018c00d06f20064017829500660974a2a401d802637fc121801c801b0a5413b801300460064006800b006609741518031002a173c070876106423e3c09b803b0bee149c05680fa8077043c176805b0ce900c69b982eb0df61abc899803b25ae2054961820326e644cc098800f09ea49b2006c023052a00cc12e82a304c200c400b8019001a09ac6aa890f011500c600b80130e46001c166402d8d9200c40164037a6e60c04002402185ea459200ec01326e60c3417a8eec801b004c187800c8027007434d802100250076010801d06a200841f8801680270074167801318e5008601084350039008601a827726e6008418a923705d60c5c00e80150122025c1088817117a00cc14a825d019e04c40249133001e1abc1f4809b194608b401f8023006e0004017403780660a8c12e9373003a00fc1bb8335006e44a407e80b509b213ac27789f6807f00749b9836d2952109c4fb4037862e4dcc00e80150122003c09880330542025c18a81ff006e0ddc16b8333073a10bc02f84ed13ed00de17586fb0d1a12a2010c033003a00549b98f030866075200ec02107ca0074010803f006e008401a80330032007404481d50072010409480d7247100fe00c801d0042022400b8039007e0fc40b483c701d100fe9b9830f003d00de28b8326803b04bc01b806b06ee00dc0108039062a013402883490ba2007410980af0716032c3e1896a803b00640108039006e0c54026805101220bac9b9801d25b200bc88e87650175007601080e1006e00d438a801900d64dcc01c80910b3e0bac18a831110321fe40268051007e0d240198061003a097408880e90156034448780af043a0d4a00ec2e91632046c00e8bc328b2066c0a3905a80d74dcc0108039006e02442cf82eb062a0c4440a92c3102e) (q (ReplayFast.packedGroup 4 0xd9451340038032001c01793730002023c002805d001a1d941d7801f00060f22002c019005e44541b28005004a002e1cc8b28800f001c000806100ba00640058d9300521bbc01b8031002d002e1b280190cea04cc0208e69075e40a2003c00100c201741b2834f26e60064047800700063fec030805d099a421401e8e68800f006433a804702660102002c36514490006048800107ca1c540028e1b000e002c00980830096009c33380108027001c0488001000a00e474580e902d23a3a005c007000a00ac003809100020f9400c80050e4e038474580e9003604cc3b0803f1f1d001e0488001000a4dcc01c8e8b002a0144065813e800b024400080e107ca005400c80070016001404180e9003604cc3b08f8f00c6149c222400b812200041f28e8b121e0016048800107ca004c07080070dba006401c8e8b002a002c046804b123a49bc41180051785002e0038137012200041f2801904ee03a40998032800f001c06b80070122000401c806707ca0064393871501d2006c08c8b1a800f0244000803900ce0054745805107ca00649b985d10692002c5e1802d0256032c003400b8122000400a8e8b007201449b98621003a2582003c0070eca002a008c2eb002100ce01d8032802f020400b404180e6005a01fc2eb017d009e1758026806f) (ReplayFast.packedGroup 2 0x1a80010006001c01180210009001e001800106b2017403080190139000e000800300462fac002c10307ca0174004800e800700640008007005e000c002805d07320ebc1e48d93165201ec0cf400580060064003802f06ca00146c9800a800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36942 : (runProg 6 (evenMask 217) (s36942,get4 s36942 0) p36942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h32 h44 h76 h82 h84 h88 h94 h96 h100 h102 h104 h106
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s36942 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3436,(R Z7027 u44 44),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4576 u100 100),Z7791,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1828,Z5360,Z1828,Z1828⟩,⟨(R u113 Z2732 113),(R Z6232 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3697,(R Z7178 u82 82),(R u20 Z161 20)⟩,⟨(R u30 Z1085 30),Z4756,(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2121,(R Z5550 u100 100),Z2121,Z2121⟩,⟨(R u88 Z2900 88),Z6558,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z3946 u106 106),Z7305,(R (R Z376 u24 24) u40 40)⟩,⟨(R u30 Z1299 30),(R (R Z4959 u76 76) u106 106),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2348,(R Z5785 u100 100),Z2348,Z2348⟩,⟨Z3086,Z6747,Z3086,Z3086⟩⟩,⟨⟨Z618,Z4254,Z7631,Z618⟩,⟨Z1490,(R Z5095 u106 106),Z1490,Z1490⟩,⟨(R u113 Z2536 113),Z6032,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3227 u94 94),Z6859,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3510,Z7056,(R u65 Z27 65)⟩,⟨Z960,Z4646,Z7837,Z960⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5404,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u102 Z2782 102),Z6282,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3746,(R Z7200 u82 82),(R u65 Z232 65)⟩,⟨(R u88 Z1158 88),(R Z4819 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2156,Z5581,Z2156,Z2156⟩,⟨(R u113 Z2955 113),Z6628,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4028,Z7375,(R u1 Z424 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4987 u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2377,(R Z5843 u106 106),Z2377,Z2377⟩,⟨Z3112,Z6770,Z3112,Z3112⟩⟩,⟨⟨(R u30 Z690 30),(R Z4332 u100 100),Z7663,(R u30 Z690 30)⟩,⟨(R u30 Z1509 30),(R Z5131 u106 106),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u113 Z2568 113),Z6094,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3256 127),Z6882,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,Z7112,(R u1 Z44 1)⟩,⟨(R u20 Z985 20),Z4688,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u102 Z1969 102),Z5446,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2811 63),Z6346,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z281,Z3813,(R Z7251 u82 82),Z281⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R Z4886 u106 106),(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2237,(R Z5637 u106 106),Z2237,Z2237⟩,⟨Z2990,(R Z6688 u44 44),Z2990,Z2990⟩⟩,⟨⟨Z478,(R (R Z4084 u76 76) u100 100),Z7432,Z478⟩,⟨Z1389,(R Z5031 u76 76),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5879,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3140 63),Z6809,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4419,Z7735,(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5175 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),Z6148,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3272 63),(R (R Z6912 u44 44) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,Z7144,(R u65 Z117 65)⟩,⟨Z1053,Z4732,Z1053,Z1053⟩,⟨(R u104 Z2064 104),(R Z5511 u100 100),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2855,(R Z6474 u44 44),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z308 15),Z3854,(R (R Z7283 u44 44) u82 82),(R u15 Z308 15)⟩,⟨Z1282,(R Z4916 u76 76),Z1282,Z1282⟩,⟨Z2316,Z5707,Z2316,Z2316⟩,⟨(R u63 Z3023 63),Z6727,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4138,Z7569,(R u15 Z519 15)⟩,⟨(R u20 Z1409 20),(R Z5055 u76 76),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2514 49),Z5984,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3189,Z6840,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z757 79),(R Z4488 u106 106),(R Z7761 u44 44),(R u79 Z757 79)⟩,⟨Z1770,Z5332,Z1770,Z1770⟩,⟨Z2684,(R Z6188 u82 82),Z2684,Z2684⟩,⟨Z3372,Z6970,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3463,Z7033,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4584 u100 100),Z7796,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R Z5378 u100 100),Z1871,Z1871⟩,⟨(R u113 Z2743 113),Z6246,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3708,(R Z7185 u82 82),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1095,Z4764,Z1095,Z1095⟩,⟨(R Z2133 u106 106),Z5564,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6572,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u88 Z382 88),Z3978,Z7333,(R u88 Z382 88)⟩,⟨Z1303,(R (R Z4969 u76 76) u100 100),Z1303,Z1303⟩,⟨Z2354,(R Z5819 u106 106),Z2354,Z2354⟩,⟨(R Z3096 u44 44),(R Z6752 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4274 u100 100),(R Z7647 u44 44),(R u79 Z646 79)⟩,⟨(R Z1494 u94 94),(R Z5105 u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2540 113),Z6042,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3234 63),(R Z6869 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3522,(R Z7063 u44 44),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R Z4656 u106 106),(R Z7845 u44 44),(R Z964 u84 84)⟩,⟨(R u102 Z1956 102),Z5411,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2790,Z6292,Z2790,Z2790⟩⟩,⟨⟨Z244,Z3760,(R (R Z7222 u44 44) u82 82),Z244⟩,⟨Z1167,Z4824,Z1167,Z1167⟩,⟨Z2203,Z5585,Z2203,Z2203⟩,⟨Z2965,Z6662,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),Z4040,(R Z7389 u44 44),(R u65 Z440 65)⟩,⟨Z1356,(R (R Z4992 u76 76) u100 100),Z1356,Z1356⟩,⟨Z2384,(R Z5849 u106 106),Z2384,Z2384⟩,⟨Z3116,Z6777,Z3116,Z3116⟩⟩,⟨⟨Z708,Z4366,Z7677,Z708⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5136,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u113 Z2573 113),(R Z6104 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3260 127),Z6889,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,Z7116,(R u65 Z65 65)⟩,⟨(R (R u20 Z992 20) u24 24),Z4700,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1989,(R (R Z5466 u100 100) u106 106),Z1989,Z1989⟩,⟨(R u63 Z2821 63),Z6412,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z285,Z3823,(R Z7255 u82 82),Z285⟩,⟨Z1254,Z4897,Z1254,Z1254⟩,⟨Z2274,(R Z5668 u100 100),Z2274,Z2274⟩,⟨Z2998,Z6706,Z2998,Z2998⟩⟩,⟨⟨Z485,(R Z4098 u76 76),Z7450,Z485⟩,⟨Z1394,(R (R Z5038 u76 76) u106 106),Z1394,Z1394⟩,⟨(R (R Z2475 u40 40) u44 44),Z5956,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3154 127),Z6815,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4444 u106 106),Z7739,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5186,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z6158,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3292 127),Z6917,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,Z7160,(R u65 Z128 65)⟩,⟨Z1064,(R Z4738 u76 76),Z1064,Z1064⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5520,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R Z2881 u24 24),Z6486,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),Z3864,(R Z7287 u82 82),(R u15 Z320 15)⟩,⟨Z1287,(R Z4920 u76 76),Z1287,Z1287⟩,⟨Z2326,(R Z5765 u100 100),Z2326,Z2326⟩,⟨(R u127 Z3045 127),(R Z6731 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4152 u100 100),Z7588,(R u79 Z551 79)⟩,⟨(R u32 Z1413 32),(R Z5078 u100 100),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2524 49),Z5998,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u30 Z3197 30),Z6845,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4500,Z7766,(R u32 (R u15 Z761 15) 32)⟩,⟨Z1789,Z5337,Z1789,Z1789⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6202 u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3378,Z6978,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R Z7041 u82 82),(R u65 Z19 65)⟩,⟨Z889,(R Z4624 u106 106),(R Z7811 u44 44),Z889⟩,⟨(R Z1896 u38 38),(R Z5390 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2753,Z6258,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z200 1),Z3719,(R Z7190 u82 82),(R u1 Z200 1)⟩,⟨Z1112,Z4795,Z1112,Z1112⟩,⟨Z2142,(R Z5568 u106 106),Z2142,Z2142⟩,⟨(R u49 Z2921 49),Z6596,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u88 Z393 88),Z4004,Z7341,(R u88 Z393 88)⟩,⟨(R u30 Z1307 30),(R Z4975 u76 76),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2361,Z5828,Z2361,Z2361⟩,⟨Z3101,(R (R Z6759 u44 44) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z657 79),Z4290,Z7651,(R u79 Z657 79)⟩,⟨Z1499,Z5112,Z1499,Z1499⟩,⟨(R u49 Z2544 49),Z6064,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3248 127),Z6873,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,Z7070,(R u1 Z36 1)⟩,⟨Z969,(R Z4662 u106 106),Z7850,Z969⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5415,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u102 Z2795 102),Z6318,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z268,Z3764,(R Z7228 u82 82),Z268⟩,⟨(R u88 Z1212 88),Z4848,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R Z2214 u44 44),Z5596,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2977,Z6672,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z449 65),(R Z4052 u76 76),Z7394,(R u65 Z449 65)⟩,⟨Z1369,(R Z5001 u76 76),Z1369,Z1369⟩,⟨(R u102 Z2394 102),Z5860,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3120,Z6784,Z3120,Z3120⟩⟩,⟨⟨Z719,(R Z4384 u100 100),(R Z7681 u44 44),Z719⟩,⟨(R u30 Z1519 30),(R Z5152 u100 100),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u49 Z2595 49),Z6112,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3264,Z6897,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3619,(R Z7132 u44 44),(R Z87 u82 82)⟩,⟨Z1023,Z4712,Z1023,Z1023⟩,⟨(R u104 Z2004 104),Z5487,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2837 127),Z6434,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z290,Z3830,(R Z7263 u82 82),Z290⟩,⟨Z1260,Z4903,Z1260,Z1260⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z5690 u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3009,(R Z6714 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4110 u76 76),(R Z7463 u44 44),(R (R Z507 u76 76) u106 106)⟩,⟨(R u32 Z1400 32),(R Z5044 u76 76),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u104 Z2491 104),(R Z5964 u82 82),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3165 127),Z6820,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4464,Z7746,(R u79 Z748 79)⟩,⟨Z1712,Z5191,Z1712,Z1712⟩,⟨Z2647,Z6168,Z2647,Z2647⟩,⟨(R Z3316 u96 96),Z6929,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨Z141,Z3666,(R Z7165 u44 44),Z141⟩,⟨Z1072,(R Z4745 u76 76),Z1072,Z1072⟩,⟨Z2083,Z5529,Z2083,Z2083⟩,⟨(R (R Z2885 u24 24) u40 40),Z6538,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3874,(R Z7291 u82 82),(R u79 Z335 79)⟩,⟨Z1291,(R Z4944 u76 76),Z1291,Z1291⟩,⟨Z2330,(R (R Z5771 u100 100) u106 106),Z2330,Z2330⟩,⟨(R u127 Z3056 127),Z6738,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4164 u106 106),Z7596,(R Z562 u76 76)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5083,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2528 113),(R Z6012 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3211,Z6850,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z765 15),Z4508,(R Z7782 u44 44),(R u15 Z765 15)⟩,⟨Z1811,(R Z5342 u100 100),Z1811,Z1811⟩,⟨(R u49 Z2701 49),(R (R Z6214 u44 44) u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3397,(R Z6996 u44 44),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R (R Z7048 u44 44) u82 82),(R u65 Z23 65)⟩,⟨Z934,Z4638,Z7817,Z934⟩,⟨(R u102 Z1906 102),(R Z5398 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2777 u38 38),Z6272,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3738,(R Z7196 u82 82),(R u65 Z221 65)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z4806 u106 106),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2146,Z5576,Z2146,Z2146⟩,⟨(R u113 Z2946 113),Z6616,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4020,Z7359,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1324,(R Z4979 u76 76),Z1324,Z1324⟩,⟨(R Z2372 u38 38),(R Z5838 u106 106),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3108,(R Z6763 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z669,Z4310,Z7658,Z669⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5125,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u49 Z2548 49),(R Z6082 u44 44),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3252 127),(R Z6877 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3557,Z7106,(R u1 Z40 1)⟩,⟨(R u20 Z978 20),(R Z4672 u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5424 u106 106),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u102 Z2799 102),Z6334,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3794,(R Z7235 u82 82),(R Z272 u38 38)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R Z4866 u100 100),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2223,(R Z5614 u100 100),Z2223,Z2223⟩,⟨Z2986,(R Z6680 u44 44),Z2986,Z2986⟩⟩,⟨⟨Z466,(R Z4070 u76 76),Z7422,Z466⟩,⟨Z1376,(R (R Z5018 u76 76) u100 100),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5869,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3124,Z6790,Z3124,Z3124⟩⟩,⟨⟨(R Z723 u94 94),Z4402,Z7685,(R Z723 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5156 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2607 49),Z6130,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6904 u82 82),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3635,Z7139,(R u1 Z103 1)⟩,⟨Z1046,Z4722,Z1046,Z1046⟩,⟨Z2029,(R Z5492 u106 106),Z2029,Z2029⟩,⟨(R u127 Z2847 127),Z6448,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z294,Z3845,(R Z7270 u82 82),Z294⟩,⟨Z1267,(R Z4908 u76 76),Z1267,Z1267⟩,⟨Z2300,Z5703,Z2300,Z2300⟩,⟨(R Z3015 u106 106),Z6721,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4120 u76 76),(R Z7481 u44 44),(R (R Z511 u76 76) u106 106)⟩,⟨(R u32 (R u20 Z1405 20) 32),(R Z5051 u76 76),(R u32 (R u20 Z1405 20) 32),(R u32 (R u20 Z1405 20) 32)⟩,⟨Z2503,Z5972,Z2503,Z2503⟩,⟨Z3183,Z6825,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z752 79),(R Z4476 u100 100),Z7756,(R u79 Z752 79)⟩,⟨(R Z1737 u38 38),(R Z5320 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u20 Z2666 20),(R Z6176 u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3322,Z6936,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3683,Z7171,(R u20 Z155 20)⟩,⟨(R u30 Z1081 30),(R Z4749 u76 76),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2096,(R (R Z5544 u100 100) u106 106),Z2096,Z2096⟩,⟨(R u88 Z2892 88),(R Z6550 u44 44),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3883,Z7299,(R u79 Z346 79)⟩,⟨(R u30 Z1295 30),(R Z4950 u76 76),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2343,(R Z5779 u100 100),Z2343,Z2343⟩,⟨(R u127 Z3063 127),(R Z6743 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4182,(R Z7618 u44 44),(R Z588 u44 44)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5087,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2532 113),Z6024,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3220,Z6854,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z786 79),(R Z4560 u100 100),(R Z7787 u44 44),(R u79 Z786 79)⟩,⟨(R Z1815 u100 100),Z5355,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2719 49),(R Z6222 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3418,Z7007,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,(R Z7028 u44 44),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4578 u100 100),Z7793,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1834,Z5361,Z1834,Z1834⟩,⟨(R u113 Z2733 113),Z6234,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3701,(R Z7180 u82 82),(R (R Z188 u76 76) u84 84)⟩,⟨Z1086,(R Z4758 u100 100),Z1086,Z1086⟩,⟨Z2122,(R Z5559 u106 106),Z2122,Z2122⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6562,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3970,Z7324,(R (R Z377 u24 24) u40 40)⟩,⟨(R u30 Z1300 30),(R Z4965 u76 76),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2349,(R Z5786 u100 100),Z2349,Z2349⟩,⟨(R Z3092 u44 44),(R Z6748 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4264,Z7632,(R u15 Z622 15)⟩,⟨Z1491,Z5101,Z1491,Z1491⟩,⟨(R u113 Z2537 113),(R Z6034 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3228 u94 94),Z6860,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3512,Z7058,(R u65 Z28 65)⟩,⟨Z961,Z4648,Z7839,Z961⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5405,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u102 Z2787 102),Z6286,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3756,(R Z7215 u82 82),(R u65 Z237 65)⟩,⟨(R u88 Z1159 88),Z4820,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2159 u44 44),Z5582,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2956 113),(R Z6654 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4032,Z7385,(R u1 Z426 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4988 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2378,(R Z5844 u106 106),Z2378,Z2378⟩,⟨Z3113,(R Z6774 u44 44),Z3113,Z3113⟩⟩,⟨⟨(R u30 Z691 30),(R Z4344 u106 106),Z7664,(R u30 Z691 30)⟩,⟨(R u30 Z1510 30),Z5133,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2569 113),Z6098,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3257 127),Z6883,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3598,(R Z7113 u44 44),(R u1 Z45 1)⟩,⟨(R u20 Z986 20),Z4692,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u102 Z1970 102),(R Z5447 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2814 63),Z6402,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3814,(R (R Z7252 u44 44) u82 82),(R u102 Z282 102)⟩,⟨Z1235,(R Z4888 u106 106),Z1235,Z1235⟩,⟨Z2238,Z5649,Z2238,Z2238⟩,⟨Z2991,Z6690,Z2991,Z2991⟩⟩,⟨⟨Z480,(R Z4090 u76 76),Z7444,Z480⟩,⟨Z1390,(R Z5034 u76 76),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5935 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3151 127),Z6812,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4422,(R Z7736 u44 44),(R (R u15 Z741 15) u31 31)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5177 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6150 u44 44),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6913 u82 82),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R Z7147 u44 44),(R u65 Z118 65)⟩,⟨Z1057,(R Z4733 u76 76),Z1057,Z1057⟩,⟨(R u104 Z2065 104),(R Z5514 u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2859,(R Z6475 u44 44),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z309 15),Z3860,(R (R Z7284 u44 44) u82 82),(R u15 Z309 15)⟩,⟨Z1283,(R Z4917 u76 76),Z1283,Z1283⟩,⟨Z2318,(R (R Z5761 u100 100) u106 106),Z2318,Z2318⟩,⟨(R u63 Z3024 63),Z6728,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4142,(R Z7573 u44 44),(R u15 Z525 15)⟩,⟨Z1410,Z5074,Z1410,Z1410⟩,⟨(R u49 Z2518 49),Z5990,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3194,Z6842,Z3194,Z3194⟩⟩,⟨⟨Z758,Z4490,(R Z7762 u44 44),Z758⟩,⟨Z1771,(R Z5333 u106 106),Z1771,Z1771⟩,⟨(R Z2694 u100 100),(R Z6194 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3373,Z6972,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3464,Z7034,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4587 u100 100),Z7804,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1885,(R Z5379 u100 100),Z1885,Z1885⟩,⟨(R u113 Z2744 113),Z6248,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3710,(R Z7186 u82 82),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u30 Z1096 30),Z4767,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R Z2134 u106 106),Z5565,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6580,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3980,(R Z7338 u44 44),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1304,(R Z4971 u76 76),Z1304,Z1304⟩,⟨Z2355,(R Z5820 u106 106),Z2355,Z2355⟩,⟨(R Z3097 u44 44),(R Z6754 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4276 u100 100),Z7648,(R u79 Z647 79)⟩,⟨(R Z1495 u94 94),(R Z5108 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2541,Z6050,Z2541,Z2541⟩,⟨(R u63 Z3238 63),Z6870,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,Z7064,(R u65 Z32 65)⟩,⟨(R Z965 u84 84),(R Z4657 u106 106),(R Z7846 u44 44),(R Z965 u84 84)⟩,⟨(R u102 Z1958 102),Z5412,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2791 102),Z6302,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z247,Z3761,(R Z7223 u82 82),Z247⟩,⟨Z1168,Z4825,Z1168,Z1168⟩,⟨Z2204,Z5586,Z2204,Z2204⟩,⟨Z2966,Z6666,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z441 65),Z4042,(R Z7391 u44 44),(R u65 Z441 65)⟩,⟨(R Z1362 u31 31),(R (R Z4995 u76 76) u106 106),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u102 Z2388 102),(R Z5850 u106 106),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3117,Z6778,Z3117,Z3117⟩⟩,⟨⟨Z710,Z4368,(R Z7678 u44 44),Z710⟩,⟨(R u32 (R u30 Z1514 30) 32),Z5137,(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u113 Z2575 113),Z6106,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3261 127),Z6891,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,Z7117,(R u65 Z66 65)⟩,⟨(R (R u20 Z993 20) u24 24),Z4704,(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨(R Z1999 u40 40),(R Z5469 u100 100),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2823 63),Z6420,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z287,Z3826,(R Z7256 u82 82),Z287⟩,⟨Z1256,Z4899,Z1256,Z1256⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5669 u100 100),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3002,Z6710,Z3002,Z3002⟩⟩,⟨⟨Z491,(R Z4100 u76 76),Z7451,Z491⟩,⟨(R u32 Z1395 32),(R (R Z5039 u76 76) u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2477 u44 44),Z5958,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3162 127),Z6816,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4452,Z7740,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5187,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z6162,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3293 127),Z6919,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3660,Z7162,(R u65 Z129 65)⟩,⟨Z1065,(R Z4739 u76 76),Z1065,Z1065⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5522 u100 100),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6488,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z328 79),Z3866,(R Z7288 u82 82),(R u79 Z328 79)⟩,⟨Z1288,(R Z4938 u76 76),Z1288,Z1288⟩,⟨Z2327,(R Z5767 u100 100),Z2327,Z2327⟩,⟨(R u127 Z3049 127),Z6732,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4158,(R Z7592 u44 44),(R u79 Z555 79)⟩,⟨(R u20 Z1414 20),Z5080,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2525 113),Z6000,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3198,Z6846,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z762 15),Z4502,Z7767,(R u15 Z762 15)⟩,⟨Z1791,Z5338,Z1791,Z1791⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6204 u82 82),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3380,Z6979,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R Z7043 u82 82),(R u65 Z20 65)⟩,⟨Z917,Z4628,Z7814,Z917⟩,⟨(R u102 Z1899 102),Z5393,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2768,Z6262,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z201 1),Z3722,(R Z7192 u82 82),(R u1 Z201 1)⟩,⟨(R u88 Z1118 88),Z4796,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2143,(R Z5569 u106 106),Z2143,Z2143⟩,⟨(R u49 Z2932 49),Z6608,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4010 u100 100),Z7342,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1308,(R Z4976 u76 76),Z1308,Z1308⟩,⟨Z2364,Z5831,Z2364,Z2364⟩,⟨Z3105,(R Z6760 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z658 79),Z4294,(R Z7655 u44 44),(R u79 Z658 79)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5113,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u49 Z2545 49),Z6070,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3249 127),(R Z6874 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,Z7098,(R u1 Z37 1)⟩,⟨(R u20 Z972 20),(R Z4664 u106 106),Z7851,(R u20 Z972 20)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5416,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u102 Z2796 102),Z6326,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3765,(R Z7229 u82 82),(R Z269 u38 38)⟩,⟨(R u88 Z1218 88),(R (R Z4861 u100 100) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2217,Z5597,Z2217,Z2217⟩,⟨Z2979,(R Z6674 u44 44),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z450 65),(R Z4058 u76 76),Z7395,(R u65 Z450 65)⟩,⟨Z1370,(R (R (R Z5014 u76 76) u100 100) u106 106),Z1370,Z1370⟩,⟨(R Z2397 u106 106),Z5863,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3121,Z6785,Z3121,Z3121⟩⟩,⟨⟨(R Z720 u94 94),(R Z4394 u106 106),Z7682,(R Z720 u94 94)⟩,⟨(R u30 Z1520 30),(R Z5153 u100 100),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u49 Z2596 49),Z6118,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3265 63),Z6898,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z7133,Z88⟩,⟨Z1025,Z4716,Z1025,Z1025⟩,⟨(R u104 Z2009 104),(R Z5488 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2840 127),Z6438,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3831,(R Z7264 u82 82),(R u102 Z291 102)⟩,⟨Z1262,(R Z4905 u76 76),Z1262,Z1262⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5692 u106 106),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R Z3012 u106 106),Z6715,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4112 u76 76),Z7465,(R (R Z508 u76 76) u106 106)⟩,⟨(R u32 Z1401 32),(R Z5047 u76 76),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2493,Z5966,Z2493,Z2493⟩,⟨(R u127 Z3166 127),Z6821,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4466,Z7747,(R u79 Z749 79)⟩,⟨(R Z1733 u38 38),Z5192,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u20 Z2663 20),(R Z6170 u82 82),(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨Z3317,Z6930,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3668,(R Z7166 u44 44),(R u20 Z147 20)⟩,⟨Z1074,(R Z4746 u76 76),Z1074,Z1074⟩,⟨Z2084,Z5530,Z2084,Z2084⟩,⟨Z2886,Z6540,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z340 79),Z3875,(R Z7292 u82 82),(R u79 Z340 79)⟩,⟨Z1292,(R (R Z4945 u76 76) u106 106),Z1292,Z1292⟩,⟨Z2338,(R (R Z5772 u100 100) u106 106),Z2338,Z2338⟩,⟨(R u127 Z3057 127),Z6739,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z579,Z4170,(R Z7600 u44 44),Z579⟩,⟨(R (R Z1443 u76 76) u96 96),Z5084,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2529 113),Z6014,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3214,(R Z6851 u44 44),Z3214,Z3214⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4510,Z7783,(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1812 u100 100),Z5348,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2706 49),(R (R Z6216 u44 44) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3399,Z6998,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R Z7049 u82 82),(R u65 Z24 65)⟩,⟨Z935,Z4640,(R Z7833 u44 44),Z935⟩,⟨Z1912,(R Z5399 u106 106),Z1912,Z1912⟩,⟨(R Z2778 u38 38),(R Z6274 u44 44),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3739,(R (R Z7197 u44 44) u82 82),(R u65 Z225 65)⟩,⟨(R (R Z1153 u24 24) u31 31),Z4813,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2153,Z5577,Z2153,Z2153⟩,⟨(R u113 Z2947 113),Z6618,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,(R Z4022 u106 106),Z7360,Z406⟩,⟨Z1330,(R (R Z4981 u76 76) u100 100),Z1330,Z1330⟩,⟨(R Z2373 u38 38),(R Z5839 u106 106),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3109,Z6764,Z3109,Z3109⟩⟩,⟨⟨Z671,Z4312,Z7659,Z671⟩,⟨(R u30 Z1506 30),Z5126,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u49 Z2549 49),(R Z6084 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3253 127),Z6878,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3559,Z7108,(R u1 Z41 1)⟩,⟨(R u20 Z979 20),Z4676,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5430,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2801,Z6338,Z2801,Z2801⟩⟩,⟨⟨(R Z273 u38 38),Z3799,(R Z7236 u82 82),(R Z273 u38 38)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z4867 u100 100),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2224,(R Z5616 u100 100),Z2224,Z2224⟩,⟨Z2987,(R Z6682 u44 44),Z2987,Z2987⟩⟩,⟨⟨Z471,(R Z4072 u76 76),Z7426,Z471⟩,⟨Z1381,(R (R Z5019 u76 76) u100 100),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5870,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3127 63),Z6791,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4408,Z7686,(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5166,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z6132,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3269 63),(R Z6905 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,(R Z7140 u44 44),(R u1 Z104 1)⟩,⟨Z1048,Z4724,Z1048,Z1048⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5493 u106 106),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2849 127),Z6454,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z300,Z3847,(R (R Z7278 u44 44) u82 82),Z300⟩,⟨Z1268,(R Z4909 u76 76),Z1268,Z1268⟩,⟨Z2301,Z5704,Z2301,Z2301⟩,⟨(R Z3016 u106 106),Z6722,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z512,Z4126,Z7484,Z512⟩,⟨(R u32 Z1406 32),(R Z5052 u76 76),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u49 Z2510 49),Z5978,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3185,Z6826,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z753 79),Z4482,Z7758,(R u79 Z753 79)⟩,⟨(R u102 Z1757 102),Z5327,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u20 Z2667 20),(R Z6182 u82 82),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3324,Z6937,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3684,(R Z7173 u82 82),(R u20 Z158 20)⟩,⟨Z1082,(R Z4750 u76 76),Z1082,Z1082⟩,⟨Z2104,(R Z5547 u100 100),Z2104,Z2104⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6552 u44 44),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z349,Z3885,Z7301,Z349⟩,⟨Z1296,(R Z4951 u76 76),Z1296,Z1296⟩,⟨Z2344,(R Z5782 u100 100),Z2344,Z2344⟩,⟨Z3071,Z6744,Z3071,Z3071⟩⟩,⟨⟨(R Z589 u44 44),Z4184,Z7619,(R Z589 u44 44)⟩,⟨Z1447,Z5088,Z1447,Z1447⟩,⟨(R u113 Z2533 113),Z6026,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3224,Z6855,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4564 u100 100) u106 106),(R Z7788 u44 44),(R u79 Z788 79)⟩,⟨Z1817,(R Z5356 u106 106),Z1817,Z1817⟩,⟨Z2724,(R Z6226 u82 82),Z2724,Z2724⟩,⟨Z3420,(R Z7022 u44 44),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3439,(R Z7029 u44 44),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4580 u100 100),Z7794,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5362,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2738 113),Z6236,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3703,(R (R Z7183 u44 44) u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨(R u30 Z1093 30),(R Z4761 u106 106),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2130 u106 106),Z5562,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u104 Z2902 104),Z6566,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z3974 u76 76),Z7328,(R (R Z378 u24 24) u40 40)⟩,⟨(R u30 Z1301 30),(R Z4966 u76 76),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2351,(R Z5787 u100 100),Z2351,Z2351⟩,⟨(R Z3094 u44 44),(R Z6749 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),Z4266,Z7643,(R u15 Z634 15)⟩,⟨Z1492,Z5102,Z1492,Z1492⟩,⟨(R u113 Z2538 113),(R Z6036 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R Z3229 u94 94),Z6861,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,Z7060,(R u65 Z29 65)⟩,⟨Z962,(R Z4652 u106 106),Z7841,Z962⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5408,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2788,Z6288,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z238 65),Z3758,(R Z7217 u82 82),(R u65 Z238 65)⟩,⟨(R u88 Z1161 88),Z4822,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2162 u44 44),Z5583,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2958 113),(R Z6656 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4036,Z7387,(R u65 Z434 65)⟩,⟨Z1341,(R Z4989 u76 76),Z1341,Z1341⟩,⟨(R u102 Z2382 102),(R Z5846 u106 106),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3114,Z6775,Z3114,Z3114⟩⟩,⟨⟨Z702,Z4356,(R Z7673 u44 44),Z702⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5134,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u113 Z2570 113),Z6100,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3258 127),(R Z6884 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3602,Z7114,(R u65 Z62 65)⟩,⟨(R u20 Z990 20),Z4694,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u102 Z1975 102),Z5452,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z2815 63),Z6404,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z283 102),Z3816,(R Z7253 u82 82),(R u102 Z283 102)⟩,⟨Z1242,Z4892,Z1242,Z1242⟩,⟨Z2240,Z5651,Z2240,Z2240⟩,⟨Z2992,Z6698,Z2992,Z2992⟩⟩,⟨⟨Z483,(R Z4092 u76 76),(R Z7448 u44 44),Z483⟩,⟨Z1392,(R (R Z5036 u76 76) u106 106),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5943,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3152 127),(R Z6813 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4432 u100 100),Z7737,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5183,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6152 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6914 u82 82),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3652,(R Z7158 u44 44),(R u65 Z126 65)⟩,⟨Z1058,(R Z4735 u76 76),Z1058,Z1058⟩,⟨(R u104 Z2066 104),Z5517,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2870,(R Z6476 u44 44),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z315 15),Z3861,(R (R Z7285 u44 44) u82 82),(R u15 Z315 15)⟩,⟨Z1285,(R Z4918 u76 76),Z1285,Z1285⟩,⟨Z2319,(R Z5763 u100 100),Z2319,Z2319⟩,⟨(R u63 Z3025 63),Z6729,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4144,Z7575,(R u15 Z531 15)⟩,⟨(R u32 (R u20 Z1411 20) 32),Z5075,(R u32 (R u20 Z1411 20) 32),(R u32 (R u20 Z1411 20) 32)⟩,⟨(R u49 Z2520 49),Z5992,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u30 Z3195 30),(R Z6843 u44 44),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u15 Z759 15),Z4494,Z7763,(R u15 Z759 15)⟩,⟨Z1783,Z5334,Z1783,Z1783⟩,⟨(R Z2695 u84 84),(R Z6196 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3375,Z6973,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3465,(R Z7037 u82 82),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4588 u100 100),(R Z7808 u44 44),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1886,(R Z5380 u100 100),Z1886,Z1886⟩,⟨(R u113 Z2745 113),Z6254,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3716,(R Z7187 u82 82),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u88 Z1105 88),Z4785,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2135,(R Z5566 u106 106),Z2135,Z2135⟩,⟨Z2912,(R Z6584 u44 44),Z2912,Z2912⟩⟩,⟨⟨(R u88 Z391 88),Z4000,Z7339,(R u88 Z391 88)⟩,⟨(R u30 Z1305 30),(R (R Z4972 u76 76) u106 106),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2358,(R Z5822 u106 106),Z2358,Z2358⟩,⟨Z3099,(R Z6755 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z648 79),Z4282,Z7649,(R u79 Z648 79)⟩,⟨(R Z1496 u94 94),Z5110,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2542 49),Z6054,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3241 63),Z6871,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,Z7065,(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R Z4658 u106 106),(R Z7847 u44 44),(R Z966 u84 84)⟩,⟨(R u102 Z1959 102),Z5413,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2793 102),Z6310,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z249,Z3762,(R Z7224 u82 82),Z249⟩,⟨Z1181,Z4836,Z1181,Z1181⟩,⟨(R Z2210 u44 44),(R Z5588 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2972,Z6668,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z446 65),Z4044,Z7392,(R u65 Z446 65)⟩,⟨(R Z1364 u31 31),(R Z4998 u76 76),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u102 Z2389 102),(R Z5851 u106 106),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3118,Z6781,Z3118,Z3118⟩⟩,⟨⟨Z715,Z4374,(R Z7679 u44 44),Z715⟩,⟨(R u32 (R u30 Z1515 30) 32),(R (R Z5150 u100 100) u106 106),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R Z2593 u82 82),Z6108,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3262 127),Z6895,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,Z7128,(R u65 Z68 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z4706,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z2001 u40 40),(R Z5481 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2826 63),(R Z6430 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3828,(R (R Z7260 u44 44) u82 82),(R u102 Z288 102)⟩,⟨Z1257,Z4900,Z1257,Z1257⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z5671 u100 100),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3004,Z6712,Z3004,Z3004⟩⟩,⟨⟨Z502,(R Z4104 u76 76),Z7458,Z502⟩,⟨Z1398,(R (R Z5040 u76 76) u106 106),Z1398,Z1398⟩,⟨(R Z2478 u40 40),Z5960,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3163 127),Z6817,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4456,(R Z7743 u44 44),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5189,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z6164,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3295 127),Z6920,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,(R Z7163 u44 44),(R u65 Z130 65)⟩,⟨Z1070,(R (R Z4741 u76 76) u100 100),Z1070,Z1070⟩,⟨(R u104 Z2076 104),(R Z5525 u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6490,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z3868,(R Z7289 u82 82),(R u79 Z331 79)⟩,⟨(R u30 Z1289 30),(R Z4939 u76 76),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2328,(R (R Z5769 u100 100) u106 106),Z2328,Z2328⟩,⟨(R u127 Z3050 127),Z6735,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4160,Z7593,(R u79 Z556 79)⟩,⟨Z1424,(R Z5081 u106 106),Z1424,Z1424⟩,⟨(R u113 Z2526 113),Z6006,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3208,Z6847,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z763 15),Z4504,Z7768,(R u15 Z763 15)⟩,⟨Z1808,Z5339,Z1808,Z1808⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6210 u82 82),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3392,Z6980,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R Z7044 u82 82),(R u65 Z21 65)⟩,⟨(R u20 Z922 20),Z4632,Z7815,(R u20 Z922 20)⟩,⟨(R u102 Z1901 102),Z5394,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2775,Z6264,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z207 1),Z3733,(R Z7193 u82 82),(R u1 Z207 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z4797,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2144,(R Z5570 u106 106),Z2144,Z2144⟩,⟨(R u113 Z2940 113),(R Z6610 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4012 u100 100),Z7356,(R u88 Z396 88)⟩,⟨Z1317,(R Z4977 u76 76),Z1317,Z1317⟩,⟨Z2367,Z5833,Z2367,Z2367⟩,⟨Z3106,(R Z6761 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z659 79),Z4298,Z7656,(R u79 Z659 79)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5114,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u49 Z2546 49),Z6078,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3250 127),(R Z6875 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3543,(R Z7102 u44 44),(R u1 Z38 1)⟩,⟨(R u20 Z973 20),(R Z4668 u106 106),Z7852,(R u20 Z973 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5418,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2797,Z6328,Z2797,Z2797⟩⟩,⟨⟨(R Z270 u38 38),Z3773,(R (R Z7233 u44 44) u82 82),(R Z270 u38 38)⟩,⟨(R u88 Z1224 88),(R Z4864 u100 100),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2218,(R (R Z5610 u100 100) u106 106),Z2218,Z2218⟩,⟨Z2981,(R Z6676 u44 44),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z452 65),(R Z4060 u76 76),Z7396,(R u65 Z452 65)⟩,⟨Z1371,(R (R Z5015 u76 76) u100 100),Z1371,Z1371⟩,⟨Z2401,Z5865,Z2401,Z2401⟩,⟨Z3122,(R Z6788 u44 44),Z3122,Z3122⟩⟩,⟨⟨(R Z721 u94 94),(R Z4396 u106 106),Z7683,(R Z721 u94 94)⟩,⟨(R u30 Z1525 30),(R Z5154 u100 100),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u49 Z2597 49),Z6120,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3266 63),(R Z6901 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,Z7134,(R u1 Z91 1)⟩,⟨Z1044,Z4718,Z1044,Z1044⟩,⟨(R u104 Z2010 104),(R Z5490 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2841 127),Z6444,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z292 102),Z3832,(R (R Z7267 u44 44) u82 82),(R u102 Z292 102)⟩,⟨Z1264,(R Z4906 u76 76),Z1264,Z1264⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z5698,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3013,Z6716,Z3013,Z3013⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4114 u76 76),(R Z7479 u44 44),(R (R Z509 u76 76) u106 106)⟩,⟨(R u20 Z1403 20),(R Z5048 u76 76),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u104 Z2497 104),Z5968,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3175,Z6823,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z750 79),Z4468,(R Z7754 u44 44),(R u79 Z750 79)⟩,⟨(R Z1735 u38 38),Z5315,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2664,(R Z6172 u82 82),Z2664,Z2664⟩,⟨Z3318,Z6931,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z148,Z3670,Z7167,Z148⟩,⟨Z1075,(R Z4747 u76 76),Z1075,Z1075⟩,⟨Z2089,Z5531,Z2089,Z2089⟩,⟨(R u88 Z2889 88),Z6546,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z341 79),Z3880,Z7294,(R u79 Z341 79)⟩,⟨(R u30 Z1293 30),(R Z4948 u76 76),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2340,(R (R Z5773 u100 100) u106 106),Z2340,Z2340⟩,⟨(R u127 Z3061 127),Z6740,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z586,Z4174,Z7602,Z586⟩,⟨(R (R Z1444 u76 76) u84 84),Z5085,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2530 113),Z6018,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3215,Z6852,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z767 15),Z4512,Z7784,(R u15 Z767 15)⟩,⟨(R Z1813 u100 100),Z5349,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2707 49),(R Z6218 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3412,Z6999,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R Z7050 u82 82),(R u65 Z25 65)⟩,⟨Z937,Z4642,(R Z7835 u44 44),Z937⟩,⟨Z1923,(R Z5400 u106 106),Z1923,Z1923⟩,⟨(R Z2779 u38 38),(R Z6276 u44 44),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3741,(R Z7198 u82 82),(R u65 Z226 65)⟩,⟨(R (R Z1154 u24 24) u31 31),Z4814,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2154,Z5579,Z2154,Z2154⟩,⟨(R u113 Z2952 113),Z6624,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4024 u106 106),Z7361,(R u1 Z414 1)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4983 u76 76),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2374 u38 38),(R Z5840 u106 106),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3110,Z6767,Z3110,Z3110⟩⟩,⟨⟨(R u30 Z688 30),Z4320,Z7661,(R u30 Z688 30)⟩,⟨(R u30 Z1507 30),(R Z5128 u100 100),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u49 Z2550 49),Z6086,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3254 127),Z6880,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,Z7109,(R u1 Z42 1)⟩,⟨(R u20 Z980 20),Z4680,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u102 Z1967 102),(R Z5436 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2806,Z6342,Z2806,Z2806⟩⟩,⟨⟨Z275,Z3808,(R Z7237 u82 82),Z275⟩,⟨(R (R u88 Z1232 88) u96 96),(R Z4884 u106 106),(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2230,(R Z5634 u106 106),Z2230,Z2230⟩,⟨Z2988,(R Z6684 u44 44),Z2988,Z2988⟩⟩,⟨⟨Z472,(R Z4076 u76 76),(R Z7429 u44 44),Z472⟩,⟨Z1382,(R (R Z5020 u76 76) u100 100),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5872,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3128 63),Z6806,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4412,Z7687,(R u15 Z728 15)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),(R Z5173 u106 106),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u113 Z2621 113),Z6136,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3270 63),(R Z6907 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,Z7141,(R u65 Z115 65)⟩,⟨Z1051,Z4726,Z1051,Z1051⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5505,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2850 127),Z6456,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3848,(R Z7279 u82 82),(R u15 Z302 15)⟩,⟨Z1273,(R (R Z4911 u76 76) u100 100),Z1273,Z1273⟩,⟨Z2303,Z5705,Z2303,Z2303⟩,⟨(R Z3017 u106 106),Z6725,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z517 15),Z4130,Z7486,(R u15 Z517 15)⟩,⟨(R u32 Z1407 32),(R Z5053 u76 76),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u49 Z2511 49),Z5980,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u30 Z3186 30),Z6827,(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨(R u79 Z754 79),Z4484,(R Z7759 u44 44),(R u79 Z754 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5328,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2668,(R Z6184 u82 82),Z2668,Z2668⟩,⟨Z3325,(R Z6941 u44 44),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z159,Z3686,(R Z7175 u82 82),Z159⟩,⟨Z1083,Z4752,Z1083,Z1083⟩,⟨Z2107,(R Z5548 u100 100),Z2107,Z2107⟩,⟨(R u104 Z2897 104),Z6554,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z353,Z3886,Z7303,Z353⟩,⟨Z1297,(R Z4952 u76 76),Z1297,Z1297⟩,⟨Z2345,(R Z5783 u100 100),Z2345,Z2345⟩,⟨Z3073,Z6745,Z3073,Z3073⟩⟩,⟨⟨(R Z590 u44 44),Z4186,(R Z7626 u44 44),(R Z590 u44 44)⟩,⟨(R u30 Z1452 30),Z5090,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2534 113),Z6028,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3225 u94 94),Z6857,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4568 u100 100),(R Z7789 u44 44),(R u79 Z793 79)⟩,⟨Z1821,Z5358,Z1821,Z1821⟩,⟨(R u113 Z2727 113),(R Z6228 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3432,Z7023,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3460,(R Z7030 u44 44),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4582 u100 100),Z7795,(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5375 u100 100) u106 106),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2739 113),Z6242,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3704,(R Z7184 u82 82),(R (R Z190 u84 84) u100 100)⟩,⟨(R u30 Z1094 30),Z4763,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨(R Z2131 u106 106),Z5563,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u88 Z2903 88),Z6568,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z3976 u76 76),Z7331,(R (R Z379 u24 24) u40 40)⟩,⟨Z1302,(R Z4967 u76 76),Z1302,Z1302⟩,⟨Z2352,(R Z5788 u100 100),Z2352,Z2352⟩,⟨(R Z3095 u44 44),(R Z6751 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),Z4267,Z7646,(R u79 Z645 79)⟩,⟨Z1493,Z5103,Z1493,Z1493⟩,⟨(R u113 Z2539 113),Z6038,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3233 63),Z6862,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3521,Z7062,(R u65 Z30 65)⟩,⟨Z963,(R Z4654 u106 106),(R Z7843 u44 44),Z963⟩,⟨(R u102 Z1955 102),Z5410,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2789 102),Z6290,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3759,(R Z7218 u82 82),(R u65 Z239 65)⟩,⟨(R u88 Z1162 88),Z4823,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2189,Z5584,Z2189,Z2189⟩,⟨Z2961,Z6658,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z437 65),Z4038,(R Z7388 u44 44),(R u65 Z437 65)⟩,⟨Z1343,(R Z4990 u76 76),Z1343,Z1343⟩,⟨(R u102 Z2383 102),(R Z5847 u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3115,Z6776,Z3115,Z3115⟩⟩,⟨⟨Z704,Z4364,Z7674,Z704⟩,⟨(R u32 (R u30 Z1512 30) 32),Z5135,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R u113 Z2572 113),(R Z6102 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3259 127),Z6885,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,Z7115,(R u65 Z63 65)⟩,⟨(R (R u20 Z991 20) u24 24),Z4696,(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1977,Z5453,Z1977,Z1977⟩,⟨(R u63 Z2820 63),Z6410,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z284,Z3817,(R Z7254 u82 82),Z284⟩,⟨Z1247,Z4894,Z1247,Z1247⟩,⟨Z2241,(R Z5664 u100 100),Z2241,Z2241⟩,⟨Z2995,Z6702,Z2995,Z2995⟩⟩,⟨⟨Z484,(R (R Z4096 u76 76) u106 106),Z7449,Z484⟩,⟨Z1393,(R (R Z5037 u76 76) u106 106),Z1393,Z1393⟩,⟨Z2454,Z5954,Z2454,Z2454⟩,⟨(R u127 Z3153 127),Z6814,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4440,Z7738,(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5184,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z6156,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3291 127),(R Z6915 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,Z7159,(R u65 Z127 65)⟩,⟨Z1063,(R Z4737 u76 76),Z1063,Z1063⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5519,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R Z2880 u40 40),Z6482,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z318 15),Z3863,(R (R Z7286 u44 44) u82 82),(R u15 Z318 15)⟩,⟨Z1286,(R Z4919 u76 76),Z1286,Z1286⟩,⟨Z2321,(R Z5764 u100 100),Z2321,Z2321⟩,⟨(R u63 Z3037 63),Z6730,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4150 u100 100),Z7577,(R u79 Z550 79)⟩,⟨(R u32 (R u20 Z1412 20) 32),Z5076,(R u32 (R u20 Z1412 20) 32),(R u32 (R u20 Z1412 20) 32)⟩,⟨(R u49 Z2521 49),Z5994,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u30 Z3196 30),Z6844,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u15 Z760 15),Z4498,Z7765,(R u15 Z760 15)⟩,⟨Z1788,Z5336,Z1788,Z1788⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6198 u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3376,(R Z6977 u44 44),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R Z7040 u82 82),(R u1 Z18 1)⟩,⟨(R u20 Z875 20),(R Z4622 u106 106),(R Z7809 u44 44),(R u20 Z875 20)⟩,⟨(R Z1894 u38 38),(R Z5381 u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2750,Z6256,Z2750,Z2750⟩⟩,⟨⟨Z194,Z3718,(R Z7189 u82 82),Z194⟩,⟨(R u88 Z1106 88),(R Z4789 u100 100),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2141,(R Z5567 u106 106),Z2141,Z2141⟩,⟨(R u49 Z2920 49),Z6590,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 Z392 104),Z4002,Z7340,(R u104 Z392 104)⟩,⟨(R u30 Z1306 30),(R Z4973 u76 76),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2360,Z5824,Z2360,Z2360⟩,⟨Z3100,(R Z6756 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z656 79),(R Z4288 u106 106),Z7650,(R u79 Z656 79)⟩,⟨(R Z1497 u94 94),Z5111,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2543 49),Z6062,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6872,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3539,Z7067,Z35⟩,⟨(R Z967 u84 84),(R Z4660 u106 106),(R Z7848 u44 44),(R Z967 u84 84)⟩,⟨(R u102 Z1960 102),Z5414,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2794,Z6312,Z2794,Z2794⟩⟩,⟨⟨Z261,Z3763,(R Z7226 u82 82),Z261⟩,⟨(R u88 Z1211 88),(R Z4839 u100 100),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R Z2212 u44 44),(R Z5591 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2976,Z6670,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z447 65),Z4048,Z7393,(R u65 Z447 65)⟩,⟨(R Z1366 u31 31),(R Z4999 u76 76),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2390,Z5859,Z2390,Z2390⟩,⟨Z3119,Z6783,Z3119,Z3119⟩⟩,⟨⟨(R Z718 u94 94),(R Z4382 u100 100),(R Z7680 u44 44),(R Z718 u94 94)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z5151 u100 100),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨Z2594,Z6110,Z2594,Z2594⟩,⟨(R u127 Z3263 127),(R Z6896 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,Z7131,(R u65 Z70 65)⟩,⟨(R (R u20 Z996 20) u24 24),Z4708,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R Z2002 u40 40),Z5484,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2834 127),(R Z6432 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z289 102),Z3829,(R Z7262 u82 82),(R u102 Z289 102)⟩,⟨Z1259,Z4902,Z1259,Z1259⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5689 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3006,Z6713,Z3006,Z3006⟩⟩,⟨⟨(R Z506 u76 76),(R Z4108 u76 76),Z7459,(R Z506 u76 76)⟩,⟨(R u32 (R u20 Z1399 20) 32),(R (R Z5041 u76 76) u106 106),(R u32 (R u20 Z1399 20) 32),(R u32 (R u20 Z1399 20) 32)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5962 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3164 127),Z6819,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4460,Z7744,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5190,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,Z6166,Z2645,Z2645⟩,⟨(R u127 Z3296 127),Z6924,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z139,Z3665,(R Z7164 u44 44),Z139⟩,⟨Z1071,(R (R Z4744 u76 76) u106 106),Z1071,Z1071⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5528,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6492,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3873,(R Z7290 u82 82),(R u79 Z334 79)⟩,⟨Z1290,(R (R Z4942 u76 76) u100 100),Z1290,Z1290⟩,⟨Z2329,(R (R Z5770 u100 100) u106 106),Z2329,Z2329⟩,⟨(R u127 Z3051 127),Z6736,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4162 u106 106),Z7594,(R u79 Z557 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5082,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2527 113),Z6008,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3209,Z6848,Z3209,Z3209⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4506,Z7773,(R u32 (R u15 Z764 15) 32)⟩,⟨Z1810,Z5340,Z1810,Z1810⟩,⟨Z2700,(R Z6212 u82 82),Z2700,Z2700⟩,⟨Z3395,Z6992,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R Z7047 u82 82),(R u65 Z22 65)⟩,⟨(R u20 Z926 20),Z4636,Z7816,(R u20 Z926 20)⟩,⟨(R u102 Z1905 102),Z5395,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2776 u38 38),Z6270,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3735,(R Z7194 u82 82),(R u1 Z213 1)⟩,⟨Z1129,Z4799,Z1129,Z1129⟩,⟨Z2145,(R Z5571 u106 106),Z2145,Z2145⟩,⟨(R u113 Z2943 113),(R Z6612 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4018,(R Z7357 u44 44),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1318,(R Z4978 u76 76),Z1318,Z1318⟩,⟨(R Z2370 u38 38),Z5834,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3107,(R Z6762 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z660 79),Z4302,Z7657,(R u79 Z660 79)⟩,⟨(R u32 (R u30 Z1503 30) 32),Z5115,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R u49 Z2547 49),Z6080,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3251 127),(R Z6876 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,Z7104,(R u1 Z39 1)⟩,⟨(R u20 Z974 20),(R Z4670 u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5419,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u102 Z2798 102),(R Z6330 u44 44),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3774,(R Z7234 u82 82),(R Z271 u38 38)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R Z4865 u100 100),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2219,(R Z5611 u100 100),Z2219,Z2219⟩,⟨Z2984,(R Z6678 u44 44),Z2984,Z2984⟩⟩,⟨⟨Z459,(R Z4068 u76 76),Z7397,Z459⟩,⟨Z1375,(R (R Z5017 u76 76) u100 100),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5867,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3123,Z6789,Z3123,Z3123⟩⟩,⟨⟨(R Z722 u94 94),Z4400,Z7684,(R Z722 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5155 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z6124,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3267 63),(R Z6902 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,Z7136,(R u1 Z92 1)⟩,⟨Z1045,Z4720,Z1045,Z1045⟩,⟨(R u104 Z2013 104),(R Z5491 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2846 127),Z6446,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z293 102),Z3842,(R Z7269 u82 82),(R u102 Z293 102)⟩,⟨Z1265,(R Z4907 u76 76),Z1265,Z1265⟩,⟨Z2295,Z5701,Z2295,Z2295⟩,⟨(R Z3014 u106 106),Z6719,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4116 u76 76),(R Z7480 u44 44),(R Z510 u106 106)⟩,⟨Z1404,(R Z5050 u76 76),Z1404,Z1404⟩,⟨(R u104 Z2498 104),Z5970,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3177,(R Z6824 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z751 79),(R Z4474 u100 100),Z7755,(R u79 Z751 79)⟩,⟨Z1736,(R Z5317 u100 100),Z1736,Z1736⟩,⟨(R u20 Z2665 20),(R Z6174 u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3320,Z6934,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3680,Z7169,(R u20 Z149 20)⟩,⟨Z1076,(R Z4748 u76 76),Z1076,Z1076⟩,⟨Z2095,(R Z5543 u100 100),Z2095,Z2095⟩,⟨(R u104 Z2891 104),Z6548,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3881,Z7297,(R u79 Z343 79)⟩,⟨(R u30 Z1294 30),(R Z4949 u76 76),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2342,(R Z5776 u100 100),Z2342,Z2342⟩,⟨(R u127 Z3062 127),Z6742,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4178,Z7604,(R Z587 u44 44)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5086,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2531 113),Z6022,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3217,Z6853,Z3217,Z3217⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4558 u100 100),Z7786,(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1814 u100 100),(R Z5353 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2712 49),(R Z6220 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3417,Z7006,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R Z7052 u82 82),(R u65 Z26 65)⟩,⟨Z943,Z4644,(R Z7836 u44 44),Z943⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5402 u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2781,Z6278,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z227 65),Z3745,(R Z7199 u82 82),(R u65 Z227 65)⟩,⟨(R u88 Z1156 88),(R Z4816 u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2155,Z5580,Z2155,Z2155⟩,⟨(R u113 Z2953 113),Z6626,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4026,Z7371,(R u1 Z415 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z4984 u76 76) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u102 Z2376 102),(R Z5842 u106 106),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3111,Z6769,Z3111,Z3111⟩⟩,⟨⟨Z689,Z4322,(R Z7662 u44 44),Z689⟩,⟨(R u30 Z1508 30),Z5130,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u49 Z2551 49),Z6090,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3255 127),Z6881,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,Z7110,(R u1 Z43 1)⟩,⟨(R u20 Z984 20),Z4684,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u102 Z1968 102),(R Z5444 u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2808 63),Z6344,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z276,Z3810,(R Z7248 u82 82),Z276⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4885 u106 106),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2236,(R Z5636 u106 106),Z2236,Z2236⟩,⟨Z2989,(R Z6686 u44 44),Z2989,Z2989⟩⟩,⟨⟨Z475,(R (R Z4082 u76 76) u100 100),Z7431,Z475⟩,⟨Z1388,(R (R Z5029 u76 76) u106 106),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5875,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3138 63),Z6808,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4418,Z7733,(R u15 Z732 15)⟩,⟨Z1659,(R Z5174 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2622 113),Z6140,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6908 u82 82),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,Z7142,(R u65 Z116 65)⟩,⟨Z1052,Z4728,Z1052,Z1052⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5509,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2852 127),Z6462,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3849,(R Z7282 u82 82),(R u15 Z305 15)⟩,⟨Z1274,(R (R Z4914 u76 76) u106 106),Z1274,Z1274⟩,⟨Z2312,Z5706,Z2312,Z2312⟩,⟨Z3018,(R Z6726 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z518 15),Z4134,Z7568,(R u15 Z518 15)⟩,⟨(R u20 Z1408 20),(R Z5054 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2512 49),Z5982,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3188,Z6828,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z755 79),(R Z4486 u106 106),(R Z7760 u44 44),(R u79 Z755 79)⟩,⟨Z1765,(R Z5330 u100 100),Z1765,Z1765⟩,⟨Z2678,(R Z6186 u82 82),Z2678,Z2678⟩,⟨Z3326,Z6944,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3688,(R Z7176 u82 82),(R u20 Z160 20)⟩,⟨(R u30 Z1084 30),Z4754,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2108,(R Z5549 u100 100),Z2108,Z2108⟩,⟨(R u88 Z2898 88),Z6556,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z374 u24 24),(R Z3934 u100 100),Z7304,(R Z374 u24 24)⟩,⟨Z1298,(R Z4958 u76 76),Z1298,Z1298⟩,⟨Z2347,(R Z5784 u100 100),Z2347,Z2347⟩,⟨Z3082,Z6746,Z3082,Z3082⟩⟩,⟨⟨(R Z591 u44 44),Z4188,Z7629,(R Z591 u44 44)⟩,⟨(R u30 Z1456 30),Z5094,(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨(R u113 Z2535 113),Z6030,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3226 u94 94),(R Z6858 u44 44),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4572 u100 100),(R Z7790 u44 44),(R (R Z810 u76 76) u96 96)⟩,⟨Z1822,Z5359,Z1822,Z1822⟩,⟨(R u113 Z2731 113),(R Z6230 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3434,Z7026,Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36942 ok36942)
