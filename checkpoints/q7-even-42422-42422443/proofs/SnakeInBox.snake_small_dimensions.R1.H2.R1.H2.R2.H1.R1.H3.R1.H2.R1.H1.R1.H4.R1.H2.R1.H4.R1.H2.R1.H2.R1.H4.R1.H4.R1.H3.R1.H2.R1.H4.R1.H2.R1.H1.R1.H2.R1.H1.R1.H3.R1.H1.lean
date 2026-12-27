import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s33201 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 1062939679261392932) (lf 57349)) (node (lf 10805813397) (lf 9664004112) (lf 10805813397) (lf 10805813397)) (node (lf 1564855) (lf 117661569302606) (lf 1564855) (lf 1564855)) (node (lf 15906726091) (lf 945864779774967878) (lf 15906726091) (lf 15906726091))) (node (node (lf 22541666164741) (lf 3244381) (lf 945853786067976242) (lf 22541666164741)) (node (lf 125355399856260) (lf 119856968712216) (lf 125355399856260) (lf 125355399856260)) (node (lf 16174932113) (lf 909832137216704520) (lf 16174932113) (lf 16174932113)) (node (lf 7718199347) (lf 666607519426314248) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224988445433233416) (lf 107212584615960) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8781505959233624260750) (lf 1116992771199516712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510733373595) (lf 1062930883168428052) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 8560036924712169029644) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 13087719478) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418983) (lf 1135030259721961516) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990851) (lf 1004418177033715754) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 81369766592532) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335431) (lf 3522875) (lf 7453313359374526644262) (lf 1335431)) (node (lf 1319067) (lf 702645107438092312) (lf 1319067) (lf 1319067)) (node (lf 1459221259480481796) (lf 138553498501216) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104396091621) (lf 1004423676739420234) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2885804043) (lf 3211625) (lf 7748542339243313807416) (lf 2885804043)) (node (lf 8486322024707295297670) (lf 85766202261532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569875) (lf 122604674252808) (lf 14698569875) (lf 14698569875)) (node (lf 8121147507) (lf 8560036922513145774088) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570224147) (lf 1080971123154092056) (lf 5570224147) (lf 5570224147)) (node (lf 92487031319405306755432466) (lf 16912449576) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1567320846489067548) (lf 1004411579561197604) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 17249050845) (lf 828739303156154380) (lf 17249050845) (lf 17249050845))) (node (node (lf 84628054144109948558278664) (lf 13826023502) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 66524279136297) (lf 1135006070465888308) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638241445) (lf 1004423675128807474) (lf 15638241445) (lf 15638241445)) (node (lf 3293453) (lf 7305658340891777351716) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 7305739408983605051434) (lf 2483200005)) (node (lf 6509830173) (lf 1134990677302902808) (lf 6509830173) (lf 6509830173)) (node (lf 15637995657) (lf 122604673818632) (lf 15637995657) (lf 15637995657)) (node (lf 16175194343) (lf 127556167467096) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944059559941) (lf 3195253) (lf 1062977062656868420) (lf 15944059559941)) (node (lf 58827026571307) (lf 1134992876326354972) (lf 58827026571307) (lf 58827026571307)) (node (lf 103366625961301253300994070) (lf 76972190007308) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2039929) (lf 8707754990291166740488) (lf 2039929) (lf 2039929))) (node (node (lf 29138736029701) (lf 1335336) (lf 29138736029701) (lf 29138736029701)) (node (lf 29140480991253) (lf 98960341893164) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843423) (lf 860280998456541222) (lf 1843423) (lf 1843423)) (node (lf 2105535) (lf 1044912087149379596) (lf 2105535) (lf 2105535))) (node (node (lf 828750302635262088) (lf 16644595832) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 101717040857240) (lf 102266795671606) (lf 101717040857240) (lf 101717040857240)) (node (lf 16040911015) (lf 101161445818424) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 765702104391434276) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764917767) (lf 3277139) (lf 8707908131370195288106) (lf 4764917767)) (node (lf 352291) (lf 7896017195049270280216) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 738665112055087112) (lf 1695823) (lf 1695823)) (node (lf 1974511) (lf 127558315049064) (lf 1974511) (lf 1974511))) (node (node (lf 5301739535) (lf 3539325) (lf 5301739535) (lf 5301739535)) (node (lf 59926403964965) (lf 119852807585832) (lf 59926403964965) (lf 59926403964965)) (node (lf 1549304248956297302) (lf 828743701672427540) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 141303956185273) (lf 6125057699778824273932) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10268876933) (lf 1008913530592428078) (lf 10268876933) (lf 10268876933)) (node (lf 12416622741) (lf 14362001452) (lf 12416622741) (lf 12416622741)) (node (lf 942187) (lf 990896932522786854) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 8560054943508725055508) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 1117015860944044067) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 15033172032) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16175145189) (lf 115455096930372) (lf 16175145189) (lf 16175145189)) (node (lf 3195173) (lf 828752499174735908) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 90119) (lf 3309875) (lf 1044925281288912932) (lf 90119)) (node (lf 10537312397) (lf 1116971880478507024) (lf 10537312397) (lf 10537312397)) (node (lf 11806492703664705568800) (lf 138552290541646) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846250187) (lf 1004423676470984774) (lf 16846250187) (lf 16846250187))) (node (node (lf 9740061028098481635332) (lf 3408225) (lf 1044932977870307378) (lf 9740061028098481635332)) (node (lf 30239724216359) (lf 138548666662936) (lf 30239724216359) (lf 30239724216359)) (node (lf 131956429406352) (lf 1004418174752014344) (lf 131956429406352) (lf 131956429406352)) (node (lf 16846315699) (lf 6789140484234552836104) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956877) (lf 878300893584719896) (lf 9731956877) (lf 9731956877)) (node (lf 16107552912) (lf 117653516058664) (lf 16107552912) (lf 16107552912)) (node (lf 9224371956933029675210) (lf 860278799299035172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 7305676342096147333132) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 1135014320695902262) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 1116988373153087534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 1044957720505810986) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 909808496374530068) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3440961) (lf 91265371242534) (lf 1597579)) (node (lf 1826977) (lf 8264843990133075312664) (lf 1826977) (lf 1826977)) (node (lf 56630687948871) (lf 8265105228598277226574) (lf 56630687948871) (lf 56630687948871)) (node (lf 138554573168874) (lf 111058459811914) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 10403029131) (lf 3178861) (lf 8707809059874974351416) (lf 10403029131)) (node (lf 31338833174537) (lf 85766202294300) (lf 31338833174537) (lf 31338833174537)) (node (lf 14765670548) (lf 860278797688422412) (lf 14765670548) (lf 14765670548)) (node (lf 7986896983) (lf 765686709349597192) (lf 7986896983) (lf 7986896983))) (node (node (lf 10403094675) (lf 878300893853155356) (lf 10403094675) (lf 10403094675)) (node (lf 133602945179827) (lf 1008923970718318632) (lf 133602945179827) (lf 133602945179827)) (node (lf 14832853149) (lf 90166329540644) (lf 14832853149) (lf 14832853149)) (node (lf 1056879) (lf 828739305035202572) (lf 1056879) (lf 1056879))) (node (node (lf 84122774184073) (lf 14362894422) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524816023605) (lf 123157382692916) (lf 66524816023605) (lf 66524816023605)) (node (lf 7449944167) (lf 1062972119552196658) (lf 7449944167) (lf 7449944167)) (node (lf 3440913) (lf 8560036937906308562980) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 8117396148228301717546) (lf 10000343173)) (node (lf 4362346513) (lf 10200907800) (lf 4362346513) (lf 4362346513)) (node (lf 58829979639883) (lf 105014501302310) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 129757338239064) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652990688889487364) (lf 3252619) (lf 8707908146763358076998) (lf 9887652990688889487364)) (node (lf 90068884478223274941366282) (lf 123155772080156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804116164807) (lf 1044940126306500620) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926621122665) (lf 1062924286098604040) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182836931262867980292) (lf 136347495456808) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64325255864357) (lf 1080962874132037676) (lf 64325255864357) (lf 64325255864357)) (node (lf 1843297) (lf 860288695038050342) (lf 1843297) (lf 1843297)) (node (lf 2056383) (lf 738671707312914452) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 1008919579315667022) (lf 6107389979) (lf 6107389979)) (node (lf 136351858458776) (lf 123157516910646) (lf 136351858458776) (lf 136351858458776)) (node (lf 1908841) (lf 1044957721445335096) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 7748434241857140441124) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 7305739413381651562546) (lf 10134560903)) (node (lf 1400995) (lf 819738699360550936) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339945998) (lf 860280996443275272) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974509) (lf 6051162634893771505672) (lf 1974509) (lf 1974509))) (node (node (lf 9731956875) (lf 3473791) (lf 9731956875) (lf 9731956875)) (node (lf 1351139264859291684) (lf 138546786959400) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1794139) (lf 891794096455729172) (lf 1794139) (lf 1794139)) (node (lf 136905708339384) (lf 738667309266403340) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 12147925125) (lf 927848737702264884) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 16643981356) (lf 1499191) (lf 1499191)) (node (lf 1892581) (lf 1062954526560845862) (lf 1892581) (lf 1892581)) (node (lf 8657969217) (lf 801722102096216084) (lf 8657969217) (lf 8657969217))) (node (node (lf 10477894764999764770828) (lf 1117024662070427760) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16980025501) (lf 963883575726948416) (lf 16980025501) (lf 16980025501)) (node (lf 1925227) (lf 120952655151172) (lf 1925227) (lf 1925227)) (node (lf 3326245) (lf 1044925280483311652) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 7305676356389798494246) (lf 77978150488493595035746308)) (node (lf 8117288054694580748428) (lf 1116971880478670864) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 581699) (lf 136353804124246) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 108864469893190) (lf 1941613) (lf 1941613))) (node (node (lf 10268778629) (lf 3514795) (lf 945857082321043512) (lf 10268778629)) (node (lf 88859811084653856798556166) (lf 9150512885654113337368) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12470512453668972421186) (lf 1004423672310235144) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727329415221) (lf 8117306057544056471560) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731940489) (lf 10939990040) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 136347495432232) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 860285396368900132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558125) (lf 765688910251900940) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 48929945346069) (lf 1008913531397734458) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558581) (lf 7896026217641687826484) (lf 35737953558581) (lf 35737953558581)) (node (lf 7047258149) (lf 1004403883919212594) (lf 7047258149) (lf 7047258149)) (node (lf 3383707) (lf 990873289667346452) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1062940778773020710) (lf 1089541)) (node (lf 1237135) (lf 810731499300388888) (lf 1237135) (lf 1237135)) (node (lf 12027736546106338197510) (lf 9150593980134220103758) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211051) (lf 1004423677276291154) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624270987) (lf 3211631) (lf 101162855104568) (lf 13624270987)) (node (lf 57728185999397) (lf 95667980976156) (lf 57728185999397) (lf 57728185999397)) (node (lf 1802388) (lf 1004403881369075724) (lf 1802388) (lf 1802388)) (node (lf 16712130775) (lf 801715508247674888) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 10469531676) (lf 14161207443) (lf 14161207443)) (node (lf 8929061901273753084066) (lf 1117012562409111592) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 139103322218653) (lf 1044940127917113380) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007679) (lf 7748524300655548481548) (lf 1007679) (lf 1007679))) (node (node (lf 101715631349909) (lf 15033720928) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737953443865) (lf 8265069185507607035956) (lf 35737953443865) (lf 35737953443865)) (node (lf 7449927751) (lf 122607492825138) (lf 7449927751) (lf 7449927751)) (node (lf 3178773) (lf 6789167521225479897124) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3359055) (lf 1062942977796112426) (lf 11074183301)) (node (lf 10805813393) (lf 1080947480969183256) (lf 10805813393) (lf 10805813393)) (node (lf 12175328513094792527882) (lf 14965997631) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856946281) (lf 1062970465587028060) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 702640716170477700) (lf 3506553) (lf 8707908148962381332554) (lf 702640716170477700)) (node (lf 129205167055019) (lf 9150512887853136592924) (lf 129205167055019) (lf 129205167055019)) (node (lf 999917328870719638) (lf 1062972117002059788) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306077753) (lf 6051198665889813790732) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268876947) (lf 1335340) (lf 10268876947) (lf 10268876947)) (node (lf 11363716797751741415444) (lf 1116992771199516716) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12987084341976450695200) (lf 122606687125542) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958111) (lf 738671710534139924) (lf 1958111) (lf 1958111))) (node (node (lf 12550643867) (lf 1117010363385823267) (lf 12550643867) (lf 12550643867)) (node (lf 11585104751532957909018) (lf 1116994970222854202) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66528037642281) (lf 105015709433912) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 828752495953510436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3293529) (lf 8707691962986127622194) (lf 13355835527)) (node (lf 55528357437477) (lf 102264782405656) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893197967) (lf 860288693024784392) (lf 13893197967) (lf 13893197967)) (node (lf 7986913395) (lf 630578719186059272) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222795) (lf 878300893047848976) (lf 11745222795) (lf 11745222795)) (node (lf 61026049777679) (lf 12080021544) (lf 61026049777679) (lf 61026049777679)) (node (lf 50033349713947) (lf 945837291984273428) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615731) (lf 8117306059743079727116) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691192343) (lf 981891933230809140) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 1008919572671741996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876131) (lf 122606687518758) (lf 1876131) (lf 1876131)) (node (lf 17249050849) (lf 828743699860488212) (lf 17249050849) (lf 17249050849))) (node (node (lf 10478164980977407000588) (lf 684626311150501904) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16912957596) (lf 1008923970718318656) (lf 16912957596) (lf 16912957596)) (node (lf 7315742763) (lf 127558314950724) (lf 7315742763) (lf 7315742763)) (node (lf 3424553) (lf 891802892078989348) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 7748434242956652068902) (lf 1335429)) (node (lf 221199) (lf 7896134284241535614992) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 136354072559706) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314408036) (lf 1004418179181199434) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1006739467) (lf 3260771) (lf 101162854940728) (lf 1006739467)) (node (lf 819750800901554310) (lf 9150566928849641881624) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698602707) (lf 1062954524547579912) (lf 14698602707) (lf 14698602707)) (node (lf 13724918087124272316468) (lf 6272640657369000624136) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1319057) (lf 963859940656201752) (lf 1319057) (lf 1319057)) (node (lf 63225878454323) (lf 14630469672) (lf 63225878454323) (lf 63225878454323)) (node (lf 68725718605853) (lf 105014366863396) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227553884) (lf 828739301813977100) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 48932092846101) (lf 1597504) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558569) (lf 963869282075672628) (lf 35737953558569) (lf 35737953558569)) (node (lf 7852564549) (lf 1004411580500721714) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 6272640672762163413028) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 6789203553321033809962) (lf 4630585349)) (node (lf 8191210140627507527822) (lf 963853888912687128) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14430036103) (lf 9150593984532266614870) (lf 14430036103) (lf 14430036103)) (node (lf 7449927727) (lf 1062972121699680338) (lf 7449927727) (lf 7449927727))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 108859436351556) (lf 7453250302387237781643)) (node (lf 10920940896786378440712) (lf 10469507100) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 48934106587159) (lf 1004411577950584844) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 8707691939896383438856) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 1008913529384468508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 1135039055815114792) (lf 1482805) (lf 1482805)) (node (lf 794719) (lf 1062972118612672548) (lf 794719) (lf 794719)) (node (lf 2105595) (lf 1044912086343942156) (lf 2105595) (lf 2105595))) (node (node (lf 720660063086346376) (lf 16107724912) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 101717107974297) (lf 8855401024664405458996) (lf 101717107974297) (lf 101717107974297)) (node (lf 16577798375) (lf 1004413779926663224) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 765702102512386084) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617319431) (lf 3539279) (lf 945849388021465130) (lf 2617319431)) (node (lf 15100813457) (lf 6715425574329711493144) (lf 15100813457) (lf 15100813457)) (node (lf 981897982089117834) (lf 1004379691844468744) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657386792662171752) (lf 1062977062656868447) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 85771370446980) (lf 3375485) (lf 129750157590616) (lf 85771370446980)) (node (lf 1053937981793255562) (lf 100059182366760) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 66526963769431) (lf 860278798225293332) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950943288) (lf 666609715228344332) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86321931657349) (lf 136352529055788) (lf 86321931657349) (lf 86321931657349)) (node (lf 12148170917) (lf 123151745286188) (lf 12148170917) (lf 12148170917)) (node (lf 876645) (lf 945860936248999974) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 8707610881700160389140) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627467) (lf 1008926176385433690) (lf 12550627467) (lf 12550627467)) (node (lf 16845856947) (lf 9150566947541339553850) (lf 16845856947) (lf 16845856947)) (node (lf 13282196226605860028456) (lf 108858027065412) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3473695) (lf 828752497295687716) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7305658333200028598407) (lf 3440987) (lf 97864320057394) (lf 7305658333200028598407)) (node (lf 88255274414894044026257412) (lf 1116976278525181976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1974479) (lf 74773166587912) (lf 1974479) (lf 1974479)) (node (lf 7986896979) (lf 6051198663690790535176) (lf 7986896979) (lf 7986896979))) (node (node (lf 1187857) (lf 1008913528579162128) (lf 1187857) (lf 1187857)) (node (lf 11745452175) (lf 100059853537320) (lf 11745452175) (lf 11745452175)) (node (lf 121510733439179) (lf 990873288258060308) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 6272640659568023879692) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893331) (lf 1135014320561684532) (lf 10268893331) (lf 10268893331)) (node (lf 101717107859607) (lf 1117010363385823276) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892515) (lf 93464864260138) (lf 1892515) (lf 1892515)) (node (lf 1157563659344281824) (lf 8117396136133673811988) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 10537361549) (lf 702640711002193936) (lf 10537361549) (lf 10537361549)) (node (lf 516155) (lf 1080987063388209216) (lf 516155) (lf 516155)) (node (lf 8255266859) (lf 7785406532) (lf 8255266859) (lf 8255266859)) (node (lf 3326251) (lf 909817292467552292) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90117) (lf 3522863) (lf 8560280132286187012132) (lf 90117)) (node (lf 10805813389) (lf 79169132527632) (lf 10805813389) (lf 10805813389)) (node (lf 1564847) (lf 119860592590926) (lf 1564847) (lf 1564847)) (node (lf 15906726059) (lf 1004418178912763974) (lf 15906726059) (lf 15906726059))) (node (node (lf 22541666230281) (lf 3277149) (lf 1062947375842787378) (lf 22541666230281)) (node (lf 1026919682161262724) (lf 123155503644696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1974497) (lf 909801897895477256) (lf 1974497) (lf 1974497)) (node (lf 16577880275) (lf 6125057697579801018376) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971784716) (lf 878297595049787416) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16174669969) (lf 1080966172666970152) (lf 16174669969) (lf 16174669969)) (node (lf 138003407855819) (lf 1062972117538930708) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 8707610877302113878028) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 981891933365026870) (lf 14429642899) (lf 14429642899)) (node (lf 135801968320663) (lf 1135043453861691436) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990819) (lf 122606955724842) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 81371645640724) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597575) (lf 3350935) (lf 828753596807315494) (lf 1597575)) (node (lf 1319063) (lf 702645109048705048) (lf 1319063) (lf 1319063)) (node (lf 1459221259480481796) (lf 136355548954736) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1135039063399416036) (lf 1044946171204460618) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2885902347) (lf 3260777) (lf 909828285704781880) (lf 2885902347)) (node (lf 31338833174565) (lf 10469310492) (lf 31338833174565) (lf 31338833174565)) (node (lf 8929206034056095482002) (lf 666609717040283660) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147495) (lf 8707610875103090622472) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 1116982327987077144) (lf 5570256915) (lf 5570256915)) (node (lf 92487031319406406267060242) (lf 963883575726948392) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 15101305051) (lf 909832139095752740) (lf 15101305051) (lf 15101305051)) (node (lf 16980484317) (lf 8117396131735627300876) (lf 16980484317) (lf 16980484317))) (node (node (lf 84628054252200188107210772) (lf 14362001443) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524279136281) (lf 113261777895476) (lf 66524279136281) (lf 66524279136281)) (node (lf 15906676901) (lf 1044940128856637490) (lf 15906676901) (lf 15906676901)) (node (lf 3326221) (lf 7453232293481722200100) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 7453313361573549899818) (lf 4630683653)) (node (lf 2214797329) (lf 810731499300421656) (lf 2214797329) (lf 2214797329)) (node (lf 1908873) (lf 122605479125012) (lf 1908873) (lf 1908873)) (node (lf 16175194319) (lf 127550328922200) (lf 16175194319) (lf 16175194319))) (node (node (lf 24740957921293) (lf 3277173) (lf 127551134302276) (lf 24740957921293)) (node (lf 58827831877675) (lf 113260167282716) (lf 58827831877675) (lf 58827831877675)) (node (lf 103367511432038939215151126) (lf 122604942458892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440393833) (lf 909801897425715208) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182728842672787832836) (lf 1597480) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 64324987412517) (lf 927840484519739436) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827035) (lf 1004396186532397094) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 1062926485658894348) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 16912449571) (lf 1269787) (lf 1269787)) (node (lf 136351858475188) (lf 12214337590) (lf 136351858475188) (lf 136351858475188)) (node (lf 16577781959) (lf 122607895248952) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 6789203550022498926628) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4765048839) (lf 3342675) (lf 1044928579823796266) (lf 4765048839)) (node (lf 417827) (lf 8264952076524132401176) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 1004392885984198664) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175177961) (lf 129750157590623) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301723147) (lf 3359103) (lf 5301723147) (lf 5301723147)) (node (lf 59926403964941) (lf 123151745122344) (lf 59926403964941) (lf 59926403964941)) (node (lf 1549291054346977304) (lf 1004403881905946644) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 140754200477928) (lf 6272631652368769122316) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12147957909) (lf 107214463828020) (lf 12147957909) (lf 12147957909)) (node (lf 101716973625493) (lf 14630469676) (lf 101716973625493) (lf 101716973625493)) (node (lf 942147) (lf 1004423674323501094) (lf 942147) (lf 942147)) (node (lf 8658034785) (lf 8707628896098669903892) (lf 8658034785) (lf 8658034785))) (node (node (lf 15944730714125) (lf 1117015863829921888) (lf 15944730714125) (lf 15944730714125)) (node (lf 12550840477) (lf 16107044928) (lf 12550840477) (lf 12550840477)) (node (lf 16712016101) (lf 122609640030276) (lf 16712016101) (lf 16712016101)) (node (lf 3227941) (lf 891802890871013412) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3391797) (lf 1062939679798427684) (lf 155655)) (node (lf 121506572181645) (lf 8264952072126085890064) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441222253865320480) (lf 119861129461846) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16846250155) (lf 1044957722384859206) (lf 16846250155) (lf 16846250155))) (node (node (lf 84122371432583) (lf 3440993) (lf 1062947376379822130) (lf 84122371432583)) (node (lf 56628540153895) (lf 7896134288639582126104) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728595) (lf 74773166751752) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 738665110243147784) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187983) (lf 878301993096364056) (lf 1187983) (lf 1187983)) (node (lf 16107552912) (lf 119852807749672) (lf 16107552912) (lf 16107552912)) (node (lf 8191345281055680184474) (lf 1004393987374891044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 765688908372852748) (lf 16846119099) (lf 16846119099))) (node (node (lf 7896026202252887867526) (lf 12483584058) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 123156980039726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315726437) (lf 1062972119015325738) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 1044916484390453268) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3473729) (lf 1044926379994939430) (lf 1335443)) (node (lf 1269911) (lf 8855139800492854706200) (lf 1269911) (lf 1269911)) (node (lf 47834057990151) (lf 9150548944137946316878) (lf 47834057990151) (lf 47834057990151)) (node (lf 138554371817700) (lf 122609103437898) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11476770955) (lf 3244397) (lf 990893079266000952) (lf 11476770955)) (node (lf 57728185999399) (lf 10469343260) (lf 57728185999399) (lf 57728185999399)) (node (lf 14765670548) (lf 1004393985764278284) (lf 14765670548) (lf 14765670548)) (node (lf 7986667575) (lf 8560054936911655288840) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 878301993364799516) (lf 12013707411) (lf 12013707411)) (node (lf 102816485367955) (lf 1080981565829988392) (lf 102816485367955) (lf 102816485367955)) (node (lf 139103053766813) (lf 122606553071652) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 1044912086343778316) (lf 1056863) (lf 1056863))) (node (node (lf 101715094462613) (lf 14631067738) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638497305) (lf 131953475846196) (lf 31339638497305) (lf 31339638497305)) (node (lf 7986815079) (lf 97864320016434) (lf 7986815079) (lf 7986815079)) (node (lf 3457297) (lf 8707610890496253411364) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3162443) (lf 8560118005998136262698) (lf 11074084997)) (node (lf 6509830161) (lf 927825091356885016) (lf 6509830161) (lf 6509830161)) (node (lf 50033081278475) (lf 122607492390962) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040714415) (lf 12818743384) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887652997285959254020) (lf 3408249) (lf 1062958371496099910) (lf 9887652997285959254020)) (node (lf 90068884532266470469812234) (lf 131951865233436) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 118211661586583) (lf 1044912086343999500) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926621122649) (lf 8560280116893024223240) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10182836931263069331460) (lf 107214463729708) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 64325255864341) (lf 100059853537324) (lf 64325255864341) (lf 64325255864341)) (node (lf 12987084341976450695256) (lf 1004403883113906214) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2023663) (lf 738671708655091732) (lf 2023663) (lf 2023663))) (node (node (lf 85232590957988797898440714) (lf 981902379597906006) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1531963) (lf 136351656640566) (lf 1531963) (lf 1531963)) (node (lf 66528037642343) (lf 1062950674377465912) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440925) (lf 801730899531415588) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3178841) (lf 7748461271151486107698) (lf 11208302727)) (node (lf 1466531) (lf 100065759117336) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339913230) (lf 1004396184519131144) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974505) (lf 6124949611188743929864) (lf 1974505) (lf 1974505))) (node (node (lf 9731956871) (lf 3506559) (lf 9731956871) (lf 9731956871)) (node (lf 1433647) (lf 95661806960680) (lf 1433647) (lf 1433647)) (node (lf 51133398278219) (lf 1004411578487455764) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315186360) (lf 7305649320498383061004) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6641530511650192507012) (lf 963869287243235380) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772796967) (lf 16912449580) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925349) (lf 1062972118746890278) (lf 1925349) (lf 1925349)) (node (lf 8657838145) (lf 8117369114535909539860) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127537679366701088780) (lf 1135043453861691459) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12483723420) (lf 1008919572671742016) (lf 12483723420) (lf 12483723420)) (node (lf 7449976939) (lf 122610311200836) (lf 7449976939) (lf 7449976939)) (node (lf 3162407) (lf 1062939679261229092) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 765703202024013862) (lf 1106053)) (node (lf 270363) (lf 117657408552976) (lf 270363) (lf 270363)) (node (lf 614467) (lf 138552827412566) (lf 614467) (lf 614467)) (node (lf 62129722712109) (lf 108859436556358) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 10268844169) (lf 3539297) (lf 101160975892536) (lf 10268844169)) (node (lf 88859811120682653817520134) (lf 8265105198911463276568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12470404365078690807826) (lf 1044940126038065160) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727597867061) (lf 8560027915313891016712) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10805715085) (lf 10201096216) (lf 10805715085) (lf 10805715085)) (node (lf 32439284441139) (lf 138546787123240) (lf 32439284441139) (lf 32439284441139)) (node (lf 1810525) (lf 1004400584444756004) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 6789203536828359393292) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 48929945346057) (lf 1116999922454822970) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772813353) (lf 8264961099116549947444) (lf 31339772813353) (lf 31339772813353)) (node (lf 7852630117) (lf 105015306387506) (lf 7852630117) (lf 7852630117)) (node (lf 3424519) (lf 8707908119275567382548) (lf 3424519) (lf 3424519)))) (node (node (node (lf 872488965) (lf 3178821) (lf 8560280133385698639910) (lf 872488965)) (node (lf 1564823) (lf 819738698689347608) (lf 1564823) (lf 1564823)) (node (lf 12027736550504384708614) (lf 8265123247394833252438) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211047) (lf 1044950569250971730) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 3285391) (lf 8707908139066776682552) (lf 11476885643)) (node (lf 57727112224777) (lf 98966515908636) (lf 57727112224777) (lf 57727112224777)) (node (lf 1761367) (lf 76972189843468) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 828737102790721544) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 13087506460) (lf 12013756563) (lf 12013756563)) (node (lf 8929043885775664726162) (lf 1080987063388209192) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16980353181) (lf 1044957720103157796) (lf 16980353181) (lf 16980353181)) (node (lf 974959) (lf 8707754992490189996044) (lf 974959) (lf 974959))) (node (node (lf 101715094446217) (lf 15033172035) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524816023593) (lf 9150512901047276126260) (lf 66524816023593) (lf 66524816023593)) (node (lf 7986798663) (lf 101159633674296) (lf 7986798663) (lf 7986798663)) (node (lf 3195157) (lf 765702101170208804) (lf 3195157) (lf 3195157)))) (node (node (node (lf 738671712145571973) (lf 3408207) (lf 93466273546282) (lf 738671712145571973)) (node (lf 15100813469) (lf 1116976278525018136) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519691862294538) (lf 127558314950719) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 70926084186217) (lf 1062972122370768988) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 702640716170477700) (lf 3539321) (lf 1044946172009840714) (lf 702640716170477700)) (node (lf 129204361715851) (lf 8043744272225569259548) (lf 129204361715851) (lf 129204361715851)) (node (lf 1108007568553951382) (lf 76973599350796) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528305946681) (lf 6124985642184786214924) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 99516339626131) (lf 1597484) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622771) (lf 102258876825644) (lf 12416622771) (lf 12416622771)) (node (lf 12987084341976450662432) (lf 1004411579695415334) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1958079) (lf 6272640663966070390804) (lf 1958079) (lf 1958079))) (node (node (lf 14698127515) (lf 1117010366271782998) (lf 14698127515) (lf 14698127515)) (node (lf 11585104751532957843482) (lf 123157785346106) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 13282196226605860044900) (lf 101162855161912) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 7305739405685070168100) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3342681) (lf 828760195756130354) (lf 11208417415)) (node (lf 88255274414894044227608610) (lf 10201071640) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16040714439) (lf 828737104602660872) (lf 16040714439) (lf 16040714439)) (node (lf 8255348851) (lf 630578720528236552) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745222791) (lf 10939924496) (lf 11745222791) (lf 11745222791)) (node (lf 11142328850567594852366) (lf 963869282075574312) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357961242) (lf 1004418175557320724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 8560027917512914272268) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838675991) (lf 1008905283517022260) (lf 5838675991) (lf 5838675991)) (node (lf 101717107957927) (lf 1117005965339246636) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925351) (lf 860285396771553322) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 7305739396888977145876) (lf 17249018097) (lf 17249018097))) (node (node (lf 10478164982626875768844) (lf 83572547584016) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 16912908444) (lf 1080981565829988416) (lf 16912908444) (lf 16912908444)) (node (lf 7449960523) (lf 129749620613188) (lf 7449960523) (lf 7449960523)) (node (lf 3457321) (lf 8707755005684329529380) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 801732000922091558) (lf 1597573)) (node (lf 188431) (lf 8265105194513416765456) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 138553095848026) (lf 1728707) (lf 1728707)) (node (lf 13429734148749317144620) (lf 111057050468426) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1812045835) (lf 3309923) (lf 7453376419664914595896) (lf 1812045835)) (node (lf 1035927981531652258) (lf 9150593950447406153752) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16309215443) (lf 1062924286098661384) (lf 16309215443) (lf 16309215443)) (node (lf 13724936101522781798452) (lf 6789149491433807593480) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1204243) (lf 963877532842246168) (lf 1204243) (lf 1204243)) (node (lf 63225610002451) (lf 15033172008) (lf 63225610002451) (lf 63225610002451)) (node (lf 68725987057693) (lf 90166329376804) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599021) (lf 7305739392490930634764) (lf 16980599021) (lf 16980599021))) (node (node (lf 48930482233353) (lf 136352529055808) (lf 48930482233353) (lf 48930482233353)) (node (lf 35737953558553) (lf 981883680853590068) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852564517) (lf 1004413779524010034) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 6567788577942053109796) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 7748434245155675324458) (lf 1409392645)) (node (lf 2214830105) (lf 1008889885857480728) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 9150593986731289870426) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 115456506323026) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 3506545) (lf 115456506216516) (lf 1155085)) (node (lf 10920940896786378424328) (lf 1008892084880932892) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 65426915254343) (lf 1004413776973873164) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781943) (lf 828737106011947016) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 1116999920441557020) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 95661806960684) (lf 31339638579237) (lf 31339638579237)) (node (lf 778331) (lf 105014367256612) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 1062926485121859596) (lf 2105591) (lf 2105591))) (node (node (lf 828750302635278484) (lf 16643981347) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 136901614297269) (lf 9298122882434240004148) (lf 136901614297269) (lf 136901614297269)) (node (lf 15638257863) (lf 1004418177973239864) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 8117333094534983532580) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 1044928579018358826) (lf 4764803079)) (node (lf 1008894837687255184) (lf 810731500105793560) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1053955576127045770) (lf 666607518017028104) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200723052) (lf 1062977070374420584) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 85771571798148) (lf 3391869) (lf 1062977063193772136) (lf 85771571798148)) (node (lf 1053944578863022218) (lf 4295327784) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53332287348761) (lf 1004393986301149204) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445950812216) (lf 666609716570521612) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99516339658901) (lf 878300895061114926) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170901) (lf 131948912050220) (lf 12148170901) (lf 12148170901)) (node (lf 942181) (lf 1004418176765280294) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 747678909788897300) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111115) (lf 1117012567442522202) (lf 14698111115) (lf 14698111115)) (node (lf 12550758555) (lf 13825065024) (lf 12550758555) (lf 12550758555)) (node (lf 136905372803303) (lf 122608834625604) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490079) (lf 8117396144929766834212) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3490139) (lf 891810590539431986) (lf 1122313)) (node (lf 125906229436549) (lf 1134990677303099416) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695889) (lf 122604673859592) (lf 1695889) (lf 1695889)) (node (lf 7986896947) (lf 6789068426640514777096) (lf 7986896947) (lf 7986896947))) (node (node (lf 9346855575561) (lf 1080971122617221136) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040452267) (lf 12214255656) (lf 16040452267) (lf 16040452267)) (node (lf 138003542139091) (lf 1004423673115541524) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 6789149493632830849036) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893319) (lf 878304194132918326) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669479) (lf 1008926169741606956) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990891) (lf 122606955561002) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 8560117993903508357140) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230797) (lf 85771570872336) (lf 121506572230797) (lf 121506572230797)) (node (lf 516151) (lf 1117015860944044096) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 14966227012) (lf 7181262891) (lf 7181262891)) (node (lf 3391789) (lf 8707809048879858073636) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155653) (lf 3162419) (lf 8707854084876131860516) (lf 155653)) (node (lf 121506840682637) (lf 9664036880) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441187619047669792) (lf 123159127523406) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16040943819) (lf 108858027212870) (lf 16040943819) (lf 16040943819))) (node (node (lf 9739988966106397196292) (lf 3318163) (lf 97864320221234) (lf 9739988966106397196292)) (node (lf 1026919682161262724) (lf 131951596797976) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1843345) (lf 1004413776705437704) (lf 1843345) (lf 1843345)) (node (lf 16577880243) (lf 6272631650169745866760) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971784712) (lf 810737553325326360) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1425552) (lf 524328) (lf 1425552) (lf 1425552)) (node (lf 120410684874907) (lf 105013293514772) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 6789167508031340363788) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 1008913531129298998) (lf 12282159239) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 6715425586424339398702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1597603) (lf 1004423674591936554) (lf 1597603) (lf 1597603)) (node (lf 3260675) (lf 891794097865015316) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3375425) (lf 8560118003799113007142) (lf 1204363)) (node (lf 1319055) (lf 85772107743256) (lf 1319055) (lf 1319055)) (node (lf 1459221259480481796) (lf 138554572243056) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1135039063399416036) (lf 1044957722653294666) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5033517067) (lf 3309929) (lf 8560199078488010473528) (lf 5033517067)) (node (lf 22542605918217) (lf 1008892084880736284) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832787605) (lf 1004384090159480844) (lf 14832787605) (lf 14832787605)) (node (lf 8121147479) (lf 6789167505832317108232) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 1116999920173121560) (lf 5570453523) (lf 5570453523)) (node (lf 102816619602099) (lf 1008919572671741992) (lf 102816619602099) (lf 102816619602099)) (node (lf 123709890977949) (lf 1004413778584485924) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606910172) (lf 8560117989505461846028) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 84628054252200188107210760) (lf 14362632278) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35737953542185) (lf 117659824472116) (lf 35737953542185) (lf 35737953542185)) (node (lf 129757943210148) (lf 1044957721042681906) (lf 129757943210148) (lf 129757943210148)) (node (lf 3375377) (lf 747687704002871332) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 7748461266753439596586) (lf 4630814725)) (node (lf 4362346521) (lf 819738698689380376) (lf 4362346521) (lf 4362346521)) (node (lf 15570878600) (lf 122606552866852) (lf 15570878600) (lf 15570878600)) (node (lf 16175194287) (lf 127558314950744) (lf 16175194287) (lf 16175194287))) (node (node (lf 80999653353768227677749252) (lf 3309941) (lf 129750157590596) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 117658213859356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 103367511432038939215052822) (lf 990868890211549196) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440295513) (lf 909801899304763400) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10182836931263069331474) (lf 117660831105064) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 64324987412501) (lf 963869282075574316) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827031) (lf 860285396503117862) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 6272631656766815633428) (lf 2056431) (lf 2056431))) (node (node (lf 3959660571) (lf 16912769148) (lf 3959660571) (lf 3959660571)) (node (lf 1116994424628740248) (lf 1008906378532094006) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16577781927) (lf 1004423675531460664) (lf 16577781927) (lf 16577781927)) (node (lf 3244315) (lf 801730898189238308) (lf 3244315) (lf 3244315)))) (node (node (node (lf 79187223900077411688054791) (lf 3359063) (lf 1062942978333311018) (lf 79187223900077411688054791)) (node (lf 1351843) (lf 8855247886883911794712) (lf 1351843) (lf 1351843)) (node (lf 43435743043599) (lf 860278797419986952) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177961) (lf 129757338304620) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301723143) (lf 3383707) (lf 5301723143) (lf 5301723143)) (node (lf 59926403915789) (lf 131948911886376) (lf 59926403915789) (lf 59926403915789)) (node (lf 1549304248486510616) (lf 81370236354580) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1153058410315186360) (lf 6567779557548658819084) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537312389) (lf 12080021539) (lf 10537312389) (lf 10537312389)) (node (lf 12148056213) (lf 15033172012) (lf 12148056213) (lf 12148056213)) (node (lf 942115) (lf 1044940128051331110) (lf 942115) (lf 942115)) (node (lf 8658034753) (lf 765693308298412052) (lf 8658034753) (lf 8658034753))) (node (node (lf 18143888187405) (lf 1117015865977405536) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980074677) (lf 16643981376) (lf 16980074677) (lf 16980074677)) (node (lf 16712081641) (lf 6376063044) (lf 16712081641) (lf 16712081641)) (node (lf 3260709) (lf 945846087204765732) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286727) (lf 3424565) (lf 6567806593440074252326) (lf 286727)) (node (lf 14832345237) (lf 9664200720) (lf 14832345237) (lf 14832345237)) (node (lf 1597507) (lf 123159664394326) (lf 1597507) (lf 1597507)) (node (lf 15772246187) (lf 1062958376529264710) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731907719) (lf 3473761) (lf 891813885987291192) (lf 9731907719)) (node (lf 56628540137479) (lf 8043708241229526974488) (lf 56628540137479) (lf 56628540137479)) (node (lf 63228026216531) (lf 122604674023432) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867123) (lf 7453223270889304653832) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88520417976457) (lf 107212584779800) (lf 88520417976457) (lf 88520417976457)) (node (lf 16107552912) (lf 123151745286184) (lf 16107552912) (lf 16107552912)) (node (lf 9224371956933029675162) (lf 860280998322323492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 8117333081340843999244) (lf 2072701) (lf 2072701))) (node (node (lf 1253401) (lf 13087752250) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 6863008549512073887796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852597349) (lf 93466273767466) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 1062930883168370708) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3506497) (lf 1062940778772856870) (lf 1597587)) (node (lf 1269903) (lf 9297861658262689251352) (lf 1269903) (lf 1269903)) (node (lf 12027736550504854511682) (lf 8265123242996786741326) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 138554573168868) (lf 115455096979538) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 13624254603) (lf 3309933) (lf 1044936275599753272) (lf 13624254603)) (node (lf 57727112241161) (lf 963856087935975452) (lf 57727112241161) (lf 57727112241161)) (node (lf 1720468) (lf 1004396184787566604) (lf 1720468) (lf 1720468)) (node (lf 16712130803) (lf 8707628889501600137224) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161191059) (lf 10469269532) (lf 14161191059) (lf 14161191059)) (node (lf 102816619585683) (lf 1117010363385823272) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980386013) (lf 990882084351082532) (lf 16980386013) (lf 16980386013)) (node (lf 1007735) (lf 1062926485121695756) (lf 1007735) (lf 1007735))) (node (node (lf 101715094462601) (lf 14631329882) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524279119913) (lf 136351522422836) (lf 66524279119913) (lf 66524279119913)) (node (lf 7047274567) (lf 105015306780722) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 747687705881919524) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000375941) (lf 3244363) (lf 8707691958588081111082) (lf 10000375941)) (node (lf 6510092321) (lf 963853888912719896) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519692063694914) (lf 122607895044152) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8855513644349823500462) (lf 14966227032) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86321394720907) (lf 3424633) (lf 945866980207509578) (lf 86321394720907)) (node (lf 90068884532267569981440010) (lf 136349911810076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 135804116066455) (lf 1044957718492545036) (lf 135804116066455) (lf 135804116066455)) (node (lf 70926621122617) (lf 8707908112678497615880) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 86321931657363) (lf 107214597963820) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987297813) (lf 12214255660) (lf 64324987297813) (lf 64324987297813)) (node (lf 12986944728738600517664) (lf 105014501081126) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2023647) (lf 8560027921910960783380) (lf 2023647) (lf 2023647))) (node (node (lf 10537361555) (lf 1008923975214694486) (lf 10537361555) (lf 10537361555)) (node (lf 32439015923739) (lf 9150566945342316298294) (lf 32439015923739) (lf 32439015923739)) (node (lf 62129454243881) (lf 1062950674377728056) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473693) (lf 8707664933691781955620) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355786375) (lf 3211609) (lf 828760193877082162) (lf 13355786375)) (node (lf 1351717) (lf 9150404799263056248856) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 860285394489851912) (lf 13893198023) (lf 13893198023)) (node (lf 2105585) (lf 6272523563778688778248) (lf 2105585) (lf 2105585))) (node (node (lf 11745239183) (lf 3539327) (lf 11745239183) (lf 11745239183)) (node (lf 25841409253391) (lf 819754091852234792) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133398212635) (lf 909808494965243924) (lf 51133398212635) (lf 51133398212635)) (node (lf 140754200363192) (lf 7748371178268217606156) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1237015) (lf 963869282075697204) (lf 1237015) (lf 1237015)) (node (lf 65424767508531) (lf 963883575726948396) (lf 65424767508531) (lf 65424767508531)) (node (lf 1990885) (lf 105014501474342) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 8707664924895688933396) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478164982626875818004) (lf 1135043458626453624) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16912957620) (lf 1117005965339246656) (lf 16912957620) (lf 16912957620)) (node (lf 8255283307) (lf 127556167467076) (lf 8255283307) (lf 8255283307)) (node (lf 3309863) (lf 90167738662948) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 8560054953404329705510) (lf 1138821)) (node (lf 270351) (lf 123154966773776) (lf 270351) (lf 270351)) (node (lf 680003) (lf 123159932829786) (lf 680003) (lf 680003)) (node (lf 68726792478765) (lf 122608835002438) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 684626317392527492) (lf 3162467) (lf 1044936275599589432) (lf 684626317392527492)) (node (lf 100617059360903) (lf 9150548914451132366872) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512451469747699730) (lf 1044909887320743944) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936103172250681444) (lf 8707601867903835865096) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1187981) (lf 13087473688) (lf 1187981) (lf 1187981)) (node (lf 30240126951443) (lf 13825065000) (lf 30240126951443) (lf 30240126951443)) (node (lf 68725987057755) (lf 860288694903832612) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619436) (lf 7748434228663000907788) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 31337759285257) (lf 524323) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813337) (lf 12080119860) (lf 31339772813337) (lf 31339772813337)) (node (lf 7315693637) (lf 97862910771250) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 1044916485195890708) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 8707908129171172032550) (lf 1409359877)) (node (lf 1826967) (lf 83567179005976) (lf 1826967) (lf 1826967)) (node (lf 14430101703) (lf 9150566962934502342742) (lf 14430101703) (lf 14430101703)) (node (lf 7584211023) (lf 1044957723190165586) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 3375473) (lf 1062950674914705464) (lf 13624369291)) (node (lf 57728185999369) (lf 7896017197248293535772) (lf 57728185999369) (lf 57728185999369)) (node (lf 48934106587207) (lf 122604942295052) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 828737104132898824) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 963877533110681628) (lf 14161240211) (lf 14161240211)) (node (lf 8929061900174174208146) (lf 1117015860944044072) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1135030266232520860) (lf 1062954526426628132) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 909375) (lf 891789699818504204) (lf 909375) (lf 909375))) (node (node (lf 101715631349897) (lf 15033983072) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524816023577) (lf 8043744285419708792884) (lf 66524816023577) (lf 66524816023577)) (node (lf 6912794663) (lf 122607895085112) (lf 6912794663) (lf 6912794663)) (node (lf 3227925) (lf 7305676355290286866468) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1105927) (lf 3457359) (lf 8707755008982864412714) (lf 1105927)) (node (lf 10805780625) (lf 783709902341521432) (lf 10805780625) (lf 10805780625)) (node (lf 99740291233317385788735498) (lf 14966227007) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323242088) (lf 122610311397468) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 79174300680324) (lf 3187075) (lf 1062964968565866578) (lf 79174300680324)) (node (lf 837765199679471754) (lf 9298122869240100470812) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1108007568553853078) (lf 122604942688268) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926621024345) (lf 6272559594774731063308) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10537312403) (lf 117660831105068) (lf 10537312403) (lf 10537312403)) (node (lf 101716973740197) (lf 524332) (lf 101716973740197) (lf 101716973740197)) (node (lf 1153045214564941984) (lf 909832139229970470) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445859000902036996286) (lf 6789149498030877360148) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627475) (lf 1117010368419266646) (lf 12550627475) (lf 12550627475)) (node (lf 12550824107) (lf 136351925076026) (lf 12550824107) (lf 12550824107)) (node (lf 13282160193960349040680) (lf 122607895478328) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408159) (lf 7453313358275015016484) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 891810587452407858) (lf 13355901063)) (node (lf 88255274378863047984037892) (lf 1008889885857677336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8781650092016033906830) (lf 1004403881100640264) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 8559919828922833928200) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 13087408144) (lf 13892968591) (lf 13892968591)) (node (lf 11142328850567594819598) (lf 1008905279020367912) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357895706) (lf 81370236518420) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 8707601870102859120652) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691175955) (lf 1008905279020490804) (lf 3691175955) (lf 3691175955)) (node (lf 101717107957911) (lf 1008923970718318636) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990887) (lf 828755794152849450) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 7453313349478921994260) (lf 17249018081) (lf 17249018081))) (node (node (lf 86322065875085) (lf 8264825971336519286800) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 1080983764853276736) (lf 1564735) (lf 1564735)) (node (lf 7449960491) (lf 129757338239044) (lf 7449960491) (lf 7449960491)) (node (lf 3162411) (lf 891802893958037540) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 828753595465138214) (lf 1138823)) (node (lf 778255) (lf 9150548910053085855760) (lf 778255) (lf 778255)) (node (lf 178127595151426) (lf 131956428636256) (lf 178127595151426) (lf 178127595151426)) (node (lf 13429788191944845590572) (lf 122609103208522) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2885787659) (lf 3342691) (lf 891813887195267128) (lf 2885787659)) (node (lf 1035923583015338118) (lf 9150666008041444212760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430134419) (lf 1062972116733624328) (lf 14430134419) (lf 14430134419)) (node (lf 13724936103172250566708) (lf 747672310840082440) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3422724115) (lf 1008895936929988632) (lf 3422724115) (lf 3422724115)) (node (lf 63225878437907) (lf 16107044904) (lf 63225878437907) (lf 63225878437907)) (node (lf 1567320846489067610) (lf 122606552907812) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980599005) (lf 7453313345080875483148) (lf 16980599005) (lf 16980599005))) (node (node (lf 48932092911641) (lf 13825064995) (lf 48932092911641) (lf 48932092911641)) (node (lf 66524816023607) (lf 1008905279020466228) (lf 66524816023607) (lf 66524816023607)) (node (lf 6778560549) (lf 1004418177570586674) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 6789149506826970382372) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 801734199945347114) (lf 2483134469)) (node (lf 2214830097) (lf 1080947480969150488) (lf 2214830097) (lf 2214830097)) (node (lf 1908935) (lf 9150666047623862812768) (lf 1908935) (lf 1908935)) (node (lf 110620845065368920025317422) (lf 122609640308818) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 15944059559947) (lf 3539313) (lf 127550328864836) (lf 15944059559947)) (node (lf 1400875) (lf 1080949679992602652) (lf 1400875) (lf 1400875)) (node (lf 48934106488855) (lf 945832893937762316) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 74772696825864) (lf 16577650871) (lf 16577650871))) (node (node (lf 29138736029715) (lf 1135014318951071772) (lf 29138736029715) (lf 29138736029715)) (node (lf 31339638579221) (lf 11677319212) (lf 31339638579221) (lf 31339638579221)) (node (lf 778327) (lf 90167738884132) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 8707854071681992327180) (lf 2105583) (lf 2105583))) (node (node (lf 828746454143238280) (lf 16644333688) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136901614297241) (lf 8855446060660679245876) (lf 136901614297241) (lf 136901614297241)) (node (lf 15638257831) (lf 101160975851576) (lf 15638257831) (lf 15638257831)) (node (lf 3375385) (lf 8560054952304818077732) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617368583) (lf 3195219) (lf 1062942977796276266) (lf 2617368583)) (node (lf 303139) (lf 98966247473176) (lf 303139) (lf 303139)) (node (lf 1053962173196812426) (lf 1004384089891045384) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657395039200723048) (lf 127556167565416) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 8633913991695749628042) (lf 360488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 66526426882073) (lf 1004396185324437524) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445145505848) (lf 8707529812508821061644) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537345173) (lf 11678277678) (lf 10537345173) (lf 10537345173)) (node (lf 99517816152213) (lf 136347495432236) (lf 99517816152213) (lf 99517816152213)) (node (lf 876647) (lf 105014501244966) (lf 876647) (lf 876647)) (node (lf 8658067553) (lf 6567806583544469602324) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698373275) (lf 1135026965952036954) (lf 14698373275) (lf 14698373275)) (node (lf 16845856939) (lf 14362001472) (lf 16845856939) (lf 16845856939)) (node (lf 16712016103) (lf 111057050353732) (lf 16712016103) (lf 16712016103)) (node (lf 3522847) (lf 8560118002699601379364) (lf 3522847) (lf 3522847)))) (node (node (node (lf 22541129293831) (lf 3539291) (lf 909824989048946738) (lf 22541129293831)) (node (lf 98967120789636) (lf 113259898847256) (lf 98967120789636) (lf 98967120789636)) (node (lf 16175079631) (lf 891817738707189768) (lf 16175079631) (lf 16175079631)) (node (lf 8255332435) (lf 666607517547266056) (lf 8255332435) (lf 8255332435))) (node (node (lf 18143082815497) (lf 878287699444989976) (lf 18143082815497) (lf 18143082815497)) (node (lf 11745419407) (lf 1008906378532012072) (lf 11745419407) (lf 11745419407)) (node (lf 121510733439131) (lf 1044916484390510612) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599019) (lf 7305658327697637818380) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282175639) (lf 107214598045750) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669463) (lf 1080987063388209196) (lf 135802102669463) (lf 135802102669463)) (node (lf 1925315) (lf 891817740988891178) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 8707691946493453205524) (lf 3187075) (lf 3187075))) (node (node (lf 14832345243) (lf 8264843985735028801552) (lf 14832345243) (lf 14832345243)) (node (lf 516143) (lf 1135030259721961536) (lf 516143) (lf 516143)) (node (lf 16040960235) (lf 909835982755938374) (lf 16040960235) (lf 16040960235)) (node (lf 3359023) (lf 945846089486581796) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 286725) (lf 3277107) (lf 8707908128071660404772) (lf 286725)) (node (lf 14832378013) (lf 1008885487811002384) (lf 14832378013) (lf 14832378013)) (node (lf 1441222253865320504) (lf 136353267253326) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16040943787) (lf 122608834773062) (lf 16040943787) (lf 16040943787))) (node (node (lf 9740061023700435124228) (lf 3375457) (lf 8707908135768241799218) (lf 9740061023700435124228)) (node (lf 1368103) (lf 136349643374616) (lf 1368103) (lf 1368103)) (node (lf 1974417) (lf 945830694914506760) (lf 1974417) (lf 1974417)) (node (lf 16846315731) (lf 6567779555349635563528) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971768328) (lf 810731500307120152) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1966254) (lf 113254932676648) (lf 1966254) (lf 1966254)) (node (lf 138003407790235) (lf 122605479559188) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 765688907030675468) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 1116999922186387510) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 11677466670) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8929278100447367282850) (lf 1044940128319766570) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 8560199058696801173524) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 3408193) (lf 8707691956389057855526) (lf 1335435)) (node (lf 1564833) (lf 7895909108658213191704) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 138555109113976) (lf 1630279) (lf 1630279)) (node (lf 131957302051044) (lf 1062972121162809418) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9597722763) (lf 3342697) (lf 945857082723811384) (lf 9597722763)) (node (lf 57727112241189) (lf 1080949679992406044) (lf 57727112241189) (lf 57727112241189)) (node (lf 1802450) (lf 1004392886252634124) (lf 1802450) (lf 1802450)) (node (lf 8121147447) (lf 765686708007419912) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 1135014318682636312) (lf 10134659219) (lf 10134659219)) (node (lf 100617462112403) (lf 1135020364117164072) (lf 100617462112403) (lf 100617462112403)) (node (lf 16980353243) (lf 1004418176631062564) (lf 16980353243) (lf 16980353243)) (node (lf 1056891) (lf 8707691942095406694412) (lf 1056891) (lf 1056891))) (node (node (lf 84628054252200188107194376) (lf 14362001475) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35737953542169) (lf 119858847760436) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892455) (lf 1062954527366152242) (lf 1892455) (lf 1892455)) (node (lf 3408145) (lf 8117315080136474017828) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 828755795830571050) (lf 9463472261)) (node (lf 6509830169) (lf 83567179038744) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 122606687084582) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 129749620613208) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887580933094851559428) (lf 3342709) (lf 909835984165224518) (lf 9887580933094851559428)) (node (lf 90068884532267570048622626) (lf 119857237147676) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 103367511432038389123694614) (lf 1004423672578670604) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528440295481) (lf 1044909887320686600) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182836929063844724740) (lf 123158389325864) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 1008905279020367916) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827023) (lf 1004400584578973734) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 6789140490831622602772) (lf 2056415) (lf 2056415))) (node (node (lf 6107144219) (lf 16913031292) (lf 6107144219) (lf 6107144219)) (node (lf 136351858475160) (lf 1116992771199598646) (lf 136351858475160) (lf 136351858475160)) (node (lf 15503777959) (lf 1044940129259290680) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 7305712384087305895972) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 828760192534904882) (lf 9597689991)) (node (lf 1368227) (lf 9297969744653746339864) (lf 1368227) (lf 1368227)) (node (lf 61028197556239) (lf 1004393985495842824) (lf 61028197556239) (lf 61028197556239)) (node (lf 17248952557) (lf 5460866824533992112136) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301985295) (lf 3408255) (lf 5301985295) (lf 5301985295)) (node (lf 1351104630041640972) (lf 136347495268392) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1549304248956297240) (lf 122605479165972) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 140754200477880) (lf 6789140486433576091660) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12147990677) (lf 13087703092) (lf 12147990677) (lf 12147990677)) (node (lf 828761849185206420) (lf 16107044908) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 106994141370981130044981282) (lf 1044957720237375526) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 6789203541226405904404) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129237020685) (lf 1135030264486920288) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980074653) (lf 16912449600) (lf 16980074653) (lf 16980074653)) (node (lf 1117024664621465828) (lf 14965997636) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309861) (lf 90165859614756) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 6789167522324991524902) (lf 155659)) (node (lf 14832345229) (lf 1008885487811166224) (lf 14832345229) (lf 14832345229)) (node (lf 565315) (lf 131955757547606) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 1062972120894373958) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268778631) (lf 3490145) (lf 909828284765208632) (lf 10268778631)) (node (lf 88859811120685952419553314) (lf 8265069170114444247064) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 50033618214931) (lf 990866691188293640) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528306159669) (lf 738665111585325064) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 9731940489) (lf 10200834072) (lf 9731940489) (lf 9731940489)) (node (lf 1966224) (lf 131948912050216) (lf 1966224) (lf 1966224)) (node (lf 9224371956933029609626) (lf 1004396186398179364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084845) (lf 8560054939110678544396) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13745439023113) (lf 963877535123947578) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 819754092523339828) (lf 1515577) (lf 1515577)) (node (lf 7047258181) (lf 122606955954218) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 81371645804564) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 1044926379995103270) (lf 7158066364012550996100)) (node (lf 1826971) (lf 83565836828696) (lf 1826971) (lf 1826971)) (node (lf 12027664488512300269574) (lf 8855446074954330406990) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1957999) (lf 122609640079442) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 3342701) (lf 1062950674377670712) (lf 11476787339)) (node (lf 31338833158153) (lf 981870486713892892) (lf 31338833158153) (lf 31338833158153)) (node (lf 14765670548) (lf 1004400582834143244) (lf 14765670548) (lf 14765670548)) (node (lf 16712130791) (lf 8707664918298619166728) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 10940022812) (lf 12013723795) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 1080983764853276712) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101304989) (lf 1004423674189283364) (lf 15101304989) (lf 15101304989)) (node (lf 1007727) (lf 76973599129612) (lf 1007727) (lf 1007727))) (node (node (lf 88520954912905) (lf 15033172003) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279119897) (lf 138550545711156) (lf 66524279119897) (lf 66524279119897)) (node (lf 7047274535) (lf 97864320278578) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 6567806592340562624548) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074117765) (lf 3293515) (lf 828755797709619242) (lf 11074117765)) (node (lf 10805813401) (lf 1008889885857513496) (lf 10805813401) (lf 10805813401)) (node (lf 12175256455500754599946) (lf 122609103093823) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974385) (lf 1044957723861254236) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720901) (lf 3449251) (lf 8560280153176907939914) (lf 86321394720901)) (node (lf 102816082649227) (lf 138548935098396) (lf 102816082649227) (lf 102816082649227)) (node (lf 1108007568553951430) (lf 1062926485121916940) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077785) (lf 1062924286635638792) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 99516071190675) (lf 4496818220) (lf 99516071190675) (lf 99516071190675)) (node (lf 11363716797751741530132) (lf 1008906378532012076) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 106390194929471084095537184) (lf 91265841004582) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023615) (lf 8707601874500905631764) (lf 2023615) (lf 2023615))) (node (node (lf 10537361547) (lf 1008923977362178134) (lf 10537361547) (lf 10537361547)) (node (lf 67623924949035) (lf 9150593966940080570422) (lf 67623924949035) (lf 67623924949035)) (node (lf 66528037642341) (lf 1062972119954849848) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490077) (lf 801730901410463780) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3277145) (lf 8560118010396182773810) (lf 11208351879)) (node (lf 29140078370853) (lf 837753097870065688) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040714443) (lf 1004400582565707784) (lf 16040714443) (lf 16040714443)) (node (lf 1990771) (lf 6789032397843495747592) (lf 1990771) (lf 1990771))) (node (node (lf 13892722831) (lf 878285499884830736) (lf 13892722831) (lf 13892722831)) (node (lf 61026049810471) (lf 98960341893160) (lf 61026049810471) (lf 61026049810471)) (node (lf 67626072694859) (lf 1004413777510744084) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 738667310608580620) (lf 2056315) (lf 2056315))) (node (node (lf 1677910035) (lf 963877534721294388) (lf 1677910035) (lf 1677910035)) (node (lf 93696104730989123407855638) (lf 981897974504865836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876163) (lf 91267250511910) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 801722105317441556) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478164982626875817996) (lf 5756068777307456864272) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 138550948823196) (lf 1135020364117164096) (lf 138550948823196) (lf 138550948823196)) (node (lf 7315742795) (lf 127550328922180) (lf 7315742795) (lf 7315742795)) (node (lf 3326247) (lf 7748524313849688014884) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 8707628905994274553894) (lf 1204357)) (node (lf 221207) (lf 136349106503696) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 131956025983066) (lf 1630403) (lf 1630403)) (node (lf 68727060930605) (lf 945866978798223434) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1138699) (lf 3195235) (lf 1062950674377506872) (lf 1138699)) (node (lf 127005875364007) (lf 8265123213309972791320) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512453668770955282) (lf 1044957718224109576) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250681396) (lf 738665113464373256) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1187977) (lf 927848735823216664) (lf 1187977) (lf 1187977)) (node (lf 63225610018867) (lf 14362001448) (lf 63225610018867) (lf 63225610018867)) (node (lf 53332555816989) (lf 1004403882979688484) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227619420) (lf 801717707270930444) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 48929945329673) (lf 1335360) (lf 48929945329673) (lf 48929945329673)) (node (lf 66524279136309) (lf 927840484519837748) (lf 66524279136309) (lf 66524279136309)) (node (lf 7315693605) (lf 122607492431922) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 1062930883705405460) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 1062940779310055462) (lf 2483101701)) (node (lf 1826959) (lf 10200875032) (lf 1826959) (lf 1826959)) (node (lf 15503909063) (lf 9298140915524447191126) (lf 15503909063) (lf 15503909063)) (node (lf 7584210991) (lf 1062964968028889170) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624500363) (lf 3457393) (lf 945864778902454340) (lf 13624500363)) (node (lf 10920940896786378440740) (lf 100066027552796) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 65426915254355) (lf 891789698409218060) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880247) (lf 8560117987306438590472) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 981891931620196380) (lf 14161436819) (lf 14161436819)) (node (lf 8929061901273685835922) (lf 1135030259721961512) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1826911) (lf 1062939679261450276) (lf 1826911) (lf 1826911)) (node (lf 115457138689183988937637950) (lf 945832895347048460) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6789122479188201341064) (lf 16107462768) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279021593) (lf 8265105214304626065460) (lf 66524279021593) (lf 66524279021593)) (node (lf 16040927463) (lf 1004411580903374904) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 7748398213060121411620) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3490127) (lf 891806192492920874) (lf 1006706695)) (node (lf 15100813465) (lf 95667712540696) (lf 15100813465) (lf 15100813465)) (node (lf 1053962173398212802) (lf 630578720997998600) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323242088) (lf 1062977068226936936) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 85771571798154) (lf 3219847) (lf 1062977062656868440) (lf 85771571798154)) (node (lf 1053944579064422562) (lf 98959536521256) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9076798001593970114710) (lf 1004392886789505044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 6789068428839538032652) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12147925139) (lf 136350381572140) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740181) (lf 113254932676652) (lf 101716973740181) (lf 101716973740181)) (node (lf 843877) (lf 1004413778718703654) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 747678907909849108) (lf 2105473) (lf 2105473))) (node (node (lf 14698111123) (lf 1135024766928781398) (lf 14698111123) (lf 14698111123)) (node (lf 12550824091) (lf 8855419042361449857082) (lf 12550824091) (lf 12550824091)) (node (lf 13282196222757368004648) (lf 108864469516356) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440927) (lf 7748461263454904713252) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 945853783786160178) (lf 13356032135)) (node (lf 88255274414891845003001860) (lf 1080947480969347096) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1843407) (lf 105012487815176) (lf 1843407) (lf 1843407)) (node (lf 7852679219) (lf 8707493781512778776584) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 963877532305375248) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11745452199) (lf 1135006070465789992) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825607806998102042) (lf 122605479329812) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8255332443) (lf 738667312487628812) (lf 8255332443) (lf 8255332443))) (node (node (lf 5838921751) (lf 1008913530995081268) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669491) (lf 1080981565829988396) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892547) (lf 1004403883382341674) (lf 1892547) (lf 1892547)) (node (lf 17248952545) (lf 828743701202665492) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537361557) (lf 9150269686876188377104) (lf 10537361557) (lf 10537361557)) (node (lf 532543) (lf 1117012562409111616) (lf 532543) (lf 532543)) (node (lf 8255266891) (lf 12818743364) (lf 8255266891) (lf 8255266891)) (node (lf 3309867) (lf 8560199067492894195748) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 7305739406784581795878) (lf 1204359)) (node (lf 86441664369572614215221262) (lf 9150593946049359642640) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 178125514752004) (lf 136354475212896) (lf 178125514752004) (lf 178125514752004)) (node (lf 139104396091627) (lf 990902975072010314) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5033271307) (lf 3178857) (lf 8707755016679445807160) (lf 5033271307)) (node (lf 1035927981061849222) (lf 85764860084252) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16309248211) (lf 74774576095240) (lf 16309248211) (lf 16309248211)) (node (lf 2023543) (lf 8117315064743311228936) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 1008913529116033048) (lf 5570207763) (lf 5570207763)) (node (lf 92487031301390908245950482) (lf 16643981352) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1567320846287716380) (lf 891817740586237988) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 17249050861) (lf 7748461250260765179916) (lf 17249050861) (lf 17249050861))) (node (node (lf 48932092846089) (lf 13825761358) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339772715033) (lf 1080962874132135988) (lf 31339772715033) (lf 31339772715033)) (node (lf 15906709733) (lf 122607492595762) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 747687702660694052) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 828755794488393770) (lf 4630618117)) (node (lf 4362346525) (lf 1116976278524985368) (lf 4362346525) (lf 4362346525)) (node (lf 1630345) (lf 9298276029010826690656) (lf 1630345) (lf 1630345)) (node (lf 16175194347) (lf 122610311200856) (lf 16175194347) (lf 16175194347))) (node (node (lf 24740152582155) (lf 3178869) (lf 129749620555844) (lf 24740152582155)) (node (lf 32438747504683) (lf 1116978477548437532) (lf 32438747504683) (lf 32438747504683)) (node (lf 65426915254295) (lf 1004418175020449804) (lf 65426915254295) (lf 65426915254295)) (node (lf 9150697582724241866934) (lf 1062924286098440200) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29139004497941) (lf 327715) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864371) (lf 819754091852234796) (lf 64325255864371) (lf 64325255864371)) (node (lf 778319) (lf 122606553301028) (lf 778319) (lf 778319)) (node (lf 2105567) (lf 8707908114877520871436) (lf 2105567) (lf 2105567))) (node (node (lf 828750302635278472) (lf 16643981379) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 136901614280857) (lf 9298167918430513791028) (lf 136901614280857) (lf 136901614280857)) (node (lf 16040911047) (lf 105015709204536) (lf 16040911047) (lf 16040911047)) (node (lf 3408153) (lf 8707628904894762926116) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764852231) (lf 3227987) (lf 8707854088174666743850) (lf 4764852231)) (node (lf 319523) (lf 7600869289869380583448) (lf 319523) (lf 319523)) (node (lf 8634058124478159274122) (lf 860277697908342792) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200706664) (lf 127551134302303) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3154255887) (lf 3506557) (lf 3154255887) (lf 3154255887)) (node (lf 24741897609229) (lf 117653515894824) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769369) (lf 1004400583371014164) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775456441) (lf 666609718449569804) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 99516071190661) (lf 13087653934) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622757) (lf 13825065004) (lf 12416622757) (lf 12416622757)) (node (lf 942183) (lf 122606687289382) (lf 942183) (lf 942183)) (node (lf 8658067521) (lf 6789167512429386874900) (lf 8658067521) (lf 8658067521))) (node (node (lf 8043618171440365453450) (lf 1080987068958376032) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16845856923) (lf 14630469696) (lf 16845856923) (lf 16845856923)) (node (lf 136905372803301) (lf 122609103093828) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178789) (lf 8707691955289546227748) (lf 3178789) (lf 3178789)))) (node (node (node (lf 22541129293829) (lf 3178845) (lf 8707809056576439468082) (lf 22541129293829)) (node (lf 125356406513826) (lf 117657945423896) (lf 125356406513826) (lf 125356406513826)) (node (lf 15101190289) (lf 1004411577682149384) (lf 15101190289) (lf 15101190289)) (node (lf 8255332403) (lf 8707529810309797806088) (lf 8255332403) (lf 8255332403))) (node (node (lf 10035172900632860393480) (lf 107212584583192) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16040452263) (lf 1080963973643681832) (lf 16040452263) (lf 16040452263)) (node (lf 138003542139083) (lf 1044957719029415956) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 747674509863337996) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429659287) (lf 12215148598) (lf 14429659287) (lf 14429659287)) (node (lf 100617327796375) (lf 1117015860944044076) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925283) (lf 1004411579963850794) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 828743703081713684) (lf 3219847) (lf 3219847))) (node (node (lf 88521223348365) (lf 79167790317584) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564859) (lf 1135039055815114816) (lf 1564859) (lf 1564859)) (node (lf 16846266603) (lf 1004413780866187334) (lf 16846266603) (lf 16846266603)) (node (lf 3408175) (lf 1044925280483475492) (lf 3408175) (lf 3408175)))))))
set_option maxRecDepth 524288 in
private def p33201 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x159685891130cee41b42b285630ac2157c0a98097004a17242c485710ada1e7c8ce90af0b4a20cc3be87f522be411c171918f85960f2c1ac8334a2bf00fc8c7515d8cd24556391862ca227457c8579093081e168c7ec825d02a6025c00e80150b1215bc2b48dbf1b864674419877d0fea212c44a879f1e4202b405480a70156428c82385fb0ace11442d78461204616b484e843b0ae215a40878095053a05fc1758239059a080c0d784b107961c8c1f8479f8b1242c40a99093233a20ec3c587e7106e1e0c3cf85a31fb209748c88025003a15c42b691ab2146444c823915504ee0ce41a1915d20d9444e41d878b0fce20cc3be87f50b463f6412e9093012e00742b8856904ea0b7c2fd82a70592444c81151ab84ba025c01280151b7e370c05b80b50162411c16f80cb229a09e40f08f77067245440b551a9835e08e28afc1530b12424c207919d10661df444a915f214602dc82382610be2159c2d6843f21394676207841ca2bf17bc0a9919d1fb2424c20780250b12225421f909d0b5a159c130826322be411a8cec6110b9209b42d251979152235444a511385d60a720a9d0b12226054c7ec919d232e424a8d3c4130bde159a8d2c6750cee429c09b906ca3471c4c34d51778ae215ac1709176a343097401e82e504f1467e2f7861aa33b15c42b7834d06863ddc8368049025600ba8cbd1970fce1e2c41d815323373f64022840f22e9465e0a98fd9008a0974889858904ee09e48aa904705be3c848bcc04722f1464e12e8279229a0d0c7bb812b20d9054e88985710096424c2c481531e4200fc8c99199232e09f28ccc40f0849465e19c85a3215e15c42b7804b005e046c85885890ad620cc41b877d0f062014455835920da098c33b832107960b6c82391958be20b8c30d51938c9e45f608b830e82a7444c2b8856f009600bc08880d104fa02540a990fb049e06ea8bbc2db208d444e2b8801322ee45f4849804322263dda8bed1771fb200f48be8f20a323168c7ec8045212545fe06881f503fe08e28bdc06900ce004c08683db047145de8bf904722ee01ac811909322f63f64036909d0b5a104402a801f0b121084419877d107e10c423085a3215e097c858856f0ad6463c2f7845b2145463e2c4842110661df444a85670cee457e8af906ca31b10848c5c61d231320dc8c3c8c9115545fe8bb806b2046424c8bd8fd90b4642bc2f8806d213a097c208858922fe45f4790809d084220cc41b877d0f061fd43cf88ab0592032430d918585d6460e07c91818c9e0c228bec06900ce004c6df8dc322f90436101810d01a145fe0348067002636fc6e182e31e4245f608780d1040607e411c517b80d6408c12f806900ce007c00990b10b1215c42b68dbf1b860a9c13b8339069a0d0c7bb906d066a0f541eb9047047209d40d7820102523c828b9c34322e6411a8bbc06d213a45dc8495179821e03528bbc7e70f1620ec20891758b12108a8abd1570fe945ce16d83d520d945562b88569054e45528b8c46108da42742d6805b086145ae3c388c30d3545967ec82e50c2200f4858825d0b1215c42b6840f0b4a45ac8b2914d04f241b47bb833902560cd41e583d5208e02742f8916f85961fd43be916d906610928b5c40f22d316248b3c7e70f1620ec212516584c616242d08fd921620b941a18278a2c70c4413185890ae215bc2b48dbf0cee159c2d685af213a408c03b843b053e458635e81890711457e2b8856d06b245761ea8334a2b70b8c16f90af0b463f628acc84b22af23544195155a0460bdc14e515385c20b9482380ab1e4109d601f826105be167413a5151835e06a411c514f8b32010c212514d8b360d3413c514b8d7a062426951498482087c2a787d3228f239444347a781c2187430d875b0e2e041446d88dd0f4d45163f287b791661eda8a1c21f10ee23743ea51418f862244468513f8c06161c01482daa27b1bfc286513b8b4209fa89cc0ab01a144ce20c9132a26f16f41bc8073053d44d60938239035605aa899c60d016e116a898c35f1efd44be1ac8f6e8fdf001c00287eea25b02ac895c2f705b104a60b58025024e044c06841278252049c11c511fa23e1faa894c5470c9611d23f7c677063d1e3e3c787ee908f2214423512785ee0c22892c8d51095448e3be883ea243001c00085af0521447e46a889ea23b23543fa511b82fe08e2430c78710c144662d68430a22f1dfc45051158bae157c34a511386ca09f2403c787100d21063bf8840a22309941b1827ca21f1684140484f909e1fda886c26504f9213e3c5884e850309941404f2b9e563ba2885c8d50fd5442676883611dcd441e1328284a20b16bc2eb4f2b8b423caa881c107220322343d5c8b90f5543fe0c18187005d18b6316856b0c5106160c28181005d43f62a180ef01d600bc250850d0a16182422d50fb82f605e401750f98dfe074c28650f781be041287ac077053d236640c88e511b143ce1fb840aa1e30d5c877c12b066543b687683a907220e9458050eda1da2f1c1c98b10a1db0e5c1d68af8a1d743ac87683af072e29a2876d0eb178e0e5453c50eb87520e441d38a6ca1d32a1c60f84db1821439e2c686d10d2943961b983c4a1c7097413a50e1874e0ea4492441f881e107a86fd0df21c200cc01b8ed0a1c3437c73c803d1ccd437e01a803b008239a286ec24d0811) (ReplayFast.packedGroup 6 0x466e88e87dea32f19dc08e8147063e20143d851938df61db43aa518f882e151c2a2843aa30b1b7c3708754a2f7065c0a35177860202c407a845aa2eb0294164480591aa20128b9cb650c2e3082141c26506c601441415171a2e20abc1548f9ea2e340741528fd0838307042cd8597218907067f585931fd906f60de8223038145a609b84a286df0fec1b7442180721084042815382a620d286ec3f721b9459e01c8420a2cb105c03880f508750a76133807705fe0a728b1c3732155456e0568458a2a7074c0e784588ffb23943fe41eb8a7215440f5912b91121f2646e87c8a1eb05fc0df46fb8dfa1bec2c340db8a2e2d8a06bc0d7002a036a877c267053942ae13390f4a14f18dc32e4dc1815a11726dec59f0c02189a4b2c539049a43742a8893f905a223e448888e91571684450c04f050121960268127005d212e37c81c907a11fd61ff87090c7e1d523f5c5410a5e15523cfc54307fe1c2c3aa479785061e4602884b08f17177437147878d1604dc19947838ace465c30e477f868a04740a4477d87620e7c5e146738b2209da314c5b500c610ca2b1d0e30a97021c13dc7e102a7235c3cb410d8ada15c42c48153215a16842cf8fd9215e424c858825d008a45947908563021a453413c91931eee0ce41a1854b009a08248368833066a1df41e583d50fea411c2f882cb012e0362086c153215a16847ec859f215e424c2b1827b22ca3c842b8856f0ad636fc6e182e122a619cc8bb904720460b641ed82a505f23ad4023810d22f6043c11c90fb0129158e3f3878b1076152e0a990ad212616848cd427b82a642b484985a11fb2011412e90b10b3e42bc2c485710ad6438c13b82e122a645ca0a9c5890ae215b485881531d6a1e7c2b190a3082609ec7ec825d056618a481185af00b2424c8b6877d0fd60a4c1b4854b04ee0ce41a683431eee43bc836454b8fc21dfc3cb88a10a951bb608a80d48ce715c42b582e122a644ac823462982a63ad413d8fd9056609743cf90b10b1215c42b690930c5219cc13b8339069a0d0c7bb906d02560cd419983d50312411c13a8f21009a08240b581bf04aa036a339c1531d6a424c3cf85632146104c8b4462982a63ad484985c904f616943cf85632146104c2c4856f0ad219cc03b843b08e611e48b381531d6a09ec7ec82b304ba1e7c85885890ae215b42b58dbf1b8609dc19c834d068618a47bb906d0e361c7c095833307021d52339c1530bb31724222454b84be16bc15680590522021c8c285d484f7054c75a90930f3e158c85184130b12168c8578421106a1dfc45088330efa225442585ef0b921ba485885710ade15a46df827b002a007404b845108c2152c2ec82ad20461bb414f85ad04fa42741ac91610875152e0a98eb50f3e158c85184130b4642bc84985ef0b121084419877d109609ec04b845108c2007400a88390f0e230c41b87831156225485885c90ae215bc2b48dbd1b82186432986510a961b0c2e885cb127e469c13e8b210ce619d422288650e6e429c21d84b111c6132c299852d0f2206f45518b1b110e28dc11d85528a9709ec2c481531d6a1e7c2b190a30826424c210801510721e1c46190b10ae209f419c869c84f7054c75a90930f3e158c85184130b12168c8578421106e1e0c45588350efe2284419877d112a17bc2e486e9216215c42b7856d0ad236fc6e18dbd1b82152c156902321561bb430c85d10ca226ec61391a7088a19c43398677234a01dc87a906d005e09ec4b2829d07020cd417f91478e021d524b2c7570ee22f9460f8737049a154c8a388e28ddb25942e9861716d11ba6376873b0dd125963468693234e098c4b2835920d942ae0a98eb50a960ab481190930f3e158c85184130b12168c8578421106e1e0c45585ef216215c42b485ad0b9a427430c861b00ee1c4c14e90ab05ee411c8ad8f21009e457e10780d88a97054c75a90930f3e158c85184130b12168c8578421106e1e0c45588350efe22842f790b11b7a37042a585d922c6172c8af516382a63ad43cf85632146168c85790932162104c2c48421106a1dfc450893f10661df444a91a70bae19dc347906d06b22bc28afc58902a63ad43cf85632146104c849842110721e1c46188350efe228488a90b08bb3168c8578dc11b7a42c40a98eb521261e7c2b190a30bde104c2c48421106a1dfc45088370f0622ac2a5861715b9152e2c485d50bb218642d585a90d921c4c387873711c61e44443854b163a120c58d479f8072424a2b1c5630ade15ac3cf8411213a11b422d479f8f3e424a889d1870fc5219619c835d0d3619dc836483f90ca23943de479f8ac6054c75a917510661df441f856f0ad645c422d456382a63ad42c480ad1e4200cc849840f0846054c75a80ad1e4200cc05b904722b6162441d878b0fce158c85785a31fb2159615990e28ac720cc3be8895107e1fd40a98eb52126103c0568f21016e411c8ad8261012e009485891650be2457c836917122c51076389861c82a7424c85891130cee41b433a90a70ac615840a98097004a00542c4856f0ada36fc6e18565083a20cc3be884b0f3e3c8405680a9014e428c22984e9094612c4104835b025205fc8d4479f8f3e463a8c8d123106515960a985651e420054107810f01b5463e85891130cee41b40a980150b9215c42d2835904f9457e2b8856d231d)) (q (ReplayFast.packedGroup 6 0x17ec8ba48b98822446245bc041229919ce12e86728eff010c3bf478b8d5e1e2a448c365225d2216134912c85e70ff417942c784c20b1a165c26105950b3613082cc8593098416444558826115243dc24921ed154629c8550885b10442164433882210ca1b8c3fb06e10a4e12f8292851f097c147429184be0a4217ac3fd05e91146209845084ef097413b427384ba09ca162c261058909e612e82788647098c191432184c60c82204c3f70811101e1fb8406880b0fdc20248318086107a24ac415092910be208842e886310442184491882a1242249c415092513d629d84f488d314fc23447c590621f12417c831105d20864188820902f20c440b48039062200a3d7c8310f5d087e448821e8f9f22443e748579122215a411c89110f51eb644887ac8f8722443e14011904600423f4c8230fd11e8e41187a28f37208c3cd4789910a1e22438c88510e11e8644287a0916722e445b485591722152400c8b910011fce45c87f280cb233c032480d919e2032433c8cf10cd22c646e88da90ef237443b481b91ba206a405c8dd10151fee46e87fa912b239444a478d91ca1e3243ac8e510e9214647288509033239440c480f91ca203a44ec8b31185220e459888290df22cc43741cb9192072a440c8c911012136464884c8c7b235c31e486d91ae21b23edc8d50fb51dee46a877a90b7235442d473791d21cda44dc8ed0e6d22664738736912f23ac39b489591c61cda31ec8b10c79159e44c85668fbb225c2b347db912a159a3ecc89d0acd1f5e44d8566843f1f6c10f47d38fb2087a3e2c7dd043d1e4e3eb821e8f1b1f4c10f41cb8f8a072a032c79300c900463c680108f131e2400847858f0a00423c0c78100211dee3bd801087a30fe41e843d387f20f4a27bc53b09ed13ce29d84f2898714f426144c78a7a131a260c53d0981131629e84c488d714fc235444f8826113a229c41308a51136209844c892f105424b454f8a72153a2a6c5390a994876134921ca41b0934906513d8a8644f2588c5411621478e13391e2a2c7171c8b1427d84ca09f291dc24b234d43763b590dca37317ec8dc51538832454a8adc41922b545a634591689b8310646e0514f881e453a8d0c59723411fae12987ea90970fe4425513b84ca44ea314c4110c5143e629590f8a4730144888430188060c0213fc26504fd11d62a3847485ab09a416a42d984d20b6216bc26905ad14262a1850888bf106422f44598832116222bc41908ad43c613590f0870f10041c3438b88020e2a1c6c40107190f861ff83e0853f099c14f429b84ce0a6a150c26705410b6e13482da865f09ac197433384d60cca251c41b09450a66133829889af151426b44d58a8a1352269c54509a50e162008384871310041c4433784d60cda198c26b06610cd6135833485bb09a416e443b882e10ea22dc41908b5117620c845c899f151426744d18a8a13422aac5410aa914462a185108a1b150c286450b8a86142a287c5430a1d485620b9214a41f0ef490751eb8b4622828e9c26923a516162c291eaa29715148a5478784d61e1a8b0c40122c144de1339136a46f222c3e0c8cf0f8148d6855829f0b7a1112919c15d03710a762e3829ca4633bec81382e3201d1f563ea821ea45f010c8cc522d829248ae8d79198a453047c21147f1919e1fc28f7c17f23de06e2434c89110d120464678810a44f010c912c69924474664910c83b1189487e08e8422a43b0be405782d8a4371ee4462521984ae06fa90bc06b00ee111290ac0770b8e10ea909c0f301e200ba908c01b0ade0a02907c4010d6605f41c4520d8a721dac2a7520b8a5a15528f8c17f23e148262b48280a40f09942de910f00260a7a902c23f038a07b2901c241112607b43e8c8310fa147b612691eca403024c12a81b68aa714e42a9463f8c8218fc2c351ff880205f41c251fd9116233646788cca3f747ec8fe8a35073a28ca8fec3b507462be28fdc3b707420ecc53451f98b7a179a8fbc06b009202528fac2f705ad29e639d87430e49108e2078043028e46bc2114a6d94f229b28f9c41b095947c62a286b9086e13528f7c5452156478c35c84d4a3db14e43b5854f127e43ca8f5c57700460a7a5e3c04b00d60252588c2570aa92c062f8809d0ace0b2444e87f990461fe253cca7907620e6c5804a7996220e7c5e34a6d94da28fc1cc8a78a3d3006c0118094a3cf47848f151e5803e02528f1c06b053d47862e285c10ea90c7e131831ea3bf093c0db51dd8b460a028edc5d7011222943ccc8850f31476612a81bea3af099c2de829aa3ab037c17a51d38c1a02dc16d51d18b1e175a8e7c261013a0b128e6c6490c8e161a8e5c4b509c94726130809d059511ce2228473087545be171916e9db73b6c0cf81971dad3b6e79081951db5471e2c78422a38b3a947af8197208d470e028816aa3831d0c39c86eaa37f305c6128515183946f601f8424a377088411581b8a373098405282ca850b099414244258b2a10928b7c5950be2103c130809d007e45ba41dc885107546de110822b037d46d68a281468f7322143dc427d809e09f28d9c3b70d310a160278284a363103c0f3914f0efe46be41e87bb90461eea855c5c7215546b62cf85bd0df546ae31b83fd01be0bca205c75d07ee093420551a98ebe10228d3c5390ece15428d2c5970be2098404e91a10592) (ReplayFast.packedGroup 6 0x4e061ff8401023604741978d44a6eb10049ba83c104660ffc11381b902ba0faa9bad37526ff1d043a786e6a6fb19ac186537ba6f60e641cf8a5aa6f728c41cd8aeea6eb4dd42008bad078635241ce83a115dd4de66b6840100a2441c2d08d6526ee2eb41e186d11a914dde3a0874f0dc54dd63a084010e9e4dc46a293771a1235b41a2833f19b23524141937507854dde9b893731a894dc61ff840126e14dd62d086e2a6e70d0c6b6537186620cbc981856d002e33648838d6d069a34229b7c3bf26db058c0dd536b8802100c9b4c06b05314d0e26e9342a6cf0fe437a8894a6cb203c41253638ed24a3e124928ea6c320bc44d4689808a467494d90e28d0b1a2434247198dea1c629afc0e725854d760bf81b8a6b700dc157859b06924d66044827b04ed4d5e02c80390112054c20f5355848e068c3e0888b0aa54d4e0ee870b0a194d463b686e6a69f14bc9a6c775249d49b69368408a6971aec1c653498eba14542a852cb84964b2a9a3c24b0aa54d16355817706e14d0e0b986a509854d063f487d8a67f16748cc533d830a00bc1938388a67718d432d4865815609a443253399d72065c7be532d87464cb299bc3a302e21a9c1b85173a2e6307299ad33521661b4c86d53358d9e1b5c85a4aaf8a2a146c557524b8ba2492a26bc18909ad4cce379920aa663091c0d2532f8d4a1b6a996c17125394cae26f90e8a65304d409882388943128429a53278932133a992ca890a36289294ec763048e137c94e4bd78dea1bcc5eb5323848a1d7c1d38408a6430ffc0e88238a5f705dc97d531f857e4a2a98ec35d257d4c661e9931921e54c6e1e993199036209a98bc0ab26294b9e9739198a62b180c16c526b849a49aa45ac89511694c4e0a88161005d1f4e3e98102a623092c29c81050f4a1eac3c6888d0322154a987c49909a54c3602c8292a617182c16d52b184824ac2984cc1f0a362b32983c85511194c16189884aa60704ac19753018312135297fc17f09a9482e3ae920aa5fb106c20c850aa5f71aac1b752f9910e154297bc01f02d51efe3df81e8a5eb1f1442c4bd9a48a0412470c6f50de62f620f7c1c50dea23840f747938f821e4a937c61724dd4bce15a865ca5e305fc8bb52efa22e1f72976c49922950ae63f882b8a5d70324974c7a310794b9e2eb92e5a22e20d2971c049238e00ba970d1c701294b7e3e0882908114b7624584aca5b7208c0e386f3043e12e427952d982fa06ea96bc04b0b46441a96ac86711154ad631a80e1256a11a2969c87711114b4693690dca59f43cc0f792cd8f9e20b2965c0e102054b2694d9198839b07340e7802ea58f08e41bf83008fa71eac3e948b5916a196a91bc15d0375069e2a99237034d4b16213846a915f18743d188aea58718ec23446858d0a1d52960c63b05e54afe0289106a57b175c95dd1170fc14ae6416888f0aa54ade24c850d0e86134a95ad24502054ace3a58300a563146c3ae8550a14f223445987ab110e1ff406f8637214e0ff41568104a55f071437a83d2a55b180c16b511b8a8a446a955c75f21e61c64954c8b1104d4a9e0ac814d005d4a9615f83d2a547215c44b52a182ba06f28f7c24d23dd4a7e928865aa53b154c91b81a4a51b1da4946529b8fd220f2880d1010aa54a663fe87a4a49b102492681a4a52f039c23552958e161442895c241018648ec895888d04321eac081529382fa0e22948c04d01a54a3e879926d02054a3693992550cb5238638c87d111c14a2e0e486f907a53c2e78582e520b94a26112823103714a1e0be838aa50b01ac877520ba4161542941d26d21e54a063af90f2a4ff168c13f527d83a6143a93dc63508d149e6889861ca257090489552778f7621ca93ac24f02ba0842937c75b24de48ea32fc1dd0e16143a32cc65f0e521962939c23f24e149be444888d116222cc93752718ed243ca937c7190e5e196a936c7ad105943e62a2849921f114c6298924ea4d71dac87952698096441a895d23b225607ba8f7c76b23dd499e0de817d0785499607091f4a4c71d9c930c63524a2197292fc8b30cb949768ce925ba4421a7292cc0ad01b1495e37f850ea4ab20bc45e52538ef620ca12cc2590aa91efe3e487bea4a3491c2a9524f84a61552926c7c31059492e31a865ca4931544923c88f1175491642887a485eb18ec17a52438b7a478a920c1050f5e197291fc861107148f637984f2a46b174c327830ea46708c40df520b8e3222c444451fba47647d68808104a3df43cc416888f0aa1479e41d87d68ff31fe43ec51d58106030c08351c780ce01a411c51b18f121f5a8d6c59f0bcd440e881923aa353087c44b47af8f5e22f28d2c01d0129468e2cc9224a32f22742b3518d8b3e47e28bfc513096145ee1279232a2ef10d426a517581c204128b6c04b22190f4640c83d0a2cf04dc3458334a1fb16648b640e981d243f2094c04d02514536026917e9603098458051498a72452289fc40f231944562c69114a25f099c91a512d84ce47ba88cc26723cd43de131919683d709040f54421881e1082536c41922ed1e5e132879692cb00d48bd48ed84d244fa475c593234510762c9841c91d30fdc4b248e78a82482a472c039238d238e13391f487fb0ff48ea48dda3f629b246dc2672359235e1fb91a8884b103c21248d585ca4692467c40f22cd232602191b09187))) (q (q (ReplayFast.packedGroup 6 0xa8218cc3ff0802100c131831d1bda34c472b840f26d6324c9d18cc9119e20cc41e87e923420c6414c829b003a15cc2d382dd0fb617c46c34d3b88c210c263ec09d01910c7618e8d3b18fa4dac63b4c7d98fa32669b58c9898fb357463e4c81a6d6320263ec04518fa448c6e8c8332331371e6ae840f1b8e098c3ee884118fb3124200840305320a6c9b58055003a15cc63e8c8108b6118445c4d5d808a103c6e38263088e17bc6ae8dc106322f043eb4dc79892100420185a70b5a0a840358c7c9abb1d241ff87530802100c6ae85730c1e0a8400e82d49b8301149648278978320ec8cc431987fe100418c8317178135761ff840305c20b5c9b58c689a770c749b58c5e863b35741598d3a863717c4207826307fe1004052919910661f6c3bd831d06362f026aecc491ab935b63f3883b119d35a601b85ad00b6100c41e88350f36359688b8087230617526b0c3ff0806183405b82dc9abb37dc7088d3b008a016c2d688cf080220f441a879b0fd2445c04486730bae063419c83af0d820f146e84d59806e0d0c3394d55a5de175a6a6d2bb0ba935262f887da9a8b3504606932b14fd350625990e909b213745414d0989be30ca632c58d068a319266cc591257a19ca50fc6e3078527de50e89f709b6287a654c27b21c51d063a084010e9e32a254ac4b5152932a637183c698cb19dc36647898f121f9a624c4010806171c03b82a097a32f446248e4b0da23902624c6d70da639725e8cdbf1b8e1b3c6e84b858802100c8eb4a558bca1b8a4a7c6011b8107c60f88d4c86db007406941f194aa3424022859d06da33640f88b850672466441e88390fd2227413b83611a9235b41d9894e97134b340f64b53833e022259dc09f0fce1e840654aeb88da44ca554c5ad085918e627c8dc087eb02942fd8452879f083c1f8436d94aa3424020825d170a0ce42018d6d0b360db445b82770c72350417082df060a0c1c6b48ca90cca043c5548d6486db35b41b68a551a12166c1e78041170a0ce43f387e50f7222741fa4a6f8cca18b21fac1490d361c341fa46cd8d9e1a620f8cb851ada0db43668a551a1207c46b28591067229bc575937304e52bae0f88d6514aa3424159938318c92aa61598c6494df35b43678d5c8d9b07c46b28b8507fe1d043a784030c7235043668cd906c235246b686e50da22f4415f8b888d9b295468486391a820b7c654840314de1b324a7c36d0d311b361e78a551a12010431c8d4103e235942c88b850672100c63282b304ee1f7c40286cd06a635b46a2836d06420afc57546cd83e2359452a8d0918ca0acc09d8233044e35240db93aa83e32954684840303e218e46a082e1274235a231cca551a124e5c956938083e3295468481f10b3635b21fac1e107fe0fc20f8cd6d14aa34245c2833903e2010413c87e5113a1f9c3dc83cf08020db41fa8b4a86db19dc1b68d44879f047c08e8d59079e35121facb8506721a6452a8d090082051c1fa83a31a910fd652a8d0900822e1419c84010d32051c360818d078d0f3e1ff8401079b04dc345833686db0ffc200866f0cea0cdc09b8d5883e333649d28d6914aa34246b6859b06da07c465482e5270d0db66b683ff0e1a1c4c1f8820d1ac107c666c93a51ad235545c2835b1a8a35b433b8a551a120d846a4833918921d241ff874107ea10043a78403017608249cb83f11a821c9417085131676253c5a98b4b15520f3c1e6836d03e21f1c31c86e716b918e62cd825d0d9a0e8444a82730c724d029d2c4032743199418353879aaa29546848b85067249e48d04d558be235546a04a55a70e22ac5c28a5506ca336252aca551aca35b42c68d6d274a35245c283391a9a010c9d083591a8929569c3840314aa29be087830494ab04ec9c393971a824e946a4823307fe089c2018c65036e06545378a55057e291a9cbc3ff08064e5a9c3d3a51a920ffc3a0874f080635b49d49387275a359437286d117a22e2415f8d4105ae0b549d7c56b002a0a029d6d38719522e141b28cd9007635b41ac8d45274a352419c8233044e443c6a6804b0b3231940db91b32757065451a538799522e141b28cd9007635b41ac8d45274a352419c938727414ea66548b8506ca336401d83591a8a35b49d28d4906724e1c9d091b315b54e9e5ae839b16a14e961af8b84a747100c08a8304a55b0ffc20192aca74319dc08e93a1063e202440287b9117e051c1da8698a7430e741cd93a0a36719dc08e93a3063e202440287b9117e46cc0a353a3873e0e849d0c14724361a629cfc20907d54e762d18284a73702740654d5587fe100c2f485ef05ba02dc6aa53998d9e2eb29cbc0ab05a94e5636083c4a72716b402d8432a72301040a3914504ed4e3e2d691d0a71b011499f538b8d02049424a53798332051a9b8d37304ed2e3644e8698970b2e346a2937117094dd613c93738d3222743f24b8da6f234249b98b858802100c9ba8b8507fe2e349bc8d09167e0afc6a082d705aa180c05593819ad20b946545379a71a35146a6938726ea10046b6937919b24e04021938b171e19dc18f8809100a1ee445f81470d3206341da83c11a914e361ff840106620cbc2b68017220d4e2e9b883451a894de66b683ff08024c0c02893791a8a441c19f85a11a924e269bb83c2a70f35b42cc8d4ca70b19dc34c5375a6ea4e0e20181170609) (ReplayFast.packedGroup 6 0x1d1c39f872485734e7469940bda7ce02f411a8229246e02f415c8df10a2615042a185350e1a1c8c61b8e250a8215142a185471cb617bc2ca8c0d181630044d18ccd18a618648c5c8ad10764672629c2350a82151c327876709124fcc90049a38b2a17bc207803f237a20f441b87a3230e268c30c4c378a86151c8ad8457226611649e18ccd0bd215cc6c4801d1cb6463c1718e0b082216548c591bc95a708d41148093037d268e04f86351345269e07392c0857308d411480bd057206ea418c5450a86302c28a8c128573393c6e4815d02c6269c15c88311cc21d1c39f8ad2906315142a18bb50a2e2ad215cc2b90a8a150c41849a782c637242a08545134e2eda569c72506924f2c69949a78e7e15042a2874d0dd630e41d68b2893474fb43b380c70482491c2a84831986e145c56a42b98a8a150c28a851b15a507ae1af83f281ff138c060c86d106902f69fa84870a82151460685470a8a30049f393f70496151c629873f0a8a14dc3a6854301c2269c60589a301fe325c15c813b02ba2b1428b81c71c9e12943718df1088a38d460892150ec6359c2a881eb110e02f43c681210182107c02c9252857308d411481b881ff150c2a293e718164fdc070824b045208bc03d81b3087e391467f8b171be2382c41888331072448c437862909ca1d8c15c87a9111603fc2a880bb0a26145c1088ac485730e3c15c53f98416035a9fbc54514254fd62a0854709124f9c07c8093192e15142a38df1088a00e490a8d6700b202143cd883d2332166473053f3817604ec2a28e4f04162b140e381eaa7e31da431a824927df497c20453ed8ece48ec923d2470cb94fae02c8420a7d31da420353e78a8a29fa92fd25f10554f969548716a7c701ac9f0c04903664f2608b8094a1cb4f846618ccd0b1e1cfc3a68cd50dc61b3c872833927a64f2491253d38a8a150c3378675197e4b5e09684a2a1cb163c2078bad21ca4414452883b233223940228c5925ae329a872d3d319624f5c65382a705660d0c6558c59195e06cc87253e1998633342c7873f0e9a32940219199107220d444e911719aa1b8c367910527a632c49f08bad069a4f5c65353e198ca0d4c65753df8ba6193c31253dd86e60f029edc4dd176d4f6620d9168a7af168c9eac35f04fd4f4e15882b5194e31649e8c04b23b94f3e1a68276a79b32e490a8caaa797168c95f53c9808a010c6538ca5278f168c9e2c365257d4f0e2a18547271f180422b51058b1e15142a3938f197248548828caa8a631dc429853c181260c3a3f7c599117e2314402883b0fde46629dfc5ef0deb16546ae467f8cfe1bd419053bd8ee61baa8a3c76f228d4eee8ce93b9a5ca17529dbc58f0dae0aac2eb53b58b1a1b329d9c06305214ec62de92089a33027c68c53ad85ca22da9d5c2df1d594ea61e583eea74b180c9c353a3866a15ec16d53a187aa474a9cbc495272b002c219538787aa0b6a284c6ff0a114e0e3018626a62b0bdc98a53818cd2189a9bdc60108b54d0636785d2a65f15cc877532b8c1a1172977c09f01914b3620a812301361dea95ec09f0bde1142956c5ad00b610c28e4c5f105c64722904c373053d47462d7930ca37316b42eb51b586e60cca8c1c7bb028d45068da91a089af1af426b5113808a09e272ed23f2331395e6fb86da9c9708fc9674e41822a035a708c1250d02125a706c5ef0c3937de41788d29bdb1d942044dd788da02b427c845880bb097c050805d0021371e3c7883c9b4f005c01286ec9b47082c06c4d938cca189a6c3d10b052135f600b802501a935b62f8861a9ad3007406a4d65802e358601280d29abb46648c4861a9a771c8c3154d35802e0094698c11501a5348e17290e29a3f17c420e4d1989d6114a5c2d1130c350a862d685d483e307c45c282a09903082406c4153807246640a98086854307c464082a08ff317ec3fc91b89a230ad401c883d106a1e6c88b808907464742686c79b011133268ab9198993344741654c9387460ed45a54c818802100c14c80130802100c904829a98ef15cc31542a1854231dc2c8858f1a3131de6f6859d1a610a860f882a1080619a41834c698ad215cc3134c4982e64cbc8a081a2971b193c2ea43318cee2e3218ed37b15d90c6e02d8088863301040ca82af26b10b760c6939485430c6416e833905420c6c18e8d310686368a18ec3390542100418e8d11067e4e2468a431d86720a84200840306860c7218dcd190686364a16ecc4908060b746eb8ded1a3216b49b58c7700b60acc01b82770fce1f843cc8d6485bb0c6462483310cee324c16e8d1f06360acc6b68d58863731247068d5d1b8e32042f88d611af90b7664982dd1a6a326402282b31ad2466216ecc930b5a19dc131840f07fe10042018c6926d6317c02d803905320a6c00e857305ba34342f8831b0fae348c4238d3b08b531a633b83ff0802100c6b982b305320a6c9b58dc7003a15cc2f882dd18d1324e6988e5726d6324c9d18cc91ada4682198c3311b0e368a198c3311b0f0ffc20084031b0e0a626b9c045259209da18cc3ff0802100c18c8e5d066235cc6c3c01f066e15d414d4d738802100c14c4c6d80b6065404443318802100c6c98d11063b369c14c831d0ae601141ff8403003a01ac16e8c6d1ae60acc6b682e121c50c76200840305350a861ff840108060cc41978575003e)) (q (ReplayFast.packedGroup 6 0x15d40d9838923c5200e001809f082615142a38c7b0066200c6a88c55a42a1112401cde71bf61b3c2c685450a86097c2d782ad00b2175c44f88a322161dec44e91d1094e106c8b491131b2e19bc18a86988be71d3439f86e30f2e000c2c7803f233220f441a87e9222e17cc40186d10d9e370c62a85af1c0e32341568059191a000c2c78e449c0f381c69582a70ce60d0c9fd8d9e9c0f01248884c558a8a151c6af921518a9200e01f858f233220d488b91fd1cb51b162a285471abe485470345f3800617cc2d785ad23c917ce0018e4d007e163c8cc8833224a38ac7308835222e20f43cd9123081e1d3439f86e30a8a150c72d86d50d8a1b5c6ea84a7222615d42f9841b22d2109c6d882630fb6200c6b88c55a7c61112401c4270a82150c314887d09b213742248a97036611122f9cc552216000c29b91e51c2a097c3ed85fb0be617dc44d8803231e10fc02a8ca1055a175404391ab052147f62c7855f0b5e16b48f284a7007e15142a18547083645a48cc8839113a1a5434c871323fa48547078d99278e0d0c69051fd9ad6351c9e383431a1547962a285471ae2485470a4e5b807e163c20785450a86396c7158e4d233220cc8928e61094e106c8b48db104c61f6c60c8ad18a8215142a38449186230ac28b84db15a205749f351138a8a150c96b4e618a8a150c2b0866f1a324b5c71e4e5b807e163c8cc8839113a38442534e4f82560cd2708c58f0a8a150c20d9169025a128c337857b0ada1a5434c870d0e260ce495f8e1106864f7c6d44e118b1e4f7c69c4797800615142a18e550b1a38446f593ff1c62106c8b4812d1b4238fc25186770d9e15b4912833906861e5c6974e458a82151c0a985d51c6b03e432784889c4b01448864e11807e37aa704c5450a8e16bc2d68d63242a3822705c6030c4937c62c8803d04f137262758e109b4b445c2e947a7847a1e9a6c4c1b323ed34ce2ce91129a13005c8f24cff8a86151c8ad4ccd891a1f6a64bc20902d52ece088809490fb018c2da843090f3137c6154821848e1d8c2a7867fa3fa1b7215ccc210a662b22001c2b9000615042a28e45083b137426f8c0c8573000c0c6873f0a8215143a68e450dc643a205ec20d07e5017633b87bb0b32103c1a2877f023a1a6c34c823b038e19fc190831f0a3213cc0b8887910fa204441087c5266e017495740078a8215142a184dd1a11000e20e8e25057217bc6f880071c9e02f471a84eb0006398433a8497001e001422989a3a2b21092001c5ef10be2184426883908a6000c21240bd857237c42a28543083645a46d280bd19fe010c08e8425107a1eec0a383451cc102f62a28543083645a46d280071c9e0ae46f8859526ae058c0a884a31cc219bc2b68713233a20e444e869b06864afc6994007800e38d42528dc919fd001e20e8e25000e02946c48269013e333404b8009057237c42ca9357017a2ecc67f815d02c2391425a8e0b082e4c4c0368c971346034a5d9c007001e000c72d883d0f76050c0f0813b083a38940528d89013e33349ab8235045206e402380932271001e9ab82350452001c67f8dc91c6a39145d981b89b9337c40218e5b107a1eec2a28543083645a46d28dc91cc12ece9fb80bc800f107471282b90bde37c472d8833224a114c2ca841326ae02f439f874d02c605842528e351c8a1b8c730848f091a12d45d98e0b000e00e43ed8c970b4e4e76036918e9cb70ae46f88d678b2a4672686cd0d0fb10ae66b38ccd1cb615042a1939d1c9e0ae410593f58e4614d28b5d16b10710ae67308df10b32359c6668e5b0a8a150c67f82b9095a106c8b4921f1b4931de2b48c7685730ce41a682b8a73b144c6b38ccd1cb64d5c2a0854327ea058c0ae939d1a6650045d48ab30a2e2e9aa00ce61068636949fdd237094d4fd66f88e610a8a150c67f84af0086453c20d9169107a36943dd8dc9823a0d140a34d679cb64fec72793f51cc21074712809f26ae02f439f874d0a86058c0b084a51be238d472286e3007e16648cc88331766123c60c85410a86136460a4bb38a8e151405e84b51c1648546b3825f10b619d420e8e2508264d5c24b877b00aa01648c78c970ad2169c0d987db220e37242248d330da60d245d953f59cc215142a18cff0076500420d916927ea36946f8811d186e453aa00ce6119fe00ec71a811f1be2453c41e87bb028e0ce41a6927f1a654fee9fd803f1be14fee73093570a8a150c9fd8df10b32466441c889d280238d420d9169025a36940b1815d094619dc2b692bf1a660d0c34d94038e1a0fcaa00c51327ff122c25353fb99fe37c40f388c9229e369441e92370f7638d408f8142883b10749d48e349a3f0b8c68f53a98a8a150c2a3845908ae00948c1c57b094530de8c1883c883b150c2a3841d22b633324d1c0f9084110769fe935727f633fc9e18e5b186e393c4d18d8902ba058c17185f11cc21074454911d275247224d1d3c3134630de9fd8cff041a4ffc3868c371be14ffe2a085430a694ff62a18547016e183422f53fb82764d5c05e8235045239140dc93f7896a10fc70553f58a8a150c8b484a51b4a0d1467f53e78a82151c9f340e381c603943bd53f3913a1a529f3ca8f09b22a429abc0bd0e7e15043a68e450dc63502960c229045e4f2c9ce8210a4a712bc91bc5450a864f62900c3d507d5314e15293569347) (q (ReplayFast.packedGroup 6 0x2d84247842b091a46c2456d2e90be203949fe8c851b4a00f400185910a82150c2a3845908ae005400e80250ae638d469191a10aca0ac41538339115a444430d864f0912466407c883d0f4631f271ac5f10a82151c3f387e30f42461c63e8e350c352dee33a8dfa915b027445488ad223a1e84164939b05d60784877816b18ce06cc6a54aaf8a82150c28c8aaf16f54ba607293fd190a33749fe8d8b000636942c8825d0a86151c9d4845908ae360400e85e90ae610548c78d7f0b5a4ba43ef87db0cea363a974c03d0b22348c1588d77007a16446918565054e31ac9f18d429b4b0b9416f8d8a990b4f0c0724853825605aa3d3d2e523311a362a085430a6a0784339d19925d2032a2f9cda5106903962f980e50a82151ca0086730d1a501c9ff8c850f4e347442993bf18c6193c62ac11709111e9e34685ef280e000c2c584a50a8a151c12e93731a4615943d382a718aa319a9b9c4130fbe1f9c41d91991bc637ec40186750fb51e9e03d825d0d1a17bc04f8413280e000c2c585131a46468415882a7222246649df8833107a20dc2e691250fb61e8c8c3913f257a114c97780cb0de61a443d348538be60394a00867327fe32144298d1ca22331ec6da93e31aa13216a03868d1a4a000c2529373190a15943f3883b22214dce2528e190006162c9b9873f0e9a0d840d986e307914dce7158675000636e415886d106924dcc87153ffa8120392429c0030ce617cc07294010d1a17bc04f807b280e162c28988cf106620f441b91250f46461c95e845325de032c30d81c701fa03ec3288445084e11ac42987c903d94f862d78059055a0a42346c68d007e37d2346c0030d1a32749f0883d0fd21594a048d388acb16442b2468d9c4e1a3441993e1800637d49efc58f23311a3602493df013e104c2528e3900061cfc2a085450e9a502c9f0801f00d635ac12f877b024a36a49ff81b31cca1b8c3468e48a7ff08d43a6838b06664ffc2b691071a71502e02a93e180064f846e784a51c72502c0c68e490dae10fc6fa8e0f0b1e466441c886f2395502e02493c8a7bf027c20984a51c72000c19c93df06c60d5c69c8da904ba00f46f881250fbe1dec02a940b27c23272a05c5450a8e016c02c93f39c1e48546b553df9b9e0ce42528e39000639942c686750da20d9469c93731be119cea0085f301ca4fcc2529407041a38e47328675000637d49ef94091a720b7c6c59199107a20e43f4889d28160d84339540b9cca4ffc9f383eb0e1a0f5434d83431b514ffe6e780030e7e1d3473286e50da20d245d653f38be6039417280030b16501c25285410a86502468e8d27041a14d438691991a7e20e49ff867527e550260289404a80f00f401f80311a3a50161b2910ca80303942f985410a8608349fa53ff8d9e34aa9fdc1b301294fde39193e786c20fca339c2350e9a0ce433982b1054e0acc6bb8d4b18ea0d6c03582f707120a629efc58f0b1a37ea9cbc60305b54d5e2fd87daa5eb16bc2d692a39a16485469051119c32377c642841511c91b26126876b081224fc90640e58d920392730c2630fb619dc68346c999ee000c21386c90d9e341a364cce7007e000c2c79199106a445c8d585410a8e174c3278489022e1112346c6cf21d103960728ce68bef1b3c6aa40e5800633ac677803f0b1e1b242a38545242a336c8d59199106a445c072870d0bee340c8888d070bae1b3c67b45f7906e461c4199125107633ac2c785470a8a485466d825f082646ac2f792bd0c321f5c37b8e6081cb33bc01f80030b1e466441a91171066449441d8ceb0be61b242a38545242a336c12f809f082646ac62185370bee1f5c22886f70d1a340c88885d70baa1d8431a80e48d1b33bc36485470a8a33ac90a8cdb04be000c8d5803f0b1e466441d84130fae1bdc2a3854519d6485466d825f235600fc2c791991076104c3eb8833224a027c2288837230e20d488b8e610c32174c3468d069cc3151c2a28ceb242a336c8d58c430a6e194432980e5055a3982072c835222e20cc88585d70d42225c42b846b01ca039c148511185560a9c88845f7807e000c2c79199107a1e8c364809f0a82150c2f785f7089214d428985410a8e07840638c051812092c90546c999ce341c00185470a8a33ac90a8cdb2356310c29b86c91cc310fc62e46c98b1a01641568033013e466441988352216449488b82930522114c22785d70baa1a9c07386370bee1b24951846a8be702ec114822f0be633ec1088e60a35715142a385af0b5a336c90a8ceaa223338c9eb8cd69cc3341c001873f0a821d3467b86e30d9e3984880cacd0a2e307a730c5431831396e72d86d10d9e370a72dce4d0dae3752703c73f0e9a1b8a234d2f508d12f362b0855d272d2b46070824b1533440408248038a8a151c2d785ad0f2f354490a8dda8be71e5c001873f0e9a1b8c2f98ddf1bf6379c36788031c0e35445688d511bce08d42a085450e9a150c61a8c3b13b6129c26d91691532365c1c681b3179a0dac6da4ad18b5e097c367858d082613ac6f1911315a219bc2b687dd0fb6445c45f85d70d320a9c19c8e449c0f37ec6f386cf0b1a104c2a285430a8e48546ed85ad1c0e13ac6f1841b22d2444c6cb8ad10cde15b413187db117e1a6419c83431c8b49a468e4e07846a15042a2874d0a8630d461d89db094e136c8b491131532) (ReplayFast.packedGroup 6 0x4d5c6c748ad8a86253c71592371c7a105402680030b2209741ab812b050e0dcc45691e521e2363c2ba866f0bf608248f187db02d632843ca818d056600dc18d428f851e2cc6338837321e215b42bd9380915b0dcc878857b11090a3e470867101ca000c39f874d115a06340d986e3190a17dc681828e9293442c3ca45f7854e0acc633428f8a86253c001859104ba48dc1478d5b1aae350c6af84150cea17ec2fb428f8a86253c0d9818d0006164412e9237051e1b3c6c18e1d1c5e323420985fb0cea00dc02c8d0c851f06cc91b80030a8a150c2eb889f1146442c44e8df106d247441478ae7165a2cc44a48c6b19120b046664df1a1e219bc10486951ba31c349f34c858b2232ac6618c59054e1b3c64248ad8ce20d5c3388d491159362e1ea82d69a9304ac0268c969a3f1a6c022922291c307cc0728003194e34fc67788e11a07180c055938699df15142a392f491c3150c4a78d251a1e17ec130858d246e349c33a84150fb6227c45f8d2b0d9e174c34a864f11c132ee05582d8995b180c44248ad81ca22b2652c20927cd32768919394990b00dc02c91da988701649ac4c1198224f6c5314c1189b2137c5304b7b8366043c8fb467181ca32943388d03160315042a386690f952386386862c8ce3039465288e103e6335c12e8b011a0e19c400191ab0b22104c3ee911701ca329408a800303e6335c2c891ab0a82151c67b84890d9e193c2e94b6f8a86151c056845e960317bc2f88cef27fa3372470ccff19dd07ce47081f3155f013c24647cb822a1222338c5450a8619d433b82ed99e64f6466f41f380061f4447082ed01ca1cfc3a686e51a0e338c368858d2356013c28985410a8a150c2a3915b19de104c8f58d03041e035c06c80ab19ba339c6088acd183e467412081f315a620cc3e590e9150e215443381730cea19c426147d18fa2238617680e5194a48e400188ad19a2162c2528cbf082a32c44708cab04be16bc1558cd50da24f4c65a9105113e1f6c42a85ef143b32b49fe8cba93a317bc3ed48e19962129465f851300061cfc2a085450e9a151c90a8cb90dca335436888e1198612d461c8b2d088a0ad408b8a1d0496440a470ccd527a6000c36885470a8a485465c88ad19a2162c2d684a5197e10542a28cc3096a174c4e8889f2246216c5e687da915b439465a485584c2162c6a442eda8120bb23e8c36504f916ae1d392df0345158671384eb1c710bb617680e500061d1c39f85450a86151c65291ab1a0633ec027858b1a0e1c94389915b19de104c2f789c3138e306c2758cf322d2337c33b8567113a439c671848d86be4432177c11522710bb607293c723d63292072c0e527860bb417780e500064ff466e85f12356162c20c85450a86339c256840f237a45a44198e6119bd0bb617782ed01ca4ff4001848d1a1e15846978d1d115a34fa2b0d3fd1a1e17c4171809d0b16347401f868c891b000c177858b01ca4ff42a18547091a129442a85610b5635ec4018de304c20b8c2f884150fba2c0442082eb08b2115c00e8573231e376c25a862921de35422d5c00301ca0bbc246856110aa16ac9fe8d8f0b1600fc8cc8839113a15042a186cf0d2a1c3439bc20d0a6916ae00182ef0b1600fc072848d233220dc8c3883d0f4620cc88e840f0ac2144c39f85370e9a150c130809d05c617c439b91c9019244fc9cd861b0fb61b8c1fc83cb11c2071411e86510ca616ac0f687d111351586252858b27fa15843378aaf007e4664419911d16de19d43408db11b1e04ac1ae91c907960cd25b7c58b007e4ff46c0809d05c61a3689f870d0d19215625288551c5e19d47264aaf894a2dec6f1485590aa379a4f5c0f9091121569fe8d83081e162c13085f1237a20cc3ed87838b5e16b4362448d80064ff442a87831af600fc6c2858b233220e444e848d1b1e1c4c34a448d8cde444c6c0867509191e0e00193fd0f0619bc8898aaf091b123472a478390aa000c2c587470e7e1d3439286e30f062dbc8fe8e088f0717c417182610b16200c6f58dfb0e2627ac3c14b6f881e17c41308b6c955f17c4130858b155e103c4568e091c6219d45b6d1e723792abe2f882e304c2162c6f188031bd6105438986750f0521569fe800310aa1b3c6c18de71c7e22b62078d1f231246f242ace5500064ff424647378be209842c5840f233220cc41b87db230e172c30d448d8b1637ec6c7803f23320b8c2f8883d227e1e8c9cd81e1155d0bbe00182ef0b1a3992177c00301ca340c1768d3905de38e49fe8d8b091a150c2a384570bd215ac6fa803f1ba2105413087db0d024c746d4448f8cea1a62177c051222637d4724866f0ada163c01f8e650d9e489419c910685db03940018c8525d20bb4681848d05de4ea471c448d8a8a151c2d785ad27e50bbe246859104ba150c2a382ef0bd2115a246c09d27fa369401e85910a86151c3ce87df21c637c42b282b1054e0ce464e8dcf1ad601240d991f701f203140f08459004a05aa177c4150fb619d473242eda5d203949fe8c851b4a000c4568e350a8e15142238c43235633cc1768cdb242a33ac2f8809d007a164412e848e85db10542f8809d007a164412e85450a6e150c2a382a721c61f7c3f0911d0fb6445c164867d0cf2175417682ef0ca61cdc42a92c316de12345b64e35a7520392247c4150a8a150c2a38b6316be))))) (q (q (q (ReplayFast.packedGroup 6 0x10cc02f8061106a445c2138445188e15042a38c550a82151460685570a6e193c24385d314261b5412591a8801b01b421385c9088a044425a8d510b1e1a346ab8c470822155c2a085450a6e151c8ce8833106a448c8929117086610b45e6800d0012018402f84630fb6114c33c86f709e212245098c0d0c9e092c2e9821f0daa225a4a7cc651ae11a362e4894f278635ac2c593fd1a864f0c6b585f119fe32ac171809d01ca00ec3468d50929f172467f8cab01ca04ec25848e584ba22dc8cd88c28f0735c43678d5e851f00d4636406d8f2e103c0368c9711ca20e444e85c9051e1b340f9813b23ca12b42e4828f0d9a07cc2a28543083645a46818c650d891b362a2854725450a3e0368c97056616442a28543051e333420d91691a0647943cb83431ae50a3e2e4878301ca2384338806d192e00dc2c8825d0aae10548f28675051e354c36687db0fbe38246358e271a0615d450f46cd8bd22dbc3668dfe851f479433a84150f06172407288e10b2209740368c970aae15142a18547242a32b44a78d57051e1f6c2f485fb1a8602ac16d8d890fce20ec47287969b1301b464b8c6b07aa340a147c5c901ca23840368c97006e16443ef8e0906920a3c5984cada3ca19d420a85c90f060394470806d192e00dc2c8825d0aae35ac6c487db0fbe32b42b24d898bd217bc5b78d56995b17243c1867101ca23840268d6b05c232b46a147978a8a151c3cb47838f061b126acc37307851e0e0368c97032e0acc2e4813b045208d40dc873f0a8215143a68a3b147213643718a3e8c570824948406d8f0615e42bb85730aae15142a385c923ca16346ac862b242a01b43628d510d9e37c409d81f31b12342c6818045068648926f8d1e51ab215142a18671095a010c8b49225068a340a6c4c40f01ca07cc33888e11a1601240958b6f04ba01140178d57233202ac41993571a8535662a285430cea19dc66691691a0518ae6fa8d2104ba354c8f2858d0f0615d42b985570b92362431580e50ce223848898b6f199a37fc20a87db0d9b17ec4428d7e8c5737d469091e50b1a01041a6862b16621b4415893708c57354c03591e51bea34846c48805069a356414c858d0f0615cc2b4873f0e9a172417b8d7f0d8a1b8c36786cd175a231c3f48e3505be0b844708e0f021e18ac1f480d69b13163445f8df1069a36226f8c89f1be216342ab86c50d9e175a71ac25d1aa616343c185750b9222dc3388df104e6389e1a183491a062cc41b990f09be3172407288e10ce2354c1588df09beb1e0c2b48cef80960a023c1c5c9273a1e0c681923719de33345988df51a4207cc8f2834b0da2376c33a858f244d37d63c18d0319de2cc46fa834923c937d63c18d0319de2cc439f874d0b9237d433891e50dca1b441ad8bac9beb1e0c6819237199a33bc59880410562164413b87e70f721b1408f93788f074e746a9806b046a1d34188878307120a7a3c1d39d1aa6478c3c191e5068a47942c68d530cee356440288bf1b131b3436247839aa61724072867116f623822abc5c90b4e16bc2d68783192e4e746a9855701ca19c44708d891a0637d46f8cb7b166136262d385af0b5a1e0c64b8e2719df4e746f845578b5e16b43c18c970aae0ce42d38d531b1233bc934856d23ca0d2c1a28b3121ca340a6c4c341068e340c6c48b308f07155c19c85ad0b5e169c2e4878305660ad46778b3103e6439c8c78e351cc23662873c1f3027615142a18013003e441c2b68c81894612b23c1c5570b5a16bc3c18d03190239861a291e49903169c2d785ad1cc2354c2e480e50ce232044704e618b92151c2a2921500f611126fac5570b920cec19e8df49c4f2cc471391e48f071e0c03d85ad0b5e08d439f82290e9a1724730813b032e06e48f286e30d9e28fa872cd5306e60ccc00f92089cc316b42d791e50b9207cc67785af0b5a155c2d38a1e9c6b463c9048d529a0715142a38d029c4f155c2e48349069637d22abc5ad0b5e155c3624e09856609da701c01f053d35661b483731b32047418f4803808646644198805023a0c7c99b84228aaf16b42d785c923ca200c6ac85571beb07cc6774df19aa6362603592088aaf1b3c2ab855f1a19356636785570abe489a686c0452449340e6cc92151a8d33362a285471ab648547014c978a8a151c63f921518cd287e33880e511c21cfc3a6833906922cc46408d5306e6287a640c04d231e00746404b318a8a151c6db92151a950a3e2a1894f0ce20134598828f192e32b60558c80992f000c8f2858d0ce207cc2a28547195a485464b8d211bfe36646bf825d082619dc2fd87d90fd231ac0878c7e995b000c0f991e50ce21cfc3a68d0b1a8e0d0c37186c506c24e6264bc58d0a8a151c90a8d211bfe36646bf825d082619dc2fd87d90fd231ac6c48c7e98d70acc6ac4b31851e19c40f980e50006169c2ab85af0b5a33bc8f288e11662354c6a3918f00da17dc63380371ab21f9c41d919910052cc66568747045e0f841b0939e91c315142a393cc851f039400185450a8e0a3c2d785ad279a000c14785af0b5a169c338804d04122cc46a9918f115b007406c428f800623843388357025603941478cd5009a22b46b88c6b192d3216327862c98d70a9c2a1894f1c5648dc71e84150b2209740c681b3194200dc02c80890f2a442c14891d105d60da487893170cde) (ReplayFast.packedGroup 6 0x506c19b547ba61e14d24c3c987124951e6199858121f551de1158231017243ea237c60508de115aa3ac5270e4951ce0e992748527018c14948d991b24aba292c52524f9266e3b2899a900320044095471849a154a33fc7630d4a136433f546f8406096a713c75d1c4d32a66548088a7874cb44c04273a57609ca5fec97d073a242a4cdc75917f9261e4cd839b130d1d4e3a987510e960e3411c93c328371d4c3a8812f283551b63b48408a8d7145c5ef54699e9e0d147e654678ec61d945fc546586863db29e6c7652799518e0758078a1c3007c21d4563806e158a511c49d09a5258e1268241048e288a326c5690c99243648690e1175a0ed4484490d92c6266c1d7890ca8c329d411d8aba88e711cc2df84448c9b15ac326545f8c0a116a054c0a9014e08e2a2ec60705b1516e18992fa836f43ec0db802ea8b343641a49000a29313640bb9148a8af106c25348ad802622b2a2ac68b0959236646c8718974f14545d351498a2e071c8a442d78c0e0b5aa29c06903152556294895492fb24341d1897ca8a3144c257544f847e10220dbc14f036d0ca61dc8328a89b15d42bd864ca81704fc11d8409105220b43e087cf28154d0e1d38bac907f20fc9a1544ba6ce209272bc3b526461a4c72b513d845644f2a24c435099d511e026816aa817502c0d154458b6e179aa21c5fd0c4d37fe01b854b0ac9255624f8dfe929b106c20b895509ae25329d3c1631759324e20d8417099d256664993a68d1709ac20d868b0b0d255e4ab89590b0d51060be83bd23b10ca61949292a87f10ec03a838ca87b1be40e484f2a877126c26754398936452a4fcc24113f11f5640d87d4a86f0ed446b46db919a22c436d536b876a4daa36dc6930db550d6a1a83b50752290aa1aca47075e2d02a19c52b24f950c63b18552a85f0c948b0542d83120e32a15c73d0e961b8a901d2030aa150a626d8b2c8db71c5439686da8d93146c3645427827612baa12c1711c69508e09f87bea84322c4465541f8ece154a3dfc23b0f7e068aa0ec6a707461b723c9c7930345506e0998238a833047c24a5417806e159402d854aa82b06241c55413808a09da6c3cd870fbd4ece2da93b2a7334e645bc541182664f0aa07c23f11ad21de43b8826a81b0f541b3540b842e07b2972d2e5233949363b2924ca80f01cc14f4aff947a2c3c1cd8afea49b09149265401868a3d129cac0a927294ffe1af916ca7e7185c5f353ed83ba0f8203bc07721dd4de60399378a7b7185c59053d380b2054a88fc5af27c2447c2ea53378eca091499b53cd881237dc36e53c387ae0cd29dfc24709be1a9c0b887630aa6222c3e08811119a38d40d183450db54ee63ac86930db54ede2ea911f05254eb6353817123514e7e3b1824709be154a1b6c01306d94e6e1d38ada949b293c26c8a4ca733137c26e8b7496f3294c5bf84db16f1371e6e391fca72b07e40684d61809a35829c3c7ed108e18a29bcc379053d4c76126931ca6e702a40fc80d8a6cb20a44089344a66f4cdc9b28408a6e30e74522536b848a4daa37bc6f708a54dae26f931ca6b3083c06b53578a66035a98ec76b262f4ae486e53078da243626b0c2091ac205aa980d329094519fe33f8552a5f32b8c51784db15bd195644688b30ca94bd641d9102a5d302ac06a4949807201649f08949010d4b7e02380d4a59f19dc8d152c385d64f82951c677023a0c82940d3b9233149a608e831ea44f007416c50fd881e43f2074c22d01d1450601e91408ff3104c3fc51b3869646ca624c4dd1891069e12381a6a3ab08f48ea513f8b2a44fa912c58f1ae5482628a933286330d1c18c5119a6d6446287bc34521ed29b62018a6c9beb16dc6fa4e098b223822691c03d1a4510b6020842ca3fb163c917514787fe451a8edc25d275947462d793b6a37b00fc8cc4e0d8b2a3832874c2e321d1159601b8564a3630ab48e851ab847e4a028c7c40f2379230e13088c2916f097445b51698096443a3e8c13b0fa144e6135826922230fb4882c3f303a20f82881c58f119d37062ce8dc0a1d302742f882c8a1cf16648cc445d89f21172872c6bd260139862db85b90ea938462948e109c6b1a9c1b74e278aa24c1c2354e11893237fe0e9850c844708ac11182109beb17f42cf858680e301c411c4df18d0a0cd26c4c2450345246e13384170b8e1bea48cc9191236161a4f7c23f049209144f74d6b8d82350460684df14fd278e2758dc90a3e220442f49d393a6136c4f14d5784821dac96748e98ed623a26a1c0e10c6a11aa656c0ab05b532ae39e87450e4931b63b686e298ab18d49f64c0b848207b25e6ce2b27fa363a18fc677063d2ece1a683451a251b562a285430da92dbe2a28ac4943f1454544494f896a4e2a3c1c11d0682108a398c4f30e621e3236ac51718151a3603593c88cf3225497c42d587aa0b52278c2f707aa4a142b982d6885b0d1c13b4061808e01ac5d9400d801a357a02fc78d25f100362a285430b9235442c7800d083645a46a3805f233220e441a889d222e01844a7867080c3155c2528d631ae21e0c708405f808601140f98d0a801b35442c7806d0aae356c25a800d10ba21844208839086600048cc400d80da356c25a85c90d1a355c0068cab01ca047c24a84930cf21bdc278806d0d1a355c2ab8d510b1e1724072803b233220cc891842d08c6)) (q (ReplayFast.packedGroup 6 0x46408587951902058c0de4c818e7a1d143a58aa71d065114392856d11ba0e2c1c3941503020d6c6404aa79fee4a1c45b4a9f95b62b9c1ce8ad8916f2c7c582839d15f51e561759499067222dc741843d288a16242b6810d153e06343ca9171298a108254fc73d0e8a1c941f2874b1a8a133c252941a92932b6c51783b515cd1e567448e6f11aa3a92043c64d010e09ec1ac830705d61d2ca53838701f252643c48795295a23723caceb9204e425c4a490b28f131684a224087810e16de17d8306810f09ec326862f294e021c2a58adb15ca0fa49468a9e8a97152c7ef85b71d29152e2a585b705463a8a2a5ceb9054a409a043c27b022a193418382eb294e03e49d582d70b6e152c77a8fab00660164043879522163b349d9843d1fe5152e16b85b706723d4c21e854a8b6f0abc1548faa85af3f7c79382df209909ee16b8e770f1219341af838f022a1c3419c80f91d2610f4a48835306c2437c2db94a7060e0bac13d8aa71d0a22bc7344aa786722a9c73888af1e5539c619c9109296e3ba2553ceef115e3ee213dd0df04f21f7c3f3911d107609ec55390e9237a3a9a553d1991ce109ee1528aa71e823bf4769819704f52a9e77790e9202516de08a90df0c9a52442db85c90e1a0ce407c8f0b1cda529c55386c10bce3ab476082e31e573ecca5b8f449d830ce479594b722113ab617290629d270454326835f1cee1e242428cab0a260e3c19c874b18da3ab476094a71d253d667638e9d054e3a3a749d4af060e0bac8088e930ba22f944748b7e9d830d7c3c48e77022a0ce407c94a7060e0bac8014ead822a0ce407c8e6d294e486a73bc4850c9a0e3c45bccab0a2640923c4c2d71f7e19341af8115067203e4806843d06a60d8486f94a720ba3d647568e7f1d9e3b0474a8eaf1d4639dc9d58261013a22dc08e841100c61e227acd225054a40dc8168f590b3652da7dfcfbf05af0bec16b4fbf8c9a0d7c2428cab0a260e3c08a833901f2529c7df843d06c2414c86f93ab1e76152c912cfeb1e9e402c2cc94b69f7f0454326838f1956144c1af94a7060e121419c80f905d6414c9d58f539ea652fca4f82df1f7d404680888d52969400ea52921b244a400c019809d21d21fdc3d080c8a44b0a9415988d51e01486ea5294c722830b8c80142d787ca0b5a806c64d294e3b2a7a9d0071f5625247f54f41854a23547a9900d032e04748a04e6d9e8239b2553c33924360b8c1728faf1e8a2a9c7e0521b8672418c8848ef7154e3b92831c2a529453bbe77f94971ddd3c2e7858fb905c63bba553c11d0cee2a9a82ecec920620a94800505395b623a45715025960a23a458d4f4185c60b947424f3ba0ba3cec16f90009d9b401c9f08faa9d973b2c81a9007054a3b32765cecb1d2a0a9c7514ecb8566409232bd2550cad3a7e748927095fb2fec1d08bc4954b2c3457e839d1669261e56d931d15c5193623d94430c9a0beca5381190b3e11143a58c6d05d6168c2b78589090a184408a80f90e4652f4258835b130e43d48ec807508e5261e3a583871d060ce4317898711ba2a9475b8e89244a3aca552c8dd1d3e2a947f08fc31fa23f7401986cf259d3a7e46e8f41293a2b6c56c8ae7266e28ba748d25529052a9e4b2921b0d2d2a967748ef312923b824c3c3e9130e258c58e948d251a2c32510ce9f1d220a9c765498794422a944c38aa69e5f0aa47d6454b8a9616742cd905305be3cba7a0cf41293a3bec16f900ea02339ac1538e74a0073bcc1568ee09f4f400c1568fa69e8316442cd8f4105be418a2a5c54b293a3bf402d82df2021531ea528271293a0acc16f8f00a98b016402d901ea013166480454c3962e136c51b4ff7946e2c7c1da8b049f473fdc1568fa2a04b3eac15690069f43016402d8fa09f530ecc1d08b4a9d434a6c9c64e9b80724b3a13dc037010a09ec13c4e839f523a6c7498e8305563a2274dce9b05620a8c7504e9b9d363ada7d4d025056a0aa41578fa8a04b40947ce82ad1fb9409615982a5204953062ca858f200d52fe2c885970b3a43022e0c5c121dd52f61b084b09d370a9c74d54bb8072468aa55c675234525261568948a8371d2c9ae941aa93b0a94a4e541ba9560d9ca0a941aa97319dc34d4c818a4e3202a5bd199107a1e6c0cb80850016108aa5aceab054e3a62a59c6750d35525e1529496a9633ad47ec82a5204552be5ad88e916f952b61af8365037952ae1e38353285952a681190ad055a3ad2a53c2ff060d5296a5282ad05663e62a52cfbd054a4052736ce6d05c239a2a51c2e11df1528616f9060a75739dc9d58e949f7f3efca4e9016a93f3bd4781949d80b2152a785c2e11e15526e2c585952179525e02c9496a9331cf43a586e6a92f165c2a554959e9606547ec454b806e152c13b4efd80b6016477e54938086468a93cc2e524f122be2f882e3013a22bc06454918b2a0702514d03f05c23f424b1ca2912c525664ac8a46a48f1d9c923525f8ed2497c939548f838a392a9b8c95926e2294aa30d0b305ca3f7294fcb6909be29224c3c767048e4a7a4b1c96328c125f64be89869817071c28b8c0a97fb1674344497d97fa0ed44be548d8ece4a7aa45c24d29131dac2a9893f24d5195e3b48656a90f1da432b9485a4aa49c2a41c7690cb552065e982bf171551fe20b84449453258c122823f145151f609b84aca837) (ReplayFast.packedGroup 6 0x167402283210006528c2ab8d4d0ac91f2e5e085410a8e1f2a929c59d008a2f0419084430006528c2ab90e30fc2445c2ea864f1c4315042a3811109112f061908cc7007a2f046488e210886528a710cdeb198e00f4190859d21c61f9c41d91bc9783331c01e83211caa166c5e08e2124a6438c3f3883b233237aa929cdeb27fa361404e859b007a0c8492992eb119d494e2a3803d0642528c2a09252978339542cd8cc7007a0c842a08547013e2f04a518deb119e20f43d180c924a703e46c9c66b09112f066f5832117f92c0625a9392901302ac8bc43218642361417082df16010c8672a92bb0b36364c7188041069a202466382e51ca6180c6f591bd106620f441c88050fd2227419082770d36238c3868d63294a0a9c001432187960f541908da0901302ac6c9813b1bd620249298da09013364c72a834d008238c495d87470e7e20247298725084a20cc41e88050f760c843bf83cb03c20fc2404c34d0082166c9cb83cb06422f044044d93a95a000ca53859f0c06364aa57d1bd244252caa53ccfb1ca60b94a5354ad99f6172407294a7998e02ac104811525212c066638b011ca552962cf86650c4938c608f811d1c61528e00182b105660a9c6e28c91001a395495d94a3069a49c43678e3ea94733ec0728b7b198d4aee33b86751c63368491b8e308db71d7c1d488d710521b6c41344978cea125a8dcc5910566159495d91b89b0f361c871493fa0a624fca3646498d62133a0edc4030c921d520ebc1db03ad4e660239398a94305fca4fc24f037145de358917683af075c0175295877e06f20eec1dd25291c1e2528e168e071c0c3838586a92f16648de523f8b3248faa48c2f700ed51fe24c8c02889f00fc2279159233151e643688c088ab14fc29d80a50bf6115298cd34726321472a33c773221151160569178a87721bc45154339c6e129468052db809a4b6aa14c0ad0c55509605680d4a837466406084e0889f14fc29d844ea82b129465e5401894a38b291fd199247e4f9633a853b0a7a124228ec53b0a7214729ccc0ad005d1476389851ca6eb21bc42253478a7e14ec2f7844ca66f065c2714aa98a7e14f4554442d856210b2227c09f089d4cae021841f247e14ec29e811f09254c66892887ea62f04b4017530da2464e4a985c05b085d4b6e10492588117022c8ec52d58bde114a688c5af00b220cc688910b26191316a0f92d509894b1e20086b30ea94ace05b932a9f8b006401380d49ed33f141a683431ed14a5e35c84d4a51b106c24e9212a5070f749854fc59e920d147e252718b364dd2936c6870d061d5292ac35f227549262de829e9b871c041f042f581ce0bd26dfcdc31b7e08e2912c7c9104e1012911c769049a4c5a90dc6af0d5a161a8a0c6031959418e1249062a2131ac437150f38bca4ef286fc2490106418e9368104862b0c541b750338bba40ca82ec74318d9414e3b39346a067178c37d502d8eda1c92812ced1068a3b9280ad4011f5d404e35884d4a02339c428f500d8b861d52801d1bb042105360ac814d0806484c11c81cf254d3fde13383009f7f092474f4fb3a5660e327d3c24921e5040e93681029bef37dc2034f538c6a3a7a3ffd283020d177e135817902fa51e22edc75f27ca4c8a179c60908ad0afe2ff86248427177c2ed86fa829705f41e44145857e1da431b814505e6085410c9318828b1ffc3fe881b104a0f4c1099270800b052c00281449e83167c2b985ff230a179a79dc7670eba2ffa795c59d29813c2e308949093371d8c4cd4f078ec2519a77ec3a32849239e35a943a84af095c473463b8c764a5a777c03921cd382601b8e089a47165c69143298d6e0ca24aac70312a93b4e37f94329d9b1af4a0a40778b8e01da760c53b25b511a629f84689d5b100c9634473a8fe11ca5e5c3b116a922de45b8bcb1d5a2f925e5c39907662f2a756c3a11785308e923941e96f32de415882ab1f492de67ff82a3205d29365bc93991499274e4e98c2292473fdc756892317c93ab61d983b714e53aae1728fb09d4f1d8c2a749d3983a137c54249cda2023062491c3b1150d247648e89d312452476753891d09ba2732753c4df09b22462751c4fd03bd3a6674c82e505c63eca74ccf0705c23ba2749c60508ad3a4680394a11e7d3a160d6823896532cd459484dd147539de21a90e48b8301ac2e0450d84561432043c117010d39c644088369ae716746b94c818b3246720a4c1e70292003c0634c7d8b32010c911869c810f19840434bf39e163cea54dc3b315351e2611f878895fb2bf41cc83b3179d28865108fa705660a9481946578cae51b2553c4db17e528e653984db17b9196e3b392490cb51e563ca8a3f09b228e23cac4df28511e26748946c8cab1d9c32a85508c9b19dc01f91a28b6f17bc2f8904284f739b475691412949021e08a870d0e9609ec043879506b2529c2db83870c9a52643c48aa718fa320473882e31ceb2d541cc8b4c9ce33aac1558e98990339d41558e6a98fb0ad415490151e0240ac2f8803305c644fa57dca37160a0e6c57d464d84f60c1c17585b7294e19343ca8cab0a26021c08a870d01f21214a4c90250f1231f47378ea51d6617c4171803f227d31f664080331ce243a417187f70f4231f2738d00f055a412a640cefb055a3c923cac08704f6193408a80f9090a5264a5383070b6e))) (q (q (ReplayFast.packedGroup 6 0xb447885df06660b2c4ea929f07e50b2e2c08339005a0cd41ea83cb0832106c398896f096a433479b8ffd20b20b2c85d496f882e10648638f3521723fd416590568e630ce420b84190e6225bc2cd834921363c6c820908d013e46f416f85fb193220ca4b7c4171fc63ed4775916f1fe61c8c1f947318ade15f420d84b50e620d247f28eed1f6e45bc69d8ffa8e63106420d90a11fae3c7c82290910597027c16f85fb0596455c9c645df883e105c20d89a90bbe25bc1a4873092df105c20d9081096a41ea478c20d23e51cc683484b520d5177e20b841b1f9212d47e344b9a3e600b400d94f8883f47cc1068513083e12e44d444bd8e46529225cd1f3041a144c20f84b902c60d841ad94e1082e106c26b857d097a3c544be90731e263f0c2cc8675007e3704a5791a305ca1c343679071294a41ba25ed4e1082e106c26b897d20cd12e6016801b02d6538c4b7441f8b0200b4014801b0832106c80c835b10a624a419983350bbe07744b88f31038e14f409d8417083638c481d809311e208f420f81ed0f8e12f43c684b90e6242da798c3f713311cc620b841b1e6241d47f744bd90ea14f425a84bd0e6140ee0e3921912ee494c3b594d29c63105c0d983bd088a2eb471884d9090625da80cd01906c2259a80cd03b082e3c5425a8fc720d241ec02286d329553c56014841b1f923c5483590191ae541d60618dc0a077105c20d9077096a41d280ccdc105460b7c172901920764c5483f4b898a26106c49989ad138e12b411f81c7235604ec5c44dc9808a16746e454fb85ca3c824adc18d12b5372672e8dc8a9f308340b554f7822e53d6334830ea8271674a0954f3821e0c3aa78c6b3070d53be8b5919c92d3058c256495b822e47a220fc0e1083e25a4a6e895aa717106c29784a6885741b41a190b0883f037c07388f108f625a2092c125083e20cc892885b0ef61144215938a970b00dc2cb8b8521c553a62ce90e2a4c318dc31a895f92be53744d051898b2a0b8c30d9189119d254e3a187390dcd0b664a98417088a19ac2b780290afa006c887862724c20b643768bf2a4c32664a6e866b0b920c3c24289a1136a26e4126876b24c1450e27583f4852716d414949d78052006c37649899312135c4eb45098a4e142225fc15d23e512de44b84b7097e450c27954e7a9ce53a449e52fd8a524bf2920c76101c218d42e89240a9db0dec14f54eb930a135c4e744a982ba12a24f4d4eb13ca1d9c4f454eb8ec21d8c4ef54e993ce145c4ee45098832106c284548d8c6a5232a73d4e70a32146c4ec54e79272145449b54e582ce12baa71c417083605fc26854e18d62324aa6fc77104ad494e01680230052006c92954dd8c96105c20c80f508e9536e0d986e8a5fb074c97e512981ea44a2a6cc5e528cd535e1de92d8a9ab093c990542f877650ba9bdc46d26f5534e120851724053fde28d824124153da67b48ff695f30e9c1ca8af8a9a317f42ff8754a99f137c0b883a326614a7e359935097f34a7c5b24aa794ee2a9c5fc4137826e452a511c6b114453fae3a5873d0dd53caea5f8f2b1fd6162c7f45307a60e435a594c24f029a06ea24ec49d09591e563ca8b28a99b2c6c51b84df163d532e2e186b1087550e620b84372872161aa64cbe109b22f72a63c03f298b163c2d79280a9833f743678fe080cb01943bd4559807e0274064879d0f46447441e82c90ab24662269c17f0d62134aa5bc2410a2e15428c8d191271952d608685e7215952b643a821909e50e861d08b8ea863092ca1854a782fa501a915d22b000950b635e942c9fef3fdc7f65299a16a4a647945417833e0c6a5a9c05916a50a0e2d0828296a70aa45a9460d85d643a205bc0b70c1a0b62238c0b108e21162179c4ff05e51ffe12480c30ffd0c7e1599416851b201412f8677023a1f6c3bd828d063d528e02680ad1b454dc634283368c4715b4311445d89621174256532f8792458298dc2fd21dd1336266843aa62f0f5c19b48858b3a46f210ac049262d041e17b932f110904060808215020d1f161fd81710f894bae113823303714b4e070936297b303845ec8d4289eb154496984f4a57749cc0e2931aa2931d8c8a4522785360a642b99226a5330b8c8274813876643721fec28901be18dc1fe929902091fce3f98812a4a726644cb802e922b2454488802ea0a341449a18a86a0a30ea41da8a5ca0131d2c2e0838a92b34dc44ac4ff784da3da483c83411f053cb62ce859121293a662ca858f0b32436a72ac58f2011394e2cf86231c7f15cc2b585e69c6315dc2b785e69bd715e42b885e69b8b09a47fb4da1a1ca01dc7664d8587521a4c1a74327864e0e126b1ce9920a23fac16f8f2c9a5f100c67dc305090e0c1a663c597170a348a648c5af0ba92f061ff840106ae0cba4fac245049227d23e5c5f10c390d8e028910e86430d8c1908d2f0fa212c2344c261013a1dea1b1c3211a5e44ec6f5868906720c8469787cb198e2f0467d83631caa37142cc92bb237a20e444e86990da638fa5e0c339064234bc7188e550b324aec8a78833107a20e440287bb113a051c34c835906be36846e283a3063d1f2e19088ab1a5d1a261908d2f0b4237ac01f88a1198d0c866f58bc1064216749298c910f96193c97588cf0d1220dc15291871ac619947298d6d0c3636142f48884a5d71f2c32792531922) (ReplayFast.packedGroup 6 0x193c0ee830e85b33f6485782e1208d095e3b393548037006c12b81dd11f5095e07c830f0037120c92989b50036095c98e41a18ee6295200dc38f0036095c0d0877505b2484422186eb12862de43598584834307740d0801b0bca0d461c786e88343095c0d093c105b106861a8825711fe247c477892120a6092c3b3888d214e22cc48194dd122e068431a92f286a3256c1f741a181c22a620b7ce6d275500a6122946c803705bc00d80290a5a2792014c01b0052249412382572912494a016c13f181500a69298257003605bca6f948b13c9006e12b841f0ade068400d94e30aee23dca188945112620bc40989988047092c93294308037105c20d835109ae15bc0d08257005a008c014801b05b201ec9e1891486a3107c4d443138b1e47f42d691e68343107c0b78257082e106c47889cf09ae538c4c2891f07460d4424089e913be12fc0d0893906261f0c46886dd0ba2251a189d4e3123e08ec20b841b09ae26140b88257096d06864c2850913b214ec79888f1034225dc1f389910df20c4c44d88171df9120647e848113920e8c0b8850913b214ec798857d06062584073878d038e07242a789388afb095c2be4351a9c6247c20b841b09ae26141d181710a12276412b88f904860d442bec7bd096f257c0d2435191f212dc29d8f310f1a0d440e4854f87ce264220fc16f0a9e107ca6f89b4883f15f412b82d900f6095c47a841f049647d4a18457d8a9e15de12b809305b1153e01680230052006c2a789148adf05bc296c41b0a5a129a2a7c17304ae153c92983b524990d4649c8f3111f2071c25b878c83bb045c1f741a18a66106ca72416f834205bc4bc89ed03ba249c1d7894d04ae106c929876506a2091449e84090b5620b409d888f095e144c297920d13cd159e7a28f5d06863d920eec1a103b91036823832385be3c820eec41b095a05741f9416f834200b400d81dd24a624340b78bad12120914a1b882d111e0c8c4bb938b02d647ca191c257241a1454364897125fa24a20b7c1a103ba494c38b875f121a15bc00d910704ae05bc4929323105a223c1a8893b06464bf44f289db0a2a48321a8c257005a006c20d81e1281605aca284323a71624ea0b7c75f04ae05bc1918df727710c8e2c0856f0afa15dc20b841b0d4a1a9c48c84d7121505be349875f04ae103420d9323048a395c41488250db61cb435086a30d4e1f0440688190c2a3c2c2ed8513095e04ec6c48351069e085c0b7825d05c2159c1e9880706451c5e3af82570b0215bc2be8577129624044ab89331cad12a61d583b7175907760ee89988833092c8fa43ef84ae0b620eec1a1126a106420d84a903ba4bf41f744a98342106c38b85130952539a38bc25723da27944bb89d911e20ea4349871728424ee249ac41b094e4e2c2918b891331203e126875d2572102a0d0c1a102c647ca0d0c1a1101e26d247ec24524a523c620b841b0d4a1a9ca75480f890a095c8f482d8896f038406f84b6834323c40d0880f1332095c36483b5138123c601680230052006c48a480f91e2203c47e48f191e2203c49d48f191e21f04445939e91e3105c20d896709ae23c44078257126a05cc4af933092cf153ca6789808a9f095c4af41a1924e27b4a2b81a1027647ca0d0c257048e1d8c289854f11161f044a681a112bf01ec16c494d882e106c0b98171131124ce35286a7129923c61da925284af515c4eb82568e6308ac0dd4257a422095a25fc6350c6e12de4e494dd12c10b2e3b386350e61095e25b82cb04ae144c01680230052006c20d89b509b2136c4e08915097e1c3429388f1095a26b4120813b038e24cc2f289b90ece480a499c41729b6111225fc311241e260449984bf0a6924ce20c841b03ba2634189896912cd12de798852d0596120c4e3848511ea26e4930875b0a4626b4379841f0a7a144c2978933047a071c76084b6883f038406f895e859726a4a7094e30596107c01680230052006c4b789148597105c64984190836134411587430a2207844bd82cb0a691cc639888968cab18d432a42cba9c600b4011802900362454165823b082e324c3a5841908361344118847504561d0c28883fb29c227044d689a1138e14ec0e387590de6120c24289b911ea498407093ac92f714b4a71802d004600a400d891529c225be4da84df138124ae10684ac91e324cc29989c687fb020c1fe480f82ce47ca398c88f296d12e628991ee883f14bc49942cb882e106c26b898084af107c19c825729c612e212bd1f3041a24cc20f82cb04ad177e7f0904f05be3ca2165c33900360834016816b0276144c92983a90eca08fc2048829105a20343e78d8503da203c26c88f10bbe277212bc41f0672144c016801b0832106c165838f23e604ec106816b24a61cc41de893b04ae20b43e7920503da264c0ee89da84af4374a07944f13ca27b43ab82568e630ce400d820d005a05ac929813b071e144c3988935047e4894407c419083648140f6898f03ba272a398d2530a26106420d873125f624ac11f8405105a1f3c90281ed12f607744c14731a4a6144c40a880f0f9e209486e88f10e6207b449e89378ebe101a478c5130e42095c293893913b207b611f81c703d91cc692985df139627744c192fb101e209486e940f13b214bc49b47178de61d7c38b45df8832106c0ee852907dd0b2e20f83390b02)) (q (ReplayFast.packedGroup 6 0x8d411481ba8dab1b542d589b7159a271c55c89df87662a8a4e3c6d50b562ae45b789b7159a136498e49b78e9a068236ac5ab0e9a150c28b86d517be26dc0d08c18936f150c26c931d07662c622d5c54322fe16ac0f089c713b6277c4db8517182e18d45ef874d0a86522c92f84d90b9231b460c49df8276150460e86350a82150c60a81c7183a2f84939823f105a1f3c0f480e50b92497a4e7c3431a2d265e2a083ab163516ae8bf813b0a82150c4ef89cf237e05744f188ff13ce16ac0b389968b5720c40b984db0a8616ac5f383a7263916ae12385150b562f7a4f1c62d027615042a38c0517c245cc5418635048a521c10485c901ca33424e7c51322fe277c0b381550e1a1d1c39f85430a8e1c94308938f13924f1c10483e7139e444c19a89ed1a4e344c4f18d2493db27b41a18e3d1bf6372471549ed995e36746cd8d97110a13ac80849e98686367a4f3ca1f1501277e28989c713b62b2c31a89df157127961378d2a93bf150456487470e7e093474f86110e49276e2a085430a33276c6108c150a322b224edc9db159e145456349dd9b520d1473249db8a2e146c60d49978a82150c4cb8bae93b32d8c28a8b6a93af38f41a68d2693ab272c6838cd70686337a4e7c5410a8e2eac5d48ba30c2a2e524e5cbb31b620d0469f49c98af615b431349c78a82150c2a38c03180a145c56149c5802635a24e0c58d0b2234fa4dec6750cee26e66f192371b2d26de36a8b6e936b51a41a6946493633b741a68ef4935b3d0c16f90649357005400e80b3012a06d474249a982c64a524d2c87915221364545487989b621e24d0c59d1a3d267e2cc871322d6109235ac6b5030613424ccc6cf233a20e441a889d222e44524cbcba71751052e0a5838c93273b9c79483431e2526467d782e31f99263e171900a931b445c8d882dd86d20b724c5c1730b5525a648a873b12d12626127927502ba1cc24c2c7670cb9260e24c84d085bb175c16e8088930308d411b807892ff24f40dc407180ea01c24bec5e30bba161a4bdc75b0d260ea438a92a927d125e6061928e92ef07341084971a4ce45ea2bec5e50af925be1dc92d892d312649878527227921de0e3923d10ee503a27ac1c7048213d24b3c24b23f51ad626790e50d6a0cca4b0c0010016051a4afd387052516fe2df900c8037006c5944215803608524aec01b27311c0e00d870283af006c0eb41cd803607324adc01b2065084e00d821292af006c90d414d803605324a8c01b28ed06de00d81b6929b006c6fa494b80364cf24a3c01b254d251600d931290cb006c4324943803647324a0c01b25c518fe00d863e91b7006c46d493f8036464a37dc01b0df5061600d8184927b006c87d40e9803603a249dc01b21fd00be00d802e8b0f006c2c34939949a09bc6088bac926b409477b46878d0e13ec251406580ca20ca499cf7b054e3d1a494c2e105ca3be2493c5950841249677082e31f31248628b8d56923f405c16f8f02902f00641758817060d2476a1683c69233179435893bc91eb15b447a45818766160248bc2a91a21245637f9474862b093449f417582ea0c522bbc1d50aed243602294e892171daca3844cd8b861332484c133262d240e2ce8e54885b1644216408b82f6022a480c24d13e90c9e0c0832691ff1dac79d48fd82562f0247dc01b05d60064909405d8a76017247cc3fb2759052601d814891ef090490148f58aea5152479c04521f923c61598dfe8ff309843fc48ef875e4efa468c2e11d51226e2ca8618902f00641758487060920363588c6c900f1acc636478d80320bac18246db85d60c1a13dc2eb2301006613d8019136109ee4a8899712ba1e340768dc5022a045c181857104f6510c36d427b92ba1e34935882b11661dac4a080ed1b8a18bc08a8117060609ec32e89b684f709942b8826704d2172415682b304f6510c7d547ef85523e923e1c5d10cb915e61358267285a160c2b8857f0af247fca78891c8f7b05fc809478d932e0c3c935882d0f5a09344ae826704d21914334866b060203747e288f3020a250403d826504ce09a4765827b12a11e266e183ea8eeb03848314757a04e42cc1538fde8e5b408c15390ac8e2f18bca4146db84ca09a40b746c981c21612351c24928d91556135826704d208ac1168fb28a4b18d43c4402b9df63b9c1528e6e804309247a94019890a23cc4ae8019005624bc4ae8021133e03844a880c326c6265a00cc0210a5e0062129c3b121bd006600c802b890626da010c0f50c96371200cc8f3004e15fc22d899f0a7e18d407082530032371439e924e803309ac133942d134a00ac010802704d200641168231071a1a7c39d87430d662c4429283e1137a24544d5898b0ec205cc12183f90df207248d44253933e18d429f825311e609ac133826912fe1a8c180822d0aaa14c49a687570e7227144de899707c21a9c124839d0812512c4c546a38e7a1faa350c6352905185631a824d1d3d176e32383008b0b1d9483145818ba214222bec1a10dd21acc1e04577865a0f822b7c6770fde1a622a7c0430b3246ca296c01b0e8640cc6364509849a077631a81dc89af0ab41598fa4897f0bdc18344b794ca185c53344818416107e05692908837191480444178b5e164415385d687df1dac83143a3848208fc11e8a0e81df03d4077830483bb1da49f7401b8036) (q (ReplayFast.packedGroup 6 0x1d3458c86e7037e2a52272c349055e328219fcb6f01b20c8419f8d3f16521b342528d27071e1cfc2a2874d16321b9c25a86d316590cfe5b7833b01b20c842528b29071e0ce41a48e3d1ae247941068b19096a37ec2ce804523322ff441e88390f3621bca0b8ca10092214c0c684e51cb6000c53784f11b1d0cee19d833f1b612ca65948b6f96de34fc1a58cd696df0d1c1a48d0696530e3c3a6873f16321b9c1c7874d046a0a1c1c5833b01b20c842528b2916de349c69f86d321d608d4114818d037e1104690887f26ea472a5b7c339069236c498183d51b1e29bc5fe8dfa94df036419082e11cca1c8c5374b29871e1d3411a828707160cec06c8321094a04ec19c82290006039436b8b6f0692335471e8db102563524199818d037e15d46fd939d23a22ca470a4b6f80061b5c09d80e501b20c84252838f0e9a08d4143838b0452349c6538d13009a082c0958853066606340df85751a3a4e748e88d21165350ec8e54b199c9a0d246954b11a42e0a7a54ccb9b173a14545d04a5586b63522507c345243d0a3e15a803501120a3c5074a1f9baa341c0ca8ca0943b2874021803918b92876673803518f50b362de804921de00bc1758097059927a62a2854713d127d60cc8422867f0d24689433b867e0cec69f49ed90b6253a4f4c5bb087513ae11b8235045208bc27549e599420d0c63749db85061f424e5c557268126de8c1845e936719948d647938ce203943c94997808648aa4c5c87f122f10f469048d7991a319c644887f896a18a2433cd5b19120a949d948318a82151449c87948fab150c2a289d527b2275c67947bf8b360d0ca5c4793994a329a2d5c6750cee16ac693475f8bde17c469293fd1a1d1b562a285431b364f6470c45f78a8a150c6d493d91c7116ae91b8d128ac304746d844f7a29e010c61b44eb9b7e32340ca8cf6898f065c0cc8c7489830a1c2fb82ad18c5119e48b910288c7166468643f986ca21fa11fc245131505066ce84b51b31039e66a8343195d03662898747046a1cfc2a082290e9a150c2d586d516ca305406c8ba901ce122c91b846307ca0fa42908bd315922f843928141071e13041c48c1f17924dbc1cd8a82828308fc2a08543182a1be41fc873f0e9a119c60f8a550a82150c60a8547180a15146068537077e2a0c0b9883102821012233c23f0a82150c60a86f907f2151c6028545181a14dc35287651bda20b441288231032225427b931f08ce2e2c4bc89e488c71b542a080d91752039c91b848b0a8630542a38c050a8a30342d58235045214dc4ed8c2102ce0f8c3798be117a61d7c0e484eb15064dbc60f86a5098226dc1dc8bc9126e05dc414882d104a219c4119367098e118c27b44c1846a15043a6838f073a1302275c3f70a82150c60a86f30a8e30142a28c0d046a14dc3a68173106209140a088d7071e0e6c260c38917910506414882d10ce208c10f84c108ca13da073c0e70daa150406c8ba90a8630542a28c0d0b56144c3a382350e7e1d3429083e915922f8439294510276058c1b0835b0faa2a0c1c4817310621efc1cd8bc881cf1b542a080d91752144ca7289da81b3150c2a280e727b2036419c85410daa30545b285130e8e1cfc2a387251842265c0a0915b0ac21c4c71584eb1c79039e06c83390a261d1c39f872513b61e4c0738997895e21fe95f85a10fa11e4e06c873f0e8e144c39289db067208a411780e70f26084495f856d22251e4e2a28543050a15b46d384a282831e4c0a093fd1b4a34e41718d0e8283158417281408f2733446538cbf05c213ac50e41419a4a13ac69340e78a821b542d5814113aa20c40ae8a8281b31b542a085430a8e4e3c06c89db01ce2c6a0a0c1411a550c0e71e83431b3905064f48e4c81cf0ce42a085430daa30545b285ab0a2609bc4fa8d2509d6349c91b89d502ba2a0c4188d2a81b3150436a854301ce2a0c2d586210a8e4e3c0a087930faa2c6c19c85410a861b5460a8b650b561d1c117826f04fe335c6928ca702c213ac06b80d91a4e02ac91b83031a1e0f84a4047938a821b54289814101ce2a0c19c8b6525822c6c137815d19ad14860e381c915920f9c5e941418daa15042d586210a86151c9c78339182a2d942a28b1b04fe09bc4e58d2527b213ac4eb40e78a261c3419c85410a861b5460a89b3135e151c6028b650a8a30342d5853702e620c44cb8ac925820f9c5f08bd307ee09141d386f90392039c5c58793028204f44e583110a42212c43f881f01c6087a3c9c5410a8630540e4824507ee151460681730a8e301429b879301c227961818a14932f15142a086d5181a05cc2a18c150b5604fc0e387d5132e508a418c18d0a8a15043a681a11a891f5633280e481cf0fe407387d525491b5641886d493b351ac55c483193da150c41889d913ce278c1d889c693b320c44f683e913b20ebe8288be514e60ebc5ca49d98a2620c41c785ab0e8e1cfc3a68a550e4920c64f689d907d2150c41889e709b6287a4ecc9ed0b56144c2a085450a8627646a289e51062136c4f349e58e8e1cfc3a68c6d0cc61c924ecc9d9263a2e524ecca990a86276428989c713ea279254cc5130e8e1cfc98e8b550e4a4b044f28b0494ab19943724a1fa63a278a507c05900d927d6114822f227609f43e8821093db1b540ae917e93c72f7c28a8be6938f2c8428a8b18936f) (ReplayFast.packedGroup 6 0x534c556412182d60154213818d059a0a0c07385371b62344c6258d9d13ca365c0a08675006e016c7778833107a20e4891885b0f3621bc219842f092a124404291cb09c616c42d980e10242048c12586cb08d213bc8d4405582d6063416680e707f2105402a89e51b2e314c68144159bf6328462991e480ab08d411481b902c2063402a8c7b1bb61e5c142879b114e10f420a40558b3604940229199106a445c02a849718a601b400189e92762354a24bcc9718fe27a420ac0030d9e105a02ac045233220f43cd8833223a04ec20a805518b231fc21e80e480ab01540228c53011201b4470826f0006125c21e8980892f049419c85450a8e48541b9930323ae0f2c1ea82eb239e35fa20ac01d01b2368c19043f982d6063416682831a7e349c68e8c630d9a00e47778059106620f4891879b011213044c5800286770cec653434b9c2a335419dc9e901c90b360b58d2b059a33dc19d818d191a379c1a58c530d890d2e6f38c8d006e039c6cf81250672150c2a3933f106620f488e879b06360a14159826f1abe000c1b993b1260643c48eb801d07aa15ec1758d8308be230c70e433b81ce367c1668cf702560364190820d02d63234695812506721d7ca238cc31bce03949d88d5f054a0b2c9fb8e4882d70cec14184ad05060494073833901b20c841068049036605ac429811b1b62344c6ce8d970cea166c0228e5d09290cee141812501ce0ce406c83210676083402481b310a6367c21f814086770cec67b87d50ce212d42208cea867704ec181c28309590b36726834d1a550b2e1728bfc850b00dc02c82a50111017e622867501b214dc3668a9500b6472c24a842f09c60214365812102460384125805e85070364190848b094a1f52092c28f01ce36446ea82831a2e0d34671812b024a0ce406c8321046a1d34165838b066615ec14284bd1b9d0a161478dd50506345c1a68ce301b20c8419c874d01ce364411a82cb07164c0c1e5820d045236d42a1854527b236ec6a582851aee166c092867505c245bc658804d1a9249640df8db908821fe42da8db685970a3c09285bd050a35dc6ea82831a2e0d3467180e71b2204ac2cd826b067208dc11a873f045208bc3a682cb07961b9c6df89b31062373c0df85f11b6a01ac166804519910b2e06c8321041a0faa142c28f1baa0a0c68b834d19c6039c6c88339046a1d341ea93031c9e0e2c2bd88e285070d2c092c28f06720494141827f1a2d0a0e141828f1baa150c06c83210a820d3439b8ce285070a3c6ea80030b1a155c2a1854501ce36449ec8dbb0cea105406c83210a8e1c343918dcf0506345c12e834d01ca32c472d915b0d2a36e44e888be85070a3c2a1854501ce36449ec8dbb1baa36d406c83210e46373c09280030aae19d420a8339050a32c48c7883310aa35dc1ea9107002a005c9d141258e9a1cfc372828f1baa039c6c880d90642049439185a501b20c843918dcf0e1a15ac00185430a8a4f646dd81f31b6a0a0c16542ef804a0b6a165c11f0b1a155c33a8415189a150429b85430a8e115c6dc85ef229e20cc41b885b0fb6461c24b899d125a26ec4d7861909de1b0c165428381b214cc19041258ad6036419081250b460a0c107828f196236d46e78dd5000616342ab874d0e7e1b942a1854501ce36449ec8dbb0cea10542a384571b7246f42f7883b0fae270c34989ba8507150c06c83210a8214d2092c28f1baa03641908d17069a338c10684f10b49039e0738345051e3754073813b062227549ff80e7068a328401a83450622098c19c85450a86151c13e93d71bf633544ee840f27aa12342b4856b0ada004c00a801708be128c21d8e2b1c7a385404f85ef0249039e188828f01ce338c4ea92550ce1039e147833b01ce0a0c1fc8d1685070a3c06c83210676039c177820d094a0ce41418d271a560c0c65384e51a3a166401f875f13d21a04690475f80264bda272c28301b20c842528d270366318c68e8eef1066216c4a7891686070a0c181818d0366347463180d906421294693820d00723bbc419883d10b61e6c4a786cd1a4201644f48085003a03e4948430381b20c8410684f11a7212946939447003e34744f48d21129e218441c8d6685df37541418d3e81cf0364190820d094a0c4419c8343060639341778dfb0b3a011427280e7288e007c4f48e150d0339744a744e581b20c846fd859d041a15042a185350e1a1c8c73282e5231e20dc8c38e0d0f962f32177c34301b20c8419c820d051e37547268311094a0c0c0c681b313ca0bbc66a93e701b20c843918e651bf6463c629883313da4792177c0d9064208343a3822f009a0bba19dc28f0fa20cec4e78dd486770394188833b09ca039a278c0d9064215042a193f489cb0364190804d041a0ce43a3822f05df0fac17783e08677036419080030fa227042ab84a504c6349c69f84150d0234ac36787930e1a1c8c34a8d39117e1d7c3ed428f86760a3c1a5c33922750cfe00990ee851f0cec19c80030fa207cc1a58dfb23fa20f43cd916d071e287c1478ca086772dbc19d84e500920ce41c7833f074a0eb43a6873f0dce13c4429807b027615042a18547157e2fb45fb8bfb0482302c3e687ab15a645d45084a959a4e12d436644f181b2083419044e5867e139463182a90d9a03641908b6f094a349c1d683ab071e08d439f85450452)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x231446391230f721e6443887e904ee0a943cb805b050a0b0467384a51bc6472c25a819b086613845dc91a70b62491a117c6c10bca0b142cd8037001e4cfc8d188390cde227434e881712fa1c3418380d906421d443a38237046a08a411783ed07e60b44106830107c206e49ee42c5801e37ec6b98dc1054a35c453784bf1b1d0b0600780d90a82151c0cb896114be298c5328c5501090a6e090800f1a7e16ac148d4bb1a390a3e01b8cd8850b0634141c08502d703e41874123845208d409181211a2e08dc117816b098e36fa0b5cdb5001e16749148dbb246e37540a08d90824708dc11a8229045e338c0918dbe824b00dc1528c42824708d411481bf01b20c842528dbb0242345c63a8037001e15042a285431baa36d433a91a31342304438681670a6904860918121024a375406c8321046e08d4114822f094a48dc6718d911b7e36d426381418b32283a091c121024a31d40918237046a1cfc2a08545045208bc3a686e71b7e1e54141816b166236dc1568141000505ae3a681210e7e0494373800f175a05ac63a4283824204942a28541024608bc11b8235045236fc63a800f1cb6304400181411b6e05ae1178237046a08a46df8dbb1baa36d4256803921ce0d7441989ed1b2105064f48013221d04960928123024205042d0816b05064f14275428382d61d3409081250246003c11a82830716357c1548a3314620d641b58d9e850704840918125028216843a6873f0dce0a0a0b5c16b0242048c09281410b421d3439f86e70a821514369879505520a0c6b8416b82461d34090873f0dce04940078bad06ca05ac51f82a90282168433584ad23f248dc6b88d4719b6153c6a842838cd647e20b5c19f09d505063a6873f0dce000c0f982b51cb6065451f412599420484007873f0e9a1b9c64686d3175a0494637867706ca287402f4125801e328436983591759048e0908235045206fa090c35f13b608d411481b924aa048436083c88243003c39f874d0dc62eb2073c00f1b2e367c367949280bf003c63d91a31941003e092800f13b60ce411a873f04521d3492a93ff0dc606e41e440558a8a150c63793d9191100466e38292801f0c0c008800f01ce0ce406c8321027608343af80551a2634846a4833a80ab05ac1668011001e0ce406c8321041a1d7c02a8ca118f6125c2cd80450f4d0156008800f06720364190820d0ebe0494073805513d2366470a8ddb1a92214c9d88eef197200546a9883d054a1fa416582751c1e4e946bf40558022003c19c80d9064208343af813b024a08d439f874d00061b8c072806d050e0f141b4838d236235248858cb511e60d2a008c00f02d60a0c09280e7067203641908055002236743ea89d7191208343af8d4910a600dc6f18cbf002a4cfc0728833107a4ec488587e91ab6219c15282eb04ea0b546c0401182d60b34007805500220a0c02f814101b20c84091820d024105060018b0118f5048e00882cd10fe0a0c0b5800f00aa017c09280e70672048c3af8d9727623542091c011059a0a0c0b5800f00aa017c090cdfb069a339a02fc4ad008a4cfc419885b10fe12d409280e706720364190813b041a1d7c02f8675092a002c21985570006048463793b111ad048625a8045267e20cc42d8675092a002c21985570006048c248883910de227443f859d024a039c19c8121033605049d88c4b050a1b044184285886616cc2d880d90a6e0a120a0c4330b6616c406c8537188e0504142c4e10d2a1bcc3ae8678828315042a28d6a824312d42a085451526289c8e586cb29a5017e09280e71b6232846b88b012762000a008c055001e05ac891883300224e3402f4011908a21bc43088490f760b3425a805504ba1044007816b01b215042a2854713aa04846838ca1023e065c01a814300b6004424a849315262a2c8e5844b0cfa1d8c27a4121824a0ce41a6859b0cea317409093dd19b5048602d803710921fa43c7884704ba10442da82a50fae0a4487185e905d60b046c58cdc80bf21243f4878f108e0974208812501ce0ce406c8321027608343af8dfb18f6365c2cd8675006e016c6a48cb501ca4ec46a885b5054a1f5c14890e30bd20bac1608d8b1af5015668e82cd02d6318c1418d27096a039c6898d3f0b56003c092833901b20c8477788332246216c43f8b012832342c0018cd7276208343af400f859a05ac141818d00aa04840078d3f1a4e3474631859900724664419883d1072448c42d879b10de21fc02f400f846a08a40dc818d024a0ce40a08dfb18f6378c01b805b096a19d414291cb10d621cc88e912310b61e6c43f8433092a0c6c6a885a7001e09bc1b9829b26060bac17b83cb058a35ea142c12506721b041a788490f360a14147434f8d82049419c887f051f35646a84141846a08a40dc813b031a039c14780450b3a46644198839224621bc0a08e3d069e328425a8b012396202c02d84e30ec6232c21985b30db105062ce8045046a08a40dc9199107221bc4199123031a049419c81411912235c8e583730d820f0a0a0c59d008a466441c886f107a1e6c419911d02c20364190820d02760634092833918a60c6c159826f000605048e58d5b06e64ec498191d7003a48041e582eb1b4636048e78cbe8283049419c86c10d1e1b2c0a08d591ab5050641c886f1066216c0c68545096a125424884e30246) (ReplayFast.packedGroup 6 0x7842e984dd245501b602f800700aa000c2c7806d01ce049465c81211a4238840f9864f0086466441a911713963852092c43f000d039e02a8007087e000c036812101ce3482090c05f001e0a9c6b940e7800601b402f858f007e466441a911723a236dc41c889d01ca003c39f874d0dc638543678c65175a0d546cc4093800e024c09280e7088615042a2873f0e9a000c0908cff27521b8c2568c3902761b3c0728cd48243000c39f85410a8a1d343718e2b0d9e30e2073c05f0126049400385410a8a04841148055000608d43ca80e71a4a0a9c022933f001a20e408b91f7095a38ac44e86710916319436a40e7989e000c02f800f0a8a150c0f987d1008647f40738833107a20e426f8199100a22745d68c351b720d542568e2b1b36122c02e42358a8e150c1148459003a00549e48006845304840498125000e110c0c680070006039c33880e5036608d436b8228846b36e467f8cb08453003c9d340e780be163c2ab800f23fa108c64e88328127036439f85410a8a1d342a38c2901261b9c1c788e917d1024e2a285470a8230a400380d91856039c3b1809314322c8c125855111262fa44178812824b15042a28465024235140928007046a15042a28229052230e40498a1b26da001c03d85410a8a0e3c3648bf085230494003807b046a151411480931426058c0dd838f07de2f72092c00f0a8a2e92090c0070e7e1d3409040e78a8215142a380e71851017e6f38dfb137a001c007805f024a063404782911bb627a4001858d0d9e1a64a3c84e68523001c092818d00be37ec4de800f0e7e1d3414884e710e621b43dd88c10d321a5c15085890b361b9c1df8e448543063400780d9046a15042a282290a862eb461c8c3b02c612d467381bb071e001443b8bfa852337ec00386cf0886000a092c05f1bf626f4003807b001e1cfc2a085450e9a151c0928bb118522a3c26e8c310dce1b8c0d083bb071e17242208c2f164a490c5f58ddb1aa21da4122840910fa20a442287f1113a0aec2cd8698824b017c6fd89bd000e003c39f85410e9a150c2a38443087e000c3718ddb0b1a1b3c4f08125187617a422484571bbd04962088699117e23143ed88710852138202fc0070e7e1d3402f812188861b8a02fc0070886017a073c5450a8e269202fcdfb137a003c2a285470006163436786991182445c4e580e700be21e4548405f9bf6000c36780070a82151402f811713ed017e003807b01b2017a073cdfb0b1a1b3c4de800f0d32230488b89cb0c9e001c2a085470126122202fc0e112cd0156221800781ce323402a80d906423284369805f094a001a02fc0e71942322433a805e81cf015409082af001e039c0cf8d731bf6015409082af001e35cc2cd935b024a016c3cb42858cea2682090c12118c634ac02a800f1a7e16ac3698290850716aca49422f8cd212fa02ac055191a039e0908d2b0a82151c0738de7045e364c001422f8b3a003c2a085470aae0acc70487e1222e2e3424441238fc2445c15040e79bce121c64681211a5600dc08a8cc301ce1f9c41d933e81cf003c06c83212342455472440558246039c02a405f8242318c63d804500bd01560908c63001e03641908ca10b3631ec022933f1ae620e444e8007094a322433a94b300be0d84360870d0242318c11a85410a8a24e48bd93e6800f04846318c7b008a4cfc41c889d1066201441e8c4118ba12b424580550cee050402f805d000d039e091822f01ce0a0c1b081211a7e0a140cb8d06850b003c6fd8d07095a167421192370ac10a0e090800f01b20c8411a85410a8a08a42a18bad182206340dc813b094a45ec69f8e3d082a12d45da8bb7156a1d8c11bc1c729a5039e07381230a8a1504007822f175a304411a917b01b20c8411481b9094a04ec0c686cf0006048411b8283050a347477788332246262c6854283801e166c0928d511ab619d4a0189a0846f15142a0800f045e2eb4608823522f6036419082290372129409d818d0d9e000c3658121050e08dc1608a9501b20c842528037267e20f43cd82c505063332162c00f0cea37444d042c19bc612d43cb4237801e03642a085450a862ed45db8ab5038e23da073c12306c212b411b812101b20c84252923701ce0b041628d128583003c2cd82a5024a35cc0cb8ce681cf0364190822f094a048407382c1058b335c68e819702810b0611780e701b20c8425285450a82287400782c1032e339c20e91a2858328741178545046a08a40dc8547058219c46738cdb267e485441e8ceb0f360a0e02d866b05050b0687b8369078d039e06c83210a8a129491b848b0242003c2a18d13058a351c4dc859b032e039c2118003023616f4251866b053715b42f34237845e048400782350a8a08a42a1855b0cde16ac33b8675058206e41628197024a08dc251811b084626f211bcd9d1ab60dcc1e3422f8242003c39f874d045e0eec14d82370dc6156c33785ab0cee19d42ee82c1058a065c09282cd06a63672166c5450a8648dc2518e031a8d0b162a2854305d90b0606c8321094a0d5c6ce429b8242381c2f282c51a7d08de360874d034208da142c0d90642349c2528cd6846f048400794bb1a3a00dc2cd92710d32231c3f48277054a354418784bf1af6045416f8cb4845f1b0400780d90642151470385c90bca0a6c01b82c50b3608bc4de8699117e)) (q (ReplayFast.packedGroup 6 0x26869048b0a8e131c2458642f5896212b40fe84fd0a690a2614482f48e8f1d94a47432587e60fc43a38324933b0114773498ba0963c9416f8fdc91c7163c471498180863b42191d04706463f62495c92b0a69253e80e8fd1054e42524a5c2ab05623e7a4a0d03f1e320b7c7e8493f920653ba038d0ed00e1247e48f8faa846b036411a84ac92730fc41f98325864a0f8247bc0450b5e23da48bc2e105ca3c3a47bc2a70aad1d561ac875491e73e8c746433f84fe44342b4833e91c74b942e948e18b3a0a949e9482189be208246dc3f307e20d4c3c148d7927a00bc06c81ba9197425c78c82e3207d231e16b816f055e0aa4492854a918b16d48f348c1953629d2453cbad14ba21f626f8ba890f30b9484b48778d661b8a439cef305c63ef2438c05102c64432436c457275e1162433d047215e0b8c79048659ffe0ad474743a19636522c582407180e22eb41d983a085af0b5c43282e31d55219677382e11e09218685794fb1fb1214e51b8b1b163e4dac582484786b20d7c1c446878d0e12b2422c5b90d7d20fe14a802e8d9b08c411281ba8d931b343644831a26e06e2405c3611ac11fe616883d50d860e323fac4c900d91f5e30785868f270fcc3c983f0898f131c7294709946a136c584449f893e14d2382c7090e0a25f23eac59f0c4d131e26391ac8dbb1d8436e47d18b321674785900a836f057c0db47cd85da12b23e5c6031c16255c38f86e6826f04dc8b046e58b764a5a073c3ff00da039c372478f8e861e3a3cbc9570dc51e4e1a983e08f1f183c36147838e164fb23bfc5af0b5a407a3afc00308751d561f083f08ea301cc14c474d84a20842365c71d0d951d1e3a183d907110e2e1c5838d06a60f2239fc76d05991cde094829e8dd70dec03646b58f0e1ad2372c7050b0d1b6602792e88dab11e490a468585b615cc34245b38b6639fc0cc8ec88da34cd498346cd9db6399c0cc8e728d971c8403646c99db639ba362cf210d9e3c92361c6bb0d6e161a34cc2eb0032100c16783db127a017a349c60900d91a162bd86be8a1f0854287468187b60faa059c3db01664e5a33ec71b0e3e01b233cccbb0ad62282338c9570dc918662e294ec8bef030c55c45bf8ac218922d9c19f032a3e322d8c6bd031202a44a541fb840a07ec02f45ab84b6017a2b0c9570241155e2c792808a9f06d40d680a88a8f06d40d6805e8a8b02a406a4543839a017a084c1130212017a2a0c5411dea162c77945418b22165c79f453784a2074410843dd87fe0f941ee87790581131e38d82c0879b131c1e6450f879a0d9a283c59b00824f3a27ac5970b363e5a278c93b09a113be43784e089d702d405882c489cb26c47a144e385220cca22fc50708bd12d625a84e31e660b7c82a44e385c20b94784445f8c12117a26ac7030a1d131e32f93d8898311a402f43df87be017a25ecee71fb6079c7a344b59dd63fcc1718fb4892f3eec77882e3200911a60ec81d5005d034e02681a9035e02a423480d303ea07ca074c52901d11256200817d00bd0a0e1288282829f053c0af88fa89270954076805e89230f548b344698f1a02a4026894701a5119647d8300811b0bdc05b407380e601bc02f40698b1a4662033c069011a019c0a3444b8cd645f20c0d34b0302128a224c59d0f0511061a2926888531dfc8d790e6883b02cc02f42bf8b3e236c15f44158d621baa1fcc43f09a90d561aa83c5878a067c0cb8f46878b3a240cc8e7886ab52547474071a1da2bb45d6839d15dd000e0018070869f000c970434b800616fa19dc00313550c8600194d08637000ca6a401b8006006a183c00326e1076e00181da8607000c6f8414d80060532054c00301510bb6001926c85ab000c7a042cd80064b1a162c00322a10b060018e608543000c8a3429180061a12141c003264108e60018864846b000c994422f80062502114c0031d5907ce00191c6828f000c8a6412980064782093c0032231049600191848243000c49f40e780061fd2072c0032269036600181268127000c094406d80061d5202fc00304710176001926d2601015602493fa801b255c3734007807a00ec7a34003801a001c22180031c5e01b400380d9064233dc0728cc3001f04449fc4003800e0034221800318a2017c03d800f01b20c842a085450a86122c25292371c9a33dc6cf804323fa015433b8833107a20e4a4988050f762274368805d24d21dfc9968171047630cc41f81a480db04ec96e405580be48dc72681411b3d003602a806d0126017c06c83210006003409084a50ce247f441a9117000e0364190811126ae039a090c00d000e0364190811101ae082c256400d80da024c25a80d90642003433880e5094a32fa006c05f00da024c25a81470006003c8fe8839113a04940068d3f0d9e0a0a006c05f23fa20f43f4800f1b82468409082df001a07cc732822f1b1d07ce02f806d23fa20d488b8839113a163c04984b5001e1b3c63e8c6513961c3464285f6828f000c0368093096a017c0f991fd107a20e43dd889d00be07cc02187d10006163c007873f0e9a1b8c1148e3d246e36c408e814713ea13746ea835f175908a602f858f001e1b3ca498c65175a19bc256805f001e15142a192370946046c4fa835f1b21049665f923719aa319465740e780be010c2c78557000e003c06c83210a82150c71085350c9e) (ReplayFast.packedGroup 6 0x914a36842182e20dbe2f4882910220dc41b782a505163aec34e8677232d033637485e50b922ebc0668a6314ca296c25b8a66819b1ba42f2830f19f603b44a9913903261ba42ee85e50bc61724a4c8baf0842136c3f981831776303c5df83011c163ae417283f3050639bc0c380cc981f24dc3744bbb99f644e42ee82a5032e24dc5df8bbb1ea92efe855940720252eee07683f307da0a0c0b2940712760b3c1804937887a43923f9cb9b17322eec25bc2b721b910862e48b9d177a2efc49b82b7905622cc5f641938dd2179489d8fe11d120c3c21086e922763a240cd81930bca178c40b8baf29324dfc7f084b70dce255c2f486b117361a7c4a982cd0b922ea426d876717222e6420482b7105a1fcc4478513234d12de89d85e50eda303c25b8c10981f44ec744808122760c3c60b84db18152ebe3c78bae9807045416b4baf861e09bc374913b1fc23a245d78420817b02f401c8fd0884303e421e8fd11fa6166402d8420975f300c18747f3975e3f8215bc2b70fe60dc25d7cbaf1f8619dc462c25f087a3f447e9840f0b3223147774c0384de1ba489d8e890102300c0cd8c0e982f45cc608c62d1fbd303e60786e8817b12947e88fd70b32439c33a8839113a1a5438680bc981f172423d8c1d03bb2f840ee8c049807136c374913b1fc2300c3b68c0b887a04547e88fd30c5a439c16b8833097e18a689186291f39300e9bf86e92932254c03686b10b9211ec6008a390a12303a5fdceb7032e3dea5fbd0b108560b341a68291066604ac7bb4bf185d633ea5f6c6170cb12fae51d948b14692fa6086827f13712f3625f82d6948b2e343734395872a0eac1c98a44872b28bc1ca8ad88fdf1fbc747437f81da0a0c1bf84bf22212e8e1cf8b3e971b1dcc1874335825e0cd25b7cba3171a2dba5e5c66b061d1e463c8910c975f138c3c3812b09551e3e33586e88b574ffc0c2445d890a120c1874305895a13e425842f5a8da10247838c3c840f23a451c41859a5e045c21f82f5078e43941e48a3f061e19b4334866109060c1468484430b4a0d8422e81850d0e1f3417c806d09fa27d41be85aa830b34243c681850f1e081a17ac117061e19b4334866109060c146848a3f08862bb4a33857d0b4a068416694530d5a1abc1b084ad08ba27d425187d704b6245417c82f48acf159c5d78341069a40f21abd0291fce0a9c85e41859a1228fc3c6804923ee0d5c0c288fb1f65176e47d85da8c430f842bb862097831ac4043876d0a5a01b20ebc1d7019d25f637182ed12f915ce2b991e30bb52ee62cf85dd0b7d2ede243862c86eb0dd41eb805e976b0b3c0c242078d0e01b20fec20703fa017a27ec4b109fa12b2263ce3f0b3e131c38f86248407080c0fc805e97671d2c3c74133808648b2097c12f02652ec6519839114692eae0e98baa975f40547e04bab8a521d3257cc3ab15f12e9e26d8b7697372ef453284db17712de65bc8b9a8d271a4c22b4ba595de4c7457a4ba39682290c1d88ad6973729741d88b9488bb12b4258845d09f2460a27ec4fd09452e361d583a5148d2e261d583a5072629a2302c6050c12049471f4b7987560e9453946938c0a1a4a5b7d39b145d2d4639f83c0966b0b3439b4b31825651f224fc49f09592cb6a618b1a96530b341e04b2598da18b2580c04516012c8e39792aa96330b543ea49cf94922f2c56e49af939e26ba584c6bb2509273e4e78b4b073e291a4c0c03f13012c0601e80411db12bee3a280870f252bb63a187390dc52b4e5b48a4916aa4dac5b2429b8aea0a6a55fc68702492ad63be8afa955b2b2c2e88acc953704a42c346238af6188a54ac0870cf9288e5b38add0ba22da22f9c58f0be5213e461884f07e917ce2f9919891eb2d1c5a284db1485019e00e8066851f0acc147414d849e0532034c04300d110a60218428892715ec47a44038806124a0c1c1831445133603a84cc82530a1c0944a918be24622547c76124952a2e1fd914894eb0b9466345fd849e400a16ac5fd05a929be156911e94bf2d9498e8b54947f00548d249b196d22d9426c8b60929326c44a44a27a1b2420c0a08f8c8faf121c3c687d6943f53245f2433b815e0cea50ec3b9250d27d625684b10a52128a484c90906cd1df63be89f494230e941d58a7a918323045084a1b943628741d489cb163d287658283ad17c9286e57889cb1729286600e90ee918323041d883b717f528465868b35076a28ea3a3c53509fa12b2288cbe115922f4c3a38c1e89ab144425284d4941f2ff484949f7a6fe1582099c13300bd27d6539839914d527b660f931d17c91f5e31f87d693d3091c53946878d0e12c217ac74f05ea017a4f2c6bd25fd2786a1a8a5326862d724eeca4f16fe0ed45ac49dba94e0954039849321dd275e1b383e5066d27561d689cb16b9033e05a8458819b0334067802e93a30f641a9830285070fcc14183ec939f0ec41cc8a4493970e941d98bac89af3d6426b902f054a3ffa4e0cb6529162d523c4c78907e507c60f889c105520a8c62f49c39f522d741cc8b50938307c463882a51a2926f68b88eb293733f6485682b31d6926c64d88b5d0762294a4d8c3b3076e291a4d7cadb145e0e6c56c49ab855e0a8c74e412983e204a24d2c1f9021114de29b83ec8ce305749f3466794922d8426d8b648c4302d4017461f8c42187c33386650ce1))) (q (q (ReplayFast.packedGroup 6 0x24c0328a870cd6530209ec065150502fe3628f2880cb03341d78065033a024c32780bd215a19a485782e1208e1114849949111ee408a032c0cd075e0674049806508f202fc886827d04fe38942228013002a2f442b485a30d9210ec330866d266a0b8c8e284ad25061fd205fc19300ca06740498487017e020c75b86cf1d7502fe26f8a0b04de5302032c19d0126121c32780cd175a064c13781f1221a09f413f8e25088a00c42c486c9084e11e460f8a17180e26fc4dd8247010602fc0708eb7020a3acc73d87a90be646640c8813d0b5e01920f8c093090e03347448083142d06763358093819a024c4f0819d04da2fe405e419d819a024c4f0819d145e294c52885d105ea04340f890ac833b0674066809313c20bd405e89b9141d0ade28a934912ce221c10c887524790676066809313c2067415b82f5812603345fc419d8b922b9c56b8ae3048e137c08694b523f216ec811909d11de19fc4af419b855e3b1a049c09314ba03340498bad033a12a40cd8bbd09be043413f81f11371066e0ce80cd0952024c5d685d1033609b489d8e2517f602f20cdc0cd01262eb40ce85d10952066c8568e831d6e137c0418a0b088a524408a898a8337067406684a903360ade08681f1a3f252c20cdc0cd012621f45d64093833a0334049819b09520eb454e419b833a09bc066809313a602f2049c0cd075e067413780bd0126066c1878a8314e6160423d8a7c8337067413780bd0126033454340bd821a09fc7ec4093833a02f42e8842b017a06742e884df056e09bc06683551d123f740cd809307563f7c6b58be121f20bd460a882504120f9c40c8ee709722f4a049c19d04de0c3c67d80ed0ba23f740f880cd01260eac7ef82d70c2612fc7f0826f1f3a3a2434788c4817b067413780cd017a0f142108c1e896f11ec21d40bd833a09bc71282b7019a02f460f84b71fbe35145f290f921ba3064412820907ce20647738bd509730b8c94544b7861e33ec07682511c4a07c41d58e8305fe07dc38f871b0cfa017c03983830e6d0eae71f87d4817b06741378e251fc23a2406680bd1fb6129c6a291010932306215bc19d056e17441d5842ba27638945fd43ab89be09bc60b42b7833a09bc06682b707560f14210cbe509721e421d5c4db1c4a3a247f08081061e302c08a8e830c5a2f3215bc19d04de033461f8617182e09fc71285a32671067606683af019a06745d68af514624dac577419d8326043413f8fd9021a42c4215834d1eee295479082df05ca411c9c190ae83275334066c6e9019a067415b819315ea254ca4c831d15de1cfc4078af68327033415b840d033a064c2f2913b12a6526439f83aa881b2be45d843ab97d60e9c5878b130c2e18b4a2c42b7833a064c89d80cd174a3f6415b876d216210ac1a683ed07e63ddc1ea820908190ade15b8fd886ff0beca2e42b79a5e254ca4c8bf6833b064c066819d056e2bd4518831d09b624dc57942b78bca17244a99499056e28ec51e8a35072249ac519882b0e7e22cc5f68a40856f2be41d389370e1106760668a37019a067411fc76d0dce1ac4596419d83261794066819d048e2c744a985c9047e1c245898617056e2c1c32a92090a362c2c7088aa0856f1ac421a9327134108fe2f285c90a1212dc0908b26833b17245868b33166e091415b946c83272b74066c6e9019a064c0ce823f06df2e241b78a5b073229621b7c3b1073e2e3a11fc0cd2276064c0ce85e5061e52644a9873f072a0dfc67d419d8bba179489d8d2f29623f6411f924923ae501c03782f7208e0b7c79082031159064e1b7819306de17742f2913b019a52c4143924923ae501c5df82ff05fa007c8588fd91a5e0c3c0ce82830eda138c2158a4316922d0459f8b45048e4d94a36419d96b22df43b4819c86df03345b7836e872b26ac3f7436f8bca44eca58823f92a6526439f8cfb06fe0c3a0cecb47149e2d645ba834d047d033606686e883270e545d18a42824311ec18740cd819a292406681210eda1b9c3588666824304840668b6f033a064c26d8b60832717940ce836f061e17245ac8193048a184432b847b0c6a2dc20cec5e50bba254c89c830f2932178c5df8cfb01da0c040ce8587087a239a0c9c5e503262df20cec2d107d9064e2ee85e522762d645a7824528da20a4408819316ea2efc0ce4193a68a0a1c0ce4121819a2dbc2f285c90242064a1b7cba716f9064e47a8b4716922d0473b8509168504860668a49019a17940908b7d09b624dc5bb4121819a048426d893716c104862bc913b03e2178c2ee86b3293204842f280cd032506768b9854a83272d645c09323105622cc2e491730cb103362be86e90b9203344a99499032606745318a6514b60e6452c873f14ce0adc205419d87620e7c0ce8b9d173e2e3c26d873f17322e8473b92ed0c2e2e5c54c86548327526406683a507560e4c4a98a690e7e284453b8617061e254ca4c873f2276064c316854a83271cfc67d84bf07e60fb488880ed04a2074411440cd832609c412e86e90bba17942f1949912a62ebc36080cd0e1a1db439f86e70d3e1ac45cd842114c6241c4828a5b14b229844fb90dd02ee0dba210c76d0dce1ac434f895329321cfc386825d0d821fcc26d896b12da2e645c8800d084243723f9c76d0dce1a7c4a994990e7e1c3412e86c112e625d45ce8b9313ee) (ReplayFast.packedGroup 6 0x12a636a844488570f441c38065095212dc215835b22c112de028838707a212a425b8da105fa19140c486bd1a5e12c436581fd28f512de1c383d1084212a674194cc88630c0467d442b87a21086855844488174d6425843dd85ee33ea0b4c78d02ce05a412d85b087a319ac02843878f1e01421aac2d10bb50cc617b922685eb1324a3d42b980da0d2c35f4093803a007c7518002810312dc2224051810201443748922810b0e1c3698f2f1d2d014602882b9010223747668d4480a30194049805101020bd415c828523f2168419c84bf1ac605bc0cf82af075a1b4c7778a9d066220f441c835b0f761e6c44e84b1047e144c30b926f1e9e258404242b9850a019415c835901260d5425f94f10efa02021aac355078b52640ab435580ca0ae4a4c895306b20d9402892070d661cfc423916104561d54111851323de28e215cd49900ca024c04082f5078a1b044a9838706b612fc2a583cf06aa2a1430b82b915110e1e19c84bf0a960f3c1c382a922e23e6c74d8fac879f0a8c15782e51cd50f16360816f033e0abc0b78d6306720eb477794bb106620f42af91230f3610f425a805b0862021423089ea86630eb46b194bb0cee264419843ad9dee263c7e040858072021217ac093010234bc263895329320bd21c3ce8b1cd23a5c3268e8686633bdc7748e9b1dc90bd631682b98e7e1df20c9c58f0b2a42ca05ed2070e7e18b2040c051010202f40c94291a16a41c49679096841b3df47af82e31dad081e13487ca827b04f472041f1a1ca2efa0e4d04b1d4a0ab480740bd87ba02f20c8cf251cde0ab477d40bd819a02f2084c44503e218b205ec093017a3a0c25f81090102262c2ef86cf150d04f61f4862c82131ba405ec0cd00ca0d6c1b180bd07560204049833905ae12fc2a5802b05ca3a247f08fc31f3a00cc33b8059137a267c4938fdb018623141068613145502f605e80cd8412390205ec363017a01941ad86c101260ce416b84bf027a152a05ec0650c5a34bc1f294990bba167c9a886ad11da1ac44a9873f0e464f1c19c881719f60c3c5dc80ed0c020c049248013003e02f2040c0cd010204240e486e900a2137c0c88065019a02043748d2f08150206066808100ca443c45585a1002a04241038e3f0572179a103c05101020334455910f02121b240e482e3238a0054941820704e245fc4744271a7e62f8a103d02d26a2144c358820682130eb4066c3dd0103024c04080cd070e3a0a066c62d01020bd4049408180ca042404080cd1c7e09c2066c06502120204066412f825e0cda066c1c9078a0b9436482e1238a09c4a06857b019a0f3c25840cda53e03320c8c9d30c2e309a040c0650126042402884df01020d6c142833905ae12fc09ecf0b137a00ac8ce82e510723f841988fc2821301942cf83ab027a18b440b8d2f26a252644ab81090c06055e187829119f504f6316859f00ca4d4435786ad0e460f94476859f26a21abc35886ad067205a40ab87d51b7a15fc05e405183222304541805107a207248b983d1027a06446978065081712c42568d45088a10d42648489010e1b2a1e8c3d107bb0d94032419da66a3ae484b819d21690f4609e80931d0601441c3c4bf18060c3a028c38723ba01441d6d15509610a460858300825311148b090aa82130d9c1aa871f0e3604a425f830f238a021c54a82df05220e043649407121204221c3c3870c590e7e41c86cf09dd0e1e049813d05eb3a0c697844503e30a74855867d0d7a0c3c23d9214827b064409e85a10bce16e48fc809300ca07c454183b7073e2f3c1ac838683e3064409e85a10bce443c0288015115607c471f806515060ae636481c905c647140eec3dd05b504f65418191118207740f881911c7e024c032827102d2059c1ad8d4522c245cc2a5813d24920bdc00e8d3105ad09c60e4835504e20b84a0691c4850b0454187427183920d5417282e10d9232b48e241dd832201941f4896311821724187847b03ba274a0f8c3ab0323064437441c98b664ce20ced4bb0cee41c20c8c191150503361f48d3513ad020675c80810199064660e809303224a7c0ce83b1073e2f120cec06512a6178c0c8819d03921f546de93830afe07c211fc69d0ab61a5a0f8c1f10e4612c20f8d3510d621ab42ee85e30672055c0b4910f0e4602f638689530d82129c25184d526e625042ef80bd0b32496a0e4c70d0bc60ce48168eb9216a065c7be84a5278a42a484b82851fbd06763b6870d0c2240b448a851305720f9460a8bd317c2148437c92bb0ed20b8c725419180ca024c31691730d8206440cf839f0b663b3c0b4910f1d2a09c475f83390ade0d6c75741918c5a45cc75c8081032e3df4066d0b50672425c8d1867706b641c205ec9411902177a049d4cd0dd201940498b1b017a28f426d8b2b0d624d4459c8aff161e50bc976916108162c0c5eb8b2f062220940e483d0817b08fc2f185c91636024c032833927b618b432c88bd105e02f4520840b146902f60cf85b31d7e35cc9e28e9481271ba42e4816b1636280423d8b1d162a14245824065819a024c03289e1032202f43358be8817b033403289e10322283c05e4191819a01945fc413d9b42475a032c0cd027a067403283af17d101960328a36827b03341d78065027a064471281938962144c4748a728323033403294cd032209bc52e4191819a)) (q (ReplayFast.packedGroup 6 0x1440de815d07a104de0bf90e5252e0a7a05ecbcb00a204dca20808b249202f433583c482b704545e540bd97960144084808b033606f409b9441066209a42ee85e319f60bec05e815b128e0214167856107d902f609b80510bba178c5e58255011633ec17d9441066209a40cd8109037a02f40af81b70d3202142b083f08337089c11981be82b31d0c35687d682a7058c50d413780a206f41b185c902120034335829b1bd633ec187808b23b205f40bf9249026e0c044a6811500f22b8c5738adb15b22b7c126839d0cfd04de028866b061e022c67d8deb037a04a60b1815d128a0b3c1f54109844a48ca079c16307d6058434c402b86b64802006c02b00a2003404591d902fa44ba006c02b001a01440de830f0cd203cc712835d025103ce67d802b02120a5c006830f05fe34bc028866d01cf099c0de84a9025204dc35e85a501ce03ca084c00d084200ae02881bd001a21c4741400d9a5e01440de91b706c6003408485bd005504f64e589d5168103ce0b18302817b0fac1f982d113ed01e609082d680cb3edc77682e31ff5003600680510b7a46dc697802b93b62f2a006c05119f600340bd80f3087a01e2006c051102e04f403285e5061e17240068e7508f62d9c5af8b550a122d92006c1bd06c6179467d85e3061e03b40fc91d9031a00ac05e81570e7a003205ec1bd06c633ec18780ed04aa476405e800d0eda0fcc1f681590d3100360de8817001904f667d81bd02fa4a1c8ff91d9037e1d2c35b812b061e08942f083010d860214168802f02be393a090c16300e10196028812102fe19ac4d881bd06c60c3c1d5818d005601c408a8064805704542a580f9137a00ac2ca82e51f3a4fac744412180a247645e540bd9a5e0194a4c8239060100360bd8231001a2514323808585a60c02032c54b118e0f3c1ad808480a3019437480bd024201940288949130e04340cd82a911420c3c67d83dd21263c8407c82eb0ab2411a090c0650dd202f4327806500a2252475a810d0242066c15488a107ba424c79090470cd22a44857412180a22b8c5178ae726d62b6a05ec0650dd2054a032c291040e34bc090949912a604f40ab80bd024201941038051052207c4a4c8953067218b439f89af03910a4610383ab0241081e332812083e30484032866500a2205c0f88d2f075618b45e0866683e304840b4c665061d048633581210cd605a42e4805103e22d9c5b28b5f048e498a0f8ca4f14a2292c3b386350cba22ec447890b148d07267ec8dc1212505a60a985dd02d2443c01883630cd6014421e866700ca12c428986c100a20ce435881f103924d441ac829122e607768f78b5482d305a402889ce83933b344d7416982a619ac028843d039205a457192f90d624d449938ae915c214544748ada839310f42ee805103e2199a0b4c05100ca0ce42a589bd0b2a0a14015803f1b8246647448f9d1fa620cc7d085b5224610cc259866682a701445fc413da93209a40e44109872a52c2028c1090dd2054c084816912a652640ee80bd02a601940b481dd02120144a4c83dd027a254c191862d0e7e2ad20eec1690212054ca4c859f040e055a0e4c6031771054e08486e900ca054c1ee810902d201440e4830517e6481c1b183590d660e244a9935104561d541c39173061e1d3428991ed04e1072643388ab05b1054e08486e902121b04028806502a607241ac94f115690726032805102d204243608153060a0e5419c84c682a70ce475a90af212616540a98861119e20e41ac889d21624e148364153915652c46b98fd88213054c0ee81691a5e042402881dd124607220fcd38328860c020e4ceb5215a408c8498bf127c24bd43f6415380a20c140a983dd1246219a0a9c05103ba0c140fc81c901f2248c75a90af2126408c02c949b02a507e615483dd03f2219c15a84b708610aa6a5482a908563a720eec169075605a425c85a10bce443c00a88ab1c7e0144032892303ba219a25cc169075605a4028806506720c145f983dd09720e54263c30f01f2131c26a8ec9206242fc2ce949c89ab0b942cb8e73293a3bfa263ce8f1fce40047d2859527a512e67ec9093296235ca182c115039305a418741918c960c120b4c78f00ca064433581c902d112de79c82e320b504a609484a885530aac1548ec688570ad4154902e82d319ac0b4864f00a2248c75a9023215a3c8484982ad298d05a6032842b032219ac2438d2f02d212a2218d0d7056a3b22215c4b703210f4624380d6870f42fc2d98a2683f33b2473982e31d510646028819107ba07e43348bf2833726e443282b1033507e60c883dd19f60bf43348645090e014403282d911ba51bc06b81f9041208a41b3430581ea0c020c8c05100ca0ce40c8839510a506463278eb51fb2408ca58866b215a164470485af1a9905a63c688a1009e15a46b4829f02d216c4258820504b50146032819108560f4402881c9888a12a4855835922c106461c38d45070e0644a66419d86ca0c14436419189723b3402883d1085619a4218838700ca237419c819103920d64171819c89730f442228d2f00ca12e40b38cfb05f212b425884cb03f912e602883d1085619842228d2f00ca0d9425684b109321324365853485eb12b417a84b0886310ac027843100a112de0278431890e198436c80d5014e10c2215c051070e10ac1e887951d06) (q (ReplayFast.packedGroup 6 0x19ac0018661039d000e0498259036653d40e6802b0f1a11e4222866102c21dbc48a8473091a1694001872514f2417448d814a800705440d8815d0ede129438e86cb07120d2c21d801d000611640ef83db02b1073e47e82a902720ddc15041cd812600ac338820682630b847884093805612c40e6809329b219ac239866107861af436540938cc207343b7802b0cd6096423987cd096214cca7a8915095a11e49ec84a3002e007c09a80930342532c67d83eb088a370c0da82f90d31024e251802508b204c400f801708e61dbca7a878d27b233ec1e1910d0b4a024c0da805d05f20bf40ac838c839b12b42588479090600aca7a878d0cd60ae429a820708e6093c0e7916d011e02440d68cfb0b4a073402f82fd08e20be494693d902b206840a5415982b22ecc1e142b9896200ac29483f284b300ac103c57d0791024e22280930b8610ea0e7c24f29424a241b182350aea27d20c2c75d0aa50606200869308b2115c1bd8084805719ac336802a829f15b44fa402b8056058c0a7824f0772120c327878d0cc233ec6978181093a5284896808f0122152a0c0cd2f02c61f3467d84b10a52093c0f08513095a0efc0c68339071e01744fa80dd05fa4a2408d807b06be0e541ab8a1f11d228542c28c1e829f19b40158163095a12c41dc8479090653d43c6814f23e212742158499162214d41f2866119f634bc1af85a50b0e1bec3658085099211640ef84450c1e06d417c911a829f53d406b802b02c612c428984ad07720efc241838f0cc233ec697814f036a06b40488181122a0f9402e80dd05f20d7c12c851123de061450f8bf2830b156455541818e8e1284103414f82c612b41dc83bf2512111425483010ade0ae41f286fd05de1a1a015c66b0cda00aa049c44527b212a40c0943e8057024c19183bb080200ac0b384b1095a11e43308cfb05da053c0c486bd07160bf40fe414f888a12c429484ad095227d40c090e0812719b4015816708f20f1ca6c81a10f1616ac356844521c227d2015c361030a0c8c22284010906053c1f2876f04b611e425884ad0126198438e86cb069600aa0c2c36129ea053c3b789150906096c25683c729b24ddca15878b0b5601742068cfa829f120c06b847929ea1e341af836107e212c41ff8521029e0c8c2bc8444829f12b424184b10a6a169424f863f09420ffc336879f029e06144ab8cfb07ba014c1aa414f8962127c0e7814f088915e612d84b1095a1d1c0cd84a100061a1c21d866d069515be3e6814e8ac300fc733455fa1ca1ad2271c58f233904e6598832e81cf211407340d18f1a00bc09c80d0865f0cbc271455b8cee0c4a2accb4d16c62da45458b6086af0d5c4cb8f571e9623dc7c5435786ae3e049c88fe68a9700bc012833b08c9008e5b28b5f140a008c5b442b985da0ae2290c8db0a69076e35d81da829f066c258814f0959147e3c183770f3d142e29c853d0a7e30a227dd309184d13c6047897e8843285426c8a12829f14d427d82b881130894118814f0375002e3cc800b011109ce2c882730bad04e60e6813886db0db421044ef8e7213ba21bc6b9086d0216078808488bf02d422f428d868a0a32134c2690ff10c4e208831289df1d144e844d795fa2a9226ac38f0da1134e12582b686ff0dfc0364363a5d60d8a267c58d13310d8e8dd844526ba1d7a185c3630615131e21a912889730244047802e896f092c4fc4437886e133a24dd165242a0c020e7c323078d02e60e780b8825b04b4278447388024e221cac39512063fb42c68fe8886304d4017432f87fe0cba215c49b095910863c68d6512b91076397865a830315d49ec8180881b459422243fda15650e490a43d189b22c5a1e7c8531a8a135a1e2c9510371052e0a583c28757090c1fe43a98b5e361a1cac9030b361644861438989a6452c1e1438788f62b0a1b7c1d30a150d8e0c8848886bb43c41998179037106161df818486470ee42d542d382ba477a09ec13d05a5096612c831d96aa23a45b24259860a23a412c4305942a030c56442f599f6198418042d395b62b9c1d48ad6815f02bc20e42d181524a42154c12b060503ce24380f285231c4c28f42598bee283211ccbe7263a30820acc6af02b108ce55180c31401089e5018a09076a27c2103c8fb00bd07e638083ea83e31b640278464839320cc3148fd2837f28a484b41b797ca2f8426f8a72833712b426582f482bf419c7e88343213104a61b7840d063904264e18a9e81e74d3c06b40bd8cd20a1203cc66922aa0c3c12c87710c590036006807900a1022ea308f2480f3120c0064051890a0c3a015c6bd0875003605e86e9001a02f4028819b00f21c6c38f802b011647640be817f01e500ae015830e81e7121c4e480e788e6039a03cc02b0c5a0032015c669001b014495080bd0dd200ac0068051061e47640be817f00f22b8c5738ae515b62b6456f839d09b2488a03cc05100560c3c8ec817d037a5024079811500f103ce67d805100560c3c12a81bd021203ca090c69907d5039e15c8444805700ac05e86e8805701440de815d00a206f44388cfb005600343368add0c8a0144084830102be02f40cd81bd05ae048414b80e6805701440de887119f60bdc0068051037a00ac8ff8add02be003402881bd025204844308b17163e136458d4129890e1e3405e8051037a111421c812882bf) (ReplayFast.packedGroup 6 0xe0c16f82230fbe1f8488e911708ae0b24845855d0baa193c07d862d20f642ac1bd867c80bf33ec17b903d05fa0bac6d6846f03b2017c07e8f1680bf01ac133804700c2043c5bd81ad036a0f7c068843100bd07662378cfb05ee40f417e82eb050236b483981d901fa3c5c23983db08560d9a239d07319f60bf41408fcf1b5a0d1c2158f6e88df53dc8454273859215742fc85f50baa09cc21dc7610d8e22d2215c061021e4e5416243dba0e6172484286e907b503f61408fcf007a03f20ecc2811f9e011c0248f171ede0d1c46a40fd85023f3c2c890e90fee20ec8cc907881f715943ef9123056600dc2c8825d082216b402d831f2372100c956939301fa03ec3b086350d4a13740b9842b1176225c99d85ed0fb61bc40ec442b90d2087c96684c28247164415981230ac9100e2c882b300b6075a168c2811f9e0b4470443db8dae2eb2064c0c905023f3c1ed908b08ae1fdc41d938d20f103269be82811f9e0f6c845803701f20a047e782e5070603243ce911d08ae33ea1c1c09f013a0e0c83e43db85023f3c6d6866507b6100c1578b1920e5100e1408fcf17fa41e21edc2811f9e0b7c25f903c85030a048b683da85030a041edc40300190e0e046903c85030d94140916921110a06215908b00960e0c78b840320e60a0483c856907b620cc41a911d222e10ec80d928508af0f7417590e9207910ee8e89084870704541878403009e41cc6d680d501ae271436c80a704062284887856919f61914180829f294e0e0c9de89228857100c206d3d10019100e1af927f080649548444403a1162abc78b93ff1d62162c83c8cfb119e0bac419911d221643a49f0903d07ba406a1efc54f147d0f6e8fe8f6e85a3451400241ab901608240d881ab05a10f5e8cc88cf0ac10f46021803f1dbd0f3e4808408878b39c48cc43b9a3821c921d3c03d1676088a1d2c049037502ce05994f4871b0b7c82540b3822e00341c686690c5a34bc54a86690c5a34bc1c680b90ae202cc5e083a18d7a0f1a059c6690c5a04640858d2f08f6045c2cf8445099a017c67d838d010e15a4059849a872b02e41e4887707810e3608b800d017219a42cf83c907821acc592438b81720f020a6c117001902560248095035205321c4c48700050e1605c830e86ff0ec420443638ece4944547435d80f600321abc7630eba2e0a16ac2d50b7d0d567e888791e310d2e941837e86472de45828a37074e2bc2177c03f0ce50a5676a8edd05c23b42134cb01130108e611c8be1048a2a0a11cc24d13d1088e01e90e283af00dc65441d5868a4a8a09ac0730c31014e0ea838f01720d7c1f483c702161214029851303fa0de405c848710a604d4765405383aa0fa42428cfb06be02e41e3811506a60e3c3a681d3021602e42438ad310a6014c1ee942d14423b2c6a291bf0c2e08e2029c22305d600641288fb3052a014c4bb41d5867202e41af835303aa021c1e38485022a042c08c847b03ae50b41e741d780a633ec6e280b9078e1c342d2848706f212fc14a829700be075c37d860f15a6214c2c38d63012605bc33782b3127e0eb20eac35f0b4a02e424384850ef233ec08a810b02320f1c1f882eb00a6006417681d5176a09a20eaccfb06a60752176c37907be03920eac1d504563eca0c5c4990a3101d603a818a855302e42438aa683f712c425682350a5207ec49d84a2826b45cc474813484ab0e14584929283b3165c93c8d2283ab121c57d8156839b50b49a5843a8383027c96a414f8fa20702090c3a507262d2a072c2ff0dd502e608b811504aa03940ae935d017245ec0de8179029e4f5205cc0e502ba2eac12a935d090e014c090917b251206f4975817913ea160c14d897f157e11ec237944d05f602e2090c0e502ba014c5d5825526ba121c2fe917b251206f497585330a5e05e409083bf0ef233ec25689f500ba160c17d846f0789048612a80e502ba06f4090917b02fa014c2fe85332512073467d417b9d3205ec8618593218105ee2c5858d2189039608a811701ca0032073c2a32055039608b80e702f606ac07281d50dca26cc21e87bc83ab039c0b181ab02c205ec0728cfb01da100c175801907e6075438f910907850396073816302c205ec12a8cfb071203b425280e482f7039c154810b087a33ec17580190356100c697816102c605ec0ec42a98552039c0d5816319f61a0420142b9963e0e841e88b1a855311ec0738445242a042c0b081ab02c6121c67d815705d6100ca15801903b307541e1417b8356100c0b183f307d61c040ec8125128a0bfca3140e781ce05ec92a844482f7039c12a81b908f64d740bd843b0ad24f5212cc59922d504d61388b54824306e40be849306b9039e12a81b902fa05ec0bc91bb25124bac9ae805302420efc67d84b1095a1a1c175801912fe04d416782fb07e21b2c390868301cd04d63c98afb0e42149c02e412184aa06e40be91bb2512014c2568787024102d609a80b483ab0fac1ed81d503b20f5c41f8fb2816b02d428289b6840f24f44a281ba824333ec090878883bf34bc02f41cf88ae25420e6c3ed07861a64576910482b30b7c17084e480571634015414b8b2216342c5900a81cb34bc67d93e707d6039438081d9029640b41e1414b8aaa0fcc1f58cab0d32075441f830081273a4443989171d2100ae3678694800700ac04981cd0ede))))) (q (q (q (ReplayFast.packedGroup 6 0x155ca6285ad1eb63e140178076819319a47cb80c51eca17c405d80031d02193c1708b84818b3e0c0018e810cd63e5401c80bb0c9e0f74a628f5a817703140018e8105660ad41568f511eb63dfc3348f9700063a0432783dd1f063d945488aaf1dbd00be2438d7d0c8a00bc05d81f11ea102ee01780031d020164062402f805e19a47cb402f805e3d440018e81017603163358f94805f0bdc7b2848700063a0406b8d7d138a0bac00c88ab009e09f47c18f95005e440c05688331f1244941fa9131090613a49ac83e9056a0c2c7c840bb85660afc56e403799f619ac05d83cb226e112c7408d0505d60bdc17f8f65018a3e5c92a830f1ea200dc27a80c90672235408a8ede819303e468283eb07da269438688af1dbd03162de8267019102ee68280bb1f2e167c67d82ff03ae031205dccfb0c22112c7408d0505d60bdc17e80c51eca17c405d8edf11563d4401b84f505c20b1c88e87df04f20ce418780b902260a041e086e105d9075e2de82670bce1c1409240bb8176112c8e487f710763e0c2ca83d6818b0bdc7b282fd05fe44dc2de82eb03ae3b7c04e844b1d0200cc00c8d05019249547cb8f5105c2472446a87f7067219ac3d083eb061e078407c80c483af112c74088ab1ea200dc00c8d05040603241f58f9709ea0ce42f882e104f2466c16341238566016c01b81d721c6158c8dc812304861f7c3b08c4926190afe17083dd1ec90996a488f6500ee0baca7b8e8104ca3e5416f809d0aca19a43ef911d059217a414ec0b30c4d0996682844b0cca0afc8c6829d024a0032001cf83022e000ca7a8f968007000c0d68f5105ca3b7c17088091ec9000e0d68f5108963e5413282b100063dfa132c1ad17fa3d42001c11700060c3a0d6d17d009647747cb844b1f2a162c3278f8319de15ac1328d05063e3d9490e83dd1eb616bc0d68f7f0556155c64883d1113e19e488582eb224106b6243833b05b616ac04781b5035a130218fd16d22620c84000804b23ba3e5c2258f950b16193c7c1831f071e012c8ee8f9708963e542c5864f22da2244197830d1eb60aac1b593b6865f112c1978f948643112c7ca916d22620c84197c5ad087e3e12190cf8308963e5402591dd1f2e162c8cc8835222e193c2e986d71f1d0c7e2f88edf07a20b8c6ae431b808e509218cc2f705d643a47b2430d914215a408a826500c201ac94294a70036035a16ec0ad009e1bb202ccf5b0b2200dc15680590b5e3e0c8818d7308ce20cc41e883506720b747bf40db9556036c5b242f581ae059c13e42dda2161e6c4c641f381720c320e8c2f5061d03de07b81398bca0e1207bc6e901df074416e81ad063603bc57683e105f233ea077c0b90f1a03bc2bd856d0f2e1dcc1c240ef85ba02e4127815d29ae0efc1998025035a0c6c0e883ff03e60e143b980ef01ee191409c430b938e2c6a16ec15d293e05e4a5083850ee61b8c35689f485ab252c4a74285822e0a12168c38b00190a16006828181720f2213bc14d016602e413b8741090e272438f87230c4e510c9c186010642495c140836109560a1435883a0850b128c00f861902ad0a0638f839484ef34bc08b848704eb2c640064075899601d2139c67706861b3c23141d986b245b2097c29f0aea04ba042c587128602120cac0b90fd61ddc18741698e760ddc19741478ed20fdc1ce86a726c21a8a07dd1c11fd62cd2068c025002a0b3c23240cd871e003202fc59b006e0d2415782768013002480d82811f9e017c15282a71d62112c844405f85023f3c83c804500be422c2cb92c90199017e334800901a23c5c08a8e4100be18b2068d079019a1f9c41d8281110a3f3a066c0cd21120a047e780d11e2e348c845859f0cd64e0c83c827520790346066815b2111017e02f8531061503361408fcf20f2504c19c80cd1e2e03ec0688eb081f704546d680fb01fb0f7c8bc40fb808e0ce41408fcf1b5a41cc21693951ede358431580a705890336066907905023f3c172908b28260ce406894f71d6103461408fcf008a16448cc8835222e20f43cd88332216002480d85af00b2119c8d882dd20e503361408fcf121a41e202fd14101ae0f9c31640098012422402f844b1d61017e02f8f17050a00243359088819319942cf82d51365028e08b816880bf002406490888013028c83982811f9e017c758859119f60bdc81e82eb01a20b842f885650fbe447422b82c91e2e002406683191edd034667d82f7207a0a047e7805f1d62028c83980d105be3c5c0668f6f032a0d1c16881e11c81034667d82f7207a0a047e7805f1d620acc05190730b220bac6d78dab0aca1f7c3f0911d222e230c83e80d115ae0d9c96d8f17070609ca068c05f1d6233ec17b903d05d60a047e785650fbe4474461907d0fc2445c0519073056616446d78dab068e3dbc96d8f1707060b242ae85f90bea175c21d85d4814733ec17b903d05023f3c0688f1701460b8405e908a814703441408fcf00be3ac467d82f7207a0bac2b287df223a448c46180a320f6048c18f8403255a090c95a40a385023f3c02f8eb1056633ec17b903d05d615943ef911d118641f40688f17015a164417e8dad1b5e36ac2e3937901f6422c2f882c90012028c05081d711e203e412181471ede063c3e940fb815a4dea068c2811f9e017c75882b30b2233ec17b903d05fe0bac6d68daf1b56) (ReplayFast.packedGroup 6 0x10bc421884d0cc64e0c6de8d7908aa377203ccde5006637bc367807929ea14fc29c848708f618b4285880d1861098e08b8c56818314f429c86cf09c20304271424d8a7a14e41cf90e680ab49dc00240338066398c02a82631c5101566fc80551a7a09346c683a508a909360198e63043b0314a7a40558066398c2d185390cd247ac1218cd300aa11dc23d862d02b63b4c126415b8a7614e460a40558066398c33480510a7e14e460240338066056c71480551a7a0b74669846d0a7e2bac6c682e316bd056e02a8d3d1bf21654227934719a6213441b922f022a0bd400140339c2600cc64f821d224620cc6fc815b231e334a0adc033193e015469e811105ea000c0ad883322460876554821c82b7010c212403380aa34f429f853d00b610bc421884d0066334c9a382dd1c5100ce29f853d00b610bc8918833006610946fc405580aa37e40ad8e1323220e820adc15b19a637e402a82cb056610f472f415b9bf23a840ad43a18a7e14f4985415b8742056c72f43a19bf20154704856506720b846c68115015618ac0018341265600242488e3a80ab327c08b8c9f00aa08762218e5e80ab327c1d48cd31bf20b9410e872b0a7a3a846918d33054e0ac419c8d6f1ba601ac02a800307420d0483180091426458c2af43a99bf20ea4a228e28875314fc29d85ef089a0e96892883327190e8629f8bdb0a7211dc5f0439d871e248c55a86b321e500766ac82ff0249004e009801d09e1040e1248102872f1a141a3439582ba17f21c6c76d0a5a01b2133c17f049e099c1d290f4870701b437f831e86ff389493f8f7c86eb185c32d4371852a0b8c1728f4485ab0b7c46141f983f21c92155c5df069a3d7c16f8ed6805f253c16a802e85470aac15182b120690dae1b582a305623c02155d00705563eaa1b5cef305563b820f8cd2f03e1028669780a0869f34bc2a3412f9a5e04ba1a5cd2f07bd0d2669784ea815f34bc05740fb9a5e03ea1a3cd2f06950cee697837481cb34bc07243359a5e1512197cd2f066908d6697823483fb34bc0fe432d9a5e2f02190cd2f0c09080e6978202863f34bc34943199a5e25f218bcd2f0cf90c2e69788d6860f34bc36540739a5e01ca02ecd2f00b90c0e697834e85e334bc18342ef9a5e0c0a054cd2f01510bb6697911a858b34bc16242c19a5e0b02117cd2f045d0496697812481b334bc06c406d9a5e01b2163c1c712410afe98784990a1903de07b83ec856b1acc1de80b914890abe4918a1d116d0a4e5398083160908ee123823b15910a36188932e850316441d44275a8da437460e42679a5e093c2a1401b82fa006a077c32d01de0f0a132c5951992230a102c2a70b6a018c022825f0b2a103c9c688f7040a2ff46b988330c260b84891910b0fb622e421993b30526269c1cb831702ee200471a42638166090a126c30516c903f669780fc848b180414e400b869a002a102c58f25cd07ee3d391d083e706cc2d541e3a71a46642c78fdc80af24cc7aa40358b2619dc01a8245229e524c388870f106620f441a87bb00ad05c626c8ea68133010c2078677023a07cc8c784f702661c443878833107208ec0f18805113a11040ea938502e24abc353881d103e206c408821f11320dc404c85eb05190716021824481c70e2424440a1840a02b427c863908e215ec0fd40538172014c20083c680af10a40a0823b100a07540e284410cee04741318043081e259407183d30be21f6c02b824d0b5223e202bc05701421dea071c6a707f605c408e82630086103c40e881f10362044466821f1132200ca0e80e30b5219442f582f10c7907be0e2871903de236446f868900ae087a12cc80503a909363e288d32839091612c90e6848718049c041f38b261a6c910918e81fb043c07e41f186f21d420acc56702b20eb449a82e31369033608b80cc83d71d843e141d78aea0ca414f40858156457a005c0410a0e4e4400587e6804f009c04241ab9a5e06aa0d6c595233d067e122837e826b1d3c09a40d39a5e034a033cd2f00cd05a63a5816880df01bc98d41238e9213ba062c4870189044e126854912c602e425b40e784ce0ff2064ca2f017227fa062c0b3270502ee1c68fdc80ef093c4bb4059820a1ebc4c240378bc61ba2017c0e71fd1000e0178f971f0602ec7a880591dbe0b2c0018f95089600dc7404003805e3e5c05d8f511f06016476f82cb00060acc15882a71d023dfc7ad807703e616aa03bcf8300ee00bc7cb859500b23b7c8cc8833223a0c6202cc0bb1ea200bc7cb8f83000601642258e81006e2ff415f8f5b061e03e447040599f2a000c02c94f31d01016605d8f51005e3e5c7c182b300b20afc5fe40bb81763d6c7c18f8f035a3a0403b802f1f2e16548cc8833107a442c3cd8b531efe495467d92c31f2902ee1ee8f65035a0034557802f1f2e17c47c180770b2a3b7c171809d227e0bbc38681e103d501de7c1804500723d440d68e80806f0a941578f5b006e3dfa017c02f035a0034017838f226249fa017d4f5022e000c682827529ea045476f81171d023d447ca802f017602cc00182df00ed02ee1c7807b1f2a3e3c0de86e90dae067c5294077a7063d92017c59100b2000c1328f8502460b7c25f8f64800703147b28003005e3b7a001c6691f2e000c7408f830c9e2a42017c0c91ea23e0c0018e81007202ec32788ab1f2a)) (q (ReplayFast.packedGroup 6 0x2b140ed807b00fa01fc0f790dd11d2040c414882d102226a455986e9077a2adc0bb86ab268a4beca2d817500f20a1c15682a50622070c04d87810f0a072c3db878909da050c8998f87281223ca0f7c38f073243cc3598ab683b72b34070805106a20fba028cac90906014456441b193f62b2c3b48775158506ae23b8ac282c32b341db864f155a1ccc31a86dd1586137c23b8ac881bb2ae406e8ab902c22b34a6c81f482c32ae44ef87650d8202e44fd8249081220b442b81ab084e10d40b08ac31a862b2a0d5c765017227ec1248409105622cc416888f03fe2b240bf92ff130606c4565923b0a2614642ec86590c2229e206ecaa301ba0e3c1d98acd123207d206ec0b913f6023c03d81ab15864bc421a874b026e02e44fd824903562b0c0ed8409105a1eb40bf81ef10f6037455884750322260c95941b18cd611120b0cacd0eca02e44fd8249081220b442b8427087210d456181ab0c7601ec558816100f60e240de4161925e05840a8816311f6082c0d8800c84170bb423483ea83ff120c1c241f595961ef421380b913f605fc0fa9177158507d63b48d4310b220bc7d341ef83562b0c83181db8ed21dac565847d159106ae12480e10eea45d42c287290f4a2b3442892c50f79069e2418ac882b708843984155a2d20032005c58d0566002a079c66b01e611e424380e30dd1051e21f800c827b120c23c843f0257121c071800c8247198403641218932132c0fe8534823f0d4c48e40ff84961d8c04184df076e308c94e81a70e6a086c10b9310804f076c01340c18702171414f801f05e1025604a8cfa806b0f0414b81568003000401a40a1800207ba04cc00101310216000814680f3000410f407380022252026cb6f027a013415a812115b60e4456c405fa48620c202dc073053d013656b8b4116de04f41cc82b5167d00ce4f18be0803b0784002400f85c21592000c0a1010a0004019801d0b3200e402d80c105ea03fc0269199001e20f43f4805e809b000400e80a10072016c04280c1009a01e47288123284a387a007c03300f2003c0d58dcc81ff01e40198d2d001e34da00ec03300f237cc0008de92632377400e8cb3010a50a4060c001096102860428001003a01e401980a1196637cc6f48c7926320c6c6ee40a1818202143c6800100f202847288c8f01fe33e417a8d2d008a048c70f80ad083e07d40ff8155045d03fe03c80011ca2021402181230636387a050c07900660284021800f193603fc0198043001e01e41268e468143030404280a1023e011469482f519e9047e03c8033001e391a050c079006602846808c9b05ea34dc022824d01ff110c72c40a18066166405040c180661664000801d00f2333c66280a18a3a220c41c919c810b021408a801d04c50216000801d010a0282007c599001d021601c8084814304546594085822a016e0198599003a01e46678cc5001f0f1428e40018a7614f429c8001001e379404280a119ca016c05c811118f2065c0608a9709322a4a060c0b90a7e14ec23f85231519016e02d80d70001028625280858002003c0508ce5009a00cc6f093e510be21340428d7908aa528c6ee40a18066003c6f093e510b622fc43187bb0cea379408f80a1276a25946f7844318f10286007800100660ce41a6827d1a35016e1078000801f0004019800f00b6322c01c80c119ea028491f914f1c5a20cc27c912322b60e842368e048183322c01c8033247e500202dc00f000200cc09580c100b6013410584a524b2320c70b8039247d016e060803302b6016c64180ff19d9056e01c804318b5016e24380330a7a14e4126923f21ce20e443784e10da6056c07f805b19e2338419086388257003c00080c10256320c240815b98b600cc021824d192a14f429c914f247e20e4643886f09f218e4270915b0da631cc23c8320825700cc01c8eef01fe20cc91f9123074204ac0ad8ced1bae33c20adc4810e0d03060198079018200e407f8123247e50ca060c03300f2326c09180c1008a32544558c60825737f42408ce8814301e47238cf51c36010c091400f80f20284723800102221e340238033001e33d4021923f024638b40958e1a8143000408893f902b601e468080a119da4d1c8ac8d6681430004088878d008e0db405084ac82b700cc00081110f1a011c03c813b008648fc12684431cb238cc0918e23025702841b64001803a00cc65980011946010c660824d199603fc2218c5681ff14f429c8eef032e03fa091c9a3268d000600e9415003a00cc2458000803b091403c8df3048a00cc0ad801c80b7390c29e8539266e33f200ec2cb0a7e14f46ec8def088631e402d842f10921fa40069255003a346c8ed8ce4803b164c92a8d1b05ca088c8d082a506720d0c67d8d4f1b2a04ac091801c859710f46f7415b806609146f286cf0a7a14e4270886b10b64f940ad8de0848b09140adc53d0a720b2c23b815b09323032165c53f0a7614f4a3f8c00848b00cc01f923f00f238dc212883322460914700843d1c660934716424595520e847198443190d01e601980bd00f216641cf8001007e113c165923f048a385a000c53f0a7a32f491f93e5000200e442e8c57108210fc2178cb6873f53d429f853b0a72121423d8c2d0932142a165c53f0a7211e42418c0480571c3401540798a7e14f40598079088610f463c8dd900b6) (q (ReplayFast.packedGroup 6 0x98416b8085000239bc21f81d928124a6478d8f130ab6003a000c2d701424a6403480851e4e453c419910b000201bc7894001868a0002042c06905ae05547924069a532232c16b808506b202641bf809905ae02141ac913b00d242cc75c914f1066442c037c2d706b201ba04cc2d7010a0d6489d806905c63a9482591031066442c037c27f221a15a42b6801728220ccc1b491b124620cfc037838105fe08a409e81190cda0c3a042c2d7010a028417190390b320d1404c408580d241c46e58eb905ae0214050d4090419021633b803f081e0d14464811d038a453c2148085028220cc0f28759031e201405081d480d30b5c8b4916d087e07640bd94090672232c0078099209a41c484f82610cee42cc034831310660b0c12c409985c635d404c903883332d6c2438a02825f0dcc04781b505320bf41a78107025d043608b8bc6820f023c0488468808b044c1d18aba8047041c8578023212604341ae8eb5033233bc7ec8045022e0c2417582f7208e0b640cd8047284a0994851419b820e04341ae8eb5033233bc08b802306120bdc82382eb215e424c7ec859d008a3c8466490e8820f06641ae8eb5021a008c8498cef1fb2045c12183dd017a0c2485190471e420bac16a87f710762212011c66906ba3ad40cc806b0cd619b407d8107008e121c23c84830045041e0cc835d1d6a01ac0868cef0cd619b407d90af090e193c8498fd9008a11e42418023020e509416c85b70de9008e086835d1d6a33bc43080228333066c0cc8fd906ba3ad408b84430e5a424c48687e710760114a7a8425215d066e0cc835d1d6a045ca7a819b22f221820cdc86101560b620ccc35d1d6a0434677418383ee08040ef417794e62a144f992d314f905d63b6891482c30dc414a8f4f05be3d8a0a1c33b065d04f603683d905dd04465a883c88207112400140598496016207bc0df020a49149af40dd9252247a051c59705ca0e9a007cf71001e05847be400f801a028c76b811126b2003a051c35d1cf6045c01c803f0b2a18442128833106e44748c380571ebe0f7406e40398cd601f2007c00d02c23df40078ed71ee200fc0518425107222747bc916d00060ce401c88ea814700340078ed7000e3d1c0518117088603747b894bf03c620cc41b911d230e028c7be800f1dae03dc02bd19504f643a2007cf7102c23df4007811500ae3d1c0228103008e110c06e94251eea0c2489382eb1ebe0b84132410386ba39ea02bc161001a22ac18680dc801f3dc40b08f7d0cd63dec23c848700ae3dd416e831b22663d1c73d800f1ebd015e0b08f7d0bde121c4e2813d1ee63dc40b08f7d0cd63dec2d6864f0b2a040c9dd81431e8e015c17081071ebd0586051800c82873dc47bc859504fa0ce400187132316226c2e8925c820716548ce8837230e172430d81ad1ada15747ba8f5f27760b74046805681ef0f747af40a3a7a2040c051805701ee3dc2081d3d11e8e0f747af80bd1dae0b7c0a184431ef601ac334810318d218b42ff829f0e7e288a0a1c2ff0b81040e334829c81ef3d1c10e80bd1ebe3b5c16f8bfc81bb10fc7b98f711efa03747be8f551ef608147a340dd9ee210fc7b98f7701ba3b5c7aa825f1ef610fc7b985ad1ee2163c20782dd1eea17bc001919d10661f6c01cc677007103767aa8f7b0b1e463c41c889d040a3d1c025910d00060ce43679385007307647b3400f8072109494d800e813703dc1f940858cee0d14a49407f96e6292c1da8b5680f306644cb4051871e014403f84870f1a187c03c407f871e01f60a6830e80f314cc3b6872507721e34109830e80a30fa41d7403780f200dc028807f15910146241807c806f01f40288ac5006e13640d3407d954601e40288ac5006e1b045658aad00fa137426c8a25159202e44fd8ab927e206aa03ec0370d822a8c5568acb00f2014456286a50dba234c4178ab900f21a8c014817513f501e655c89df006d014601b805115922ae406e936b144901462418ab900a203744f780370eca28941da8409105622cc416885713f611dc56180e1096624b44988acb036218d499d927b27e2350c08185ef0b96173c2139393013e43944218841156e21343ee86f70109014601b8487159602e451286c100a21214564939f11162334551816103d5014605c8a25006e22ec447939f090a2b2201bc05100f22b2c3b3807d144a2a8c01b88bd105e067c55c403783362b34028854900f200dc04d807d144a136c5628177022e060c49786b1071e2b2c3b3865d0b9231b40a188e91571066e0bb8079159618d41c3418383061ac42f18c6d088a18b42d2819b06be470a0bbcaa300f227ec03e8a25006e0e3c041817703622ae20bbc07d144a020c028807915962b3404d84db158a1ac42a4823b125e39dca248ab7091612641d58ac715620adc325838d159d05d605c8a2480ff4c7455c403781362ae403e8a2500f22b2c028807f156e0e6c014882d111e152411d8767159a24bc26d8ac50d6200dc9a885510287144c28c82bf093210dc381407f80fe026e03e8a2500a22ae498e83b1154501fe028854900fa289411d807915962b3426d8ac521ca452c9768e77253e109c2458ac715862b3c28c86f30c6a4d2471394ad110d01f61c2807980f211e45614079890e27ec070805108c22ae43b583f704962b3449689311546094c51280dd0bca) (ReplayFast.packedGroup 6 0x29dc55e813f173d025e0b3800480ef1ba458f405f8f560402009c3eb01aa0fca005c0250259001605c878d049e004c0aa8077000a013c1874005800a02e43c68155049e004c03b800b127a0522005c24f12de02a409e80ad02fe0d9c1e684aa800b02e43c6824f002605541f4807712de06540f08339031a52840dc81bd252a25fc0bc835f06a6025c05680ab02b2017c0a0829f2156075c17585a718ee0c3c32784ab094613a415c800b000600143d8912502ca05a496a8ecf0566402a0b4cff905663b120b2d0db25aa434a005c18d0016059400287b10f6a1eec892888102d2418486490d1210e401c13084110bf619dc2cd87d882d34b5414890ce82cb3d347b08f931f0e0b84427400b8296002c0b286cf0ba6228c44e9385047e3db43898f6a82cb39f41598f4a801702e40c680050f621ecc3db91170fca48d4367816500163f2c7f88fb90cee104442a400b8082002c468827882cb420c7648c6b2001056605c878d02aa093c009807712fe02ac94481d082ab093c009896f0172005404894a125124a541f1912f061e07443368396802702e43c6801282930244047815d049e02e43c6833500ed021624b808505c20b9478640b38e8602ca0a3d33509aa008a06aca790541029e3228464809f09f41af8487009e035405392e903a20c3400640ff8ba203fa060c73b0181050611581f081430054050403b84d200ea09ec10f069504ae1b280028103045c04041119d260602083c2a30ead03e6153828081db05f412a40e981720f1a034cb231d3d00d608391b6804300d40108a8314e601a4052d32523dd01a603480a5057a29cc1fb8021150604ac542803515121d6c28989e701d2118431a913324fa0dbc32f86ef093229c453f926b291620b44128857103201cc1e984bb043211aa074c035151204ac54280f9004204ac53e847b13e600d45448a8313ce144c05282bd14e62a143ad890f122649ac7df948b104e20ac39786330c621fec45888b30e2a1964367858d0b922a1c576927d1492474c17483e314ba1a441378d54814b008411c8a73150604ac5428035151224440768111014a0944034851313ce074c9358211105605940b388b301d2297435081df14fa3a7c32c872f0c6e17244bd8a57150e06443748379078104460958a85006a03e454440ed822a0296095830e80fb090428d861706ea1cbc7fb402194e604ac54280351512292430b848513e6008423b8a7c806b00d42428a49025600d4298803713e6030c23b8176806b00d4524812b150a29cc3b48a83047201f44f980ed006e49cc4bc80c32256522c4168219058e144c6a287cf150207a424c942680fb2a0c01a812b150a29cc3b4807d006e49cc416888f0222351423d80a5296e18444b48a8082232a0ca458a7281db29cc0958531150601444f98a85006a2a1c3b083cf062a20946a2881921f22a041f483e714ba29c4982884b051a29aa03eca730a6200d4543847b150604ac5428a7d0b0228da01ac07d14e20f9401a407d80fa0fa401a407d879601f439184b107d60d84068c0390dd101f6488852d205a144c034c45d150647bc5394035806a44ec8b6800d0792201c1e0403582560c3c08a812b150a29cc3b48323080e20ac459807d07920f0435980350c221c5c18b403594ba2924191807d01a204ac5428a730ed2101c416888f061e00d46558513090a2a0c11c91a6806b0f241e086b30eda33ec18780ed02ae00d4183937906e601a40ac825103ee077a068c3c907821acc3b6812b150a29cc3b48323080e209440c8cfb057a12fc17d83470222034437f8a7125162a0203ec07d02570e742418a8314e61dac24389f308f229f43ba807b08f204aa092c79f07d903e630b8a48818f0abc50d40bf97e6270205dc421142d02ce0b49110814b2a1453e8a730c2a2a0a050c0250156119204cc58f03f5021679e82df20bd01be303860b024901a60fc83f280772c04774803b1e9100ae32286410c862864a2f400796362a0c1d88be0800302142ef80850002001c4a0806900de026416f90490b3a00fca4b88331072449444e80a1017600ac2f4857b0c02410c04f8d1908a6411427492d7004612cc367941b0a2a133c137823e8057525c41a91171072227416f8669004602cc13986cf0056189481c84170e361c7c1358a9b201d02862cf82432086027ca4b8839113a20cc89286690142411468c85e90fa902862cf82432086449405f85e90af6114c05284e90cee4b5c0509038817f167ca52870d0e361c7c3df82c10d1640e2052c59f0486410c892859d04ba103c33484530fb613a42d380a50d8246b2052c463068640e49ec80a186b610f42af402b8cde00ac3114099810a01a400089411f6202742ef94971066449405986690486189c7ea85e908a211840a6845d0911001e0078085000219a403780691282001c2ce82df209246f441e87bb0f460aac0b58148800f02144a0806900de3ec404e84bd000e00042ef90e7107a1e8c06380f929e90216206800080df45740004069800219a48aa80011e0a3c64794859904c23c8c05982431e3a02942fd84b100d220cc41c889d224a114c037914309d23c7c9ec835b028e157a037cf191e5216642078f130cee1f6c2d3806f06724f2c4c9406f9e323ca42cc93850d8226cc05f4069a33a3c62000c0691e3201a47938f050be2)))) (q (q (ReplayFast.packedGroup 6 0x6c1d980c880370574474851300090066018878f0906121c3c68479003605741278019000a25bc0848513004623a450f401b80621e3c00d848300f600cc7668a4d0046014403f835715a100ce018878f00f625640118033008e012e12592d122e9011e5238b5d265a2d2a019cb7309be292a018c66b02ce121c3c68033003228fc684801b1d9a1e3c46e8669006224ec05681fd096100c6007833903c200c4023804b1e560d5404582d727be0f8c099883d05b604743f4857b066e41c478991a11f8500660ae808f003100ce0198053049e05743c7896f116e008a029c033049e05740c6878f06720784241848700f600144b785130a6611e450f88b7001e015447484e7133602ec3ba8c048067120c3c78d45073a008a00dc033049e121c3c6806b012a06ec67d83dd05fa006c2b9805326b20012029c4870f1a262404884790a52073a019c4870f1a018408683dd00d6025419c81e10cd200cc0a7805d00660f8c1f48487147e1e34030810d19f60bf41ee806b012a120c3348053095a12c409090e50a1d01764a48bf302c201e46b1405380460b5c526403380d617943b980fa805b2d64503877516e100a627f853480331b34133400780de033400c80330156001c3b6802911d2144c53c81f926a205d425382510716042c02e402980661db405c80cd004200640558007090a121c5d48c1d16ca00a44128819005a144c655902d03f20f9c37786ff04a22f4c0a28c15022a042c5c5930525162f2415e805d00020c042578379030500b60668019017200842438485183a00a44128819105a208c5b28033015600b41f3811517a614cc81686ff182a4a2ca1e82bd091600040429239095d00b60668019017200842438485183a00a441687cf000e2ea401980ab006e04fc0f68175182900662428be1017200840038b950066020403480330eda001c05580190a2607e200cc247005a469c44688b30ece014c03480330eda21dc2e4865d0c5e18dc39f801912b500b60298247090a121c03e8bf5010e2af4036802d0a2e071c39387c70f9221d444484f30a9a122c8a582a8810f00cc040c533015600cc034810b04a201f402984a700bb32ac3b6805d0312060c258407d815601a40ba803280d301a42438be280db001c2438abd015208da034c485017206dc1238485017211ec5f28bdb06c6214a029c007022e0b42019c0cd000e0fcc24280b9090e08e402980330a2601a4474827117ce2f8c20e920a80d32f840348c2080670454003853701aa001c08c810b022e01b4019895507da197c385847b001a0e2c89980c480db02e40108485090e30946108be709be136c6138c1308f6302428485c900d900ce02980b9090a08e4243803300d209c45ef933317c101a64748c1d22e601a2019c10b02320454003853701b2014c05c8485047202ac08b8487237e00cc30b807d0b92129c03786e900da48e459684a30b4a11ec2228ecb0af6039a037c007050901b6003806d0dd1014e24280b916d62d9452f831d0cce144c28a805316c501b605c810b050606241e04053800e12649a983ec800f02ac08b800d017200840378485000e258c0438117071e0d8403680e900a6172421e90e51a8a27b4052869f14f24f34289882117c101b61b08007102e11ec08b832d00da1b7c35786ad088a0204266801f01d6046427e81de80db001c3b680870132256c03640a5860e12c204ccc6d000d01f6a428658800f1214243807d183a01f403784850172121c23d9173000e00dc5f08525180901f604c80bf00de121c01b807d0a3647bc5f1409980de121405c8b21013202945168ac1076223a498e851309b6037c56a4099890e02645ff40a580de02e42428963017e040407680a514f5040624388ff0aa6224c4179273090e11ec5f78271291903b6037848509b62f9c60991ef0a26037e0c584a6817f2dac0378aab2562224c41791ab16a9026604c91ef0a3600da04cc487184901d60ee8b6480df045c006811502ce12c40b380b9022e121412883e9102e2eac010835f015603342438513063a24ac0858cfb03fa08d403a9137017e0bec037811f013101be37086df00de0c6205fc16102de065c05f40758156045c05c8053088a0eec03a40d58276042c242818302da035206ec91f01ba249206ac0b9090e008411c81a30f8220a413a8be104ae2f8a041c08315b9016631b80df00b102ae05594f4818b050c888405b85fa125402d40ad845a0894366830281330a6c4fa407789be008a012c00d012204e400682b5171a023c03b878d1fd611941808025044a081a03bd24301f5000e0048002808703b49b4401180925012004c3ad05ca04c2001c0112016012c886800302760044095900a80070044805804b0006443c86d40038022402c004810d206e43648628003008602642d590b480134314008900b0096443c03b90b50006063474c80ad00120cf490f40ad80220764805407780224ffc805401180ee004485a4077871e110c86d82b100ed0046136844321b602b481b900b087e432c2d590c521b20a9c0c681b30206000c004938d002235cc41983690672448c3c3887f21a902b608b878d20164f8c86285ab031a04bc081800880ef051c03b40ab829a2edc06284870e3e1c6c3918277044208ac11689c9015652f41c540ab99f6121c0728157010e1d4a054c0b9090e) (ReplayFast.packedGroup 6 0x3401180ab212e423c2f7804f1fa23cb480e802f0446028c03e8a750fbe08f4885912519f64af417593b317b100f60068023007a40fc67d80ab212e511478c8fd1009e3cb4021c5f1013a0bac164911d115203548ca403da742003401180ab212e3f44833803d288a3c640218049001e0d048d087df2216015c81f808d016e4074017805880af3f44a228f190156425c83380430092003c1a091a10fbe4474a228f190156425c5f890e88087511478c90670156425c7e88f2d212a015c3ef911d00ba00bc046868d207e1834021405da216097402e808d016e407402cc2eb2766016202ed03f0be2017202bd0670156425c7e88d23234200bc1a0806b0d1a003c0d7804306920bf4052403da0ce0034011804f1fa23cb4847803d1e32202481f805700ce010402f40579e321f7c02b8e4080cf09e41a0805f805a003a02bc00d0046013c00d911d0db6230a01ec00d004602ac84b908f0bde104c833804f1fa23cb484a825d1b6600f404f8057207e017c3ef87e70fc644943d09187257a070406592ef233e187407086f3047a0414329865117b21e9403985ad0cf61f6a02fcfd11a460f74017405780463f4405590971e5a015c0af91a080af1f7c3f1911d230e015a02ec43f211a10442d687db0cee426202cc43f2119013e02780bd0191013e1aa8809037d008e011804f0065008e0068f190046110c84a90990dd21b3c050801b006500668108fd5054e4292005c45d0066002c00bc4790189002e02c801702c62f840058be50ec600cc23c8bdb00ce092c06f81bd143e01ec21f801902fe45d401b89830f562f7c44694b6802f2f840058be50ec60164019847917b6019c125801700f610fc8ba8ad10f56287c446817f13ca15444c183c30036276200bc0170019002e019800b07120032005c059160a00cc15a8bc300ba0a2c5aa85e50d8211e45ed806717c2193c125807b087e002c8ba87bd0f522f743f8881100be2e548b6826f07264bec15d831111c63da202fc3bf0dd1017602c8033056a2f0c2f2847917b6019c5f0824b00ba01ec21f91750f7a1ea45ee881106a24d1202ec05900660ad45e18b5500ce2f8423c8bdb001a0e3c1df805f17ba4d1440a87ad2596030c01b805d0135017ea6c803280bb14cc06c839480b30334010806717c2092c02c8bdb22ea1eac446939f17ca017451c806900424e7ca6c8be480bb019c5f0824b015606142a68be70a26026202cc05917c2019c582802108f22f8c07f8be50db62e1c066824b00ba507c056888b04361f040d2838f01a101768948067160a008423c8be301fe2f940668a3920261ac473b8649030e122c9938bdf2566134c0c88be7249231b202cc47917c6019c5f080cd160a008412580ab132a109c21e843508da10fc5ee8a391d7a3b1c7648ec302e61314a0f85950b9a17bc354888d00ba017a005c07b00ce2f8412581b300162f8c3b38151006a2c1402c834915a2507c5ed90a7170e10fc894400b809206a40d7807b00ce2f8412580e317ba023c23c8bdb160a0fe421f91750d7a134400581370f4a2f0c04387fd051202bc0538b8681c7057401b8be100ce01ec125847917b645d43d5888d25622f9c3b784430366019c5f0824b01561ba448a8be513b205c202ccb050896054402c86e9143d01662258be300f62f8401a834900b21ba45f2405980ce092c2e8924100b22f6c2638b8681bf1d8c360806715a201ec06681bd02a6008a04cc099205903660ae80050379035e295947281ab193c0194017871200ca005c017001503063a580c081a70cac07740cd8526019a04ac389070901e6336812280db090411e8078808b0254089806d0089032610e8000815b106482940a1806e2da4061806e81070084041806080db09240364005806603f4720820f041203cc050800512e10286019866b01e619b467d80ad01fa39041e483c706a6028411882fd01ea073422240a1806633ec322820306f20df405f80a1068d00d640b84b8804b205c01a400b902e002a003c00700490116003804480af001c02b40c5800e038a05fc00703a102ee00382328173001c18240ad800e2712054c8170c41029640b830a8133205c2964095800e0e8a043c8170429020640b895080ff001c12d407d800e27fa03cc007140d01de0038a1480df001c50b406d800e27f2034c0070911019e0038a0c80c3001c502405d881e2db2004c3ad001226b202ac76f08f20e0a029c487001a006c06b40518ede19a448a404782fa006c1694033800e0c3a018c1e723dd00b6024810f00ce034c9e4401b803200b400d878f00e1006e00d824f02ba4b62016c01b02ba121c205802d0906121c00d824f02ba1e34047809112ee144c03a402d8036093c67d801922da0574243878d0cd20b5c047809105f225dc34c853307d9006e01680190cd245b42218f2b087e121c51f92df19f6008c241801b15a653346a088a700020d5413782f70392467200dc66d088610fc01184830cd2193c3608415277a199c35983550116006c3bf88e2805b006433586610cda0ebc09491c10599006e030833105ad0066241878f0062006400d824f02ba2dfc5ac8765090e281c03d847912de2dc426b87748037120c5bf8b590eca121c03d89dd08f200b200cc0310f1e121c00c8a090036089c03b89f08037121c018878f003228243278199031a)) (q (ReplayFast.packedGroup 5 0xd40ec85a5004d002667d801b07d602241f8808f087e02fc09b84430dd211e400d848300f6001400582b90012004c1d9800180020052009c05113990026005807523de00041d98c1e800711e400180090026120c1c7801d0106005200ecb65071e0efc52f800b002a2da4474807b09b2144c5b08163012e05fc8dd92b701b5004e0068013003601ec01b84832266000c2238b6515ba01845af806d01ee45d459e87ab000e20ac005881316d1004e3358003001a120c00d8aab00da00ba004c009002601ec2418003002b2d94005806100962d7a009c003009900260068cfb0c8a44cc0048a6d0c1201e439d8015060203c422c822d0cd6004c00e83c306ee1e2200ed13319f619140048a6d0c120c04078845900f21cec00a866902ea026a00acb290791004e00280d722220fb406980b2801300ac8998cfb00120f241e087730091002601586690012033c28091530025002600a83c319f644cc00e86af0c321ab4004801f236a1e2200ec01507861dcc015831f0706049200accfb22660dec1b98297001201e422f87888013454c127805a800700243c78009001a00fc0048015000a0004334864f0906006c21f8443008200742a080931ac612d45f986610cda103c2d686d70ba62c7c44f836b05623bd47718855000613ec491808502c6056c0148939024d000e002866907ca01540608ee50cee000a00ec479033a0056004803f000a00041d78071001a00fc004804707d60fcc380857702fa0244047841b006a015405480b1070202fa004c03f000a19a432780150cd6024c004843f03e612d401d8d630b5a00f42f94009807e001467d866d0cc211e4004801d07860f24088851f07d6035c1f6401d807e19a4002801508f219ac0b78cfb05d6024c336864f06c2052c53780dd003a044407282f30a0612aa00ec009012a0f1a004c03f0cd2001400a845d08f219ac0b78cfb05d6024c33686610c9e1b04021833906c20efc1dd81610012052ca6c8a6f01ba42ac25a85ad051e174c45288a30f7222742478065016a2fcc0d08135032e007403f404388f2010c1e0804982220b3428f86ff07d9010e23c809b00aa5364357849b088900561af827f221a15ac00a847908b5010605d80a10766002a01fc479226500160028052805f00bc010403d80121b3c5f94039a6d61dac3ff806e805f11e4241807b00c22d945af91750f5622349cf86e916d100b601f899c804700e4011800d007a423c0178f19009e3f4484a802d087e003c8468041008640740318bf101f1010e01683dd207e33ec00782eb11ca4262017c00d004602ac84b804f1fa23cb401783dd207e010c67d402f807a) (q (ReplayFast.packedGroup 3 0x11423c807b001600dc1ce8021002a101441687ad0f1e214c01c91d500ed00060488cfb000600140048025001e001c04084790036120c03d8005000222dc50d83e50649003e004802519f60b3c17b82f907aa00d416291ff02361e3c45b8091031a11e421f84430036120c03d80030cd2008c00a800f0326108c19c83f3221a1c3400c400999f6006c241804508f210fc221807b00060fc41f5870d00120af417b800b006e004c0118015080a209c3fd801904da0044173800f006202e200cc66903260014327802d011646643bf88370aae461c08380190bde226a009c4430dd219b433488b7018e0ca419391ff0e86) (ReplayFast.packedGroup 0 0x198483002e0034000801b0906)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33201 : (runProg 6 (evenMask 217) (s33201,get4 s33201 0) p33201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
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
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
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
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h84 h86 h88 h94 h96 h98 h100 h102 h104 h106 h108 h122
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33201 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,(R Z7285 u108 108),(R u1 Z3 1)⟩,⟨(R u94 Z709 94),(R (R (R Z4775 u38 38) u84 84) u102 102),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5790 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2732 113),Z6579,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z155,Z3745,(R Z7622 u122 122),Z155⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5024 u38 38) u102 102),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u104 Z2066 104),Z5998,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2932 49),(R Z6747 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4060 u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1181,(R Z5245 u84 84),Z1181,Z1181⟩,⟨Z2330,Z6163,Z2330,Z2330⟩,⟨(R u127 Z3154 127),Z6929,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4436 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1382,(R Z5414 u86 86),Z1382,Z1382⟩,⟨(R u113 Z2537 113),Z6328,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3321,(R (R Z7132 u98 98) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3596,Z7335,(R u65 Z26 65)⟩,⟨(R u79 Z742 79),(R Z4904 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5813 u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2790,Z6616,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z206 1),Z3794,Z7661,(R u1 Z206 1)⟩,⟨Z969,(R (R Z5062 u84 84) u96 96),Z969,Z969⟩,⟨(R u106 Z2116 106),(R Z6028 u122 122),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3019 63),Z6776,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4112,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1260,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1260,Z1260⟩,⟨(R (R Z2374 u38 38) u42 42),Z6200,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u94 Z3219 94),(R Z6977 u108 108),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z587,(R (R Z4592 u38 38) u102 102),Z587,Z587⟩,⟨Z1403,(R Z5541 u96 96),Z1403,Z1403⟩,⟨(R u113 Z2571 113),Z6436,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3378,Z7179,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,Z7425,(R u1 Z43 1)⟩,⟨(R u15 Z762 15),(R Z4936 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1854 100),Z5874,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2837 127),(R Z6678 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z258,Z3843,(R Z7766 u98 98),Z258⟩,⟨Z1027,(R Z5147 u96 96),Z1027,Z1027⟩,⟨Z2211,(R Z6083 u108 108),Z2211,Z2211⟩,⟨Z3071,Z6854,Z3071,Z3071⟩⟩,⟨⟨Z473,(R (R (R Z4218 u38 38) u84 84) u102 102),Z473,Z473⟩,⟨Z1296,(R (R Z5329 u86 86) u96 96),Z1296,Z1296⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6234,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7035 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4616 u38 38) u102 102),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5589 u38 38) u102 102),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2633 113),(R Z6475 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3434,(R Z7201 u122 122),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3703,Z7486,(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4973,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,Z5963,Z1977,Z1977⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6708 u122 122),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3879,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1083,(R (R Z5203 u84 84) u86 86),Z1083,Z1083⟩,⟨(R (R Z2263 u36 36) u42 42),Z6123,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3115,Z6901,Z3115,Z3115⟩⟩,⟨⟨(R u106 Z500 106),Z4356,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u94 Z1326 94),(R (R (R Z5384 u38 38) u86 86) u102 102),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u49 Z2518 49),Z6278,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),Z7079,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,Z4713,Z671,Z671⟩,⟨Z1499,(R (R (R Z5721 u38 38) u96 96) u102 102),Z1499,Z1499⟩,⟨(R u100 Z2685 100),(R Z6547 u98 98),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3489,(R Z7237 u122 122),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3560,(R Z7291 u122 122),(R u1 Z8 1)⟩,⟨(R u94 Z714 94),(R Z4797 u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1629 u30 30),(R (R Z5795 u38 38) u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2743 113),Z6588,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3759,(R Z7631 u122 122),(R Z165 u36 36)⟩,⟨Z922,(R (R Z5028 u38 38) u102 102),Z922,Z922⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6008,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2956 113),Z6752,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4068,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5262 u84 84) u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2342,Z6170,Z2342,Z2342⟩,⟨(R u127 Z3165 127),Z6937,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4468,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1390,(R Z5462 u96 96),Z1390,Z1390⟩,⟨Z2541,Z6340,Z2541,Z2541⟩,⟨Z3325,(R Z7151 u122 122),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R (R Z7357 u98 98) u108 108),(R u65 Z30 65)⟩,⟨(R u79 Z746 79),Z4917,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1782,Z5824,Z1782,Z1782⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6627 u122 122),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3810,Z7676,(R u65 Z225 65)⟩,⟨Z978,(R (R Z5077 u86 86) u96 96),Z978,Z978⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6038,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u63 Z3030 63),(R Z6788 u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4136,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1265,(R Z5299 u84 84),Z1265,Z1265⟩,⟨(R u106 Z2381 106),(R Z6215 u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3234 63),(R Z6981 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z593,(R (R Z4600 u38 38) u102 102),Z593,Z593⟩,⟨Z1407,(R (R Z5555 u38 38) u102 102),Z1407,Z1407⟩,⟨(R u49 Z2595 49),Z6444,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3394,Z7185,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,Z7430,(R u65 Z63 65)⟩,⟨(R u15 Z766 15),(R (R (R Z4943 u38 38) u86 86) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1885,Z5891,Z1885,Z1885⟩,⟨(R u127 Z2850 127),(R Z6684 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3854,Z7794,(R Z270 u38 38)⟩,⟨Z1046,(R (R Z5161 u38 38) u102 102),Z1046,Z1046⟩,⟨Z2229,Z6090,Z2229,Z2229⟩,⟨Z3082,(R Z6876 u108 108),Z3082,Z3082⟩⟩,⟨⟨(R Z484 u42 42),(R Z4247 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1303,(R Z5337 u86 86),Z1303,Z1303⟩,⟨Z2454,Z6246,Z2454,Z2454⟩,⟨(R u127 Z3256 127),(R Z7043 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4636,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1446 u84 84) u96 96),(R (R Z5621 u38 38) u102 102),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2647,Z6484,Z2647,Z2647⟩,⟨Z3452,Z7221,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,Z7569,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4980 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2001 u40 40),Z5970,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6714,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3884,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z5207 u84 84) u86 86),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2295,Z6135,Z2295,Z2295⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6907 u98 98),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u106 Z505 106),Z4392,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1341,(R (R (R Z5388 u38 38) u86 86) u102 102),Z1341,Z1341⟩,⟨(R u113 Z2525 113),Z6286,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3273 63),(R Z7097 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4724,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u94 Z1545 94),(R Z5726 u96 96),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2700,(R Z6555 u98 98),Z2700,Z2700⟩,⟨Z3496,(R Z7254 u98 98),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z7298,(R u1 Z18 1)⟩,⟨Z719,(R Z4857 u96 96),Z719,Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5805 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2753,(R Z6598 u122 122),Z2753,Z2753⟩⟩,⟨⟨(R u100 Z182 100),Z3763,(R Z7646 u98 98),(R u100 Z182 100)⟩,⟨Z940,Z5034,Z940,Z940⟩,⟨(R Z2104 u42 42),Z6016,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2972,Z6760,Z2972,Z2972⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4086 u38 38) u102 102),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1235,(R (R Z5266 u84 84) u96 96),Z1235,Z1235⟩,⟨Z2347,Z6182,Z2347,Z2347⟩,⟨Z3188,(R Z6945 u122 122),Z3188,Z3188⟩⟩,⟨⟨Z569,Z4500,Z569,Z569⟩,⟨Z1395,Z5515,Z1395,Z1395⟩,⟨(R u49 Z2545 49),Z6404,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3341,(R Z7169 u122 122),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z7390 u108 108),Z35⟩,⟨(R u79 Z751 79),(R Z4923 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1788 u36 36),Z5833,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2808 63),Z6660,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3820,(R (R Z7681 u108 108) u122 122),(R u65 Z233 65)⟩,⟨Z985,(R (R Z5093 u38 38) u102 102),Z985,Z985⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),Z6056,(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122)⟩,⟨(R u127 Z3050 127),(R Z6817 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4155 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1283,(R Z5305 u84 84),Z1283,Z1283⟩,⟨Z2390,Z6222,Z2390,Z2390⟩,⟨(R u63 Z3240 63),Z7003,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z603,(R (R Z4606 u38 38) u102 102),Z603,Z603⟩,⟨Z1411,Z5562,Z1411,Z1411⟩,⟨(R u49 Z2606 49),(R Z6448 u122 122),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3412,Z7190,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3680,(R Z7451 u98 98),(R u65 Z69 65)⟩,⟨(R u79 Z786 79),(R Z4949 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1894 u38 38),(R Z5934 u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2860,Z6695,Z2860,Z2860⟩⟩,⟨⟨(R Z294 u86 86),Z3863,Z7815,(R Z294 u86 86)⟩,⟨Z1064,Z5170,Z1064,Z1064⟩,⟨(R Z2237 u108 108),Z6096,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3086,Z6884,Z3086,Z3086⟩⟩,⟨⟨(R u106 Z489 106),(R (R (R Z4278 u38 38) u86 86) u102 102),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1314 u30 30),(R Z5350 u86 86),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2478 u40 40),(R Z6256 u98 98),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3260 127),(R Z7052 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4685,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1470 u30 30),(R Z5661 u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2665,(R Z6490 u122 122),Z2665,Z2665⟩,⟨Z3458,(R Z7228 u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3730,Z7576,(R u65 Z127 65)⟩,⟨Z877,(R (R Z4993 u38 38) u102 102),Z877,Z877⟩,⟨(R u104 Z2007 104),Z5982,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2914 49),(R Z6721 u98 98),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3996,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1148,(R (R (R Z5226 u38 38) u84 84) u102 102),Z1148,Z1148⟩,⟨Z2313,Z6147,Z2313,Z2313⟩,⟨(R u63 Z3125 63),Z6913,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4404,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1366,(R Z5393 u86 86),Z1366,Z1366⟩,⟨(R u113 Z2529 113),(R Z6292 u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3293 127),(R Z7108 u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4735 u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R Z5739 u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u49 Z2707 49),(R Z6560 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3510,(R Z7260 u108 108),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z7326,(R u65 Z22 65)⟩,⟨(R u15 Z732 15),Z4877,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5809 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2774 u38 38),Z6608,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z195 1),Z3771,(R (R Z7651 u98 98) u122 122),(R u1 Z195 1)⟩,⟨(R Z964 u84 84),Z5049,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2110 106),Z6022,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2989 u42 42),Z6764,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4098,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1242,(R (R (R Z5280 u38 38) u84 84) u102 102),Z1242,Z1242⟩,⟨Z2358,(R Z6194 u98 98),Z2358,Z2358⟩,⟨(R Z3201 u30 30),(R Z6972 u98 98),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z581,(R (R (R Z4520 u38 38) u96 96) u102 102),Z581,Z581⟩,⟨Z1399,(R Z5536 u96 96),Z1399,Z1399⟩,⟨(R u49 Z2549 49),Z6416,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,Z7173,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,Z7411,(R u1 Z39 1)⟩,⟨(R u79 Z757 79),(R Z4931 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1800 100),Z5858,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2824 63),Z6668,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z244,Z3830,(R (R Z7740 u98 98) u122 122),Z244⟩,⟨(R Z995 u24 24),(R (R (R Z5139 u38 38) u96 96) u102 102),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2193,Z6068,Z2193,Z2193⟩,⟨(R u127 Z3061 127),Z6827,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z455,Z4176,Z455,Z455⟩,⟨Z1288,(R Z5311 u84 84),Z1288,Z1288⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6228,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3248 127),(R Z7028 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4612 u38 38) u102 102),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1423,Z5574,Z1423,Z1423⟩,⟨(R u113 Z2622 113),Z6464,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,(R Z7197 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3688,(R Z7478 u122 122),(R u1 Z91 1)⟩,⟨(R u79 Z793 79),Z4966,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1919 u102 102),Z5956,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6703,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3873,(R (R Z7848 u108 108) u122 122),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1072 u86 86),(R (R Z5195 u84 84) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2248,Z6106,Z2248,Z2248⟩,⟨Z3093,(R Z6891 u98 98),Z3093,Z3093⟩⟩,⟨⟨Z496,(R Z4308 u86 86),Z496,Z496⟩,⟨(R u94 Z1319 94),(R (R Z5369 u86 86) u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u49 Z2510 49),Z6270,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),Z7066,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4696,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 Z1480 94),Z5700,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2673 u36 36),(R Z6535 u98 98),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3464,(R Z7233 u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z139,Z3737,(R (R Z7596 u98 98) u122 122),Z139⟩,⟨Z889,(R Z5010 u96 96),Z889,Z889⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5991 u98 98),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u49 Z2926 49),Z6731,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z353,Z4036,Z353,Z353⟩,⟨(R u88 Z1158 88),(R (R Z5236 u84 84) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2326,Z6155,Z2326,Z2326⟩,⟨(R u63 Z3140 63),Z6917,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4420,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1375,(R Z5406 u86 86),Z1375,Z1375⟩,⟨(R u113 Z2533 113),(R Z6311 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3316 u96 96),Z7114,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4757 u96 96),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5747 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2718 49),(R (R Z6567 u98 98) u122 122),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3525,(R Z7271 u122 122),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3543,Z7287,(R u1 Z4 1)⟩,⟨(R u94 Z711 94),(R (R Z4788 u86 86) u96 96),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5791 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2733 113),Z6580,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z158,Z3746,(R Z7625 u108 108),Z158⟩,⟨(R Z914 u84 84),(R (R Z5025 u38 38) u102 102),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5999,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u113 Z2952 113),Z6748,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4064,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 Z1218 88),(R Z5255 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2338,Z6164,Z2338,Z2338⟩,⟨(R u127 Z3162 127),Z6930,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4452,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1387,(R Z5417 u86 86),Z1387,Z1387⟩,⟨(R u113 Z2538 113),(R Z6332 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3322,(R (R Z7136 u98 98) u122 122),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7338 u108 108),(R u65 Z27 65)⟩,⟨(R u79 Z743 79),(R Z4910 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5814 u38 38) u102 102),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2800 u102 102),Z6619,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z211 1),Z3797,(R Z7662 u108 108),(R u1 Z211 1)⟩,⟨Z972,(R (R (R Z5064 u38 38) u84 84) u102 102),Z972,Z972⟩,⟨Z2135,Z6031,Z2135,Z2135⟩,⟨(R u63 Z3023 63),Z6777,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4114,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1261,(R Z5286 u84 84),Z1261,Z1261⟩,⟨(R u106 Z2375 106),Z6202,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u94 Z3223 94),Z6978,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z588,(R (R Z4597 u38 38) u102 102),Z588,Z588⟩,⟨Z1404,(R (R Z5551 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u113 Z2574 113),Z6438,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3380,Z7180,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,Z7426,(R u1 Z44 1)⟩,⟨(R u15 Z763 15),(R Z4938 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5882,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u127 Z2840 127),(R Z6679 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z261,Z3847,(R (R Z7767 u98 98) u122 122),Z261⟩,⟨Z1032,(R (R Z5157 u38 38) u102 102),Z1032,Z1032⟩,⟨Z2212,(R Z6084 u108 108),Z2212,Z2212⟩,⟨Z3073,(R Z6858 u108 108),Z3073,Z3073⟩⟩,⟨⟨(R Z481 u42 42),(R (R (R Z4220 u38 38) u84 84) u102 102),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1297,(R Z5332 u86 86),Z1297,Z1297⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6236,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7036 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,(R (R Z4617 u38 38) u102 102),Z618,Z618⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R (R Z5599 u38 38) u96 96) u102 102),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2634 113),(R Z6476 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,Z7215,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3706,(R Z7487 u122 122),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4975,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,Z5964,Z1989,Z1989⟩,⟨(R u104 Z2897 104),(R Z6711 u122 122),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z315 15),Z3880,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1086,(R (R Z5204 u84 84) u86 86),Z1086,Z1086⟩,⟨(R (R Z2264 u36 36) u42 42),Z6124,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6902,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4380 u96 96),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1328,(R (R (R Z5385 u38 38) u86 86) u102 102),Z1328,Z1328⟩,⟨(R u49 Z2521 49),Z6280,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3270 63),Z7080,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z676,Z4714,Z676,Z676⟩,⟨(R u94 Z1532 94),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u100 Z2687 100),(R Z6548 u98 98),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3491,(R Z7248 u98 98),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3564,(R Z7292 u122 122),(R u1 Z9 1)⟩,⟨Z715,Z4822,Z715,Z715⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5802 u38 38) u102 102),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2744 113),Z6592,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z172,Z3760,(R Z7632 u122 122),Z172⟩,⟨Z926,Z5030,Z926,Z926⟩,⟨Z2083,(R Z6011 u108 108),Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R Z6754 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4072,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5263 u84 84) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2343,Z6172,Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R Z6941 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z562,(R (R Z4478 u38 38) u102 102),Z562,Z562⟩,⟨Z1392,(R (R Z5477 u38 38) u102 102),Z1392,Z1392⟩,⟨(R u49 Z2542 49),Z6344,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,(R Z7164 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,(R Z7359 u98 98),(R u65 Z31 65)⟩,⟨(R u79 Z747 79),Z4918,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1783,Z5826,Z1783,Z1783⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6628 u122 122),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,(R Z7678 u108 108),(R u65 Z226 65)⟩,⟨Z979,(R (R (R Z5079 u38 38) u86 86) u102 102),Z979,Z979⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z6040,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u63 Z3037 63),Z6790,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4140,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1267,(R Z5300 u84 84),Z1267,Z1267⟩,⟨Z2384,(R Z6216 u108 108),Z2384,Z2384⟩,⟨(R u63 Z3235 63),(R Z6998 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z594,(R (R Z4602 u38 38) u102 102),Z594,Z594⟩,⟨Z1408,(R (R Z5556 u38 38) u102 102),Z1408,Z1408⟩,⟨(R u49 Z2596 49),(R Z6445 u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3395,Z7186,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,Z7431,(R u65 Z64 65)⟩,⟨(R u15 Z767 15),(R Z4944 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1886,Z5902,Z1886,Z1886⟩,⟨(R u127 Z2852 127),(R (R Z6686 u108 108) u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3859,(R Z7796 u122 122),(R Z272 u38 38)⟩,⟨Z1048,(R (R Z5162 u38 38) u102 102),Z1048,Z1048⟩,⟨Z2230,Z6091,Z2230,Z2230⟩,⟨Z3083,Z6878,Z3083,Z3083⟩⟩,⟨⟨(R Z485 u42 42),(R Z4260 u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1304,(R (R Z5341 u86 86) u96 96),Z1304,Z1304⟩,⟨(R Z2475 u40 40),Z6248,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3257 127),(R Z7048 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z643,Z4676,Z643,Z643⟩,⟨Z1447,(R (R Z5623 u38 38) u102 102),Z1447,Z1447⟩,⟨Z2652,Z6485,Z2652,Z2652⟩,⟨Z3454,(R Z7222 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3725,Z7572,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4982 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2002 u40 40),Z5972,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6715,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3885,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1129,(R (R Z5211 u84 84) u96 96),Z1129,Z1129⟩,⟨Z2300,Z6136,Z2300,Z2300⟩,⟨(R Z3122 u108 108),Z6908,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z506,Z4398,Z506,Z506⟩,⟨Z1343,(R (R (R Z5389 u38 38) u86 86) u102 102),Z1343,Z1343⟩,⟨(R u113 Z2526 113),Z6288,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3274 63),Z7103,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z693,Z4731,Z693,Z693⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),(R Z5728 u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R u49 Z2701 49),(R Z6556 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3498,(R Z7255 u98 98),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R Z7302 u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z726 15),(R (R Z4870 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5806 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2757,(R Z6599 u122 122),Z2757,Z2757⟩⟩,⟨⟨(R u100 Z185 100),Z3764,(R (R Z7647 u98 98) u108 108),(R u100 Z185 100)⟩,⟨Z941,Z5043,Z941,Z941⟩,⟨(R Z2105 u42 42),Z6018,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2978,Z6761,Z2978,Z2978⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4087 u38 38) u102 102),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1236,(R (R Z5267 u84 84) u96 96),Z1236,Z1236⟩,⟨Z2348,Z6184,Z2348,Z2348⟩,⟨Z3194,Z6959,Z3194,Z3194⟩⟩,⟨⟨Z574,Z4508,Z574,Z574⟩,⟨Z1396,Z5517,Z1396,Z1396⟩,⟨(R u49 Z2546 49),(R Z6410 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3343,Z7170,Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,Z7392,(R u1 Z36 1)⟩,⟨(R u79 Z752 79),(R Z4924 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1789 u36 36),Z5853,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2811 63),Z6663,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,Z7685,(R u65 Z237 65)⟩,⟨Z986,(R (R Z5106 u38 38) u102 102),Z986,Z986⟩,⟨Z2189,(R Z6063 u98 98),Z2189,Z2189⟩,⟨(R u127 Z3051 127),(R Z6819 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4156 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1285,(R Z5307 u84 84),Z1285,Z1285⟩,⟨(R u106 Z2393 106),Z6224,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3241 63),Z7007,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z605,(R (R Z4607 u38 38) u102 102),Z605,Z605⟩,⟨Z1412,Z5564,Z1412,Z1412⟩,⟨(R u49 Z2608 49),(R Z6453 u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3413,(R Z7192 u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3682,(R (R Z7452 u98 98) u122 122),(R Z87 u98 98)⟩,⟨(R u79 Z788 79),(R Z4950 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1896 u38 38),Z5942,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2870,Z6696,Z2870,Z2870⟩⟩,⟨⟨(R Z295 u102 102),Z3864,(R Z7816 u122 122),(R Z295 u102 102)⟩,⟨Z1065,Z5178,Z1065,Z1065⟩,⟨(R Z2238 u108 108),(R Z6099 u122 122),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3087,Z6885,Z3087,Z3087⟩⟩,⟨⟨Z491,(R (R (R Z4280 u38 38) u86 86) u102 102),Z491,Z491⟩,⟨(R u94 Z1315 94),(R (R Z5352 u86 86) u96 96),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R Z2479 u40 40),Z6260,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3261 127),Z7053,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4686,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1471 u30 30),(R (R Z5676 u38 38) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2668 u36 36),(R Z6491 u122 122),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3460,Z7229,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3732,(R Z7577 u122 122),(R u65 Z128 65)⟩,⟨Z886,(R (R (R Z5003 u38 38) u96 96) u102 102),Z886,Z886⟩,⟨(R u104 Z2009 104),Z5983,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2917 49),(R Z6726 u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4014 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1153 u24 24),(R Z5229 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2318,Z6148,Z2318,Z2318⟩,⟨(R u63 Z3127 63),Z6914,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4406,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1369,(R Z5395 u86 86),Z1369,Z1369⟩,⟨(R u113 Z2530 113),Z6298,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),Z7109,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4742 u38 38) u102 102),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R Z5740 u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u49 Z2712 49),(R Z6563 u98 98),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3512,Z7263,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R Z7331 u122 122),(R u65 Z23 65)⟩,⟨(R u15 Z735 15),Z4890,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5810 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2776 u38 38),(R Z6611 u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z199 1),Z3773,Z7652,(R u1 Z199 1)⟩,⟨(R Z965 u84 84),Z5052,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2112 106),Z6023,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2990 u42 42),Z6767,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z406,Z4100,Z406,Z406⟩,⟨Z1251,(R (R (R Z5281 u38 38) u84 84) u102 102),Z1251,Z1251⟩,⟨Z2364,(R Z6195 u98 98),Z2364,Z2364⟩,⟨(R u94 Z3212 94),Z6973,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z583,(R Z4548 u96 96),Z583,Z583⟩,⟨Z1400,(R Z5537 u96 96),Z1400,Z1400⟩,⟨(R u49 Z2550 49),Z6420,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,Z7175,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,Z7417,(R u1 Z40 1)⟩,⟨(R u15 Z759 15),(R Z4933 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,Z5864,Z1817,Z1817⟩,⟨(R u63 Z2826 63),(R Z6671 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z247,Z3831,(R (R Z7758 u98 98) u122 122),Z247⟩,⟨(R Z996 u24 24),(R Z5144 u96 96),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2197,Z6072,Z2197,Z2197⟩,⟨(R u127 Z3062 127),(R Z6828 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,Z4184,Z459,Z459⟩,⟨Z1290,(R (R Z5316 u86 86) u96 96),Z1290,Z1290⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6230 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7029 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4613 u38 38) u102 102),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1424,Z5576,Z1424,Z1424⟩,⟨(R u113 Z2623 113),Z6472,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,Z7198,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,(R Z7480 u108 108),(R u1 Z92 1)⟩,⟨(R Z810 u96 96),(R Z4968 u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1920 u102 102),Z5959,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6704,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3874,(R Z7852 u122 122),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1074 u86 86),(R (R (R Z5197 u84 84) u86 86) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2249,Z6108,Z2249,Z2249⟩,⟨Z3094,(R Z6896 u108 108),Z3094,Z3094⟩⟩,⟨⟨Z497,Z4316,Z497,Z497⟩,⟨(R u94 Z1320 94),(R (R Z5370 u86 86) u96 96),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u49 Z2511 49),Z6272,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),(R Z7067 u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4704,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 Z1481 94),(R (R (R Z5717 u38 38) u96 96) u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2678,(R Z6536 u98 98),Z2678,Z2678⟩,⟨Z3465,Z7234,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3739,(R Z7604 u122 122),Z141⟩,⟨Z910,(R Z5011 u96 96),Z910,Z910⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5992 u98 98),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u49 Z2927 49),Z6736,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z354,Z4040,Z354,Z354⟩,⟨(R u88 Z1159 88),(R (R (R Z5238 u38 38) u84 84) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2327,Z6156,Z2327,Z2327⟩,⟨(R u127 Z3151 127),Z6920,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4424,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1376,(R Z5408 u86 86),Z1376,Z1376⟩,⟨(R u113 Z2534 113),(R Z6312 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z7115,Z3317,Z3317⟩⟩,⟨⟨Z706,(R (R Z4759 u38 38) u102 102),Z706,Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5748 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),(R (R Z6568 u98 98) u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3528,Z7281,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3553,Z7288,(R u1 Z5 1)⟩,⟨Z712,(R (R (R Z4790 u38 38) u86 86) u102 102),Z712,Z712⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5792 u38 38) u102 102),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2738 113),(R Z6583 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3756,(R (R Z7626 u108 108) u122 122),(R Z163 u36 36)⟩,⟨(R Z915 u86 86),(R (R Z5026 u38 38) u102 102),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6000,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u113 Z2953 113),Z6749,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4066,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R (R (R Z5259 u38 38) u84 84) u96 96) u102 102),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2339,(R Z6166 u122 122),Z2339,Z2339⟩,⟨(R u127 Z3163 127),Z6934,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4456,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1388,Z5418,Z1388,Z1388⟩,⟨(R u113 Z2539 113),Z6336,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3323,(R Z7144 u122 122),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,Z7340,(R u65 Z28 65)⟩,⟨(R u79 Z744 79),(R (R Z4912 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5815 u38 38) u102 102),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2801 u86 86),Z6620,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z213 1),Z3799,Z7664,(R u1 Z213 1)⟩,⟨Z973,(R Z5069 u84 84),Z973,Z973⟩,⟨(R u106 Z2169 106),Z6032,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3024 63),Z6781,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4116,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1262,(R Z5288 u84 84),Z1262,Z1262⟩,⟨Z2378,Z6204,Z2378,Z2378⟩,⟨(R Z3224 u122 122),Z6979,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z590,(R (R Z4598 u38 38) u102 102),Z590,Z590⟩,⟨Z1405,(R (R Z5553 u38 38) u102 102),Z1405,Z1405⟩,⟨(R (R Z2593 u98 98) u122 122),Z6440,(R (R Z2593 u98 98) u122 122),(R (R Z2593 u98 98) u122 122)⟩,⟨Z3392,(R Z7183 u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,Z7428,(R u1 Z45 1)⟩,⟨(R u15 Z764 15),(R Z4939 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z5886,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u127 Z2841 127),(R Z6680 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z268,Z3848,(R (R Z7768 u98 98) u122 122),Z268⟩,⟨Z1044,(R (R Z5159 u38 38) u102 102),Z1044,Z1044⟩,⟨Z2214,Z6087,Z2214,Z2214⟩,⟨Z3079,(R Z6862 u122 122),Z3079,Z3079⟩⟩,⟨⟨(R Z482 u42 42),(R Z4232 u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1298,(R Z5334 u86 86),Z1298,Z1298⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6242,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),Z7038,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4618 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1443 u96 96),(R Z5604 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2635 113),Z6480,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3445,(R Z7217 u98 98),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z113,Z3716,(R Z7488 u122 122),Z113⟩,⟨(R u113 (R u65 Z847 65) 113),Z4976,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1990,Z5966,Z1990,Z1990⟩,⟨(R u88 Z2898 88),(R Z6712 u122 122),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z318 15),Z3881,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1095,(R (R Z5205 u84 84) u86 86),Z1095,Z1095⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6131 u98 98),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R Z3119 u122 122),Z6904,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4385 u38 38) u102 102),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u94 Z1331 94),(R (R (R Z5386 u38 38) u86 86) u102 102),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u49 Z2522 49),Z6282,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3271 63),(R Z7081 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z682,Z4716,Z682,Z682⟩,⟨(R u94 Z1533 94),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u100 Z2690 100),(R (R Z6551 u98 98) u108 108),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3493,(R Z7251 u98 98),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3566,Z7294,(R u1 Z10 1)⟩,⟨(R u94 Z716 94),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1659,(R (R Z5803 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2745 113),Z6594,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3761,(R Z7643 u98 98),(R u100 Z174 100)⟩,⟨Z937,Z5031,Z937,Z937⟩,⟨Z2095,(R Z6012 u108 108),Z2095,Z2095⟩,⟨Z2966,Z6756,Z2966,Z2966⟩⟩,⟨⟨Z390,(R Z4080 u96 96),Z390,Z390⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5264 u84 84) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2344,Z6174,Z2344,Z2344⟩,⟨Z3177,Z6942,Z3177,Z3177⟩⟩,⟨⟨Z565,(R (R Z4480 u38 38) u102 102),Z565,Z565⟩,⟨Z1393,Z5509,Z1393,Z1393⟩,⟨(R u49 Z2543 49),(R Z6347 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3327,(R Z7165 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R Z7360 u98 98),(R u65 Z32 65)⟩,⟨(R u79 Z748 79),Z4920,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1786 u36 36),Z5828,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6655 u108 108),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3816,(R Z7679 u108 108),(R u65 Z227 65)⟩,⟨Z980,(R Z5082 u86 86),Z980,Z980⟩,⟨(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),Z6044,(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122)⟩,⟨(R u127 Z3045 127),Z6791,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4153 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1273,(R Z5301 u84 84),Z1273,Z1273⟩,⟨(R u106 Z2386 106),Z6219,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3237 63),(R Z6999 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z599,(R (R Z4604 u38 38) u102 102),Z599,Z599⟩,⟨Z1409,(R (R Z5557 u38 38) u102 102),Z1409,Z1409⟩,⟨(R u49 Z2597 49),(R Z6446 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,(R Z7187 u122 122),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,Z7432,(R u65 Z66 65)⟩,⟨(R u15 Z768 15),(R Z4946 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1892 u38 38),Z5906,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2855,(R (R Z6688 u108 108) u122 122),Z2855,Z2855⟩⟩,⟨⟨Z275,Z3860,(R Z7807 u122 122),Z275⟩,⟨Z1049,(R (R Z5163 u38 38) u102 102),Z1049,Z1049⟩,⟨Z2235,Z6092,Z2235,Z2235⟩,⟨Z3084,Z6881,Z3084,Z3084⟩⟩,⟨⟨Z486,(R Z4264 u86 86),Z486,Z486⟩,⟨Z1308,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1308,Z1308⟩,⟨(R Z2476 u40 40),(R Z6254 u98 98),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3258 127),Z7050,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4678,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1464,Z5645,Z1464,Z1464⟩,⟨Z2654,Z6487,Z2654,Z2654⟩,⟨Z3455,Z7225,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3726,(R Z7573 u108 108),(R u65 Z118 65)⟩,⟨Z864,Z4989,Z864,Z864⟩,⟨(R u104 Z2004 104),Z5978,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6716,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3886,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1141,(R Z5222 u84 84),Z1141,Z1141⟩,⟨Z2304,Z6139,Z2304,Z2304⟩,⟨(R (R Z3123 u108 108) u122 122),Z6911,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z512,Z4399,Z512,Z512⟩,⟨Z1345,(R Z5391 u86 86),Z1345,Z1345⟩,⟨(R u113 Z2527 113),(R Z6290 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),Z7105,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4732,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),(R Z5730 u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u49 Z2705 49),(R Z6558 u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3505,(R (R Z7256 u98 98) u122 122),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,Z7304,(R u65 Z20 65)⟩,⟨(R u15 Z728 15),(R (R Z4872 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5807 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2762,(R Z6600 u122 122),Z2762,Z2762⟩⟩,⟨⟨(R Z188 u84 84),Z3765,(R Z7649 u98 98),(R Z188 u84 84)⟩,⟨Z960,Z5045,Z960,Z960⟩,⟨(R Z2107 u42 42),Z6019,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2986 u42 42),Z6762,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4088 u38 38) u102 102),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1238,(R (R (R Z5277 u38 38) u84 84) u102 102),Z1238,Z1238⟩,⟨Z2351,Z6186,Z2351,Z2351⟩,⟨(R Z3199 u30 30),Z6965,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z579,(R (R (R Z4517 u38 38) u96 96) u102 102),Z579,Z579⟩,⟨Z1397,(R (R (R Z5533 u38 38) u96 96) u102 102),Z1397,Z1397⟩,⟨(R u49 Z2547 49),(R Z6411 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,(R Z7171 u122 122),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,Z7395,(R u1 Z37 1)⟩,⟨(R u79 Z753 79),(R (R Z4926 u84 84) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1796 100),Z5855,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2814 63),Z6664,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3826,(R Z7687 u122 122),(R u65 Z238 65)⟩,⟨Z990,Z5109,Z990,Z990⟩,⟨Z2191,(R Z6064 u98 98),Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R Z6824 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4168,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1286,(R Z5308 u84 84),Z1286,Z1286⟩,⟨(R Z2398 u102 102),Z6226,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3245 63),(R Z7008 u122 122),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z608,(R (R Z4608 u38 38) u102 102),Z608,Z608⟩,⟨Z1413,Z5572,Z1413,Z1413⟩,⟨(R u49 Z2610 49),(R Z6456 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3415,Z7193,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z88,Z3684,Z7459,Z88⟩,⟨(R u79 Z789 79),(R Z4955 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1897,(R Z5950 u122 122),Z1897,Z1897⟩,⟨(R Z2880 u40 40),(R Z6700 u122 122),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3866,(R Z7842 u122 122),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1070 u86 86),Z5182,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2240 u108 108),(R Z6100 u122 122),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3088,Z6886,Z3088,Z3088⟩⟩,⟨⟨(R u106 Z492 106),(R Z4292 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1316,(R (R (R (R Z5364 u38 38) u86 86) u96 96) u102 102),Z1316,Z1316⟩,⟨(R Z2503 u108 108),Z6262,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3263 127),Z7056,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4688,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 Z1478 94),(R (R Z5678 u38 38) u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2670 u36 36),(R Z6492 u122 122),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3462,Z7230,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R Z7588 u98 98),(R u65 Z129 65)⟩,⟨Z887,(R Z5008 u96 96),Z887,Z887⟩,⟨Z2029,Z5984,Z2029,Z2029⟩,⟨(R u49 Z2920 49),Z6728,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4016 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1154 u24 24),(R Z5231 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2319,(R Z6151 u108 108),Z2319,Z2319⟩,⟨(R u63 Z3128 63),Z6915,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4407,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1370,(R Z5404 u86 86),Z1370,Z1370⟩,⟨(R u113 Z2531 113),Z6301,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),Z7110,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z702,Z4747,Z702,Z702⟩,⟨Z1553,(R Z5744 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2713 49),(R Z6564 u98 98),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3517,(R Z7264 u122 122),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R Z7333 u98 98),(R u65 Z24 65)⟩,⟨(R u15 Z739 15),Z4892,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5811 u38 38) u102 102),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2778 u38 38),(R Z6612 u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3774,(R Z7655 u108 108),(R u1 Z200 1)⟩,⟨(R Z966 u84 84),Z5054,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2113 106),Z6024,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2991 u42 42),(R Z6774 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z4106,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1254,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1254,Z1254⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6196 u98 98),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u94 Z3213 94),Z6974,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z584,(R (R Z4589 u38 38) u102 102),Z584,Z584⟩,⟨Z1401,(R Z5538 u96 96),Z1401,Z1401⟩,⟨(R u49 Z2551 49),Z6428,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3372,Z7176,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R Z7422 u122 122),(R u1 Z41 1)⟩,⟨(R u15 Z760 15),(R Z4934 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5869,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2829,(R Z6672 u122 122),Z2829,Z2829⟩⟩,⟨⟨Z249,Z3832,(R (R Z7760 u98 98) u108 108),Z249⟩,⟨Z1023,(R Z5145 u96 96),Z1023,Z1023⟩,⟨Z2198,Z6079,Z2198,Z2198⟩,⟨(R u127 Z3063 127),(R (R Z6843 u98 98) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z462,Z4188,Z462,Z462⟩,⟨Z1291,(R (R (R Z5318 u38 38) u86 86) u102 102),Z1291,Z1291⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6231 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),Z7032,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4614 u38 38) u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1430,Z5581,Z1430,Z1430⟩,⟨(R u113 Z2624 113),(R Z6473 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3432,Z7199,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3699,(R Z7481 u108 108),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4970 u38 38) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1922 u102 102),Z5960,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6706 u122 122),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨Z1075,(R (R (R (R Z5199 u38 38) u84 84) u86 86) u102 102),Z1075,Z1075⟩,⟨Z2252,Z6112,Z2252,Z2252⟩,⟨Z3096,Z6899,Z3096,Z3096⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4334 u38 38) u102 102),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1322,(R (R Z5371 u86 86) u96 96),Z1322,Z1322⟩,⟨(R u49 Z2514 49),(R Z6274 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3267 63),Z7069,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4708,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 Z1482 94),(R (R (R Z5719 u38 38) u96 96) u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u100 Z2681 100),(R Z6539 u98 98),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3467,Z7235,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z147,Z3741,(R Z7611 u122 122),Z147⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z5021 u38 38) u102 102),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u104 Z2064 104),Z5994,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2929 49),(R Z6743 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z364,Z4052,Z364,Z364⟩,⟨(R u88 Z1161 88),(R Z5243 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2328,Z6159,Z2328,Z2328⟩,⟨(R u127 Z3152 127),Z6923,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4428 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1377,(R Z5412 u86 86),Z1377,Z1377⟩,⟨(R u113 Z2535 113),Z6314,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,Z7116,Z3318,Z3318⟩⟩,⟨⟨(R u94 Z707 94),Z4764,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5749 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2727 113),Z6571,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3536,(R Z7282 u122 122),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3559,Z7290,(R u1 Z6 1)⟩,⟨(R u94 Z713 94),(R Z4795 u86 86),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5794 u38 38) u102 102),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2739 113),(R Z6584 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3758,Z7630,(R Z164 u36 36)⟩,⟨Z917,(R (R Z5027 u38 38) u102 102),Z917,Z917⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6007,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u113 Z2955 113),Z6751,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4067,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5260 u84 84) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2341,(R Z6168 u122 122),Z2341,Z2341⟩,⟨(R u127 Z3164 127),(R Z6936 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4464,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1389,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1389,Z1389⟩,⟨(R u113 Z2540 113),Z6338,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,Z7149,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,Z7341,(R u65 Z29 65)⟩,⟨(R u79 Z745 79),Z4915,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,(R (R Z5816 u38 38) u102 102),Z1765,Z1765⟩,⟨(R (R Z2802 u86 86) u102 102),Z6624,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R Z7673 u108 108),(R u65 Z221 65)⟩,⟨Z974,(R Z5070 u84 84),Z974,Z974⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),Z6036,(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122)⟩,⟨(R u63 Z3025 63),(R Z6783 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4120,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1264,(R Z5291 u84 84),Z1264,Z1264⟩,⟨(R u106 Z2380 106),Z6212,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3232 63),Z6980,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z591,(R (R Z4599 u38 38) u102 102),Z591,Z591⟩,⟨Z1406,(R (R Z5554 u38 38) u102 102),Z1406,Z1406⟩,⟨Z2594,Z6442,Z2594,Z2594⟩,⟨Z3393,Z7184,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R Z7429 u108 108),(R u65 Z62 65)⟩,⟨(R u15 Z765 15),(R (R Z4941 u86 86) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1871,Z5890,Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R Z6683 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3849,(R Z7775 u122 122),(R Z269 u38 38)⟩,⟨Z1045,(R (R Z5160 u38 38) u102 102),Z1045,Z1045⟩,⟨Z2215,Z6088,Z2215,Z2215⟩,⟨Z3080,(R Z6875 u108 108),Z3080,Z3080⟩⟩,⟨⟨(R Z483 u42 42),(R Z4240 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1302,(R Z5336 u86 86),Z1302,Z1302⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6244,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),Z7041,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4620 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5606 u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2636 113),Z6482,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,Z7218,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R Z7568 u98 98),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4978,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1993,Z5968,Z1993,Z1993⟩,⟨(R u88 Z2900 88),Z6713,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z320 15),Z3882,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5206 u84 84) u86 86),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z6132 u98 98),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6905,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4388 u38 38) u102 102),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1338 u122 122),(R (R (R Z5387 u38 38) u86 86) u102 102),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u49 Z2524 49),Z6284,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),Z7095,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z689,Z4720,Z689,Z689⟩,⟨(R u94 Z1536 94),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2695 u84 84),(R (R Z6552 u98 98) u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3495,(R (R Z7252 u98 98) u108 108),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,Z7295,(R u1 Z12 1)⟩,⟨(R u94 Z717 94),(R Z4855 u96 96),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5804 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2750,Z6596,Z2750,Z2750⟩⟩,⟨⟨(R u100 Z176 100),Z3762,(R Z7644 u98 98),(R u100 Z176 100)⟩,⟨Z939,Z5032,Z939,Z939⟩,⟨Z2096,Z6015,Z2096,Z2096⟩,⟨Z2969,(R Z6759 u108 108),Z2969,Z2969⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4085 u38 38) u102 102),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5265 u84 84) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2345,Z6176,Z2345,Z2345⟩,⟨Z3182,Z6943,Z3182,Z3182⟩⟩,⟨⟨Z567,Z4492,Z567,Z567⟩,⟨Z1394,(R Z5510 u96 96),Z1394,Z1394⟩,⟨(R u49 Z2544 49),(R Z6348 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3328,(R (R Z7166 u108 108) u122 122),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R Z7389 u108 108),(R u65 Z34 65)⟩,⟨(R u79 Z750 79),(R (R Z4921 u84 84) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1787 u36 36),Z5832,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2806,(R Z6656 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z232 65),Z3817,(R Z7680 u108 108),(R u65 Z232 65)⟩,⟨Z984,(R Z5083 u86 86),Z984,Z984⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u122 122),Z6052,(R (R u106 (R Z2187 u98 98) 106) u122 122),(R (R u106 (R Z2187 u98 98) 106) u122 122)⟩,⟨(R u127 Z3049 127),Z6816,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4154 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1282,(R Z5304 u84 84),Z1282,Z1282⟩,⟨(R u106 Z2387 106),Z6220,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3238 63),(R (R Z7000 u98 98) u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z602,(R (R Z4605 u38 38) u102 102),Z602,Z602⟩,⟨Z1410,(R (R Z5558 u38 38) u102 102),Z1410,Z1410⟩,⟨(R u49 Z2598 49),(R Z6447 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,Z7189,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,(R Z7433 u122 122),(R u65 Z67 65)⟩,⟨(R u79 Z785 79),(R Z4948 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1893 u38 38),Z5922,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2859,Z6692,Z2859,Z2859⟩⟩,⟨⟨Z284,Z3861,Z7812,Z284⟩,⟨Z1063,(R (R Z5164 u38 38) u102 102),Z1063,Z1063⟩,⟨(R Z2236 u108 108),Z6095,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3085,(R Z6883 u122 122),Z3085,Z3085⟩⟩,⟨⟨Z488,(R (R Z4271 u86 86) u96 96),Z488,Z488⟩,⟨(R Z1311 u30 30),(R Z5348 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2477,(R Z6255 u98 98),Z2477,Z2477⟩,⟨(R u127 Z3259 127),Z7051,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4680,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1465,Z5648,Z1465,Z1465⟩,⟨Z2658,Z6488,Z2658,Z2658⟩,⟨Z3456,(R Z7226 u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3729,Z7575,(R u65 Z126 65)⟩,⟨Z875,(R Z4991 u96 96),Z875,Z875⟩,⟨(R u104 Z2006 104),Z5980,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2912,Z6719,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z335 79),Z3976,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1142,(R (R Z5224 u84 84) u96 96),Z1142,Z1142⟩,⟨Z2312,Z6140,Z2312,Z2312⟩,⟨Z3124,(R Z6912 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z513 15),Z4400,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1364,(R Z5392 u86 86),Z1364,Z1364⟩,⟨(R u113 Z2528 113),(R Z6291 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),(R Z7106 u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4733,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R u94 Z1549 94) u96 96),(R Z5731 u96 96),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u49 Z2706 49),(R Z6559 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3506,Z7259,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,Z7305,(R u65 Z21 65)⟩,⟨(R u15 Z731 15),(R (R Z4874 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5808 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2768,Z6607,Z2768,Z2768⟩⟩,⟨⟨Z194,Z3767,(R Z7650 u98 98),Z194⟩,⟨Z961,Z5047,Z961,Z961⟩,⟨(R Z2108 u42 42),Z6020,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2988 u42 42),(R Z6763 u122 122),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4092,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1239,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1239,Z1239⟩,⟨Z2352,Z6188,Z2352,Z2352⟩,⟨(R Z3200 u30 30),(R Z6970 u122 122),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z580,(R (R (R Z4518 u38 38) u96 96) u102 102),Z580,Z580⟩,⟨Z1398,(R Z5534 u96 96),Z1398,Z1398⟩,⟨(R u49 Z2548 49),(R Z6412 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3352,(R Z7172 u122 122),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R Z7397 u122 122),(R u1 Z38 1)⟩,⟨(R u79 Z755 79),(R (R (R Z4928 u38 38) u84 84) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1799 100),Z5856,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2815 63),Z6667,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3829,(R Z7735 u98 98),(R u65 Z239 65)⟩,⟨(R Z992 u24 24),(R (R Z5118 u38 38) u102 102),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2192,Z6067,Z2192,Z2192⟩,⟨(R u127 Z3057 127),Z6826,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4172,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1287,(R Z5309 u84 84),Z1287,Z1287⟩,⟨Z2401,Z6227,Z2401,Z2401⟩,⟨(R u63 Z3247 63),(R Z7026 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z612,(R (R Z4610 u38 38) u102 102),Z612,Z612⟩,⟨Z1414,Z5573,Z1414,Z1414⟩,⟨(R u113 Z2621 113),Z6460,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,Z7196,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3686,(R Z7460 u122 122),(R u1 Z89 1)⟩,⟨(R u79 Z791 79),(R (R Z4957 u38 38) u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1918 u102 102),Z5955,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2881 u24 24),Z6702,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3868,(R Z7846 u108 108),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1071 u86 86),(R (R Z5194 u84 84) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2241,Z6104,Z2241,Z2241⟩,⟨Z3091,Z6889,Z3091,Z3091⟩⟩,⟨⟨(R u106 Z495 106),(R Z4306 u86 86),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1317,(R (R Z5365 u86 86) u96 96),Z1317,Z1317⟩,⟨(R u49 Z2509 49),Z6264,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,(R Z7063 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z657 79),Z4692,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 Z1479 94),Z5699,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2671 u36 36),(R Z6534 u98 98),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3463,Z7232,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R Z7591 u98 98),(R u65 Z130 65)⟩,⟨Z888,(R Z5009 u96 96),Z888,Z888⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5990 u98 98),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u49 Z2921 49),Z6729,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z349,Z4028,Z349,Z349⟩,⟨(R u88 Z1156 88),(R Z5234 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2321,(R Z6152 u108 108),Z2321,Z2321⟩,⟨(R u63 Z3136 63),(R Z6916 u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4408,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1371,(R Z5405 u86 86),Z1371,Z1371⟩,⟨(R u113 Z2532 113),Z6304,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3298 127),(R Z7113 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4749,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5745 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2717 49),(R (R Z6566 u98 98) u122 122),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3524,Z7269,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,Z7334,(R u65 Z25 65)⟩,⟨(R u15 Z741 15),Z4899,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5812 u38 38) u102 102),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2781,Z6615,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z201 1),Z3793,Z7658,(R u1 Z201 1)⟩,⟨(R Z967 u84 84),(R (R Z5057 u84 84) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2115 106),(R Z6027 u122 122),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3018,Z6775,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z415 1),Z4108,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1259,(R (R (R Z5283 u38 38) u84 84) u102 102),Z1259,Z1259⟩,⟨(R (R Z2373 u38 38) u42 42),Z6198,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u94 Z3218 94),Z6976,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z585,(R (R Z4590 u38 38) u102 102),Z585,Z585⟩,⟨Z1402,(R Z5539 u96 96),Z1402,Z1402⟩,⟨(R u113 Z2568 113),(R Z6432 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3375,(R Z7178 u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R Z7424 u98 98),(R u1 Z42 1)⟩,⟨(R u15 Z761 15),(R Z4935 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5871,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u127 Z2834 127),(R Z6676 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z250,Z3842,(R (R Z7761 u98 98) u108 108),Z250⟩,⟨Z1025,(R Z5146 u96 96),Z1025,Z1025⟩,⟨Z2199,Z6080,Z2199,Z2199⟩,⟨Z3068,(R Z6846 u98 98),Z3068,Z3068⟩⟩,⟨⟨Z471,(R (R (R Z4217 u38 38) u84 84) u102 102),Z471,Z471⟩,⟨Z1292,(R Z5327 u86 86),Z1292,Z1292⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6232 u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3251 127),Z7034,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4615 u38 38) u102 102),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1436,Z5583,Z1436,Z1436⟩,⟨(R u113 Z2632 113),(R Z6474 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3433,Z7200,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3701,Z7484,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4971,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,Z5962,Z1923,Z1923⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6707 u122 122),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3878,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1082,(R (R Z5202 u84 84) u86 86),Z1082,Z1082⟩,⟨Z2261,Z6120,Z2261,Z2261⟩,⟨Z3106,(R Z6900 u122 122),Z3106,Z3106⟩⟩,⟨⟨Z499,(R (R Z4336 u38 38) u102 102),Z499,Z499⟩,⟨(R u94 Z1325 94),(R (R (R Z5382 u38 38) u86 86) u102 102),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u49 Z2515 49),(R Z6276 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3268 63),Z7070,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z669,Z4712,Z669,Z669⟩,⟨(R u94 Z1483 94),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2684,(R Z6540 u98 98),Z2684,Z2684⟩,⟨Z3488,Z7236,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z153,Z3742,Z7621,Z153⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z5023 u38 38) u102 102),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u104 Z2065 104),Z5996,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2930 49),Z6746,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4056 u84 84),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u88 Z1162 88),(R Z5244 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2329,Z6160,Z2329,Z2329⟩,⟨(R u127 Z3153 127),(R Z6927 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4434 u38 38) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1381,(R Z5413 u86 86),Z1381,Z1381⟩,⟨(R u113 Z2536 113),Z6316,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,(R Z7117 u122 122),Z3320,Z3320⟩⟩,⟨⟨Z708,(R (R Z4768 u84 84) u86 86),Z708,Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5751 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2731 113),Z6572,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3538,(R Z7284 u108 108),Z3538,Z3538⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33201 ok33201)
