import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35226 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 74772159856648) (lf 57349)) (node (lf 1564833) (lf 138549404860512) (lf 1098981670956531760) (lf 1564833)) (node (lf 13893197963) (lf 12214501430) (lf 13893197963) (lf 13893197963)) (node (lf 16040943823) (lf 122608834625572) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731907717) (lf 3211625) (lf 891794094777729044) (lf 9731907717)) (node (lf 8633913991695749628042) (lf 9150449830861283524624) (lf 129749620490296) (lf 8633913991695749628042)) (node (lf 133605361344659) (lf 864791189650931766) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130803) (lf 111063492804656) (lf 16712130803) (lf 16712130803))) (node (node (lf 82209907356971112272592904) (lf 113254932439064) (lf 990873288056635412) (lf 82209907356971112272592904)) (node (lf 65424633258023) (lf 105559559241752) (lf 1098997070428012626) (lf 65424633258023)) (node (lf 68725718556701) (lf 122605479125012) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664527037) (lf 1004413780731969604) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10330428900450345582600) (lf 16107724912) (lf 134148203872292) (lf 10330428900450345582600)) (node (lf 516143) (lf 1134992876326518812) (lf 516143) (lf 516143)) (node (lf 134156258156740) (lf 1004418175020449804) (lf 134156258156740) (lf 134156258156740)) (node (lf 3326217) (lf 14966128720) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3195211) (lf 972858892767887372) (lf 1335435)) (node (lf 6509830173) (lf 1134986279256260624) (lf 6979977264) (lf 6509830173)) (node (lf 120959836651660) (lf 119859653066816) (lf 120959836651660) (lf 120959836651660)) (node (lf 111225898279995991999184976) (lf 12818645028) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11476770955) (lf 3252619) (lf 891794094777827348) (lf 11476770955)) (node (lf 62126769446959) (lf 8855401004873196158992) (lf 990895278289190972) (lf 62126769446959)) (node (lf 12544308438262509879364) (lf 927847081992372288) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13872496543863466164280) (lf 860290894866645042) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5570453523) (lf 927848736091652124) (lf 118758396182564) (lf 5570453523)) (node (lf 8120705081) (lf 119853210615832) (lf 8120705081) (lf 8120705081)) (node (lf 1827031) (lf 882780300131205128) (lf 1827031) (lf 1827031)) (node (lf 974943) (lf 1062972120760156228) (lf 974943) (lf 974943))) (node (node (lf 12550627467) (lf 963877534855512118) (lf 1062940778772758566) (lf 12550627467)) (node (lf 565315) (lf 16644374648) (lf 565315) (lf 565315)) (node (lf 1621357445551800420) (lf 1004396185324437524) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3490073) (lf 1099000918718709842) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3162451) (lf 882782497342357516) (lf 9463472261)) (node (lf 1400995) (lf 927833891879370768) (lf 1098976173398360114) (lf 1400995)) (node (lf 113813078204559) (lf 16643981396) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 909832139229970470) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940491) (lf 3408255) (lf 891794094777892884) (lf 9731940491)) (node (lf 1089973376620322978) (lf 85767544340504) (lf 990899676335702084) (lf 1089973376620322978)) (node (lf 8191327264458147414166) (lf 113256140800078) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255266907) (lf 1062972119552196658) (lf 8255266907) (lf 8255266907))) (node (node (lf 1946361877) (lf 107215269986368) (lf 134148203610148) (lf 1946361877)) (node (lf 103916399583387) (lf 100066027552796) (lf 103916399583387) (lf 103916399583387)) (node (lf 876579) (lf 122604674154504) (lf 876579) (lf 876579)) (node (lf 1827007) (lf 1062958376529264710) (lf 1827007) (lf 1827007))) (node (node (lf 86322065875085) (lf 1080971125838446656) (lf 882798990822244394) (lf 86322065875085)) (node (lf 56630687948871) (lf 1116998271979421760) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943819) (lf 81370236452884) (lf 16040943819) (lf 16040943819)) (node (lf 3309861) (lf 134153237332072) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3178845) (lf 7305793435686459179020) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 138548129792016) (lf 882808885621522488) (lf 8486322021408760414342)) (node (lf 1513271053890756624) (lf 7084369475098456277038) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 139104933028083) (lf 891817740988891178) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892722831) (lf 927848735286345744) (lf 8707709960891962720276) (lf 13892722831)) (node (lf 7852236857) (lf 688152) (lf 945866977925791818) (lf 7852236857)) (node (lf 121510733439179) (lf 1117012562409111636) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 134153237332024) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3691192343) (lf 13087752250) (lf 103361072824356) (lf 3691192343)) (node (lf 8389140541) (lf 8855274910680699322396) (lf 8389140541) (lf 8389140541)) (node (lf 1990819) (lf 76972189679628) (lf 1990819) (lf 1990819)) (node (lf 17249018097) (lf 111057654505546) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117414157133615939732) (lf 131954482479188) (lf 108856349229104) (lf 8117414157133615939732)) (node (lf 14564253833) (lf 1117024660258488432) (lf 14564253833) (lf 14564253833)) (node (lf 16175177963) (lf 105014769303588) (lf 16175177963) (lf 16175177963)) (node (lf 3244337) (lf 74770549080072) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 90119) (lf 3195205) (lf 1062924286098341896) (lf 90119)) (node (lf 1564827) (lf 1135043458626453624) (lf 118760409694256) (lf 1564827)) (node (lf 8634058124478159274122) (lf 131953610063926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 5369225252) (lf 16040714415) (lf 16040714415))) (node (node (lf 1138699) (lf 3178861) (lf 990873288056274964) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 8043708236831480463376) (lf 120960775323704) (lf 91277957943850287122169870)) (node (lf 1089990970752647314) (lf 927841584434233398) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 6375997488) (lf 16577880279) (lf 16577880279))) (node (node (lf 88520417976457) (lf 10939531288) (lf 972892978165727252) (lf 88520417976457)) (node (lf 855784546461073558) (lf 963883575726948376) (lf 129756868477032) (lf 855784546461073558)) (node (lf 12839492372788973043740) (lf 14966128703) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872513900345131196) (lf 122608700489796) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3959660571) (lf 878301994572759086) (lf 14496366628) (lf 3959660571)) (node (lf 1564847) (lf 1080949679992864796) (lf 1564847) (lf 1564847)) (node (lf 7449927751) (lf 1004423672578670604) (lf 7449927751) (lf 7449927751)) (node (lf 3293453) (lf 134153237332048) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 882782497342259212) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 7084252365015470014480) (lf 990907372917112880) (lf 4362346513)) (node (lf 129757137633420) (lf 138551351017536) (lf 129757137633420) (lf 129757137633420)) (node (lf 140753663541484) (lf 129757338239012) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624369291) (lf 3506553) (lf 118757188304916) (lf 13624369291)) (node (lf 1369155863667154990) (lf 9150566924451595370512) (lf 990910677894529084) (lf 1369155863667154990)) (node (lf 65426781003847) (lf 981890277923520576) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283609) (lf 891817741525762098) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14161191059) (lf 89620667432988) (lf 97859890708516) (lf 14161191059)) (node (lf 33539064487979) (lf 138546787385368) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695248) (lf 909832137216704520) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105583) (lf 909835989198389318) (lf 2105583) (lf 2105583))) (node (node (lf 51129237069837) (lf 1080971125167358006) (lf 891803991053746214) (lf 51129237069837)) (node (lf 1614019) (lf 864791195288076342) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 105013293023252) (lf 1925227) (lf 1925227)) (node (lf 3391773) (lf 14967046248) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 118756651433996) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 1134999474738790416) (lf 9002893911361545863218) (lf 10847144907794593103878)) (node (lf 999912930287337614) (lf 131955757547606) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 1004423674323501094) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537279629) (lf 3539327) (lf 118757188370452) (lf 10537279629)) (node (lf 4094107699) (lf 100066832859160) (lf 972892981386952772) (lf 4094107699)) (node (lf 16711885015) (lf 981897974907617358) (lf 16711885015) (lf 16711885015)) (node (lf 16980599019) (lf 122608163455032) (lf 16980599019) (lf 16980599019))) (node (node (lf 5704458261) (lf 117660831776854) (lf 97863514603556) (lf 5704458261)) (node (lf 9224227824150620029098) (lf 10469670940) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925349) (lf 1098953083654496264) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 1098987173548294214) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230797) (lf 981897981551394894) (lf 1098997067743658026) (lf 121506572230797)) (node (lf 12027664488512300269574) (lf 1080977171541786702) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772246187) (lf 122610043224084) (lf 15772246187) (lf 15772246187)) (node (lf 3227943) (lf 1099008066416705644) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 882782499758440460) (lf 11208417415)) (node (lf 11342758024) (lf 783705505637187600) (lf 891820483057057848) (lf 11342758024)) (node (lf 63228026200147) (lf 7600923345159537033262) (lf 63228026200147) (lf 63228026200147)) (node (lf 138555110105330) (lf 990885382885965866) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 13892706439) (lf 89619862126608) (lf 7748515297854340235284) (lf 13892706439)) (node (lf 4093943829) (lf 16107044888) (lf 9002956974950468698186) (lf 4093943829)) (node (lf 9224371956933029609626) (lf 138546787385428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 1004411581171810364) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282159251) (lf 13826023502) (lf 945863679390810148) (lf 12282159251)) (node (lf 139101174472891) (lf 8043645193033766928412) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852597349) (lf 1004406080392364044) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 1098989367538040895) (lf 3187075) (lf 3187075))) (node (node (lf 270363) (lf 117658683703382) (lf 14495973424) (lf 270363)) (node (lf 14497136776) (lf 105564793733166) (lf 14497136776) (lf 14497136776)) (node (lf 16980517101) (lf 14965669924) (lf 16980517101) (lf 16980517101)) (node (lf 3359031) (lf 945830694041714696) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1098953083654373384) (lf 1138821)) (node (lf 1826967) (lf 783705503086870544) (lf 1098986069003108400) (lf 1826967)) (node (lf 15906611403) (lf 119859250413626) (lf 15906611403) (lf 15906611403)) (node (lf 62129856913489) (lf 115461539381284) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5033271307) (lf 3342701) (lf 747678905225494548) (lf 5033271307)) (node (lf 131403384971407) (lf 9298086833846011674640) (lf 120953259130936) (lf 131403384971407)) (node (lf 51132995624981) (lf 981884780768084022) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 14496292912) (lf 16577650871) (lf 16577650871))) (node (node (lf 87970662170764) (lf 107213659275292) (lf 118757188763668) (lf 87970662170764)) (node (lf 9076653868811560468630) (lf 1135020364117164056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 122604673597448) (lf 16980353181) (lf 16980353181)) (node (lf 9445872510601273245884) (lf 122610043617348) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6107389979) (lf 963877534318641198) (lf 129749620686884) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 12483625018) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 1062926485121916940) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 122610043732050) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 76972793561100) (lf 2483101701)) (node (lf 12953329821) (lf 8043483056850111528976) (lf 129756868476976) (lf 12953329821)) (node (lf 61028331806791) (lf 13825212494) (lf 61028331806791) (lf 61028331806791)) (node (lf 17181843692) (lf 860280998456541222) (lf 17181843692) (lf 17181843692))) (node (node (lf 15944059559947) (lf 3244411) (lf 1098959680723877908) (lf 15944059559947)) (node (lf 3959873587) (lf 9150666003643397701648) (lf 1062952873401057340) (lf 3959873587)) (node (lf 12618104422856248672278) (lf 963875879816708160) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905708437720) (lf 97862910869554) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14161240211) (lf 1376419) (lf 108856349163556) (lf 14161240211)) (node (lf 67623924883483) (lf 819747501627588636) (lf 67623924883483) (lf 67623924883483)) (node (lf 12987084341976450596896) (lf 74773166686216) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056431) (lf 108858027147334) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569877) (lf 107214866645050) (lf 93462246850602) (lf 51131384569877)) (node (lf 1613893) (lf 1080963977402253366) (lf 1613893) (lf 1613893)) (node (lf 7449960523) (lf 1004406080929234964) (lf 7449960523) (lf 7449960523)) (node (lf 3408159) (lf 134155385634932) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543577607) (lf 3408215) (lf 1098955282677366796) (lf 1543577607)) (node (lf 127005338443943) (lf 105562780467216) (lf 1098976173398556722) (lf 127005338443943)) (node (lf 62128917192783) (lf 136354072559706) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007157) (lf 1098983323579875366) (lf 2007157) (lf 2007157))) (node (node (lf 3154255887) (lf 10939924496) (lf 1098959680723943444) (lf 3154255887)) (node (lf 4094058533) (lf 11275075608) (lf 118760409989188) (lf 4094058533)) (node (lf 67626206978131) (lf 1135020364117311566) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846315707) (lf 14965932088) (lf 16846315707) (lf 16846315707))) (node (node (lf 85771907383428) (lf 13087604832) (lf 5369167908) (lf 85771907383428)) (node (lf 1548349) (lf 131951865233436) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 1004384090159480844) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 111057050402890) (lf 8658034785) (lf 8658034785))) (node (node (lf 103914654638221) (lf 1080977173353726030) (lf 882803388063301680) (lf 103914654638221)) (node (lf 15503843527) (lf 11275075668) (lf 15503843527) (lf 15503843527)) (node (lf 68727060930661) (lf 122605479460884) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244331) (lf 630578718380752904) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13745036271621) (lf 3490145) (lf 1062926485121794060) (lf 13745036271621)) (node (lf 10994736874783047434250) (lf 7084387473004291375120) (lf 990899676335603768) (lf 10994736874783047434250)) (node (lf 102158438020456222141603906) (lf 8855301942174068244526) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023543) (lf 105015306240048) (lf 2023543) (lf 2023543))) (node (node (lf 9346855575561) (lf 1135014318145765392) (lf 9002893894868871446548) (lf 9346855575561)) (node (lf 11363716799950966112276) (lf 927837185984806936) (lf 1098993765584617552) (lf 11363716799950966112276)) (node (lf 68725987057755) (lf 1080981565830070358) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067180221) (lf 122608163815484) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429905047) (lf 14631329882) (lf 1062957271447273508) (lf 14429905047)) (node (lf 138551351550138) (lf 927827290783072284) (lf 138551351550138) (lf 138551351550138)) (node (lf 7315693637) (lf 891789698409218060) (lf 7315693637) (lf 7315693637)) (node (lf 3252619) (lf 115455096930384) (lf 3252619) (lf 3252619))) (node (node (lf 221199) (lf 119857706958938) (lf 134148203675696) (lf 221199)) (node (lf 58829174300683) (lf 119858445107246) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584211023) (lf 14965735460) (lf 7584211023) (lf 7584211023)) (node (lf 3359035) (lf 801715503818473480) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 666609714423037964) (lf 1138823)) (node (lf 1318945) (lf 981863889643962384) (lf 111056043720752) (lf 1318945)) (node (lf 14832672909) (lf 138550948364346) (lf 14832672909) (lf 14832672909)) (node (lf 70926084186193) (lf 14967046180) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5033385995) (lf 3457393) (lf 801722100888240148) (lf 5033385995)) (node (lf 1071961176664260750) (lf 1080943082922999824) (lf 9002893916859104002108) (lf 1071961176664260750)) (node (lf 64327672045637) (lf 8855301948771138011194) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077753) (lf 129749620613168) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1543675923) (lf 13087506460) (lf 1062930883168501780) (lf 1543675923)) (node (lf 35737953558553) (lf 136347495596056) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 74773166424072) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 107764958167108) (lf 1007735) (lf 1007735))) (node (node (lf 12550643867) (lf 1135014320159031342) (lf 118758396264486) (lf 12550643867)) (node (lf 140750441922748) (lf 14362673238) (lf 140750441922748) (lf 140750441922748)) (node (lf 66528037642343) (lf 122605478903828) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375385) (lf 122609640210514) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 7231889365801174908940) (lf 4630618117)) (node (lf 319523) (lf 11275468816) (lf 1099008059235991600) (lf 319523)) (node (lf 100949364644900102929465358) (lf 14362001492) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 122606687027238) (lf 7852679219) (lf 7852679219))) (node (node (lf 1206980094371930122) (lf 3506557) (lf 801722104512135188) (lf 1206980094371930122)) (node (lf 133603213631667) (lf 10469212184) (lf 909834882237677636) (lf 133603213631667)) (node (lf 119311441649815) (lf 1080969471202164800) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615731) (lf 1004423675128807474) (lf 8389615731) (lf 8389615731))) (node (node (lf 15944596496403) (lf 100066833752118) (lf 14495907876) (lf 15944596496403)) (node (lf 94905178124558541550600218) (lf 92369446502428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 122610043125768) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 990900776048754758) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280084) (lf 107214866743354) (lf 882798990016839722) (lf 85837127663781805736280084)) (node (lf 11953940565910645915652) (lf 927847087629516864) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 1004411578487455764) (lf 16040960235) (lf 16040960235)) (node (lf 3522847) (lf 1062972122370768988) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764917767) (lf 3359067) (lf 990868890009927692) (lf 4764917767)) (node (lf 127005875364007) (lf 119856431841296) (lf 9003001997752602951730) (lf 127005875364007)) (node (lf 1513271053890756686) (lf 16912449632) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 66528306045013) (lf 860285396771553322) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5301985295) (lf 878301992559493136) (lf 846758099175309332) (lf 5301985295)) (node (lf 7852154917) (lf 12214255640) (lf 9002920943954426413126) (lf 7852154917)) (node (lf 67626072629275) (lf 117654187327572) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732084797) (lf 122610311200824) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10470203524) (lf 11678277678) (lf 129749620293668) (lf 10470203524)) (node (lf 4094124061) (lf 783712103512260636) (lf 4094124061) (lf 4094124061)) (node (lf 1990891) (lf 860278797688422412) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 118760812568650) (lf 8657838145) (lf 8657838145))) (node (node (lf 121508719730837) (lf 119859854393428) (lf 1062947375842476080) (lf 121508719730837)) (node (lf 127008023109831) (lf 1080981569588297814) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441600868458) (lf 1098983322371915796) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3506479) (lf 666607515399782408) (lf 3506479) (lf 3506479)))) (node (node (node (lf 92918464454791) (lf 3195235) (lf 801722100888141844) (lf 92918464454791)) (node (lf 837765199679471754) (lf 7896071233846752313360) (lf 118760543928376) (lf 837765199679471754)) (node (lf 102158438020456222074355730) (lf 95663954755630) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 122608700391472) (lf 8121147447) (lf 8121147447))) (node (node (lf 44531361882121) (lf 1597464) (lf 7748542319452104507412) (lf 44531361882121)) (node (lf 31339772796967) (lf 1080963973643681816) (lf 134154915053648) (lf 31339772796967)) (node (lf 68725718605853) (lf 1117012562409160794) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719037) (lf 891820491177246788) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10330320810210796666888) (lf 1597536) (lf 14496170020) (lf 10330320810210796666888)) (node (lf 138551351550108) (lf 963856087936303132) (lf 138551351550108) (lf 138551351550108)) (node (lf 6778560549) (lf 1004413776973873164) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 120959097602128) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614215221262) (lf 131952334995552) (lf 118759872757808) (lf 86441664369572614215221262)) (node (lf 12175328519691862294538) (lf 138550143057966) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194347) (lf 107758515421220) (lf 16175194347) (lf 16175194347)) (node (lf 3375425) (lf 1098953083654111240) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 118756383064072) (lf 90117)) (node (lf 1826977) (lf 138551552344160) (lf 891820483057057840) (lf 1826977)) (node (lf 14698504331) (lf 117659958689846) (lf 14698504331) (lf 14698504331)) (node (lf 16040943791) (lf 111063492804644) (lf 16040943791) (lf 16040943791))) (node (node (lf 11342520453) (lf 3228009) (lf 81369229459476) (lf 11342520453)) (node (lf 1433647) (lf 9298023783451228373008) (lf 134148203872312) (lf 1433647)) (node (lf 1089990970954113218) (lf 864791190456238134) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130791) (lf 111057050353712) (lf 16712130791) (lf 16712130791))) (node (node (lf 82209907429036952849072140) (lf 113254932701208) (lf 81370840432660) (lf 82209907429036952849072140)) (node (lf 93696104730989123407855638) (lf 1080969471201902616) (lf 9003002015344788996178) (lf 93696104730989123407855638)) (node (lf 12839492374438441861204) (lf 122606687084582) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104664395965) (lf 107757508788287) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269787) (lf 16644333688) (lf 990907372917112868) (lf 1269787)) (node (lf 1581247) (lf 963856088607408156) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 118756651819020) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 129755190755408) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3244363) (lf 9002677717688710758412) (lf 1597579)) (node (lf 2214797329) (lf 756690508969115664) (lf 129749620490288) (lf 2214797329)) (node (lf 129755929673868) (lf 12885688384) (lf 129755929673868) (lf 129755929673868)) (node (lf 111225898279995991998988336) (lf 6980100132) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13624254603) (lf 3375481) (lf 909808493555744788) (lf 13624254603)) (node (lf 62125695688721) (lf 9150548910053085855760) (lf 103361072988220) (lf 62125695688721)) (node (lf 12544308438262509879316) (lf 927847082797678656) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710259417144) (lf 1004406082942500914) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10134659219) (lf 107212853379100) (lf 93461709930532) (lf 10134659219)) (node (lf 8120639513) (lf 1080983764853276696) (lf 8120639513) (lf 8120639513)) (node (lf 1827023) (lf 891817738707189768) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 1098986074036666436) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111115) (lf 981891933365026870) (lf 882796791798988838) (lf 14698111115)) (node (lf 581699) (lf 16912810108) (lf 581699) (lf 581699)) (node (lf 1621361843598311524) (lf 122605479002132) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3522841) (lf 120960775348316) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000343173) (lf 3195219) (lf 891789696731316236) (lf 10000343173)) (node (lf 1466531) (lf 92368641097744) (lf 846774591849726002) (lf 1466531)) (node (lf 131405532717199) (lf 16912449620) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 1004413778718703654) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537246859) (lf 3441023) (lf 909808493555810324) (lf 10537246859)) (node (lf 1089971177395601554) (lf 85768349646872) (lf 107759119499332) (lf 1089971177395601554)) (node (lf 9076798002144061571222) (lf 1080977167783460942) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255135803) (lf 1098983324385181746) (lf 8255135803) (lf 8255135803))) (node (node (lf 46731190542357) (lf 113260973285454) (lf 97860293378084) (lf 46731190542357)) (node (lf 138001394393259) (lf 102265050841116) (lf 138001394393259) (lf 138001394393259)) (node (lf 942147) (lf 1062954524547579912) (lf 942147) (lf 942147)) (node (lf 9445859000902036996286) (lf 1062958370959122502) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914386186389) (lf 113255335444515) (lf 882798992432857130) (lf 103914386186389)) (node (lf 47834057990151) (lf 1135012670488936512) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943787) (lf 122605479264276) (lf 16040943787) (lf 16040943787)) (node (lf 3326245) (lf 134148204068959) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3244381) (lf 7453367388276404027404) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 6715398548333900709904) (lf 103359462211640) (lf 8486322024707295297670)) (node (lf 1728595) (lf 8855256906177794457646) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 105014769614890) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222795) (lf 107212048072720) (lf 9002857866071852417044) (lf 11745222795)) (node (lf 3825508373) (lf 14362001432) (lf 118760812445770) (lf 3825508373)) (node (lf 9224371956933029675210) (lf 1135026961187029076) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 134155384815672) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838675991) (lf 12886237248) (lf 1062952873400696868) (lf 5838675991)) (node (lf 68723839311901) (lf 9297996768450533867548) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 860285394758287372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018049) (lf 122609103339594) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414157133615939724) (lf 136352529055828) (lf 111055640920112) (lf 8117414157133615939724)) (node (lf 14564237449) (lf 1135039058768003184) (lf 14564237449) (lf 14564237449)) (node (lf 16980484331) (lf 122606955348004) (lf 16980484331) (lf 16980484331)) (node (lf 3326257) (lf 891787497707962376) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 1098953083654176776) (lf 155659)) (node (lf 1826971) (lf 702640708586242064) (lf 990899676335603760) (lf 1826971)) (node (lf 14832722117) (lf 136351656640566) (lf 14832722117) (lf 14832722117)) (node (lf 8855513644349823500462) (lf 12818448420) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1006739467) (lf 3195245) (lf 81370840072212) (lf 1006739467)) (node (lf 91277957943850287122137102) (lf 927820694518611984) (lf 14496366648) (lf 91277957943850287122137102)) (node (lf 8929206034056095482002) (lf 963870381587464246) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 14965932080) (lf 16577880247) (lf 16577880247))) (node (node (lf 720655664502898824) (lf 13087014936) (lf 8117513229723985657876) (lf 720655664502898824)) (node (lf 1107989974220161190) (lf 981897974504865816) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980353243) (lf 630578720997998600) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345000124) (lf 945863680263340100) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6107144219) (lf 878307492130979886) (lf 129756868476964) (lf 6107144219)) (node (lf 1581121) (lf 1134992876326617116) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 105012756545548) (lf 6912794663) (lf 6912794663)) (node (lf 3326221) (lf 134148203995216) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3408207) (lf 891789696731217932) (lf 1089541)) (node (lf 6509830161) (lf 7600761199080276983824) (lf 1098993765584617520) (lf 6509830161)) (node (lf 1695823) (lf 13825114190) (lf 1695823) (lf 1695823)) (node (lf 16175186156) (lf 134153237332004) (lf 16175186156) (lf 16175186156))) (node (node (lf 13624500363) (lf 3539321) (lf 990873288056373268) (lf 13624500363)) (node (lf 1369155862660497424) (lf 9298140877041540218896) (lf 118759873118268) (lf 1369155862660497424)) (node (lf 47834326425623) (lf 105559559405632) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315284696) (lf 1004411580500721714) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12013723795) (lf 107212853477404) (lf 3758489636) (lf 12013723795)) (node (lf 32439015923739) (lf 1117024657037197336) (lf 32439015923739) (lf 32439015923739)) (node (lf 12986944728738600452128) (lf 909801897895477256) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105567) (lf 909835982755938374) (lf 2105567) (lf 2105567))) (node (node (lf 51129505521677) (lf 1116999922186387510) (lf 118758396526630) (lf 51129505521677)) (node (lf 1630403) (lf 927841590071377974) (lf 1630403) (lf 1630403)) (node (lf 8255283307) (lf 81370236256276) (lf 8255283307) (lf 8255283307)) (node (lf 3490077) (lf 129756868477023) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 990868890009862156) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 95667175669776) (lf 9002902918560800620594) (lf 10847144912192639614982)) (node (lf 1071978770998050958) (lf 136353804124246) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 105014501376038) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246853) (lf 117660831105059) (lf 990873288056438804) (lf 10537246853)) (node (lf 3825623077) (lf 113260972589080) (lf 8117513256112264724548) (lf 3825623077)) (node (lf 16644776150) (lf 8855419053356566134862) (lf 16644776150) (lf 16644776150)) (node (lf 16980599003) (lf 107764957872184) (lf 16980599003) (lf 16980599003))) (node (node (lf 5704491029) (lf 119859855032410) (lf 1098976173398310948) (lf 5704491029)) (node (lf 9224227824150620029082) (lf 117658213859356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990885) (lf 1099000913752653832) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 1098987168514957382) (lf 8658067553) (lf 8658067553))) (node (node (lf 88521223348365) (lf 113260637192270) (lf 9003001993354556440618) (lf 88521223348365)) (node (lf 12027736546106338197510) (lf 1117005968560816206) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9224444023324234301610) (lf 990873288258060308) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309863) (lf 5460866824533992112136) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 8707745985290935238668) (lf 13356032135)) (node (lf 11342758024) (lf 9150368766067990708240) (lf 107757508788280) (lf 11342758024)) (node (lf 63228026216531) (lf 864786791604420654) (lf 63228026216531) (lf 63228026216531)) (node (lf 136355885498596) (lf 1004423674591936554) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 13892968591) (lf 107212048171024) (lf 972885281584218132) (lf 13892968591)) (node (lf 7852236837) (lf 16643981336) (lf 990910678834053194) (lf 7852236837)) (node (lf 9224371956382669815962) (lf 1117024657037197396) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245805) (lf 1004413780195098684) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429642899) (lf 1335380) (lf 118760409694244) (lf 14429642899)) (node (lf 139100906021021) (lf 864776896805077020) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258181) (lf 882782499154460684) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 1098989367538212938) (lf 3195139) (lf 3195139))) (node (node (lf 270359) (lf 117660831187030) (lf 120952453529648) (lf 270359)) (node (lf 14497120392) (lf 113261375242286) (lf 14497120392) (lf 14497120392)) (node (lf 16980484325) (lf 105015306240036) (lf 16980484325) (lf 16980484325)) (node (lf 3424567) (lf 990866690986508296) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 990910674404868104) (lf 1204357)) (node (lf 1564815) (lf 864770297587499024) (lf 945864778902454320) (lf 1564815)) (node (lf 14832722061) (lf 12483035194) (lf 14832722061) (lf 14832722061)) (node (lf 62129856913457) (lf 115455096930340) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2885804043) (lf 3285391) (lf 7231871355800711905300) (lf 2885804043)) (node (lf 131403384938639) (lf 963849490866536464) (lf 1098999263142838328) (lf 131403384938639)) (node (lf 64327135158341) (lf 9298140897932261146678) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 122610311200816) (lf 2039929) (lf 2039929))) (node (node (lf 87970662170760) (lf 10469269532) (lf 1062968269248233492) (lf 87970662170760)) (node (lf 4362543159) (lf 119852807913496) (lf 4362543159) (lf 4362543159)) (node (lf 138553297944732) (lf 1004393985495842824) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056891) (lf 990899676537126980) (lf 1056891) (lf 1056891))) (node (node (lf 85232590957988797898440714) (lf 981891932828155950) (lf 134148204068900) (lf 85232590957988797898440714)) (node (lf 96718788228421268288176160) (lf 12886278208) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16577781927) (lf 1062972117002059788) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 990907373118521426) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 7231871351402665394188) (lf 4630585349)) (node (lf 12953329809) (lf 702640713149677584) (lf 134154915053616) (lf 12953329809)) (node (lf 44535523106831) (lf 131955220676686) (lf 44535523106831) (lf 44535523106831)) (node (lf 1990771) (lf 122606686961702) (lf 1990771) (lf 1990771))) (node (node (lf 15944059559941) (lf 3375485) (lf 801722101290909716) (lf 15944059559941)) (node (lf 32439284424723) (lf 9298239956233342550032) (lf 891820483728162884) (lf 32439284424723)) (node (lf 12618104422856248573974) (lf 8855401031261475225664) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140754200477912) (lf 945860937054306354) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14161436819) (lf 1376323) (lf 111055640854564) (lf 14161436819)) (node (lf 94902964506261946789871642) (lf 837761900137103388) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 843877) (lf 122604673957896) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 1004418178912763974) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569869) (lf 963877535123947578) (lf 93463857463338) (lf 51131384569869)) (node (lf 1459221260487139394) (lf 1116992774421282870) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449960491) (lf 882810540257738772) (lf 7449960491) (lf 7449960491)) (node (lf 3440927) (lf 120953259155548) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 9002812825677532119052) (lf 2617319431)) (node (lf 100616656707719) (lf 113259361976336) (lf 118759202029618) (lf 100616656707719)) (node (lf 53331750412305) (lf 138553095848026) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867123) (lf 1099000915765919782) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301739535) (lf 9664225296) (lf 7231970434992514236436) (lf 5301739535)) (node (lf 4094058517) (lf 131952670539800) (lf 1098997069488488516) (lf 4094058517)) (node (lf 51133398278171) (lf 9150666037728258162766) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846250203) (lf 122609640030264) (lf 16846250203) (lf 16846250203))) (node (node (lf 10470203538) (lf 131952670957680) (lf 14495973412) (lf 10470203538)) (node (lf 4362575931) (lf 136349911810076) (lf 4362575931) (lf 4362575931)) (node (lf 1990887) (lf 105012755988492) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 122609103142986) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506840682637) (lf 1135020368882270286) (lf 97861903990832) (lf 121506840682637)) (node (lf 13893165191) (lf 131952670539860) (lf 13893165191) (lf 13893165191)) (node (lf 13429788193594314408036) (lf 1062954525352886292) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309867) (lf 9002641686692668473352) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 990910674673303564) (lf 9739988966106397196292)) (node (lf 10994736881380117200906) (lf 8855274904083629555728) (lf 107759119401016) (lf 10994736881380117200906)) (node (lf 102157552558725185994768402) (lf 9150449847353957941294) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147507) (lf 12818251824) (lf 8121147507) (lf 8121147507))) (node (node (lf 26939175854093) (lf 107212852920344) (lf 891794095449096212) (lf 26939175854093)) (node (lf 11363716799950563344404) (lf 1080959575597105176) (lf 120960775323728) (lf 11363716799950563344404)) (node (lf 53332555816989) (lf 1117010363385905238) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067049149) (lf 1062952873400983612) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 963870385950048390) (lf 786467) (lf 1098986069003108388) (lf 963870385950048390)) (node (lf 1135012671898730652) (lf 8043708243428550230044) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315693605) (lf 1004411577950584844) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 122609640030288) (lf 3285391) (lf 3285391))) (node (node (lf 778267) (lf 119859854442586) (lf 882808885621522480) (lf 778267)) (node (lf 12175328519692063694914) (lf 11677728814) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584210991) (lf 105015977410596) (lf 7584210991) (lf 7584210991)) (node (lf 3440955) (lf 74770549178376) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 6936642381429482881036) (lf 1204359)) (node (lf 2214830105) (lf 79171279847440) (lf 118760812396592) (lf 2214830105)) (node (lf 15906414733) (lf 113262583201856) (lf 15906414733) (lf 15906414733)) (node (lf 62129722499121) (lf 120959097602084) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5033517067) (lf 3482023) (lf 81367618945044) (lf 5033517067)) (node (lf 1071961176664227982) (lf 1116971880478834704) (lf 972886383780216892) (lf 1071961176664227982)) (node (lf 51132995510293) (lf 9298023806540972556346) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515496) (lf 129757338239024) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1812111379) (lf 878297595318222876) (lf 1098959680724336660) (lf 1812111379)) (node (lf 66524816023607) (lf 138546787287064) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 122604673695752) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 107759119622212) (lf 1007727) (lf 1007727))) (node (node (lf 14698127515) (lf 878304194132918326) (lf 1062940778772693030) (lf 14698127515)) (node (lf 1153027620231151776) (lf 14631108698) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66528037642341) (lf 860278798225293332) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408153) (lf 1062964968028889170) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3260753) (lf 801717702841729036) (lf 2483200005)) (node (lf 352291) (lf 783718703803252752) (lf 846774590507515954) (lf 352291)) (node (lf 100949364644900102929432590) (lf 14630469716) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255332435) (lf 860290894061338662) (lf 8255332435) (lf 8255332435))) (node (node (lf 1206980094170578948) (lf 3539325) (lf 9002812830075578630164) (lf 1206980094170578948)) (node (lf 133602945163411) (lf 783712100156669976) (lf 8117477227315245695044) (lf 133602945163411)) (node (lf 135804116164807) (lf 9150666030031676768320) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615723) (lf 105015306682418) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946329107) (lf 107214598897718) (lf 120952453464100) (lf 1946329107)) (node (lf 103916399648939) (lf 1080956280015552540) (lf 103916399648939) (lf 103916399648939)) (node (lf 843843) (lf 990866691188293640) (lf 843843) (lf 843843)) (node (lf 2023615) (lf 1004423676470984774) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280076) (lf 1080971125435793466) (lf 93463857528874) (lf 85837127663781805736280076)) (node (lf 1876165) (lf 105564391243840) (lf 1876165) (lf 1876165)) (node (lf 16846266603) (lf 909808494965243924) (lf 16846266603) (lf 16846266603)) (node (lf 3178789) (lf 1099000919389798492) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 76972793724940) (lf 4765048839)) (node (lf 6715398561535624495238) (lf 9664462864) (lf 1062947375842918450) (lf 6715398561535624495238)) (node (lf 1513262256791076880) (lf 136355548954736) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8121131109) (lf 105014769418282) (lf 8121131109) (lf 8121131109))) (node (node (lf 9731956875) (lf 878304191582781456) (lf 972880883537641492) (lf 9731956875)) (node (lf 7852154901) (lf 12482723864) (lf 1098987168514834502) (lf 7852154901)) (node (lf 104575551798932480008470554) (lf 1080981565829988436) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329366109) (lf 12818645048) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 13087653934) (lf 134148203675684) (lf 1237015)) (node (lf 8389107771) (lf 8855220867485170778140) (lf 8389107771) (lf 8389107771)) (node (lf 1925315) (lf 1004393985764278284) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 122610043666506) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719730829) (lf 6443139107) (lf 1098976173398310960) (lf 121508719730829)) (node (lf 8486466157489704943750) (lf 119858042503258) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441399517284) (lf 1099000914557960212) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522863) (lf 6936642379230459625480) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9731907719) (lf 3228003) (lf 81367618846740) (lf 9731907719)) (node (lf 1053944579064422562) (lf 8043645186436697161744) (lf 118760812396600) (lf 1053944579064422562)) (node (lf 133605361377491) (lf 1080959575597416494) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896983) (lf 108864469516336) (lf 7986896983) (lf 7986896983))) (node (node (lf 26940249612301) (lf 107214061027352) (lf 9002920916466635718676) (lf 26940249612301)) (node (lf 31339772698647) (lf 1116992771199516696) (lf 1098999263142838352) (lf 31339772698647)) (node (lf 68725987057749) (lf 1135026961187078234) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224653501) (lf 891820484734795844) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10330428900450345598996) (lf 16107044899) (lf 120952453726244) (lf 10330428900450345598996)) (node (lf 532543) (lf 981870486714220572) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 105012756348940) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 120952655151184) (lf 3178761) (lf 3178761))) (node (node (lf 1319067) (lf 131954482479200) (lf 990895278289027120) (lf 1319067)) (node (lf 99740291233317385788735498) (lf 102266795671606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 122608700391460) (lf 16175194343) (lf 16175194343)) (node (lf 3408193) (lf 801715504221143048) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 990866690986672136) (lf 286725)) (node (lf 1269911) (lf 1117024662070427760) (lf 107757508788272) (lf 1269911)) (node (lf 15772246155) (lf 119858981978166) (lf 15772246155) (lf 15772246155)) (node (lf 16040911055) (lf 111057050353700) (lf 16040911055) (lf 16040911055))) (node (node (lf 11342585993) (lf 3309929) (lf 945837291111481364) (lf 11342585993)) (node (lf 26941189349415) (lf 927820693713305616) (lf 118761349333048) (lf 26941189349415)) (node (lf 981902380672499858) (lf 8855301946572114755638) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130775) (lf 122609103093808) (lf 16712130775) (lf 16712130775))) (node (node (lf 82209907429036952849072136) (lf 113262784528408) (lf 1062930883168305172) (lf 82209907429036952849072136)) (node (lf 93696104730989123407757334) (lf 1116998268757737496) (lf 120960775422044) (lf 93696104730989123407757334)) (node (lf 12839366271999406669852) (lf 122608834625599) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139104127525053) (lf 107764957970500) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1946378259) (lf 16644595832) (lf 1098993765584617508) (lf 1946378259)) (node (lf 1564859) (lf 981870487116922908) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 122610043158540) (lf 7047274567) (lf 7047274567)) (node (lf 3195149) (lf 129749620613200) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3293515) (lf 76969035464716) (lf 1335443)) (node (lf 4362346521) (lf 85771570872336) (lf 134148203872304) (lf 4362346521)) (node (lf 129757137682572) (lf 131954281152576) (lf 129757137682572) (lf 129757137682572)) (node (lf 111225898279995991730552880) (lf 14966128676) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 11476787339) (lf 3424633) (lf 81369229557780) (lf 11476787339)) (node (lf 62126769446929) (lf 981863890047156240) (lf 1062952873400860732) (lf 62126769446929)) (node (lf 12544308438262509764628) (lf 8855365002464456196160) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13872528070710125199416) (lf 882810542271004722) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10403094675) (lf 963877533110681628) (lf 93463857414180) (lf 10403094675)) (node (lf 66524816023577) (lf 1135026961187029016) (lf 66524816023577) (lf 66524816023577)) (node (lf 70925010313297) (lf 891787499385962504) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105595) (lf 1098986069003329604) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 100066497658934) (lf 882796793409601574) (lf 14698373275)) (node (lf 614467) (lf 864786797241565230) (lf 614467) (lf 614467)) (node (lf 1621361844068098150) (lf 860285395295158292) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3244315) (lf 122610312216668) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221568645) (lf 3227987) (lf 909804095509233676) (lf 13221568645)) (node (lf 1315106069256880132) (lf 92368641196048) (lf 9002857882564526833714) (lf 1315106069256880132)) (node (lf 131405532684431) (lf 119861129461846) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 1004418176765280294) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321394720901) (lf 3473791) (lf 81369229623316) (lf 86321394720901)) (node (lf 1089973376418857106) (lf 1080949679992307736) (lf 1062957271447371844) (lf 1089973376418857106)) (node (lf 9076798002144061472918) (lf 1135020364117213262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114248065300118170422165562) (lf 1099000916571226162) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1677893637) (lf 113262785265742) (lf 846774590507466788) (lf 1677893637)) (node (lf 102816351084699) (lf 105563585773596) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 1062924286098661384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 1062972120894373958) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230805) (lf 113262784577614) (lf 8707746001783609655338) (lf 121506572230805)) (node (lf 56630687883271) (lf 113260972638286) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250187) (lf 945860935041040404) (lf 16846250187) (lf 16846250187)) (node (lf 3162407) (lf 134155384815720) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3277149) (lf 882782498147827724) (lf 11208351879)) (node (lf 1384614) (lf 6862972500923845558288) (lf 118759872757816) (lf 1384614)) (node (lf 50033618231379) (lf 7084387489496965791790) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863588) (lf 93464864358442) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892706443) (lf 963877532305375248) (lf 7305793440084505690132) (lf 13892706443)) (node (lf 7852204069) (lf 14630469656) (lf 1098989367538090058) (lf 7852204069)) (node (lf 8191345281055680184474) (lf 131948912312404) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 882810542942093372) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691175955) (lf 13087801408) (lf 1098981670956531748) (lf 3691175955)) (node (lf 8389107741) (lf 7600923335263932383260) (lf 8389107741) (lf 8389107741)) (node (lf 1876069) (lf 1004400582834143244) (lf 1876069) (lf 1876069)) (node (lf 17248952513) (lf 1062960569982378058) (lf 17248952513) (lf 17248952513))) (node (node (lf 8117414155484147122316) (lf 138551552344148) (lf 5369167920) (lf 8117414155484147122316)) (node (lf 14497136836) (lf 100067235512366) (lf 14497136836) (lf 14497136836)) (node (lf 139104396091621) (lf 12818186276) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162419) (lf 909801896485879816) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 9002902895471056437256) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 92368640606224) (lf 107759119401008) (lf 1237135)) (node (lf 15906463941) (lf 105565599039546) (lf 15906463941) (lf 15906463941)) (node (lf 1974385) (lf 6375997476) (lf 1974385) (lf 1974385))) (node (node (lf 1812045835) (lf 3244397) (lf 1062930883167944724) (lf 1812045835)) (node (lf 96218744414351) (lf 8855364976076177129488) (lf 129756868476984) (lf 96218744414351)) (node (lf 51132995625029) (lf 100062001266742) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 115455096930352) (lf 16577781975) (lf 16577781975))) (node (node (lf 720655664502898824) (lf 131954482479128) (lf 9002956945263654748180) (lf 720655664502898824)) (node (lf 1107989974220161174) (lf 113256140750872) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832853149) (lf 1004379691844468744) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513899808129212) (lf 1004418178778546244) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3959644179) (lf 927848737299611694) (lf 134154915053604) (lf 3959644179)) (node (lf 35738222010417) (lf 11678318638) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911047) (lf 76972794044428) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 134155384815696) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3440975) (lf 76971182948364) (lf 872488965)) (node (lf 6510092321) (lf 702640712344371216) (lf 120960775323696) (lf 6510092321)) (node (lf 44535523139655) (lf 117661569302606) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541484) (lf 134148203995172) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 81370840170516) (lf 7453250302387237781643)) (node (lf 1369155863667154960) (lf 1116971880478933008) (lf 1062968271932588092) (lf 1369155863667154960)) (node (lf 12618104422856248672326) (lf 1080969471202066496) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140754200477940) (lf 909832140035276850) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14161207443) (lf 1135014318951071772) (lf 103358119936036) (lf 14161207443)) (node (lf 67623924949035) (lf 1135039055815114776) (lf 67623924949035) (lf 67623924949035)) (node (lf 12987084341976450695200) (lf 1004413776705437704) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 1004413780866187334) (lf 2105535) (lf 2105535))) (node (node (lf 33537050976269) (lf 1135014320695902262) (lf 1062968270456193062) (lf 33537050976269)) (node (lf 1663171) (lf 100066833104950) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 122605479067668) (lf 7315742795) (lf 7315742795)) (node (lf 3522845) (lf 129757339123820) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3490133) (lf 76972793659404) (lf 1105927)) (node (lf 100617059377319) (lf 100065222246416) (lf 9002920932959310135346) (lf 100617059377319)) (node (lf 1071978770998018190) (lf 14630518874) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 122606687420454) (lf 16309182643) (lf 16309182643))) (node (node (lf 702640716170477700) (lf 107212047581200) (lf 81370840236052) (lf 702640716170477700)) (node (lf 3825623061) (lf 11274977304) (lf 9002956971651933814852) (lf 3825623061)) (node (lf 1794139) (lf 9298140911126400680014) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 122608700391480) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980732527781374738436) (lf 11275075619) (lf 103358120001572) (lf 83418980732527781374738436)) (node (lf 9224227824150619963546) (lf 119857237147676) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876163) (lf 860268902083624972) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 1099000917913403462) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914654638229) (lf 113262784675918) (lf 97860293378096) (lf 103914654638229)) (node (lf 12027736550504384708614) (lf 117659019165780) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 1004423673115541524) (lf 1941613) (lf 1941613)) (node (lf 3162411) (lf 630578717038575624) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3440993) (lf 118756651696140) (lf 1122313)) (node (lf 1384584) (lf 7084369458605781860368) (lf 945863679390810168) (lf 1384584)) (node (lf 50033618214931) (lf 7896071250339426730030) (lf 50033618214931) (lf 50033618214931)) (node (lf 138554908754148) (lf 122606955855914) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 7600842263877932630150) (lf 1080953530431176720) (lf 882786897804951572) (lf 7600842263877932630150)) (node (lf 7852236821) (lf 16912449560) (lf 1098997069891141706) (lf 7852236821)) (node (lf 1810525) (lf 1135039055815114836) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 1004418178241675324) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12282159239) (lf 1597524) (lf 990899676335603748) (lf 12282159239)) (node (lf 139101174472861) (lf 8855301932278463594524) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258149) (lf 1004410478438940684) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 1099000918181838922) (lf 3219847) (lf 3219847))) (node (node (lf 778273) (lf 1080981571400237142) (lf 6979780656) (lf 778273)) (node (lf 1663051) (lf 11677630510) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416036) (lf 122607492284452) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506487) (lf 74773770305544) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 666609713080860684) (lf 1335429)) (node (lf 1826959) (lf 927820693310210064) (lf 118760543928368) (lf 1826959)) (node (lf 15906463885) (lf 131953878499386) (lf 15906463885) (lf 15906463885)) (node (lf 62129722695761) (lf 122609640030244) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5033287691) (lf 3375473) (lf 765693303735009300) (lf 5033287691)) (node (lf 855780147877691534) (lf 981863889644453904) (lf 129749620686904) (lf 855780147877691534)) (node (lf 46734814781461) (lf 9150666024534118629430) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440393833) (lf 6980100144) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 87970662154376) (lf 10940022812) (lf 1098997066267262996) (lf 87970662154376)) (node (lf 3825655833) (lf 6443139096) (lf 3825655833) (lf 3825655833)) (node (lf 1826911) (lf 860280996443275272) (lf 1826911) (lf 1826911)) (node (lf 1056887) (lf 1004423676336767044) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 107214061436974) (lf 91263223595046) (lf 10537361555)) (node (lf 96718788228421268019740704) (lf 13825802318) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15503777959) (lf 1098955282677751820) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 1004423677276291154) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 747674509326467084) (lf 1409392645)) (node (lf 105563922071696) (lf 8855139796094808195088) (lf 1098999263142838320) (lf 105563922071696)) (node (lf 61028197556295) (lf 136353267253326) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255348851) (lf 860285396503117862) (lf 8255348851) (lf 8255348851))) (node (node (lf 9887580933094851559428) (lf 3391869) (lf 801722102901522452) (lf 9887580933094851559428)) (node (lf 92487031319406406267060242) (lf 9298275985030361579536) (lf 8117459212916736180292) (lf 92487031319406406267060242)) (node (lf 119311441748167) (lf 981890278326222912) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754200461528) (lf 1004418177570586674) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 7748434236364146507923) (lf 1597608) (lf 5369102372) (lf 7748434236364146507923)) (node (lf 94905178124558541550665770) (lf 864783497901375516) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876645) (lf 1004418174752014344) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 118760544133190) (lf 2056383) (lf 2056383))) (node (node (lf 85835946946058649289785356) (lf 981891933633462330) (lf 118758664699946) (lf 85835946946058649289785356)) (node (lf 1459221259480481796) (lf 864793394311331898) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255266891) (lf 882786897200971796) (lf 8255266891) (lf 8255266891)) (node (lf 3473695) (lf 122610311299164) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 76971183112204) (lf 4764803079)) (node (lf 127005875314855) (lf 9664364560) (lf 1062968271261499442) (lf 127005875314855)) (node (lf 62127843434513) (lf 16107044960) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867093) (lf 105014769352746) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301723147) (lf 13087408144) (lf 7305757411287486660628) (lf 5301723147)) (node (lf 7852236851) (lf 136350717116440) (lf 9003002007648207601732) (lf 7852236851)) (node (lf 67626072694859) (lf 9298239990318203011150) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846119099) (lf 14497079352) (lf 16846119099) (lf 16846119099))) (node (node (lf 10000416900) (lf 131954482937968) (lf 120952453529636) (lf 10000416900)) (node (lf 35738222026781) (lf 138548935098396) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892547) (lf 76972189581324) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 945866978798223434) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914386137229) (lf 117660831105108) (lf 118759201587248) (lf 103914386137229)) (node (lf 15503909063) (lf 138549740404820) (lf 15503909063) (lf 15503909063)) (node (lf 13429788193594314408036) (lf 1062930883168428052) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359023) (lf 666607514057605128) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1188959098322862084) (lf 3539297) (lf 118756651892748) (lf 1188959098322862084)) (node (lf 102816082649227) (lf 7600923328666862616592) (lf 1062957271447273528) (lf 102816082649227)) (node (lf 102158438002440724053245970) (lf 927837187193028654) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147495) (lf 107764957872176) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143082815497) (lf 13087604760) (lf 7748524305053594992660) (lf 18143082815497)) (node (lf 11363716799950965997588) (lf 864791188308672536) (lf 14496366672) (lf 11363716799950965997588)) (node (lf 68725718605909) (lf 1135024762163822678) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719085) (lf 1062972120223285308) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31337759285257) (lf 1335392) (lf 108857020432420) (lf 31337759285257)) (node (lf 1135012671898730652) (lf 927827291588378652) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564549) (lf 909832137485139980) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 14496292944) (lf 3293443) (lf 3293443))) (node (node (lf 188431) (lf 1080983770423492698) (lf 103359462211632) (lf 188431)) (node (lf 12175256455500754599946) (lf 131953073193006) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960495) (lf 122608163455012) (lf 7449960495) (lf 7449960495)) (node (lf 3522875) (lf 882780298319101960) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 7231790286609372577804) (lf 1597575)) (node (lf 2214830097) (lf 1080943082922508304) (lf 1098989367538040880) (lf 2214830097)) (node (lf 15906611341) (lf 12885590080) (lf 15906611341) (lf 15906611341)) (node (lf 70926084153393) (lf 120952655151140) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 9597722763) (lf 3506545) (lf 846758097833033748) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 1134986279256752144) (lf 972888582803505212) (lf 8781505959233624260750)) (node (lf 64327672045589) (lf 102261024522298) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445950943288) (lf 134148203995184) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3422724115) (lf 878301993364799516) (lf 9003074038853966594068) (lf 3422724115)) (node (lf 66524279136281) (lf 117654187327512) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 105012487716872) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 122608700686404) (lf 1007711) (lf 1007711))) (node (node (lf 12550627475) (lf 927848737836482614) (lf 118758396330022) (lf 12550627475)) (node (lf 140750441922720) (lf 1376352) (lf 140750441922720) (lf 140750441922720)) (node (lf 13282196226605860044900) (lf 1004393986301149204) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424537) (lf 1062972121699680338) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3293521) (lf 76969572433932) (lf 4630683653)) (node (lf 417827) (lf 819747500822282256) (lf 97861904039986) (lf 417827)) (node (lf 100949364644899552838074382) (lf 786516) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8255332403) (lf 1004406082137194534) (lf 8255332403) (lf 8255332403))) (node (node (lf 1206980094371930116) (lf 3359103) (lf 846758097833099284) (lf 1206980094371930116)) (node (lf 133603213598867) (lf 864776894657298456) (lf 9002920942854914785348) (lf 133603213598867)) (node (lf 118211661586583) (lf 963883575726997582) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 122607492726834) (lf 8389615707) (lf 8389615707))) (node (node (lf 5704425491) (lf 102265857007674) (lf 6979715108) (lf 5704425491)) (node (lf 103916399648923) (lf 1134999475544096796) (lf 103916399648923) (lf 103916399648923)) (node (lf 843811) (lf 1004423672310235144) (lf 843811) (lf 843811)) (node (lf 1958111) (lf 108858631249990) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663780156267462668) (lf 1135014320964337722) (lf 118758664765482) (lf 85837127663780156267462668)) (node (lf 1613957) (lf 105564391342144) (lf 1613957) (lf 1613957)) (node (lf 15906726091) (lf 1004413777510744084) (lf 15906726091) (lf 15906726091)) (node (lf 3195173) (lf 129749620686943) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 846753701128798220) (lf 9597689991)) (node (lf 8486322024707362447522) (lf 131951059927056) (lf 1098976173398753330) (lf 8486322024707362447522)) (node (lf 1513271052884099088) (lf 138554572243056) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8121131093) (lf 122606955462698) (lf 8121131093) (lf 8121131093))) (node (node (lf 9731956871) (lf 878307490117713936) (lf 8117414150532183326740) (lf 9731956871)) (node (lf 4094107685) (lf 12885426200) (lf 9002956972751445442630) (lf 4094107685)) (node (lf 104576584825608357357961242) (lf 1135024762163740756) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366077) (lf 14966128696) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677910035) (lf 12215148598) (lf 103359462211620) (lf 1677910035)) (node (lf 68723570860061) (lf 819740899725983772) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 860280996711710732) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 990902975072010314) (lf 17249050865) (lf 17249050865))) (node (node (lf 6936696433977169445004) (lf 10939531348) (lf 103358120001584) (lf 6936696433977169445004)) (node (lf 14564253893) (lf 131952670539872) (lf 14564253893) (lf 14564253893)) (node (lf 1639378441600868452) (lf 105014500835364) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3178801) (lf 9002677715489687502856) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11342520455) (lf 3309923) (lf 846758097832935444) (lf 11342520455)) (node (lf 1053937981793255562) (lf 864770299735310352) (lf 14496170040) (lf 1053937981793255562)) (node (lf 120410953375891) (lf 9150666020136072118318) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896951) (lf 108858027065392) (lf 7986896951) (lf 7986896951))) (node (node (lf 44533509398541) (lf 107214597963800) (lf 945837291111841812) (lf 44533509398541)) (node (lf 65424767508519) (lf 927843783054671896) (lf 129749620686928) (lf 65424767508519)) (node (lf 53332555767837) (lf 1117024657037197408) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224522429) (lf 1004411581708681284) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10330428896601853558792) (lf 16107462768) (lf 6979977252) (lf 10330428896601853558792)) (node (lf 516155) (lf 85768350105628) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 76972189941772) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 122610311200848) (lf 3211529) (lf 3211529))) (node (node (lf 1319063) (lf 136350381572192) (lf 103361072824368) (lf 1319063)) (node (lf 14698537163) (lf 105565330604086) (lf 14698537163) (lf 14698537163)) (node (lf 16175194319) (lf 108864469516324) (lf 16175194319) (lf 16175194319)) (node (lf 3440961) (lf 9002812823478508863496) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 74773770469384) (lf 548869)) (node (lf 1269903) (lf 1135039060579942512) (lf 945863679390810160) (lf 1269903)) (node (lf 129207314800843) (lf 12214599734) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 122609103093796) (lf 16040911023) (lf 16040911023))) (node (node (lf 756683911430455428) (lf 3342697) (lf 118757188206612) (lf 756683911430455428)) (node (lf 61026184060967) (lf 7896134284241535614992) (lf 1098993765584617528) (lf 61026184060967)) (node (lf 1089988771729391762) (lf 9150449851752004452406) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130743) (lf 12818448432) (lf 16712130743) (lf 16712130743))) (node (node (lf 79724190736521) (lf 119859854393368) (lf 1098959680724140052) (lf 79724190736521)) (node (lf 135801968418983) (lf 113255335444504) (lf 1098999269853921372) (lf 135801968418983)) (node (lf 12839492374438441861148) (lf 122609103093823) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513900345131228) (lf 107758515519556) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1946378251) (lf 16913031292) (lf 120960775323684) (lf 1946378251)) (node (lf 1564855) (lf 9298140883638609985564) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 990868890211549196) (lf 7047274535) (lf 7047274535)) (node (lf 3244301) (lf 129757338239056) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3342667) (lf 76969572335628) (lf 1597587)) (node (lf 6509830169) (lf 6420169578360718196752) (lf 118761349333040) (lf 6509830169)) (node (lf 1062970471896088716) (lf 136352327729216) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 140753663541484) (lf 129755190755364) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476885643) (lf 3449251) (lf 945837291111579668) (lf 11476885643)) (node (lf 1369129474381430800) (lf 8855419019271705673744) (lf 9002956967253887303740) (lf 1369129474381430800)) (node (lf 1761367) (lf 9298086860234290741312) (lf 1761367) (lf 1761367)) (node (lf 136905775554777) (lf 882803389875388466) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12013707411) (lf 981891931620196380) (lf 118758664650788) (lf 12013707411)) (node (lf 1531963) (lf 131948912312344) (lf 1531963) (lf 1531963)) (node (lf 53332555735073) (lf 1004411577682149384) (lf 53332555735073) (lf 53332555735073)) (node (lf 2105591) (lf 1099000917779185732) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 107214598307894) (lf 8707745999584586399782) (lf 1286173)) (node (lf 680003) (lf 1080959579355742254) (lf 680003) (lf 680003)) (node (lf 1621361844068098148) (lf 1004400583371014164) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3375389) (lf 14496366687) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3277139) (lf 76971183046668) (lf 10000375941)) (node (lf 1368103) (lf 1080956279210246160) (lf 972885283597484082) (lf 1368103)) (node (lf 1071978770998051014) (lf 14362083414) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662515) (lf 122610043371558) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940485) (lf 3506559) (lf 945837291111645204) (lf 9731940485)) (node (lf 8929061901273685835922) (lf 1376280) (lf 1098986069003206724) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 963883576398102606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 105015977410616) (lf 16980599027) (lf 16980599027))) (node (node (lf 46730922074117) (lf 13087604820) (lf 97861903990820) (lf 46730922074117)) (node (lf 7010609527555859234970) (lf 113260167282716) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892581) (lf 1062972116733624328) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 1098987168514752575) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386186381) (lf 963883583041880142) (lf 118758664962090) (lf 103914386186381)) (node (lf 12027736550504854511682) (lf 113260972736590) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250155) (lf 1004418175557320724) (lf 16846250155) (lf 16846250155)) (node (lf 3211559) (lf 1099008059235991647) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 972885281047347212) (lf 13355835527)) (node (lf 11342758024) (lf 7084333429808762830864) (lf 1098981670956531768) (lf 11342758024)) (node (lf 63227757764691) (lf 8855274920576303972398) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135043461982863588) (lf 118758665084970) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745222791) (lf 981891930814890000) (lf 882786896194338836) (lf 11745222791)) (node (lf 7852204053) (lf 786456) (lf 8117513259410799607882) (lf 7852204053)) (node (lf 9224371956933029675162) (lf 136347495694420) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 882808887433527356) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838921751) (lf 13825761358) (lf 107757508788260) (lf 5838921751)) (node (lf 106115557187741) (lf 864776895999770652) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315726437) (lf 122604942196748) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 1062972121162809418) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615890572) (lf 981902379597906006) (lf 115454224302128) (lf 8117414157133615890572)) (node (lf 13289160840) (lf 102266258800686) (lf 13289160840) (lf 13289160840)) (node (lf 16175177957) (lf 6375735332) (lf 16175177957) (lf 16175177957)) (node (lf 3424565) (lf 74772159692808) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 9002920909869565952008) (lf 1106053)) (node (lf 1564823) (lf 9663873040) (lf 1062957271447273520) (lf 1564823)) (node (lf 13624713357) (lf 12482936890) (lf 13624713357) (lf 13624713357)) (node (lf 62129856946225) (lf 14965932068) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2885787659) (lf 3309933) (lf 1098959680723779604) (lf 2885787659)) (node (lf 131403384971431) (lf 9150512881256066826256) (lf 134154915053624) (lf 131403384971431)) (node (lf 64327672045651) (lf 963870382258569270) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 122609640030256) (lf 16577781943) (lf 16577781943))) (node (node (lf 79724123619464) (lf 138551552344088) (lf 990910675210174484) (lf 79724123619464)) (node (lf 1107989974220062870) (lf 1080977167783411736) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 139103053766813) (lf 1004384089891045384) (lf 139103053766813) (lf 139103053766813)) (node (lf 9335178535360133824700) (lf 118760409915460) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6107127819) (lf 107214061338670) (lf 1098999263142838308) (lf 6107127819)) (node (lf 70922862534705) (lf 12215189558) (lf 70922862534705) (lf 70922862534705)) (node (lf 16040911015) (lf 122604942589964) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 118761349439570) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 118756651335692) (lf 1409359877)) (node (lf 10805813393) (lf 7895909104260166680592) (lf 14496366640) (lf 10805813393)) (node (lf 61028331806795) (lf 119860592590926) (lf 61028331806795) (lf 61028331806795)) (node (lf 17181843694) (lf 134155384815652) (lf 17181843694) (lf 17181843694))) (node (node (lf 1155085) (lf 3219847) (lf 1062930883168043028) (lf 1155085)) (node (lf 1466419) (lf 1134986279256850448) (lf 9003002003250161090620) (lf 1466419)) (node (lf 12617996332616565440534) (lf 1116998268757901376) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153058410315284696) (lf 105015306485810) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12013756563) (lf 1376291) (lf 107756703318052) (lf 12013756563)) (node (lf 67623924949019) (lf 11275567132) (lf 67623924949019) (lf 67623924949019)) (node (lf 106390194929471084095471648) (lf 105012487913480) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 108864469598278) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 927848738104918074) (lf 1098997067475222566) (lf 51129237020685)) (node (lf 1728707) (lf 100066833203254) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 860290892853379092) (lf 7315742763) (lf 7315742763)) (node (lf 3359007) (lf 134154915053663) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 1062926485121531916) (lf 1006706695)) (node (lf 96218610196615) (lf 102264245534736) (lf 118759201833010) (lf 96218610196615)) (node (lf 8781650092016033906830) (lf 131956025983066) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 1062972118746890278) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 878287698908119056) (lf 1062930883168108564) (lf 1171471)) (node (lf 7852204083) (lf 117659019165720) (lf 990910678431400004) (lf 7852204083)) (node (lf 51133398278219) (lf 1117005965339394126) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 122608834625592) (lf 16846315739) (lf 16846315739))) (node (node (lf 85771907383428) (lf 11275075651) (lf 107756703383588) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 10469769244) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 666609717040283660) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 111063492853834) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682645) (lf 1080977171206242382) (lf 846774590507466800) (lf 121506840682645)) (node (lf 14430101703) (lf 119858042454100) (lf 14430101703) (lf 14430101703)) (node (lf 68727060930667) (lf 81370840555540) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195179) (lf 630578717843881992) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13745036271623) (lf 3473761) (lf 990868890010124300) (lf 13745036271623)) (node (lf 1400875) (lf 8855256889685120040976) (lf 118760409694264) (lf 1400875)) (node (lf 63228026183699) (lf 8043645202929371578414) (lf 63228026183699) (lf 63228026183699)) (node (lf 138555110105316) (lf 1062972119015325738) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1187857) (lf 1080971122617221136) (lf 8707745989688981749780) (lf 1187857)) (node (lf 7852040213) (lf 864786790262095896) (lf 9003002010946742485066) (lf 7852040213)) (node (lf 53332555817045) (lf 981902372954128470) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245757) (lf 1004423675799896124) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429642887) (lf 14362894422) (lf 107759119400996) (lf 14429642887)) (node (lf 105565801365660) (lf 9298023790048298139676) (lf 105565801365660) (lf 105565801365660)) (node (lf 7852630117) (lf 891817738975625228) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 115461539381328) (lf 3227907) (lf 3227907))) (node (node (lf 221207) (lf 1135024766928781398) (lf 129749620293680) (lf 221207)) (node (lf 50033081278475) (lf 117659421818926) (lf 50033081278475) (lf 50033081278475)) (node (lf 1957999) (lf 12818251812) (lf 1957999) (lf 1957999)) (node (lf 3522871) (lf 1098953083654012936) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 666609713886167052) (lf 1597573)) (node (lf 8191210140627507527822) (lf 79170474541072) (lf 1098987168514752560) (lf 8191210140627507527822)) (node (lf 15906611397) (lf 136351925076026) (lf 15906611397) (lf 15906611397)) (node (lf 62129722695729) (lf 14496292900) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2885902347) (lf 3441009) (lf 765693304271880212) (lf 2885902347)) (node (lf 1071961176664260774) (lf 79171280338960) (lf 972885284268572732) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 864793388674187322) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926621122665) (lf 129755190755376) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1204243) (lf 10469531676) (lf 9003001981259928535060) (lf 1204243)) (node (lf 8120639543) (lf 131948912214040) (lf 8120639543) (lf 8120639543)) (node (lf 794719) (lf 105012487651336) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 107759119401023) (lf 1056863) (lf 1056863))) (node (node (lf 10537361547) (lf 1080971124630487086) (lf 91264834207782) (lf 10537361547)) (node (lf 106115624304800) (lf 1376340) (lf 106115624304800) (lf 106115624304800)) (node (lf 1108016365720617126) (lf 105013292859412) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326229) (lf 115455701016658) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 972868788372684812) (lf 2483134469)) (node (lf 303139) (lf 9150287701274697891856) (lf 129749620686896) (lf 303139)) (node (lf 100949364644900102929465414) (lf 138552290541646) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852679251) (lf 1004400584578973734) (lf 7852679251) (lf 7852679251))) (node (node (lf 1206973497100812292) (lf 3416479) (lf 972875385979420692) (lf 1206973497100812292)) (node (lf 102816619585683) (lf 92369445945368) (lf 9002902928456405270596) (lf 102816619585683)) (node (lf 119311441748119) (lf 8855419045659984740416) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 990896933328093234) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 107214062026798) (lf 115454224236580) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 92369446404124) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 118756383383560) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 122610043633734) (lf 2023663) (lf 2023663))) (node (node (lf 85837127537679366701088780) (lf 102265520914490) (lf 801734197529428010) (lf 85837127537679366701088780)) (node (lf 11953940565910645915652) (lf 102265856360506) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 1004410478975811604) (lf 7181262891) (lf 7181262891)) (node (lf 3490079) (lf 1062970465587028060) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3539287) (lf 118756651499532) (lf 4764852231)) (node (lf 100617059360903) (lf 117657408552976) (lf 1098997068280528946) (lf 100617059360903)) (node (lf 62128917192721) (lf 16643981408) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389599349) (lf 122606955397162) (lf 8389599349) (lf 8389599349))) (node (node (lf 5301723143) (lf 878297594512916496) (lf 7453331363877431509012) (lf 5301723143)) (node (lf 3422855189) (lf 11677319192) (lf 1062957271447568452) (lf 3422855189)) (node (lf 50033349713947) (lf 981902372551442516) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072701) (lf 14967046200) (lf 2072701) (lf 2072701))) (node (node (lf 85771907383428) (lf 138551552704636) (lf 6979780644) (lf 85771907383428)) (node (lf 68723839311931) (lf 7084333436405832597532) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892515) (lf 122604942032908) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 1004418179181199434) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506572181645) (lf 119852807913507) (lf 97863514603568) (lf 121506572181645)) (node (lf 14430036103) (lf 117659019247702) (lf 14430036103) (lf 14430036103)) (node (lf 1639371844329750628) (lf 1062972117538930708) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3457327) (lf 666607514862911496) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1188963496369373188) (lf 3162467) (lf 81367081975828) (lf 1188963496369373188)) (node (lf 129205167055019) (lf 864770298930003984) (lf 1098986069003108408) (lf 129205167055019)) (node (lf 102158438020455122562727954) (lf 8855364992568851546158) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 107758515421232) (lf 8121147479) (lf 8121147479))) (node (node (lf 26939175837705) (lf 1335320) (lf 9002902902068126203924) (lf 26939175837705)) (node (lf 1499191) (lf 100062001020952) (lf 129756868477008) (lf 1499191)) (node (lf 51133398294557) (lf 1080983764853325914) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719069) (lf 1099000917242314812) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 84626873552489231146975240) (lf 786499) (lf 990900775847247908) (lf 84626873552489231146975240)) (node (lf 138551150198940) (lf 8855364982673246896156) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564517) (lf 909804096918732812) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 14967046224) (lf 3318163) (lf 3318163))) (node (node (lf 778263) (lf 1135026965952036954) (lf 945859281344233520) (lf 778263)) (node (lf 12175328513094792527882) (lf 136351119769646) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449731119) (lf 107764957872164) (lf 7449731119) (lf 7449731119)) (node (lf 3350935) (lf 1062924286098276360) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3162443) (lf 666609716033650700) (lf 1204363)) (node (lf 4362346525) (lf 1116971880478343184) (lf 14496170032) (lf 4362346525)) (node (lf 129757137682628) (lf 117660629778496) (lf 129757137682628) (lf 129757137682628)) (node (lf 62129454063665) (lf 122610311200804) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403029131) (lf 3539313) (lf 882786895388868628) (lf 10403029131)) (node (lf 35737416622097) (lf 963849491537641488) (lf 118759872921660) (lf 35737416622097)) (node (lf 64327135043605) (lf 963872581281824826) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259515448) (lf 122607492333618) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570207763) (lf 878304192388087836) (lf 91262686642212) (lf 5570207763)) (node (lf 4362543129) (lf 1080981565829988376) (lf 4362543129) (lf 4362543129)) (node (lf 1827035) (lf 122604673761288) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 1062957271447494724) (lf 974959) (lf 974959))) (node (node (lf 14698111123) (lf 107214598209590) (lf 91266444886054) (lf 14698111123)) (node (lf 1597507) (lf 16107503728) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 765693306889125908) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473689) (lf 1098993770618060882) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630814725) (lf 3342673) (lf 846753699786522636) (lf 4630814725)) (node (lf 1368227) (lf 864783497096069136) (lf 118759201636402) (lf 1368227)) (node (lf 131405532717255) (lf 16107044948) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 1004410480183771174) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720907) (lf 3383707) (lf 882786895388934164) (lf 86321394720907)) (node (lf 837769598262853778) (lf 927827290380009496) (lf 118760409792580) (lf 837769598262853778)) (node (lf 9076798002144061571270) (lf 981897974504915022) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615675) (lf 1062954527366152242) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944596496389) (lf 105564391891008) (lf 129749620228132) (lf 15944596496389)) (node (lf 138001394393267) (lf 95667980976156) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 74773770788872) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 122608834904134) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736230924) (lf 105564055797824) (lf 7453367404769078444074) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 1080969474960392256) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 105013293219860) (lf 15906726059) (lf 15906726059)) (node (lf 3227941) (lf 129757338239080) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134560903) (lf 3539291) (lf 972880883000770572) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 136349106503696) (lf 9003074055346641010738) (lf 8486285992611741450374)) (node (lf 12396716473473078771728) (lf 138555109113976) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8389566549) (lf 882798991828877354) (lf 8389566549) (lf 8389566549))) (node (node (lf 11745239183) (lf 927831143100301328) (lf 846758100785922068) (lf 11745239183)) (node (lf 4094107669) (lf 13825064984) (lf 9003002008747719229510) (lf 4094107669)) (node (lf 104576584825608357357895706) (lf 119853210615892) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 129757338239032) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1677910023) (lf 13087719478) (lf 118759872757796) (lf 1677910023)) (node (lf 4362575901) (lf 7084387479601361141788) (lf 4362575901) (lf 4362575901)) (node (lf 1990851) (lf 105012756086796) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 1004423676739420234) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117288054694580748428) (lf 13087014996) (lf 107756703383600) (lf 8117288054694580748428)) (node (lf 13356277897) (lf 138549740404832) (lf 13356277897) (lf 13356277897)) (node (lf 139104396091627) (lf 122606686879780) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211569) (lf 74770012209160) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92918464454789) (lf 3178857) (lf 882786895388770324) (lf 92918464454789)) (node (lf 1053944578863022218) (lf 8855301925681393827856) (lf 6979977272) (lf 1053944578863022218)) (node (lf 133605092909203) (lf 837769591886659638) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 122608834625584) (lf 7986667575) (lf 7986667575))) (node (node (lf 44533509398537) (lf 107214866432024) (lf 118757188567060) (lf 44533509398537)) (node (lf 30239992635415) (lf 105558753935384) (lf 990910679370924114) (lf 30239992635415)) (node (lf 68725987057693) (lf 1135039055815114848) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527069) (lf 909834883244310596) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10330428900450345598984) (lf 16107044931) (lf 129749620490276) (lf 10330428900450345598984)) (node (lf 516151) (lf 1080949679992766492) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 945832893937762316) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 6980100176) (lf 3293449) (lf 3293449))) (node (node (lf 1319055) (lf 136352529055840) (lf 1062952873400696880) (lf 1319055)) (node (lf 15772278987) (lf 113261912113206) (lf 15772278987) (lf 15772278987)) (node (lf 16175194287) (lf 108858027065380) (lf 16175194287) (lf 16175194287)) (node (lf 3473729) (lf 882780298319167496) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p35226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14bc0db938d90d64e2e45b87a8a7131b243638562a70f08cc06f8112a70b1704305425f847e097a5d4c23f17510e761c1876307394e0e1c1839ca7031b2c287870ca6ff062c26f533d8a4603ac99e444b87560a6c225806b07b54df628b822d26d614bc9bdc80110e321cc438536b845a0e529b4c047267e00a29adc6c303220cda9acc5f90e854a1628f83850daa1d0a93dc64d02660b0a932c6410ac6079e341866a83cb07940fd81e68f9b15143e685da9daf162c02d83cc911b49043bec0750f7a1dc6457877c8bab17fc316402180424a2a2a1c12726f10086010900322a64a142a1927b0aca49942be928d0b5a49043df8771111a3b5c9ac85d49daf00848019153250a1594932857d251a49043df87710f0e150c93d9369251e1b6c9448ed701224d6c05b5265a2a64da4947854f0a9649bc9b582ef05d60b648649265247e049c162833b237a4d5c82b9379808e07540a7536b8042400c93792850a8649ec1d2856526d51ad636687428d631ad439386b0a50b00c48a94543a6d24a3c2b2854307424a129aac75d0e0d150e9b4928f0aca150c942d26f0afa454c946840b251249f436d8615248217643bbd36f0f7d150e2a1880f0eee1f041d89369251e153c2a591530b02105417782eb05b2415c8649265247e4d5c09382c5067646f23b4c84f117e1e622a1c565076914fe36d85da848b00b407c80b6804309149aa926f0afa454c9468021048a4d54937857d251a4da494787690c6e4a142a1853f0112007c2b2854d0a96122493e84cd0c2a0fe499385d6a6ef204c403535587624da49aa85808ed31da494693558aca4da494782450afa49bc9aa880f0eee1f048a9937724811da68a985cd26d2159411b85810ed20e942d683df24fa49e430a85850bae4d9e2a287cd911222b443b4769848a008693d80a320ae00dc01087cd0ed21eec9b34021848a49ec05591bd0b5e17349b48581046e0224139832700414dd630b85d69daf106482b4ed58c2a16b42eb4245a2a64da4947824500860bbc8644245a2a609149b4928f0a9e153401482ef05b24324093923e8f8f16bc2eb43418c2e1682122c24526ea49942a785491daa3b5c8a9803720ae1f1c8de834104fd1f1e1228061233a4ddc946823900c649e42c2804d23d20a143e38846a6ef15f48a9803f24dd4dd69b4928f05d6454a3e2c0cd0382072c10b42458f8a09148a9434180be0174007936d0682085a9b9c3b50bb64dc6405936f914222329b6c1d102120332122c061233a08e42b282448f8b013403192790f761da43e28061233a08e42c2824926da46f414291e8a6db018c93c858500c246743dd87690f8a013411c82490506153c2a4827ca6d315942bf915324de0e8401f936926d71f043bb880f07694da68a9857f24de00fc9b3535fa6be1f329b3c56524814d968a9936385b24a3a9b0c69102e20c3240fc81f26bf22b4403535da0064d6e07b91e88043152c010801f0afe4a3c8a982d9058a48fa9acc61723d14d5e01c823b0af209129aac3a126a6432400f801107660ed424c80392512415c0eb8150a6a715d401e849f07714d46348817109854d3e11081f90a5a1ebc45f8868a69b137c0fc885b116e1ec29a5c1630cee05fc35193498f4221cc45453478bfa18b29a2c5ff05354d0e1bf81610cf20c1435187e9117e228a0acc6cb09cd054e0ac801302a5177605080cc8bb3177429a85d88c634cfc0a7462b8c561ca431853418b5a176a99fc1250246085a99ec60908954cee1c482988e23148c304844e8e1f1c3c3928710a62f090c98b532b800e000c99553398a46112a40dc86710354cde456881e90271da44095335800a00042c38248a667204c456887ea66322b43e6532f902a2082423c005000616bc13847738ee6211a996c007000222062c283ca8edb1db444048158eda2052995c5ad07ed209641287d2a653176c993c81f115a2222992c7490c491f1e3e38248852b0e2414a48258eee20923e3c7c7115e1f3a991c8ad0f894c863a587550ba54c7e2c385a2a63b04a40ab531b90de4c6644d8790a0b305ac0b78028990f05b40b4802887370e0c1cd4bc18d96066c2734ba980d60982582c51f07fa112a337c36704620e6a1c9c37b072501fe09382c280f301e403f80288cd319bc2a5866895f72bec190831317652bee5e0831717512bd657d8b0506460c5c57a4b0595f6321c18a8b0495f70c84189831f15f5304682c83531822304c2778c0ea0b3307461084ef1845401682c80f720094a5630f861b25294c5e093864705854c560fe820503c54c4e11f801d0aaa098a922c1ff040e078a920c2370489262e11f85530572098a16ac2d513164902921d31324860b2416e9146a487490c165915c9317262c8b282cb24890b5616a82e105920b748a55311a62a0b8416e914093831cb439281990695262e16782e52289237695889c111ba0a8c4c552b1a622265c14f88eea4834ac416ad24105aa0bac8a15241a2b60b449204a6585420a945325315a2560bac8f852b1a29a48ec16c9266a3fb4ac430d861523f94ac68ff861f2561496e98a91d90c3e496a98ac61b0c2a475a989d23d22a20b44931531185420a9446b530f80ca01a410b4a6b85420a94535530d808e055a7e5d30d1f9600b401890149f974c347ea80371f954c36017803500763f32985c22d0721) (ReplayFast.packedGroup 6 0x1e56402879483f321cc0fc484d90e621323d5c8730f5520c643988308fef21cc42e479390e61e4a3d0c8730f4100363fb800c8fc71fdc3f147c38fee1f0a3c5c7f70f151e063fb87808eeb219c3ba483d90ce20f23c4c8670f11226644d8898905f226c41747d791361f5a425c8a710951f9e45387e690a7229c4294893916e22d242dc8b710b5212645b884890ef22fc43b4779917e1de242cc8bf10b1213e45f884e905322fc41447f1917e1fc23f4c8bf0fd1219644988648d8b228436241939142064a431c8a110c520e645088389047228441147e191421f823c3c8a10f0d20de45788368fbf22bc3ef47b7915a1eda3b3c8ad0ecd210645688408e47231439148b191921c8a43ec8c10e4521ee463872290f3230c3914877917a1c8a362c8b10d89151643d85448f7321e42a247b790ee15123dac87d0a8907e63db81f88f671ed40fc47af8f7207e23d2c7b303f11de63d781f883271e940c9400d8ef200323bac77500191dbe3b7800c8ed71dac00647678ece00323d4c2210a2e14bc43588b70f5206240dc88b50d7e1b9443488bf0fe20b6c19b433386fa0cca19bc37d066d0ce61be833889bb146426e44ad8a3612b2258c51b096112be28d84ae8967146c259443d8a3a10f221bc51d086d10ee28e843a87eb0e941fa43f9874a0fe21f9c3a507e511de1d38476a84f145c29645298a2e14a2295c5170a5547ee11691faa7fb0e149fe41598a3e05629efc23f27bd4fae12093eaa1130e1484453d181924f429f4c3af27d14e9611593a4a6d71d649b553b38b6e4eca9d6c2332759122e326848aa6a70e849a9535b86fa4d6a76bc3a31dad4d161c493449783143c5e0429787120a5a14ec3890539113e291844e84f3090413c427d848209f213dc24104f5138e28f84e288130eb4204407f848601fa224c5230891111e2918446889b148c226430b870e0c2a187c387061d0c461c3831089070ebc241434f870a0d3a1a4c38506910d1e1c2834684c308fc130425d847e0972131c23f04c509fe120827e857f090c15f42c384860b0a242c3af0909096e11f825a898f148426344c58a421312261c52109850c261c38308861b0e1c186466f870a19ba163c243058d0b0612182c0858b090c162428184820a021edc3ab07b512261d78488897f148425f44c18a4213021ccc38307310e5e1c1839689d7147c27544e78a3e139a272c51f09c913a628f84e8a8230eaca0853dd875e4f729e5c24127954eae11893aaa6a314849a8527b848649ea9b0c38726c150962ff862ea847044c032825ea84305eca0fc86d0f3b229c3ce429984b609842c782988f631ec40fc541d8aa6199aa0dc04b029d215643988548fd7229c3f5541984620e6aa0bc06501ce097aa0ac5930d59504e2ef85e50ac50a4e3a18293042d5046035859507b5039e07380e30051503e9c68cb6876f0e841db51fb8a2e1d64296504ba15647ec0d6904aa81b4fec31352c9a592125c24990eaa593442424f92c8890f0ebc243540b8712037c9a254098ea2146c9ff846510b2216c45f88b710d2214429681eb0961501e3a884fd196e5016110940390ea06e43d6c8050f594fbe11693eea80328e41528b9ea7ff0644361846509b94ff63668348a10b42148b4907f092245b2298c5170a614fee2fd85f90ac54fe643688a5914e229265bc517044213f42964cb3995a32cc2328cb6a7ef01840218086a7eb445c96a849526054fce393872f0e0d121e3268486a54f376c7d084951e4d4a6687192a7092a4a629f8d2112162125491544878266121a9f7c5170eb214b49bd8392a7db062c23284daa7d70eb42e4856286970e141a553e9825212229f3c017003a021a9f2d3db27bd4f8e00d8086a7c3148426553df80c209829eec51f0a42120a9edc5930b1e1d0a639c2a318e54f661d78129090d4226366834aa10b4f64842848d21114f6624d849523054d663ae9358a7af0ebc24353d58b0a01542d18077243b22143bfc8670efd485e90b921d085a489295bd2b7257a10b496353d381a20a2a9e8c22f06d614449e6434d870a0d329e7c3850d9a0d329e6c19903c54f2e2e480ab04fd4f263a386570dc90a6e1c4829aa78f0e0c1188396a78b15ac2d153c38c0e180c2b153c18476023c13953bf8ad60eda9ded3bd1fe603e481e53bd81fa03fc7e853bb8e5e1c9435947498e921b929dcc3850c86191c1a753b780720ee29dac3850c86191c1a453b38476026c13943b98ae20ee29afc5710b5e0e8411d808f007209cc9af83b8901f219c40753b18af61c043334ba98e0619a23eac8110f2f1fdc3cb47d18b2a2ea23c8c14b037119f622b822b0eaa145c2f9838101a20c9c434886f117e226c3d787d5117a1e4444c93af0516040c08286230c4a09bc2c38053011e00b42d7856704e61f4c3e8886711421dd443d87c9001a151412581650cfa07e439181830d6e0d329d7c5f307020a8c0688288a75b037c08853ab86da4ea63af839aa74f1d341c853a58a2e1d5422b852ea74708cc1cd53a1874215c41da539f811e09129ced3310f754e6e9c4875b0e851f961d585230a420f6a08ac8ad0fc9043e08a81ff021d122e099848a86070dfc18153998ee220229b5c37b26d54e5e01983b480cf0eac03380eb07b54e560148c8705760c329c9c52120b200a40ca8216a72322fc3ea538f8a2e)) (q (ReplayFast.packedGroup 6 0x565eaca8c5309e62d52acac4f109fe2d32ac9c171098d5646113817eab1f19dc34f558d82c2058c601558b82c25622096c131025a085aac4c7512943089ca5055878d7a13d43a45585844a0d843a6831f0721560e1c28199042d56060cc834caaff13ec9f74cd3aafe334a67ec0c9021d334ea4b94a9151f2a3c67e8ab108a6334a547ca8f08ae11546674a8f955a1144547557fa92e515ca3555758c1203ac226546baaea316a0cbc19701ca51aaa9bc1672a6d55f60618401084155ee1ef826caaf3073499f5577814255c2abacc5708ae297aa84d509076955ce0428112aae316fc13e556f84fa02940508110a9b30daca6c544f845a513aa52c50b294955b60cc9088aad7191ca6955698c8e19aaab3c229275e1d5c9c887f9072955960c584f70f214c6e98d8102aac7010406653ff8a2e058c9ff8530aaab55540cf82beaac3014c12555398c1254e2aafc2952abb08341885555a4f65554160555b8b8e09faaacc141043606e2aabc2a30c45555632584e6aa8b13ecaa2555388725546417886eaa9f0ac49ad554d85620cdaaa5c4fb044e550aaa4c127057d551e0b884c4aa8b1d24a1593a4aa87509caa0d42b0dc954fe18187ef116154f6073829aaa770ebc1d684e4aa7303ac14d55378cfe0c0aa9ad33d279650caa98c3fd2a61445e32f814b222d54ce3d78832aa631c94394952f89d254b610393388f5b1eb40dd552b8ad60ed2a94c2a317ed549e02385dcaa4b1eb43725523808e03323d4c4ff0f5154861be87f10ef20cdc0ad82af0619547e0c584dcaa3b081c274551b8eda1ee2a8cc24d052e0a5439b9514aa2f093414d9515841a0c3aa19c0eb2865544e1da9511816e543e3c58810aa1b20441da548784e6014c3ba87d2827704eca43550b90461dbaa84c5a32a0f1db4404550580da5272a81c3cf0899540602193e5005153fe1e78446a9fb4f9404354fba856509aa7cc79d0ffa0e52a37c6cb28dd53de1e98448a9ab08840a194d5196d51261169448a9eb058c23284aea9e715242ac866aa9e3214c43654ef879e0f92a76c143036d53ae42d886aa9d3034c08154e7a92a0edaa72c06d07cd538e42788690a61538612b82b70051537e3b293a2a72702fc06293928673062419c54dd832a065c01454db833a085a19cc35d06714ea611993a8a9b306649e754d78a625356a0f8180a9a715fc33554d18e4e1cbc38654cf8f162242a66c6890e85532e2fb8438a99319243a154c7846253163b2839aa98717dc14453cd84624f32a60c5a3297f1db43de54bd900221c429854bb807202ea9dfc0d10be64efaa5cc18906aa06eaa5bc3630e9a0e4aa5ac4ff0e9614ba33ec2a30cf952ce398834c86731afc19c54b18b7e09eaa57c7650c5d52b6126830f041a4d12a55c83110f552a60649480a94f1db43c2545d819e07c4a2e54a58d96528e0cd946ea883510431154a18a62507c0bf549f8eda222aa4ec24704cd526e14a829b0c0609faa4cc06d0225525e2f4862aa92b1f0c4085493a63614c2a48c391287e05faa47cc87061d523606c843aa9171b542755489810a4e1aa43c1850371521633f81670965511e2f89446a9070a7c06888bb8726514c08142bd8da2067415e834e8f5b1eb445d5481810a043aa3fc0e1022551f6030825ea8f7044420a9338a8f317bc3165443837e510c0bc5477833613a2a3ac207021951ce35e84dea8e30f84089546f87fa13a2a36c7770bb55136110944ca8af03241179456a8d71004056546987fa4cf2a33c0c9022151961fe9463834a1b542745461879e1122a2fc1430371517619c826f2675516e110852ea8b31d5c1c9545781c20442a2ac3890a464cf43a183ff0c82158aa29c7931001514606f933aa89f1d641c9544da74a512e9c681baa8931d641c9937b0a5d511e0698438a88b1b2c274489f9006227aa21d38b0f355106a1b8530a87f1e84400543d83161af4a1dc46509b950e6297943790e22272a1ac5ff267550ce304933aa86317dc145542f8ee6203243ec89310f950b6a1386e72857224c4355429a74a4c6c082541790ee21a2a04c0d102094ffe3bc8868a7db08c49c153e580ba017c10b53d383f221ea9dfc1030c461e5444f53a78bfa11329cbc019010d4e561e784c4a71f034c082537f8e9613fca13537d8926427a9b9c5ff052d4db63fa8874a6b304cc32682c48cfb0e1433e444b8712112a149c38905251f1602387c4a69f0e1c9ca53438a2e4d3a985c3a126e50a6611f8298919319dca0448c7847e4f92462c221271d230e018888c918308fca0b48bf8a324fb2296c7510a5914fe2b7853e917b0dec9be48b7863a4d0a45ac51927fd22be01993be915b1b249ac48a787024f4a450c37b274d0ee61d083b891370e849cb48818a324dfa439c3a31101219e020936c90bb15b4920439586f60e52144c381051109ce11d827284e308ec13843fb874a0fea297c5170a5d0f1e1d183c6879b0e8c1e6430586fe0c12125c2390495092611c824885170e0414543f7874a0fda19ac37d06690ad611e82b4900b0dec985439186f60e421dac3a107690ece1d083b288eb0e9c23a43c987460f221e5c3a3079511c61d3847088f30e9c23c4473874e11ca26dc51909b5137e28c84de8873147421c47af900a1eba401c80510051fd640287f48fdf20143f747db900a1f6a3d1c8050f45) (q (ReplayFast.packedGroup 6 0x345c1a08e869a2f161463bc6150b4116962d28d592bfe3d0468e8d231d7615b474b92410f7a1db47c1888d8b0a3c622d2cee11d763564aff873f04261cb410083890706103422681110c5e16946b78d7b1aea362c6af861f085a329414f8c768b4b084c1008ee10222103420b8d1d1a463aec2b68d592bfe0e1c1c49313047e0824446806d00c20114b0692410f761f043de93370f121db4b1c80ad00521694047960f1b3634547978f4f1b7e16dc09483f92c0a0fda68ac08f1ab257fc07e8e7b1d963a022d2c73f0e5a18bc75d8e551cc6396c07e861f0b49223639f872d1dc218bc10982010222103468e8d231d7615b46ac95ff070a0e2468b960324821f043c4960f016e22340449628911b34746918ebb0ada3564aff8d5d1cc23454731805501f2223242bc7af10ae56c2770cd1d1a463aec2b68d592bfe3b8477c85851cea49043de876d1e0a3c6630f85a09dc334746918ebb0ada49046918ebb0ada57a2765c5b7085a0fda68ecd23006200fc16582d91a3a356439683870e760e2403082631d963b842a3855307c61acc3354edb885a0f2a75dcd591db6348c1658eba9c4f106c1f34e21904e382e3e192409bfb00c49204d239c42348c6fe85af0b5a58ba6fecd591a4657fc6fe8d2f1c153796216932b265e4cb2691cd231ab257fc7108dfd1c4e161478c963d082a15ac7018e0b085a3794996861f102621fc2d04f199a46389c6ac95ff1bfa388439f82130e5a08046a980392c6a37da691cf191a4658dcb1ecdf70836389ab1dce7508363a5ab1bcd231e323564aff8e211bfa37dc2078e0b1c0616b469747858f0a1dc403a45a5870e0e0c2d28a7f063629ba6f0c5850b41348eb1b873f0e5a0e241c18e211aa6389c2b396391bc216bc3148de50c2e2fd461285d7053e348c447563984f23562697c5670b0a18542d0949f0bad34a63c1933707ed348e3c4960e9a2f084c39f844d1a46345c6978d290c3e03f42168a8cac6f3c646ac95ff0e7e084c39682011c4237f46fb8d532c6b10342268e0b1c0610b46f296338c5e044430f80fd1519585e99783f68fa71f4c3c48d9a9e330ec46ac8f191c420ed4404876d2c2d2bbe15182a515dd58c632293d6a6171b6c985562f9bc2582c701562d8c8a158ab15c033076e4e6403a56298b7e0a02b13d5e924815896019881110121e043b68077063a4f12afdc31d064a2ff275dd6131d7509e61c28387071209ecafd82789e333c642b6856b1bed3c6678c85791c41588e3f587a4ac432e3414f8b928b3f1db42cf561f870a0e1c09382c6ac37058cac79619a69205ea635c2a5054631aab0bd5ff1bfa16146f285a10c3e382a791c57b0dfe1992772c05500ed3b1e2ac86669d67584c7598df71d4a585c16882d71e463b946d9857b0e02587a759d6131d6637ac7638deeabab19149ec4ec7870a0e0c16782c91c5657546f94eb3870a0e0cb0c8eb305a20b2c770961b06e23b1ab0fc387071219b42a982632c3b003c00d8154ac371c047634f498e0219b2759d6132bfe3b0c7a48ebb007e49042bd87c10f7a203c3b683b72bbe1a4c33586690c8a1bfc759848d1d6d586601f96132bfe0b647548ebb10ba1f043de880f0eda0edc32e95deac2f37dc16c8ea4ac2b01540ba8076ac270e141c3838905820afc2a9801b04c558461c283871e4638d47524f49870a0e1c7548e351e91583e04780b6ac1b57fc1c383890b06161413180611a45582e1c283890b9202ac1405609aa36168ab03d4bf0b4158162168f79099e3dba6dfcf79035e36fab01c0f701f23a1ab00c7731031362e39f872d0c5e084c2268d8b1ade35d46af842d0c3e2a32affc387071257f62ca806b04c557ee2a8801904c557e60ea870aabef1eec3e087bf266e1e249b783f7016e11542eb55ef812257baafac585078d57ce30a85d6abe3024405d55ef8f821e2405d55ed8c8a1992af5c385070e04cc32682c69ca34dbc2ed4ddd984e0c646054d599ab23772725c1d506dd38ee2b393749c6b191c1604e31a99e02ea6cdc08f017535667288e3505ae0b446cd8e3b1c9615b40a981d51ab200dc9208e311c831e1c3df4e31870a0e240d381d51ab202ec044808f012238c472085c9050157a63e095e7901e0ed2af2c1d72619578e32286ff0cd957862c280550799577e2c293c4abbb12d49ec55db808657660948154abaf0f8c3594e51870a0e1c16095490c8e366c1778e50abab1c041b855d38c8a4fa2ae8c3870712096e030825aaaaf17ccaab55cf86c22282ae6c37d0d7e21daae5c7e90ff122ee3ab8229054a22eaa4ac03f0766525492055c9848208fc14b55c788fe131aa64c7610c51192e32594c88dcf1afc37355c5a18a570e94182ef22a157060ff9338a9970364a6555bf89e21af43a58221296a0d94aa055538456034caa98530ab7b032411781e2ab7719dc0b1822702f61e6442784b3077e0f9aadcc1a50daa139aaa1c74b2a85037606d80dd0051514ea298394a9d308ac22994e8ab6f19fc0b38304ab6b08cc1ce55b389fe06eaad8c1630cee12c2ad7c45115bd56b627f8bd4ab5715e41db55a9a8561ba2ad2c86d10de229444c95a50d45569e9b69426ab4b1c7c31055a38a6256743f78874a6d302841209368a89708840c584f32896509aad0c31d2b15567e604959d863a0584acdc679060956660d881b32041) (ReplayFast.packedGroup 6 0x1edc04483ef0b5210247b155ab8a3e148c66684cf081e3d8aac9c3e31f5154fe290851f090a4f7400d85530fc92a1e290851f0a462a1c2328a88aa0f00fc71254e789ae06447b18f830822104c7368fbf26be363aa61cf831cd9025604a805707ee1504006549583b2054aa3ac163044e1d2ca1bd421284d4d9e39587391f521ab49f04fc580c61f9217cc2f91d79338e07c842d15112dee05782030416147c09b81af03be133c2488b7a9703147c5c08ce309e633a27c1c51f0a462ca605585c908112c8e0938b178c8e0b12585c0f914592c26381851295831b5c2894a218032033250ccfa916120854101851f16463e645108d8f15823d8c5948f3f07c23e040868d4101f228642328a1695832c245918f9916163e0c39e872b0a3e10447c08627162e11945608b2096532c245918f9916162c462168f809617147c2918b0b08ca2c1a510cb231f32147c7c18a210dae144c20c81d716223c7424a8dd096474f742908ec31ba219147e2848705b63af2588cf830e7a1cac20e8f810c4e2c5a560c451164528865108f830e7a1cac2918ac11ba22c442888f810c4e2c5c7828f1d08163d8c594814b157d2ca62168b291e7d4cbe1ef810c96530f747d44b178a462c545838451162d2c465108f811652148c588873d0e5611443138b2ca657035406b8766963722943514ac19612147c7618f9915822c942328b1a95834cac7c14a219f062b04510932b8a22054a560cdd11f06105c20e8f1d1b1e288428887051e0a3bc40d68ac094433e0c7c0841d042a080c2918b111652114c0888a20a653148428f8eb6a63f012c0aa4fc1824e05527cfc6470cd93e269c18af49f073ed47bcc51f15ce2b942778ae09e9f3d3c6e84f6f81b2530a7a7c2e31c492c2676d8b091f012c7e2bc8e24961314842918b09163a114458f4f419dc214ba797c5e90c511f563ea814c9e531cf439586289e0b127c24a8fc51d7e3e6277cc75508ae4e94770d4370c493b6e39e872b0c5d3ab66c28ead1b1d3b2eaf388849d87148428f8eba9d7f19149ee4ebb8252121275bc3af09153ace3828eaf83b2144a756ceaf0ad60ed4404876d1d5a35ce29086930995356e6b994111ab53abe01f8d569d5b15ac29085232bbe35cca08931f1ab53aa63a586e89d4b13c45bd4ea1847e099274bc51709f619542968e81a7f21a7a73dc7610d651ad63ae86b49ceb541c2d04e6383f651d2730c05b0491396e07e80b68beb092412585f50cf254fa72cc0910b5a57da72ad3672be5392e36584e29c57159c68b94bf2481386e04880b69c23161c02982489c170cec1624df7812237da701c58500aa0f2a6fbc5ad07ed34762c28d1c9be711dcb0088729bdf16bc9e04deb8d9a1c226ecc5872ac1374e2c285a2815302a4055834c9b671a44ac94daf812216b499483f69b5313849f44da5807e56aa6bac7530722358e6af869e9a9b1cd42d28d4d1d4a0b5c6d94d4d9aea1cd42d28da51ac60b5c6a64da59b7e36a46d2849b093e3adc6d78ec29b530b5c1658da89b2f04846cb4dc58af200fc9204dbf8af252526d7c3850706076c38183729b2f18fc23b4d758e6a16946ba8ea105ae36ba6c5c57b0cd935d639a85a51ae935ee2bc803f076935d616882e91b4935be2bd95e29abf200c4554d59a78a221440783b28e6b169439a8dee9aa707540a94d238b5e176a68ac12926191d062a48ec68e6b37ac6a987351b2e0e141c182c91c9637ca39ac2cd1bd516962d28d532bd60e141c383832a920b043238d1506e238446fb8d97092a1cd41c287410e5a0e0c1b781db1782386c38384151c06133c61d4d159c56365c1768df28b4b0abc2d285790aee58422d2c5a51a4634546af82ef1ab23f026afd5eb1b8a35646ec8493292935661c283871c69348e1c283872a9134561c283872a921694af58385070e348c6e28d15092638d46ec4d15807e34526a1c7c310b9348e2d2803f2bd60e141c382ef0582191c7cf84951a2b539c42e45a5855e0e141c395492c220bbc6d9453f8b5e14fa107c091099e0fe2104c2091ab2083c6918ebb0ada35d42d2803124821eec3e087bd10261dfc3b68d7a8b4b16941048d231d7615b46ac8d15007600dc6a18eb32c26106c6b14d43841235641c383891d7e350c6e980612c3e154c1314d159d7616946b78d751a4615b492087bb0f821ef499b8789101e1db41da888d1cea3a5c20d840d1abe3454b074d7584123564aff8d749af7161402a85a100ea11541e54d6f9ab208246b782791cb135beb098d588b4b08246ac8d6f2c1616946c585af1af5362e75d82091ab257fc6978d749af7584c72c4d6f84123564aff8d6f1aeb584c75447778eee175a6b7c2091d7635642d28d2f0b5a584c7564d1d80aa3b6a2d2cd590412083eb098eae8413348c75d856d046e3564aff820f0e6a082439d8d1d1dc21694207841909d235bc1d1858524821eec3df87bd26de1db46ba8d171e9e3de42d693410f6e1b5c36d86330c7e3e247b7857f0906199426484c49aeb348c68e8ebb0ada49043de876d1ade3b842d2841b07623e0c446963a9adf3b842d2840f083634746918ebb0ada3564aff8f411e5e3ca430a85ad1abb175c70588908b4b34746918ebb0ada3564aff85a5248235743df8e7b26de38ec2d785ad1cc2582c7944d5d9d7616142d28d1d1a4615b492087bd0eda)))) (q (q (ReplayFast.packedGroup 6 0x371c1d7848b047a369a1f7c5210a46161c2c28d9d282236e211ec2d91b31025602b8dc9012a371c2678dc3015e0854101851f0a460f741f18db91a1e04346714095875202441d285210a3e122c6d393dd090a08f42a9811700360f8c3f28d0f1b72370c016842d00aa1dac40a8e0280b30f1405782150406147c291809507de3b0c02c843308ea0f741f1810d09523dcc7998d35085a03e45428a8b09de2a22254c3c5012a0fbc02c843308ea12a42478f8d015e085410183dd07c63d340868d4b095710b407c8a8689530f1404a83ef00b2133c219872b0e72147c3568ce088eb3b0c39587390d56147c7d88f91091e1622219c095078a0fbc02c8ec31ae63ec40578f91091e11d2039c42d197d016603984ab1eda3b0c7ab848f1a0e02bc10a872b0a42080c28a87390a3e148c3558f5307ba0f8c7968d2d021a03e45428a17152e2a54549843302c61b0426984a900b112ae29084cb1eb501ce7ad8ec31eae3db431b80570ad2123c1d381ab10be1ed440d877f1ea6341c05782150a42080c28a851f07c60f74696810d1e5a00b407c8a9300aa380c25584a9086601cc54b8a9509a6134402c485f846e381a0d5c5210a46161c2c28e4328223cb207ad533087102d601c81ab01ea02d23d1c7a311611b7e22980d30456524c08246338a42148c2c385851c7e504477e46198a42148c72394111e6d16ce29085231ca650447a64589899e338204acec31f2a3d7c05782150406148c2c48f151efa3e941f183dd021a02522c4c0af0762108229cce4928223cea1e2c3c507dd149e01c80bb0a4b1e2ca8644778b7e17b21f7c0af08410f16057842507de3d6c7d28ebf1f2202bc28f8523099e11d47bb83c501f234e41ef8f37085a332427d8457199a17a466543c59eee024405782150406147c29183c5021a0f7c79b8e19085a00dc66483f509fa209c3c580b4878b147c1e284fd154911d626782150406147c2918cbf19be3ddc21684531e6e4cbc54a43ef815e109475f82150a42080c28a852307c60f7408684751a0e3d5c7af8f531a5a3cb41f780f909a6134423b8a97150a2a4c2928527086210cc25484ab27a511de290846509de2a7a23ac0af042a080c1f1810d07ba3afc29184751f2a3df404acd3d012a3cea23ac0af042a080c1f1810d07ba3afc29183ef099e3dcc69a8f3301f210b454284ef15150fbe057821504060f8c086820b0a3e11d423b83c507de078c5a64477815e0854101810d0a3e148c65f8cdf152a114c69980f71d1511d628f8c3b0a3e13f462643ef87c615fc10887390a3e1c043368647061a0fbc5908c91062a3b4407c8d1e87df147c29184fb199a2c946498453062a3b421e2c2030416147c5188aa503c613ec3808aaa8783133c6cb42f9824e0b120c7cd9b2a1e0ee2049c69b114a21e202cc2270f5e024a02bcfa926ce015c78e8ebf1f320854101852307c60f746a08f811e7e01647da84190816363c0868f63012b03e42168a871509016602b8f1d26ce0f7479f8f8100b23bc475f8f990e661cac27680950836103c7df870d1ec61b7c21695aa812b13b402b8f1d1f024d9c1f18d4100b23bc475f8f99042a1484101820b0a3e363c0f1810d01f206cc5178a3108ca28b202cd36700ae3c7475f8f99074e01646e8804b02aa054c08b812703aa3af46c7823d012a35040168fa907ba3e0479f80f900aa01d43bd87670122023c4ed409580ae564c78e40599f52015c78e8a1907c635040ba8edc80af4d9c75f8f990a3e015c782848d1ba23ed402c8ef10e063aba02cce2505ba3b7202bcb1f2a0e4d9c75f8f99076e20443e18edd00ae045c08f81211ba23af432382c502aa011c6c78e2526ae0b74736833b1de1015e7d483b7100e0fbc17c8f3f26ce14844208ebf1f320e9c28f852300ae32fc4eb8cd708ee4cac1e1863b0ece016404a80970132276a04ad3671d7e3e6428f852119ae12a450c81630a4632fc1138d090a2a1ebc7c080938862149445840599432147c2908cd702c6089c684872b040614547da80590f5e21d48fd93831951016604680991b1e104c7b140579f520edc40383ef05f23cfc9b38ebf1f32015c64483ef1dba2c4450c82271082204c9b38ebf1f320e9c68485151ec63e0c736823b2656024c23a85390c6618fc1e68ebd012a18ec02c934c812b148427884f319ba2de4a6c82c5024e3d3a049c3a708d60f0202bcfa9076e201c1f782f91e7e286411393670a42202c9b793371026204475f8f99074e342439e872b0a2a147c2918cbd1386058c2548f8100ae1d9c1e58089031e14dc2c480951ec63e0c2048e6d0b7a023c0498fbf0c4e363c0fc8cc3082618647da84d110f502560c78a19044e4d9c75f8f99074e342428a84d5099e024404a8fb51b1e1ebc20e88b126423efa02bd3671d7e3e642918521197a12a42358a1902c6270c11383a71a12145402b83c50f6e32243d781f910ea217c2d984cf0b5a3ed4a138fbf0e961bfc66245b38d82342428a8f6309be3e0c2928e6d0b6621ea644c4d329ce3ed24edd4c31ec511b602d858b07950be69b3852114323b7410887390a4650441f08e4d061e35047c0817500a658ac6e88453262e0be464443efa6ce148450c8edd1d7e3e641d382110e72147c2918cdf19b233044ed846d08d60f0479f9411061e0c5464643c18a3e148c1e183c10ece) (ReplayFast.packedGroup 6 0x15b40028d51142e11ac6ed83a51b7a103c2098db71b9a00fc98543a59b3208dc23580570ada00146a88dc3142e0fbc6ed8639074a15149b787b90eda18542ce85d30f6a1b6c6db84191b99286628f85230146102250bc5ad0b5e36f47c18da088d711ac2e68d99000a354402b873d0e56147c29189db1b6e10646e6840f1b7a133c3138dc30c2a332c2168db907ba37224edc56d13af00fcb1347b58a8a1ed49b7880f0ba619541d946398a42147c31b86391b8e3adc6d349c3863e217e0bd943f072106ae7b384cf1f39001e2468d96800b00147c18007035610344e1885f1bc5270e01c8dfa90bf383c20680571bf654ac408878b2c1e03f46f444a988a630da235cebf1b8d06ae0038d990356001c0028e1900ae3e0c6f184a91c3e11ac6fd85af0ace383caf9888f0f124e7c42f446b8b5e023c2b383a1007211ac7178ec31c2a12349db935f100e2044405832710821e2c9b78b230176176c6f684f91b2d14fe27c84ff19bd12a67c18de30b5e159c2058dfb00720ed4405936f2be6383a235c3a1093214fc9b893b6874f00b49ea41ab800e38a204ac01f02ad001e0028057012a06ac0038dd708d60e9c7618f9c88d7148429185870b0a12a21d3c51f0a4608dc2b6846b074e16a420485f5803e00440aa446b806e15b43dd9240874f0e9c99887b7278218fc31b83271d822c8c7e44007800e11ac6d1458980a6230a235c1ab012a001c02b873d0e5618a42358ec31d1d11ae11b856d0b5e148429185891cfe5044719858708d516262d7858508d73a2c1d385210a3e185472a8c4908d6313a0d5c0051f06001c72b4095806e015c2b681ab10220ed404a41ab8a3e001429185bd0812007c0448011000e00dc3c580bb034e053c6d14095800a10340038e7880b3581c9204007806e015c2b680050a3e148c21987c10f12203c00385bd081a10241da80891cb63c22003c05708661efc9b7856d000a3e0c0038da100b2375a003cf830e7a1cac314805708661efc9b787c10f1200dc2b68007012a39bc2fa960e812b147c30b93750bb2315462785af09e239aa02cc5af26e9001e39e872b0c52015c761840b08661f0440780370ada001a002c05700b2025400280370b12270c21987c10f1206ac7b38091016e17d607e8f868357015c2b6803708661ef43b686170bea06ac2d049c380b202540028589006e015c2b68e851d3610cc2fac5ad012217d243cc51f1d65162620b803700ae15b476184330f82203c76d8007876a001c78644d3824e053a219c03710b90916a609240800b016404a82450072001476d8ec3082e3c3402b80079cf202bc10a82031e12044430f80fd09a50016016803900ae1cf43958629000e001479083e31a8d00167618039005a015c39e872b0c52001c21985890009217e1f18d108b1300b4057821504060f8c0888d2d0b1234ca219cf0d07c634d2003c02d00723b0c21980071eae3c3469a83df1e6637947b94007815e085410180051eb604442c48f76800b159c01c8007000600142908f011cf218cc2d6861726ea222499b87b707f211ac2348cda8b1300b46f2861509a603f468d83df1cfd134e290851f0b1110ce79084d31a8d091612284331c511b061f184228867016404a8417086637ec6f480570ad23b0c70a8e07092602441db86c11c1d1e8e216846c886737a402c82451c52015c42f87a308663db23d1c7a310bf105c6fd47a38122015c2b584331f1a0ed4360c0fd2a2110ce2b585250865091604a82451c0d1a5e74280af042a1484101851f1ea6044407e8588848b173476182448b3f167c40446959daa10b444493371bed091602b85670e7a1cac70786271daa09142a08889111e4cdc4078df7076a10b46fd83df1c0117d628f87c10f7e1e249b780bb0bb6069c56045b180864f8c0aa458995322a9c2328aa0848b02442b38ed5299e09122a0c5670a4234b469a8d33012216b430a8ed51112223c99b87891bee0fe470d845319ca119467844d387c63eb2254cf452822393a23ac1d90a3e2c22237c5bf04fd10ce28f86ff0a26069c05d80911c0d0f162c38585047b377ca088e00816b08b43ac839526f647ea04acdbd012a370c2168dc3015e015c39e82150e56080c29196331b4502566de805900ae36e404a80b51b6e08f420b8dd6847b148c29094111b3a0f7c6878053005a54fc6e3823901220e941f785670b5a08f443f8c771b8508f63b3846f0f6d02d602b856b00720ed4404876d07de168c34993e11b9102566dc80b51b6e015c04a8d0f07c2372204ac0390ad6148c2908db92822367411c8091074a0fbc680851500a602541da8ddb100e202475f9323266e1d9c3b68dc704960fe40b281210b461684b1285b50e9e17d205ac3df1a1e02bc02b873d042a1cac101851f082e370c0868dd70c4e03e430a8aa6812b15a4029802d01220ed4403881110124c8c99b87810eda092c12483f907ea01d42d185a10cf203642f985b501f21a5ca55843a80b3015c29085150a460f1402c8dcd1b7a34046ed83a5012215a404a8db7007212641db88071022202499193370f021e2c3b68dc907de08f41fc85410b6216d42198db928220f846ce8d0f00a602d43b393c500ee092c0b286950d321a5c3d1817a8867376c6e6823d0122376c6e68db7093215a401c83b7100e4cdc1fa842d1b8508f6290851f099e)) (q (ReplayFast.packedGroup 6 0x5520a6c073047a0efc1f24073829a01cc0ba8f21078201cc0a68dfb05c63b320d5c6470ccd05d60a680731e1205340398dfb047a05d40028d6d1c5637947808a190b5234ba0bac14d00e637ec11e803b1c5501ce11e873d0e56148c25580550a8604f401780730b9a159c31381751a2e18544428cc319ca1dfc229807482eb01442c140738a8612ac1f18ebf00e6383c1718ed080e704f409b823d042a080c1058073021a06ac21685b30816077c2068d9302ea3ee22d9c73d0e5635e47ab80f9152e11443178696835701442918e0319822a1440980f908ae21fc6ab856d0b4101ce28f85230832103c20d8fb91ece06ac0394543847a12ac02a8ebf0a3e148c00283c11e52150c7148f871b2600c420c840f1f723d9c0d5842d1c063324665881d08ae1e0403a4543800a12ac02885430b07383c2c18e8a8a87159c11e8d1710fe221c40987c31c0610b42a18dfd1aad150e028840f1c0e160c74244ab87c63afc11e851f0a4634d425580051a1a106c20c840f1e52351c69e8d2d1a66185421684cf199512ae75f83e31a6a08f409e8d330a86351c79486150955150e20d8417081a343469e8b7b1a5912ae69982150406148c6618ce5085a114c6968a99081e04321f8cbc517a211445e9414d829a12ac1f88543000a355c16e8d688a870b8c245c2df1be905361f885b30956122c1f8856b00a204f401e811f076e204440487970eda0b8c2d18543029916ce1d883a5078211d4214414d864605322a1c51f034e2c246ab81af1c3d150619d830c89570fc42b58df1007e359c002813d076e20443e1843289170fc42b58ebf1b02001401a813d076e20443e184331c290fc61f8848b007a15ac09e83b710121db475f8051095638542358f7289573afc747448b874a3b0c50b8e1487e30fc424583a5078238a476f82cb05ba3b042a18ef489170fc401e856b027a0edc404876d101a219440887c300a2168c2d086930c1a16cc20a857b0a82122c32386670dae1bfc92084aa8b6715ac01e813d076e20443e192411c5112ae7038e1f0956133c28445418af64ec438085590bd914f63a8944a8957387c0d88df48917122c6f682e91d45122e16b82d31be9119e6618ce508a62a621f8c23d07e215ac23383b310121db468b8e0e88cf15ac028803f076e20243b68d730b450fc609e848d074a011c1f884671db20b2c16e8eb90a7a3bba233c04708ea075c26987b887e3011c6f88e1f08ea075c6fa81570592049c6f643c583ae054a0bac1af161504f609e8175078a0b8c7668ebf092a3b4a1e2c175027a0f141778f26878b05d409e81370a42147c24f92a7075e122c5464175827a05d46fd849f1c5d05d60ba8ebf1c2905d609e84951bf504f611e813d07c6250420b8419081638642b68f5b1b0a3ddc34a8fac827b0ec409b823d042a080c29181750832102c7e583c51d7e105c794810d07e204f46ab8e071c5216cc70743f19a220bbc6a543c5826e3f2c205873d0e560f1468684170c4e15046a343c5826e3f2c20583b1042a080c09e8d571c0e385408684ab1c1d04f602a84ed0746014411b856d02923b949ea877b0f021a4c40988871c060f342d086770e9e0bbc17482e3027a1a7c3b388a9109a128423387b707e23db45d48eea82eb2a2c1e284911c2a34d47b9856d0062015430c807702ea3b4a30cc77b0f02204c4438e031a2e10b47ce840d1ead0f1670f8f7d0ada18643c088871a2e0f12545c3a90a42147c2458ebf151612747178a8d85ae3b12545ce1f1f760b6475c4a899c062a1e40d87c09283250475f8fa5093a3ec24a0cfa50c6712447c846199db234f401796148b6703e4216861515190f1610a82031a7a3e547dc841b081a36247af8f7d021a12aa11ec3c50a42148c11e4583806215b41a085339a86221a1e2c533074a00144a08a87008e0b7416583c48a7b0754269453b83aa548a028c5830b0e16140288a8b1f8a2c42299c2e3150d0f161e28127029e07545448ee8878b14842918a9e80a316142c382110a421ce42918a87154e16cc02883a5078a0b2c5609411061e4c5c71b40518b0a161c54381750b0a161c55385b30c322c7c3198033154214cc29d853d0a3e148c75f93e115261a4c24a811f076e2c545838b13100e2044404932b0f2e1e043b6814d00ee169c0c584f300a21d549a14b1f8b0a161c1ee8b11950e2b0417183c4958316142c38005074a25041e282cb05ba3aac2a18ee8954f0b941e24aa18a42148c68294111a052a7e75594111c6d2a4e29085231c8a50447994a8b8a42148c69394111a252a26290852328224de471e4a878a42148c76794111c71250629085231ab51ed60238154878b148429183c487830e9400280571d861ed470a8d57082a106c20e8e071bf6387c2b5848d0766201c42083c1128237b2517c0a104f925061d293170c8e2c8c12180051aae011c39e873304221cac101820b0e7237c41878a2d1bea0e6c1a685bf014209f46f494e12a2e0e344a04a2d8af63d2250bcec31da60b2c16e8eb50a863bb23dac7b5074a00141f7804702a605540ea81270f731ee416582dd1d451ee676482d11d3d1ed61d280050096106c6b381550596049c6b24639997e13ec66643ef9d5a35b21d2c00500ae35441f78d990ada0e946eb841b1b6e00fc1da88090eda370c6d1846b8ada3c621d2c0571b32) (q (ReplayFast.packedGroup 6 0x3cb67d48f2ca1034bd430b92f69f53187c30d91189e5b441430b91029caf052432e82f48dbb1b741a887291c7a42e45cf808504ca29745748f2d184a4e0c62a823116a23ea462d8ed10ea201b472b4fa996a22ba44bd897f0aca1ca439b86930d5a1acc328857f0cc6054c1f0814118ba30fc840908b211a41fc6ad86b92bbe16142d5951a9e5b088c14f8bf5049a302418c8fa918b61d4c7968eda9f531ca439b8fa90d5942e61368b9e9f971d1c32b869e9f9303f48174fbf80c2017c1884fb58ea2089c2984a21801e28827d6c45318a93ea6328866318ba30fcac281490ffa1f9c17a4fa5818e00a27ced181059e451a7ccc6c506463d227c3c32306422b727c0c31f17253d9e563832317413d8e18a831f17f93b5e16d91469cdb071c066481b808e39b23e5c7cb10363b5a7adc28517193d4e51c82a317193d3e1168eae9c7b38f430d8f4e9c7b38f48c84f4f8c2e45f27a4ca0f05462b5a7a2cbe50546293279fcadd05422b5a78ecf1d184d3cdeace8f2dab960e42794cc2705420c645fb824d18153c8618d8ad89e3b0a845fb4f1986322e4a784c2251d5d3c161928b929e031cfc39e82c305820cf409582169dfb028414a4ef5845e2d3a778c1411ddf50842984eed95ba0a945074eeb829205ea774c53102925082772c36905893b765c982a117193b6e123824d2b3d3b660a081be9dab052461f4ed186462ba2767c73f0e7a07543184ec194aa0a9460e4ebd841a042a75ac0e10c153ace8fd937b10093abe3ac94bd10093ab690e80749d5708cc9c14ea38b0e368a74dcc271d2f0a9452f4e8f8d86505a362d52914bd15162da86c50a893a2e5fc82a314c13a162a48547270e51fc3054e7f9886195c6204e6d83aa053c724c01f0199292e52582a305422942525cbe9054a292a36ec6dd1cda392273cc171049a0c3a736c7291cda39e4612941916a230fc0a9814b211539e68b087310e520d8462e870d06be14445a84e7582922d22737c7891c351e1e3c387c8963719e435140bd8cf22c6a05cc0bd000602e2736c61b22f9394e0198e529cb7114c6194e57a9aa30fa72aca39054a2e4a729c0752732226a727d3f90a61225e0cc834a8c43188435188a5112d393606f82949c931b748c84e3f86c22e8a6ebc86f1132188236ece3f0c2e1ca41cc8c250dba39148a68b9f04da01b41b08dd718b9391e1b08c5c9c8b0c7c5744e43853e2fd236ec6170e520e6461287310e6e1c243568c5d18b6390c1c686dd22b5390e32b832124cd38fe394839922c645641c68c251c7b187c8bf4c199c7a0d841a98c189c7b30341ad8c289c772e4c5d18357172138e606f822f022538de59f82a1168938ce32f865d18bd389629b8e3a9c1f161c7074dd78e621ca46eb870c9c1f168443f88852646203c99a83b49baf198c2888dd69c0f00e4700ce75076937a62c385a09baf30fc62d8b5118aa1d446eb4ddf97462cbc1b18b929baf53545744dd191461a7a6e4c2a30b4102a639880a906920d2c13e81a50c1232226e1c01904f936f6398834906960a3c6dcc0a704f936de147827a9b4f0324a0094191725112e033844a9b4715aca844da1844e535a6cec22727fd365e12194e09b270a8c9df4d8f8abe4d3a34bc4ef0d2d361601b8e2a98ef159c63b4d7980720ed26b9c7471d2d0d062b383409adb114caa94d65844256ca6adc74b2a95354611494829a97140488b47a986b61ea2463d5d1118d2bfe1108afe943308ac50c478189e61e026a3c03724811ad61c286b49a8700e41db4d418ae24d0269cc5671da934ce15295669a5b13dca1e48bf89ee22fa296c5170a5922de3a888b69a4f1d949c14b7b82da2dea42ec03110b91a2634495c69a3f087ca5b4d1b844252d268bc50b28dd22be28694a287430e8445748058eb22012689c0e1274d2f0628f8bc09a2307ec10381109a1f16842c2858723520f7c1da91a29a1b0dc4684c37903320d3a683c617173d09c604785af04e1341620080e50891340e34895469a0319e41814cf38142027499d4ce38a5e554421d4ce18eb61aca66ec62b19b7106c0874cd78336139a666c2e305ce3fba665c7370e62193c9fd4cc38812107a649c6cf192532fe10281fd03bd324e0cd847b0a1a139a644c5c1081130de286848896f7094c187443d81b217dc21e4b25964a0b5c1779250964b441c16c90b4963f2c7c92e82ef21712c7e16c82d722352c4e32582c49623148c0708216961708940bd4b07847e0eac2ca938895ff13cca134ac1843e08a41128a0a908b218c4224aa78a2e146c6794aa189fa443a54fca9f0296050457f4a9f957a05245b34a9388ca13dc8854a8da20245ec17792fa951718042b14a198546034422b931b274922f63ac88bc942f034c22a85f108752506050827e909b1ca439887068f2f1d6c3554781831616ca34bc8b50d2b53ac2954619844206e22d9c2210375160e10f94b88a870a9452d44ab81a64cac3c180b6847b1d44ac7414d90ea200c9b5413d8ea2089ca7195b080e708f4101820b00e6053475f84ab1b0a3e440028137027a150c0ef80051f4a06bc39e872b0a462dec5be8b711eb610347bb862708a22dfa2a1c73d0e56148c20584171eb63eb43138f77085a185466144ab829a10642078ebf00e608f428f85231eb63e947c884cf08363ca47d68f770c2a10b466541758086) (ReplayFast.packedGroup 6 0x46eea0883e6a1d717ac62e50718a9e15349c94bfb86a62fea81ac35f16813eb66118add044e2b746118bfd1836309c3aa84512b453e961368d649e53292c790ca5d1c87390c6124ecf808e3b3a6ebc0c7190d02c63aa8dd70a6100062a7800101623b76042826c8fbf14c443688690fd620a421d87df18693b66643830d1cc304bc10b46dd8dba3cfc575824d1e41390622895a09a1f308c682c2a117e51b761928f288a8306940ce8488820300c442e80550ef9000605886dd000239842a685490a8e1ca439b8a5d1c8201f404181010a820a0c14f860b184a09941cc938304c607f4118830d0776108c21484010b021c0c0148891856e0dda3c7c7510f1b05fc9a4869e8a832fd430482719f5a30ca080cae900da1ca4138860917ea0a7c0688c2504ca0e649c18c5503fa08c42a08b5102020eec2b289d70f1a351c3df936f0f8e4702080c351044604043c7938b032a3b623c6c56513ae4f722d3cc0918b6456462a42718a92151c30585a70a92151c305828318662ba411185650f1a0a3c1268c09062a415413891ba8f1b01b42b285ef1dba1e3401b8d470f821ef4407876d1a1d1e360698101206a1e342c388290b4210ec43f93230719169e1418ae90aca41c497e84330f7e1ef43f0876d0552169c19292808fc705c418747dfab3a2ffa138cd47273a09c2124cc1b054a294a000c0b10dba3e949e0826d000215242a3860b0e522ba402085650776275c1cc93830462219c5a8801f1a0a053c1f0814121d500061c585650e520a0c15483bb0fba1f8c3ef89d72646221c44887bd2482000401d943d0b66175c29b85a10492470c14791a4a87b43bc40d8398a783398436e53bf8562293a997c7310e5246e61b5870c9f4b02c436e8e61184a297414f8fa517ea2ba42b283bb13ae16cc132828f049a4cbc8dc4fa594ba0a7c5fa86091f4a30ca997c31918113e9652e85650776275c7d692c49cc3398430d86171dbb15941dd89d7258539862b283bb13ae4b1430f92d69c8309b405845b38b5e175c444889126621f0c4239240871b162c730418597fa0a9452640b1816206141c682331d690cf6097833c8957087c1b188a0871b061405886dd046e17bc6b2860901be2e744998b9f17262e543aa822d08a20e341a883bb0222108c2148ac7045e0fb42768b2f0a5e21a44358829271610e40f880d50b66186401b813909551e060968488871b02c40c28d6501be2e7c087806d173a1d545c98781071a04441178ac71c432cbca6a8b968f0335943c08b9f0c122e5430b8b9d08a24a8a6b2cedd173d1e0630481850dba15945cf8b9507762e742289071258a00dcb1343c388a22e7212bc0370352583a0f4c037017206a67209240832b13f461f418581621b743948b9f1d563b743048b9517261d5c0578b9d045a11440c28195165e06a412b886b27162e4c1af8b97029606f20cacedd01be15342a3873f0e7a08bc05f80c5032a07a40e3836b042e4cbca4d41e9971e1cc439487090cc60c4c5d09159158d061676e8609172a2e742288b93045a1d5c49980af046e15342b287310bde2e8c0648b2f1bbe13fc68d939f10d221ac01d8829271649043c08d650f762e6c0f88183030a061c67184390ece0fb402683c309d62e6423e80c11f4906f60de81e9037d1e7e01d924084af114429781a989fa2e5a0cac73f0e7a321cac182172936065412b8028816302c436e4177843a0dfc0b081770f321e7c3ce87e90ef24c64436830502021c540d4852e830319446ad8c3e82fb06040f5817c81632e7c9e08b2f277e19447a986091caa159439485ef14722e549cc821d07320d445ce8755287a2b1c3318141172e2e8c9cf8d5b2b7e35b401b80b10d7638841fc543d97420d44334836917222e5c0c4814b280d4ffe0f781b88f530d943d48d1b172221b41a587e7055e0bc29e0d3bf1caa2e7c9d58ba30e5219bc5c886bf147250641a893c0a77f3d4c3048e550aca1cc4394839927060d4410c823114722e7c5978b9d277e00dc92087bb0f82203c9ff8ba306d21c1c5c884ed172e06249d2938d0f214ffe99b8a39277e02c45638141173a2e54069939906a215942f784ff1a3621a44358829271610e40dc818b07f20ed42d693dd87764b129dfc3510e621ca451c9399173a2b1c0a0939f17460da43838b9109da4efa9eac8b30dc54f063288b972a8a2e729dfc18928994ede3f58d00a73f13fc68d938d037d4e6651c845517293d4e7a98b9e9cab39545cf53798e961ea22a0c5490a8e1cdc030828f1b6e150413153758156108a9b8d14305b641ea9b3c753264132561918be096572cac191831715f12cae64a831516554d5e8c082e721054d3e94a92810c2e49fa9a6cad3064a2efa997c06904c14cae5698bbf06322ec275ac5490a8e4eb475a8110a6430894a484e6d813e39b298dc443083d4c2e02f84c6a5ef142c38352a7834a0d3a90ec06b04bd46a68c486172315458e0298e529dfb038c77e4f378ea6089479b476f994a114c65c41938cba052488a41458cae3a0429840998cae1d1c069851d04461a7c45488a30f4220c40fc95cd10ee05ec0bf84390236026435e8141028a01bc0c9876ea2c306940cd8376867b0cf41625159844e19e40b087510a6221b488cc79d0fd62294680817b05b61a7a88bc77b00e9441630b92c4a11b062ca034fa982a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2e74ac9876aab0f2e745cb87290e6e561c3598ac72b3e2e84563822717322e8c33b8f671ae5567e30485ff17420a0cacf5587ab4617fc5638b9d172e089c30495930c06181c00087310e5217bc4988b9f172a28e449a8ba30eaa4d246b6856310d60fb444994930ca219141cc938306a207ecac384eb1735568e2ff8ac7173a2e5c304828309962e84acfc2272b265014434882910da212c3a884a7173e2e5451c8ba3142e13ec32a83bf071a568c5c78db308c605242515593a732396a3b5d3ab158e28e43b58b2e97ef297c14f8bf6a97352e452d55678cbe052c25155538cba39fa9e4c86d10d62294449869f0e324f22aa5c46309d53e962628fa5097d551e052827caa8b3acc5ce553389d608142635149844e452429581ef02c221ac5a0938b0c3154ae0b19320a377021426491bb04cd54a61238264a96f229444994b69e130c9478454b78cae52daa8dc141166d54361b08eb2aa1312842318db2a84751f4a115507973a53ee5cb94e7844e35cc32a87191ab5538e0a181bca9c3143ca3b54d798360a7c5f554c397f20a7c61454bd95ae0a7c56e54b998460a7c5f9549bac321a7aa25c14115b550163a88530982f310460b84fd0312500c29553d590da212c251538d803e006c0765193a71a14aa8a4d4210a551dae27e822306461d443b580f729a91dae0a083230ea21dac77750eb8bce18aa76bd62114713a160b883108c4305041b28d1b09fe21b4435879d271605e40f7861880030004310862a95b70d949cf46218bce00020bbd4fb1d5100060bb800115d104e60b384b08003000474281391dae05dc000857b29262bac3a78a0f05462b5c30490b915be2b6422a867915be14742e68ae70c4217ac57646218e5217bc32b8efd1572506433783510c422b6a77ec4ff1a360d94ad44eb59dfa526a742c5eb0e5204e4119839b000215ec2a58e851d693b5e0bb8ac69ceb05040a48b7e9657050473a45a798ae0c7460341779dae00042bd914902ee524c7a991931656316c62a85a7044e297460480ff02c219e43c7865721d5169e59585a6a3273d143629491062a4564a41861f00da527445b417782ee31540bb860922923b5c00082271812396c0b08315187e0524777874b21d518f6036826682ef18240bb46218d7e57349ea417782721ca49c180010af604e4a4991491dae17342b28219046205dc2f78c57180e25dc4b98c3114b62d3c2a2c14101a6115428e867902c20dfc191874f02f6188404c87990b321fa4414877910ee340421c832f031618f42a247a9a80a14ba0bbc7a91dae05dc780c4571e0105de28b8139046200042bd949322923b5c136826500da464c1238c0b14be2d4c61a831501a605040bb47a982721ca49c180010af61ca439b86ad0f51452676b8139000215ec2a485470e52524c8a4860b1ea60e64136938303fe08c4a5c8c5518b60d441918751232600841f0844914ba2d4407e944b07fa313a8c9c32300da15ec3a89192a9731b14a48874f00da15f42bd85650646464c30f927313ae455a8c9d5c31b414526000857b292618248a490b9173e1ea609c80010afa17342b28ba1173a2e5422885eb0eaa08c4597814103f6086439885ef064614c40588da110da21a4435806d0f3a20a49c595bb02f607d40f7843b2bc2207440987c3100e226c8c987551746195c3d4519384320d440da8433229d452684581389cb7396c52e508b8e524e0a780c45114a53b5e09c8ecf8e523aaa75ac5490a8e3b3c30580e11d693b3e394813904660e6c000857b0a96037c75acf010e5208cc1cd8eb51d9e2c7e592861f163e422c8a49192964b2c948c08ed721053a1639482330736153c2a6873f0e7a3a1475a807b0102041c06080c9190e00a4a6d8376a96f1b8c38c869ea96b554450b54ab80c611228a4c2db05de4522a51c65718b1524e39487370d59524652d82a317e50e363e5838ca90705843a795a12b22187ca3fc7a111522c6aa33cc55187e1d64a6a8b51027f08bca334139827204fc5cf544d97a6535459d50718e9613eca134ed5a9aa2db2710c465096104e609f8139000215ec612808514ba0a7c5fa808514ba2ba40368c550c1230cc394873708a638843568c5a9c431d641928ed51b411da63b4817e8dbb13fc1b18eb2827f00042bd87290e6e1b7409f944d0dba04e472a8d650c122e543ab80df173a2b1c782807b00da1cfc228958902c62e648388e20a89b1b745c95071845e41c408840b1844e02c20c9c153032518863a786209f4b05ac24446dd827200042bd87290e6e3e945258609049251342a186ad0db951be0a48da08dbb1144776875700da1b747848da105d20bb48c0544d9dda01b43948737184651343568e9aa89b294422b8a4b2b42061485cc24d04c93e9604281388ee30584a5046dd8dba099209cc13921711dae0f788c4827351341368fa50c122e5472a80df000215f42bd80d51739035e0b08d0081ab114411680ef0e5217bc39b811307ce2b1c11783bf165e4d2443688690f3a20a421d81f501ae035409c813f8d5a2e8209cc92f12663c14ac48b0b027e04e403a87710ed551361368b92a87f044c56381fb045e3c147848b2f06a20d541a68b90a87b13a4271819f27ad4f763a89392a78350fc585539d8cee12ca9c9c2272b454d263aa8530a5fb1d54294508b963e422a940c65d0d3d) (ReplayFast.packedGroup 6 0x191c3308c19112e2caa11cc3af075612fa085c1491839013e85c80d4805f089c3aa80990c12135c2d3802f2b1a013c30f8451185a306c1248c3517fe01b406f8b1b022622a4455822f10e21e844018b4723f605ec0d88804809f00bc26b958d0132169c11387551dde15140178227269221b445284d72b1a1d5404c85a72942182414185ef021603bc02782390ef63d3c99186352726384458d4635844e36f4601410b8b4e45640c2402f8bde0a0c30480d50132135c253802f01be169c3aa8085021611440898bff045e05842dacb471b4e30aa2d3d5fb1bb9042e11384d70eaa042c60581611dde15160a48c408217089c9a4886d114a17bc141860901aa026426b84a7005e0214077875504723c24085949d2725042e1a8934b01be1cc439e895f206a2fec11795832b0209d408580c520b100be74d8185063a00ba21bc7090e160a9e20e810e84731d541538bfd1f5a1f74a418b1b26463842017c2270eaa145c74d8249030a19e4720845106fe05849a493931dde21b44348239071a014c01788a5105221dc50b843700ea2c6c34f86350b6a234c3bd859b0b321eda26bc0d5049a026439b87e3065e3a6c7c384d689b3093419744d7844e1d543048e9b0492114426b82a51e9e36f452b44d7844e4d2443688a50eaa307ca1f8ec0865f021413341b984860ebc3268562813303542ff86030c0e18240008723065e02641ce823103722b9c4ba8b4f292630f43308153028617b479641b9873a08c40fd95b50c06181c30480010e6217bc3aa813d15be23dc5078ab929261944330864515da35b4adf83ed037104f606a90b92b1a1ca41cc8351073a08c40fd82190c06181c30480010a6221ac9c5813d062a0e74118821916563bba09ed5b50e6217bc4ae895f17fe29345a085631ada524c1f68645180213acab28c0481330cbc30480d50e4642e409e8ae71862301c6238c570b4e563434e8ae70bde088c3a7867906fe25cc4bb809918b24eac5a781412c3605ec32d87a10a8a22a430b8b1a827b0cbc30480d50e4642e439485ef0a2e1d5409e8c4b15d630d46058163044e0dfc33f853110da21a442988770962118c26b8eab14bd135e28b87310bde034c6b6877907da13640c184eb18a104f63948eab0279013e113958d29423bbc0178075009e015402987de827b1d54197860901aa1c8c85c813d0a2e1cc42f78adf15b2283c571837f02ce19e411580d30a6235b4436886907da214c43b8779096213640c18463037313ac572413d8eaa0cbc30480d50e4642e43948399270607ec118908d06a2089c298886b27161cc42f78bff180629345a0813d1ada118c1f684eb180a133c26b814103710cbe197882f8e521cdc416c4c90d650cbe197873701aa39e4304872315d6315c605875502c20c54620882b844e3ba2197c60901aa1c8c349832e8e471c8c61884550d391c8e22884572912294a197c00101aa25e439b8e790c123a0478c8ae71862301c2d3832f0d3b522452d432f8cf205841bf851d0e9e1cc439485ef01a6088c50b882d105620cc41787eb114a224c3d787231a02060c19782af182619bc1a58369169e0d4462c94a303161a74626861708f6139c27686e89e333a0406a87371cf21824a44874f1e322b7c5708a0f296a567a78cc74f044e14c443488291e3242369c995052b413c665268a1717fd3a063a780d50e6e39e42538283071a3a045738c070b4e19e4ace8c3d0fd2228c9404e81894e0a0c06a838d000225e41df874f0e6e035473c872907324e0c1a8821903fa08c429884c710d611ec9c58e8115c22ae4ab28ae49d034e4c6008b41180a050c84649838cba3a024bcc7371cf2129c30186070c120a0c4ba89670eaa25e447b84511e32089c1c6940510d220a450b94892b2523de47b88f90ac525e64c189850ac5259e4b389690ac525d64ba89790ac53c6678c93c312ba4e4c47b4f1991f24e4c4af4f0592d625b42b14eaf8cfe059c398873710a61facad44dbda80a21b445281632b1e0bb47774da7844e050ca108cb68ed75264a3340d58bfe1dac30485ef173e2b1c5c98b9d172a2e5c3ab822508a24d24434882901aa369c5c78f05077e10ec0fa8dbc9b4f17fc5cf8609172a11443b58b93044a1d5c72a80df0e523c640b08eaf29423bbc1a8806d02862cbc1178da702153c165c982252b0e340c7825587972608942648f059732058c6decf811dd103562ff8b9f173a18245ca8451172e2b1c3b58b93044a4d244348859105221b445287570002561c30185ef0e6e2e847828f0906a256ec06a943f1732340c9a88171077e118c326847b08760c445cd81f11b7a13bc26e86c3172150fe0b1813d2b1e125c77740d58ed62e742ff8b9f17262e5c5638609172a11441129349174256ec7848351000221a442c95871caa037c30187310e6e132c0b895b307ba0f8406a943f0c8e0a3c18855bb958e3c148ac8b8eab671cdc0b88db308c6193423d8311173636f42778b910d86064426e534b848208fc7264c2d844e1d5430f8451186a4d2c61655ab96562b840a58ab8ab5312c4a9b8463055e193aad1c6450cd5567e9a492fd196e089c27d8ab927562bb23b5c7291d561daa352c4eb189d1a8635287150d41564e46a88d10ac5561e498893527851daeac3876b0c06181c0008931126a524c33085628ed72e5c5d086090bfe)) (q (ReplayFast.packedGroup 6 0x30ec9fd847b02b1042e0b08da681534e1420f404f805e1b1479f802f0d8a18346b2877d005e1b1471b8d0f044e1d5402784d9028613f465b886d10d61e749c5885f02a602a430c81bd03de02bc0bc806d021d02a601786c5044e13f43aa8cb710d64e2c0a188a917f61f7c18a8b1b063e25944b18be910d220a4436884b0152000439882c905c2128c23188970216306c30286010ac6198415c90ba82170e043aa845101b2532c9a183ed0306062c0854897805e1b1444b80a897f706241ac879090bf00bc3628d0f1c6e13640a1885f0eaa32dc435889309fa0d9432f837902a63aa430b90de91531d5401786c50152369c44bc163105e225a3d0c227029213eca1b41bfa83e509a054c02f0d8a18340df85530ab2182c0278d0f28ae00bc3628f1d1f0e00bc3628f1d0f422c6c71b874f009e06fc2a9860d0ab2182c07084d9032622a41a88359112e1f7c1e782b9015211225fcc2271ae51e86017860d1aca1e8411381610e9e45640a0861f28fe05ea58dcbe505422ff2571c5b90bd92a2e5458c4303262d52545c22729ce25745a44a4b847e090c18549798b8628ba4bbd3f90d4125761b2895c92e7086ca13886d10d61e749c593ff02f5257627f865711a74f24a1348a98e9e3e1c0a4865d2c3608941138c22912f2fbc1508c1e90bf30a41508bf88fbf30341508be68d8b3b3c02741bf809e00bc39481bf1d561b143d0ce370efb52a4027476b85422cfa391c0310efa2172362c02f0e52013c75584d90002069c0a184d91e3a3e1c335815301a913665f682a1183906fe3068eab1ac9064e11381411b4e13f465b81ef280504f63028a8a809f00bc3948a4b1e921cdc027813d073a08640fe8231073252441a887550d8a13f40a18cb710da21ac3ce938b0c3206fc0c4819303de369c0bc80f7149e0c547a282b90619064e0178a4b027a0e7411886c52922013c7a4875509b2064c7a2958d062a369a362cb3f054628920c9c001005e292c09e839d03fa1cdc18682430e521cfc39e8731061e4f6c0c985b904623d245958fa889b320bc09e4193ab26158c151895a827b00bc362804f0e5218345258f490e6e524409e85530ab2182c3918f4509b24e0c26581fd04620c3432381928e473d24113874f0f4113660b8830d0c9a0f3c6d9413d805e3d24a488227009e1b143a784d9027a56343918f44827b00bc3948a4b1e92000439b9383073207f4118813d0619136601786c5009e52443a7822709b21e847a244d9805e1ca452580010e6e05c41869383073208c409ecf9906a21b140278a4b29ce3a2c77281270cd62cac06ac65d21a1013e5f682a314a900be06a802f027a013c2ff8ae90bfe56d46128c550eb230fc3ef8c4901be058c26c8c090632369c5a8822f0ed51f7e2ff95b5184a30fc06f87371cf22ba46048161063256d46128ae918aa1d646d38b51045e55ca027c5ff005e03540278ae90bfe316c61f8c4918aa058c33b85ff044e1d4485c8c090fbb0c742a1404f8bfe00bc57485ff005e30fc06a813d000225f44c093c30c061cdc62a8c5b0ea2089c0278c090f430584391c31d0cf2150a26bc7470caa1a7a09ec5ff005e2ba4391800101aa00bc26b85ff0c12315472d8c3f0f4200042ff802f12fa26049e187290e6e1aac330813d18b91e86017800101aa20bc26b4723805e17fc574800101aa00bc26b85ff18aa182472d8c3f12fa26049e187290e6e1c8c09e8c5d0ef71984356413d829217fc0178c490e9613eca3a813d063e3092391c00101aa00bc26484d68db313f40a1852b283e05e226bc5ff18aa30fc4be898127861b6457486090bfe30cc72d8a5d01a617bc62d822b0ea214c44348829087621b4452873709ae3124768943e89af316c3a88e5b0506129c26b8c09071a4e4a36cc6090bfe30cc62a8e5b14ba034c2f78c5b04561d442988869105210ec43687eb12fa26049e1873715d20efc62d82831db6132c253838d2b3a3024124c171049236ca0c2c31f03091a761b28b448cb7444c30b9110830b08940c245b5914a3abc328958e8a87052432e949a89af09340b8935104931934188409982c2089c18a8ef0805f026406a802f18461d5c2a180850a8a2b9c18f8c0702c2089406f81131dea06160a0835f10bd013e042824d02e2393418882b91282043a017c09901aa0004017804f09ae3bb41248add0c06181c47b8ae3010a151456c8313045a4d244368875100606147574545849a09aa26bc82f009d10de57084fb15d9061633095cf15d9013e0178099009e0614124c6092b5d061600086070c0623dc56e8185045a4d24436875515d6229433c831b0d3e19447578ae2830b3bb406a84d915b1042e2758c20809f00bc30495af013200bc77680d50e6e1d5456e8aeb045a4d244368869114a013c18d8e7915b1013e1bd8aeb010a145c39887290bde3d3c1a884d915b219e443b869f0ca21b6421b8aec805f0264017804f0a8a56343aa80d50c1200040c280df021611440428c1b17fe044c18c822f0b69042e1138755269221b43f5879d269609249e18f632b1a089c3988eef02163d3c1a8865b09ae3abc0a48c388cb705246004249ab1a25944b7895f06323d3c32d8b0a830b013cac68185062a089c304824908a24d2443687eb0eaa3bbc08582a51e9e295c32dc2d32a6d18d64b189650ac51516417802e89af) (q (ReplayFast.packedGroup 6 0x35402781930c6a0e34000802f01aa013c0c982f129710e3606a804f03260e3431ac5fd010a18ac087841b23760faa1c6c001005e0354027819305e217f439485ef0e6e22a437182270c6a1ab4328866102920e343a584fb284e21b443488750f3a212c4148803094a56141d88be918362944229948d077e0354017882f17ca0f9c0b1806d02f118d602785fb0bf200043d5863485e317ec2fe85f9073a07f439b87290732524c75082f1061a08c410c95b5105e259c78286e912e9259e1ce823103f6524c39483990cc209941bb82631b864ee2374cea111ee564c4b385632b1a114c48c93130c7a1b62178c6470cda158c0138ee483272e74563804f01aa064c31585cd0bf617e401780010e621ca439b82271d561ab45cb8aed0ca2191c3308ba30e9613eca13886b11261ba41a88c1906960bc49da4193973a2b1c5f5802f171e013c0c98ed701aa1ca439b938307321ab411883510cc22cbc5d1831511a12fae017804f032617ec06a87290e6e2f9e0b686470d591a964188800809f013c5748c3f0d4a013c0178be71aca03544178c4902c602146128c550eb20c7c6d38cfd16a12f9eada80d48d4b013c61f8ae901aa00bc000872914ba088c721839d03f607f41188c5507322d441a8814309fa20bc62481630d4a2f9c07e80ff28852f9e6048c55073a08c45a884fd02861ca41cc8351062a4522352c73f0e621cf43948737061e0c349ed8ae9187e2d440a1898112fa1cc43948737105e1ab462484870c8e158c33681530b821c0c54986a497cb307c52b829f17dd2c6e20d862a95db24d4498856295bf08ac2298530951713eca86496b83161de24b1c7a710b222024aec0d117d5256e2a985590c151eae2fd85f9005e0004ac987ab053e25623d5c5fb0bf200bc000959327f61c8e14f895a8dc730745f6829f14a90e36a618a60832724d40c9433982c219e4a4d4193800224c49fd40d5809e257406a8ae915ce2bac5708193292e2bb20c9cadd045a13ec296887510063e1cae740d592ba0e3406a8ba1032652a45a94193984e064c62b42f1945e34420c9cc4102bf1d6418f819281ab013c17880d5292e315206ac38d12ba0bc406a949702bd0bd61d783ab1b6625ba0afc02f29523592085c5110bd2213206ac2f112ba0e347c380d502161d4411387310e522cac0af8351206a058433c817b29361e74328886d0e1613b4a13410b8ea2042c5a240d5805e013c3a8895d1f0e000417a83390bf617e41c6873102a62cac0af83510b4e25ac782866b01a9169e1af83531685057e595822701de20143fe88010f3a1f9c45287ab02f605f40f7815f00da043c05781b51692197472b87230d410ce65a8835f032a3aca17ac731184a258c4b28b450bf24fec0a082f512e613f460e42f586a20d644b58c0c85e325741c680ef009e00bc2d38c55173a17e4a54873118461d4c192822518b22d3c1b183910ff6224c3fc87f110021eac3fe87e706f2528c0a082f105ea0abc19c85b518250ce61b186bf03120ce437181b50ae6095a543c66705a905b6186830b02da097a4b5c2b90b6b0d246dc834a8b4f25742da85a7009e25ac2fc838d005e1cc43349553150e08bcab794a917462a2ca8383512b012a2e5d18e3b2a0d16d6027895d12d60e34aa98a8b29520e3411785b49517554c3348f87150f054c59590d092d7309462e8c3f064a0d84a73495d8e523aac1c647a18e961e82468c74b028213fc4b947a5a76e1e92310c20d022516d6017838d0bf6508c2fc956f000219a42da84cb0c41225e10681108c4347247ad91ae8b6b17ec2fc873702e20c4412181b91b66130c1d5947127f60f5c1f080db057600a4062810e871b013c01780010c4252e444b875111520e3452e8a510b6a293433c949714c2217e19295850cae358a2dac3250b690e360178621112e22a4a5c82271dae013c00085ef1c8617f4a6b80d308a6501443488290876217c2d3838d0fbe0a7c5fe485f9f0e00bc42f88a9a97a283a44bcbf7184d1b1636e8a608b6b234446a93fb0ea2089c52a81490cba586c52b8193144a16d475984ef192629622dac35106a61b14527419386be064a1c6c227280a21b43a8895b12b22f949fd93930b6a0e32085cc1d02162ff242fc02f2972217c44b802f009e390c2fe94d708a600042f788a912ba0d44362495d805e013c72185fd0ea2089c39885ef280a21b4434884b114a20a44548c1912ba0a7c0688c1d1836052432e943f1ada10ec60f83ed077e36cca7084631822128a4aecbe706a62fa2454c227280a21a4414886d114a1f9c3a88f0917d2307460d80d102921974a1f8e5708763684350885d150e5782362c5f90e620664ac0834b048209f415c86c490bf00bc027885f1c85225e5a2829f167d217e3a8822712ba525ca6147df8ea242323bec1fb07351b1601193fa8c431ca49f6804f0e524e0c1cc821906a21b1462d8a5f15d6310462b8b530bfa13f40a18c3508a614ac60b886b06d24e2c62f81bd01ee1882362c7290732013c3628c5515ce30f45a78143064619740a990d10cd21c0431546c58e520e641a8938303f61d4402780010e6217bc3628ae9141e2b8455c85fd029613f432e8cb7280e2b7c436818b1ada212c57283ed2a96128a362c1530ea22cac19190c91516132c362949716a11b164b9819309da13cc61f896d12d6) (ReplayFast.packedGroup 6 0x116a31fca6f1c5911e628e85172845063631f8478812f4cc404b8273031a1d9a772c75f07310fe62d683f88f4b17c427e84511e81046e772802f0c95046608d8119023a1e924b3c23312cd519e33086630279517e1c386870e850c163388737060a091c14d54578bfe471a987d30f04c5515634684c486870d0caad54538bfe4d14a18d431052d282632582c093c7278c4f2865d1411278e32f865713c5510e00c80e304c24d128b4c48f22d1510624c91838926460aa1cc76528490aa621987bf0fc20aa2a18c0e304fd508e6bd8df308b14ed62308df39072202a585c6430c821d0a368c6bd09ea1b82351c34b026a1b5436884828c771d2c27d865f0d7e5504294461181b250c2268c759045a0e543fe88a50cee1a8c40088710a624ed40b19423064a19dc3ac822d0a2e0dec228861f0c2202d41ca87fd0ff21e74429887716164e74ad8863b09a2047c02a8df2a8470c943ac822d2b12564430f94f895bf1ff4400885310e24e7456f8de1266621caa10c6830d02158a3bdc76128261a043bd54038be2115431153c984524f229ffc6770d454fe634293f1879e4e54106844ca793514c08253b7854a3af29dac1630cee1d4c1ca87fd0f3a214c4528b0b2b62125c34f539d82c64e72363c6cb0d8e1cbc26487970cc63e941ea9388a7271d549c9539f8eb61c1a9c9c22b08ae14c29bec32526d54d96330879698d74d9491f4ba78d0a131251dca3b174e291c14f8bbe94d331ac534536d8b7a10225d2c5910e8528ee5d282a5054228ea5d2cba5054628fa9a1d5c90052039c030829a853b08fc14e531389ea1194981530ba8a6040a90bc655242d3b1e2bd8ec70bd94c261d683a90ab615342f6841ea54b295460e82a5187d4a8e60e8353181d3bd677a9208a06b40d49059235093e42aa943c49b240d4a062a385510bd949b622a88baa4ab13d432a93f4a4a7482c9148495215548762dd85ec9cb71ff43fc87eb0fe2396c18151f58e621c9431451c9a3fa47d2039c07300ad471e3b0862e9e831d541108f40a37706bc0d9909c851f0a3c82a4b6989fa13bc5b451af8ad635e28d4c5711af1232627788c89e8b15e47a24d1583ae345263ec22318f932e63a78cb881af0c7406b42498d2209226dbc5c31b6d46462b98d46a2b31b2ca7047e38d221f8a8a4c59524391a260b58688a2330dacab651138c12515207ac51d01e942ee031930aa11b27b44fa846513c139065ce8b95171e2e845638e41173d3b068bc906d238e3b0497a4ca999562d9c2798ca8a10344e491982ef215141560308f1c90c7140c431880a87870f0c5cf4ef1807a00fc8414e9b9de23a6c9f85035a06a42c424c909ea06b127424d921084bb163c12e4fad8eaa50e4311489f913e3af27d4cdb309953e665c98ac7064a2e821e1c3c31729304e6098c229ec7227ca2c4ea997263d3c5ce489f913e3aa21aacb4906aa303a7adcc3f187a11446154f49a17e434424990c69e8b15c42b591909e7f15b42b9857925ad3c762c7825e9e3312f42754f059e0a127c24a92869e0b49dc24b926c9deb48cc24f90a89de34fc424b849f240d3ba640f83f6982f1d547a044898c9a12223fac7f5182d317e94d929f25564ab482f8d8522bd0ce618e8338982f317c60b47818e7e1cf43c04edb831613cc30c4ec18ada095a75ec75707293abe9048a6f22713aa63ab86229d374df48534e8fa3d248bc34c92329d171d54a204aa182862a82740c21b29d939e611687590a624deca274c1398262d3a6ebc3fd0891304e1aa8c12916303046eb47f598be089410f8ac2828b1d440a247ef86fa19e418b82b111621fbc3fa8d019a02396e0f783369caf195427d95429c87415407b90009c774d646d94e3780b6092a65dc50128bd31ee19188d095030f3c2634a639502298a5b7c35906b62dba63ac0d301a231d263cc2a318f131ae6358c7b195931f6112821b145131ee14f8c7a98e742f491d82d722992bce11685309563224c3704a8195e60a945584a278542289a244c1330911287e50f8a810646284a50fc31f0642287a579caf31909318e1518b5694df15e44eb4a6394da298c5374af385463182577c74b19c52ac614f8c6294c70a845314a6994d229dc1508a9894d72ac45358cbb053e31f2535ca6b18e52ac671b8ab094232bcc5778a1305422842579cb03143a0a7c5794e3794d62a026eed38303fa0c3a45bc61f116d370e39887372a652cb636e8b2c9b7b12d41f34db98b1a0f6a6b1d2a50c2e4a8a6afc6470585343e070844896c32d8464c835916d932e63a887531971312e8d4865b05ae312a649d0810c3e186c9844c5f845a08841138abc9897494c30b9254986707f475e4bff8a8e2ffa616cb7b1b1d2d8e1a9835f06c22d8a310c1fd0c41305e580821b16d5300e110939e97ff15243054b6186be0d4c5b04beb8e7e1cc439e872917d52fde04f809d042d2fbe158953697d74f6c1314adb84422b6a5f2c14b15851ba618e86e8912f07f444b496b92d61e62576c5171d1e2bfa4b3c0e12ae5234e32b875111a522a61d795b913ed21f62e1827a905f058c33b83230a851ba63a386e88f5705040a48b5c8dd3086c0a1865506711b8e35e887c866708840c4934926da0cca31ac3e3083d0e360b0867922310bc66af88048327090411f82432abd03561d583a907c9013e20d83ea805f)))) (q (q (ReplayFast.packedGroup 6 0x35522b2c45b011218fc2b483b3100e204c74e845f1b520ecc4048837100e4cdc1f08e1688bf35c46a48f2a88b702242c0863f0ad2147428b845b08be0ecc4038809102620dc74e84590c3e39f428e85170c7e15a41d98809106e116430f8d610a3a145c2b483b3101220dc22c861f28e203e41f08d1888bf18fc2c0808908b6147428d8d6b08be3bec1f08d211bce20d442094751e1612d42b28e2288b7104441c8f13091e3c2c24e8db5025235ac28e851b0a2e3f1c22d883510263a7477d84b5090a0ff466348398ad212646c38039076a201c4048813106e3a7470e83e11e7102262c0863f011220e42088d0b1e1e12647d148398ad220e2044c41d082a15a428e85191e1e3d647d184991c460ecca318807266e0fd41fd808908de399a685c5810c7e15a47878d8328e203f474848399e1e360c6a48f588b0320e420d840d1a16360c7ac8d951042205441b8de71a6e0f7c2c04d0b9a4a20d440993371a5636546854d2b87c6146c7058d2a9a4b0f8c7098821102a342c6f383dd1d3a3492685c3e30a36342caf083dd1ae1384e1f18e129c3b361c6f38d3a9c27384c70bcde71b2a34aa709c51d0a2e342c22d80ff1ac1382eaf083dd1e55379e28e85171bcd351628e85190a2e25045179463267a332241ccfab0a3a145c1f18d4507ba3d0c74e881710723a6422d4dff8b7a158a6fcc839102d379e07c845a9b230fb46c84da98a3a145c404883708b2187c6b04d498072365440f83b4997b127c2498842911735c468583e11b05210e2ac85bd1eaa3cac7ac95dd1b75117e74e8817107239dc28e85170c3e03f422f43fb8a3a146404d85b707f5174e2d68f25264e174a41fcf251a920f2241dc837104118de28e851b0a2e331c55385fd2991160674e8f3488e3147428b861508b220dc41e888b110a175c2ec85370cae1672026c3bb08e201342c0863708223bfa31bcdf9197a3c6a2c0c471009a147428b8f1f0b0218dc41a8f4b08b118de99b8f2508263bfa2c0c04d0c7e35ac6fc858105de36d22c0cdf90a963f1c01b851d0a2e116c41f878b2c1e0bac72f82d91dce3a9c0938e0a88f3197c6d74471809a3c6c026863f1e1e3c4c28e85190a36145c23c8f0b0c6e123c2388843106e116430f8e7688f33c4c2c08d9f0a96147428d84791d3a3bec25a8565090511e62a584791e3e10546b585190a2e20644328505035e20ec6da4d9f9bf23bfc65eccbd1ced355674e8efa997b147428c85170c3e116441a883d266e22141f9853708d516062a58f131bf212746da95dd1df616142c0483b8a96577477d85851bf2160674e881310fe11ac73b44798a3a145c30a884508b23c2c41a883b1026219474e83c91df612746da95dd1e1d013631f804d0b0211e22b2c3fd197911e62b2851d0a32145c6aa88071012204c99b88371d3a116423c861f07da0fd40018089013636a473e8565285e3a34748854b0a92577425a848328c609fc1778d9e9b53147428b85651aaa202441b84590c3e379a6aacd7b0766126470e44799aaa37fc23c861f1cf935562b28e831c2e35547b094411b52384a7b0c03f08f250bc30f8e8c9c2f385c23c861f1d213a0e70284790c3e3a0a6aac4b50a96151c24193d700360ff41ed4581809a18fc2a585650b02355401c942f076a201c40993371d3a36547098dff1c0a385c27084b50905355631f85651aaa124c6d4d4750ee620341d94d558b02355420e8da89c5b205c4098823100e0fd400183b49b5318fc02685811aaa13b428e851b0a2e38b474e8da9093e4d4c404883708b218547cd8fab1e86373e25a8cd89b53152c2b2851d0a2e36a41d98809106e373a716c5650a3a146428b8817102620e4411880708b20ed430a800307ea36426d4c54b0a3a145c6d48dcf88b218547cd8dd51f5657747a14da98a96159428e8519106a20dc99b8809076a000c1fa8f611b52104c7aa95dd1e55160602685811b9e11e430f841d1ac1373e2b2803f076a38b440380fd266e36542088e829b2b147428c8d94809b18fc0268dce9ec3104c6dd4f3d9afe353c6b895dd1b053a6607f8e989b9f159469f8dcf1f661264a3880ff1d29373e2b28033285e3e5c2a58d8d27d2373c24f8e229b1b147428c84e11ec2226c40393371e4a0fd47de8091083a3632026c04d0c7d388e28c851719bd36a624c8fa31f1e36a47ac43c98a32145c7b5404d9c4635ec40388130a3a146c1778dcf28fe013403183c91e7951fe2b2803f285e3e5c0218d7b101a219440393370a32145ca3f8fb3093214140d3931ca8ff153c2a6854b0a3a1464021812927d200a4270808907ea3d82a17c493076e50bca3a4d919f6e36442098f64a8eb146428d863708e151c628e851708b637cc1d94fc781fa39da422c5190a3618dc2478fc7108a11c27e3c5190a2e1b6c24785029f87028c0144faf814200a27a5c61b1ced0ee628c851b092618dc7a583b89ed71b6c2814f4ba85e11c2792c51d0a3216b41f94e9d8a3a146cafa4d9581220fd2239d42f0a32146c08f84729a934cdc430463f9f8618fc7928d491ed6365441a851d0a2e116430f8e9c9b2b147428c933707e60fd42d680911f8e106c6ca4f41825200a26a4cf411f5e3f1c31f8f250a3a146c28b8fc30c2a0f8c1ee84591a923d2c41a88132bc1508e02a83c89e8318fc2068f249c5b147428b8d7b1be6) (ReplayFast.packedGroup 6 0x1d0a0d1d3fb0c5d01360d1804c83db01047e140038006147428b8c308007101c1ec855703ee11141ec87250006194438e81f303da1c5c28d851708b254c445786f71706199467a8cd90ec632c41b18b1c88b3101c0fb83d9000615fc2bd83eb0e521c941fe88af2672108c07080e52ac5101e0fb83d900061aa4a9886f70cd10ece119839683ef0f6422c81f70a32145c28d8cef0e521c9c1e78407164212241d941f788b21a4c22283d90e52000c32887210a3207b40fb87170a36145c67783cf089a2c84070869f0f1a2a944f888ab01fe199440183950ebe32d222cc45f07b21ca400185190a2e33e435493f8888b1114001864507b21ca439385190a36145c67783cf080d1116001864507b21ca439283fd088e130499c440788b611321ecc0030f5a0f643228407079e11c2203c4450a32145c1fe8cde87b31eb4222851713d2101c1ec89dd08b204f41fe86d288b3145c2228003106a27a42bd934719ca0ff4001857b0afe13b4328871d03e607b428b850d0a16108c5be8ce9015e0d9422c43d98f5a000c1ec857f29dd0f663d689e9080e111428a851713ba0f62203c3af075a0eac2d443d9827a0f6431f85810ac6101c99c821309761d0a4f4c4451c4520d628c84450a2e337c3d683fd079e331a3d6c51b0a2e111466c47498c86191466b4637834a222c243863688b31eb43a4444588b21a4c00186690a32145c28d844519de000c28585190a2e146c67786cb07fa50f43228cbc8fbb069431bc6d506951166222851b0a2e2c742228aa70a32145c28d8cef000611645c181490c6e33d45e095d50fb918de28d8517088a000c553845917061464677863706b6327c36a88ae8c6f1b5c28d8517088a000c553814908b22e0c28c8cef0c6e19b432188ae8c6f000c28d85170afe15ec31b8cf1106a3c7c6ea8ef32baa07647cd848d1f6d20d630d86151d29116628d85170286069c328871d03e607b438b81530fba116467a47dd8a36145c4f489eb0a3233bc28a86cb28ce517c64783151b5511661b2883486c70d8c41a444588b2083422287dd0a32145c67c868509924e523eec5170e2e07dc0f685190e42000c22283cf13e2000c390851903da07dc38b851716421f7434995a31b6527c6328857f07ce01b459083230f1913162bd862689771cbc25d84c0888b11141fe94fe888b11641068737088a1314264873708b2083422284c708fa000c32283af0886331c07480e5040e3c8c68b89f10cca00a42bf842300820f9a22cc459079e375a4f8c54f0ac2199241ac5012a4a32ea22cd4611402116400186510e4214640f681f70e2e145c1d684c9079e20d44f88cf916421134244813d0afe0f9c03683b30f19280622c80030e4214640f681f70e2e145c322883589920f3c5908cf91b661f763ee8c9088b3000c41a9503140219141e7845894031cdc1e78fa490870eb42bd8dfe906b2c143988835040a0ff478c8448906b1cdc9ca45578e521c9c9f843d98aa6155c1ec863e809b067c0144003800601347d3463f827a111c2268407041a51542b144c1840e11042754459898212fc10687370899013631f85190a36145c41a804d08b233ba238c44708921cdc22dc20d098d013623880030c7e210c026845b088e1124398820709d5013642184711402111c23888431402331c285804c940320d4001863f07ba0f8478d8d3f0aea12646c68fb2809b210c41a804d0c7e146c28b8a010cbe33d2500c3af08f6132409e89fd0caa2802667c6cb09d5331e22384490e62547265ec4e309ca1cc4a96488b834a522a421c8350c7e146c28b851d198e132432e8cce9073142c271483588e2013441a851d0a32145c66089dd19be277c1e786d31b8611ec09e48358a36145c66c46d3888e4ce425a83d9040e160427545a99b86111a2c0c6cf0da6158a238c51d0a36145c23883fd198e160423883fd0a3a145c2648cce8b0311c41fe863f0a3a145c32e8cc088e3146428b847119bd159620a810e88e3146428b847119f2197431f450381c21132238c4c908bf146c28c851719dd116e1ee83e11a7e3c6c7cb80330aea50ba22cc4c90cba33e21d9c31d26c2324204ac011012902263ae862c800718fc2b484710c7e15a42c080031e3e3eac0448499093e124c7db8dd51f360ecc25a8f431d3a204c22d88071eca0ed401c8d90876704a424284e11a2a108a044c5691e3e3eac28d85170766201c40988411d3a51d47a18dcf1f35000e2c080030112116420a8d9e88b3105420e863f0ad2013428e85190a2e117c1d98807101a2024409884110ca20dc74e947508b218342b28f5d0a061b5c2f6884305de38122b2c51d0a2e18fc2b4845f0766202441b84590c1a20344328807266e013428c83f307f616a46a285ed1cd21b5c281445f8ad2126424f84931eba372c7c9845b1d3a3ce4aee855907c2351469d8e691136207c1fd445b8a3a146471640038112160431f85690a3a146422d84210aca20d441c845f1d3a205c4098823100e0ed4001803907ea35da41cc63f0ad2124c41c851d0a2e0efc25a8cbd0c1a116441b8809076a226c01c888a997b18fc2b484931072127c0268cbd1a92353c79e81290ab2121428585ec997b18fc24f804d197a36ec2f681290a16121241ccd7f1a923d522b2c58108b602242b288359ad63bfc6ca8821102a20dc6f38d2107c2)) (q (ReplayFast.packedGroup 6 0x107c99e85132bfa067c64384eb090e1c7221fc6b1048e01cc11a843f08820ff439085132bfa10a42ee933a85570f8403183ab0556020c75082650b2a1f945f186b1073a1d8c0ff8399116a1accafe87370d0a1a04225933b282202ac9f580290cc608c40a981fd03f60ddc19d813507fa120a64ace3d1e7e275c642cc850c3e44125f1c3e119262f8a642d2c30c364b5a5f1c3e10c560f7c62d862b1da21e3a5d8d1890d3246323c7d26f22a63d144eb42ab8556018c3c7802b0026021a57cc45726f11e3e1f087d10f1e25f63b188b48f1f0f84315838b22920a0c155897d00821e3c5748c951a7d1e3e0218e3d0f1e4d3a4bec063010d0aae1c183ab010202141198eab0e4e1ca4395875f0ec625f411f91490fa2037c9d6945119e63b64155497d810218ac1f083ab0056007c012948f192601623c7c2e31e590166042806d00b22f845ee8be31762089c33c8161063a195c3c7408b81160c541898b02908f1a1ca4747e1984e3a5c62d46a586ca326a2d9c12d0b430aac08844aba3fa358a142c75f1bd5022e57c831f190901660428ad280570f84649808b005615ac142918b235a00fc2c38058850b15ac1f089d7095644848178e0f050a0aac89344ab8c2e15ac6b88d78855b164434283da8057022c1ef802b234e4b142c382ad238a0aac8359171087b11aca5f8432855b022c1ef802b234e161c962828522e23cfc235887f110e4c8c3e1933524810aae1208063075601047d7402b80560f7c1f0916a8057022c30b856700560aac920402b8756018c1ef808b0056010430b85670c560ab48d1858712fa1684014887f01424cc48e08285108d0ab601d83ab00c60f7c045802b0082185c31582ad212625f401480c3029d0ab630b862b07be161c235887f11064c8c9b793351a720a144be804100c60eac0f68029014246fa015c567055a10cc920903320ca00ac2c3846b10fe220c991936f266a34e414290631b3e40e2156c6170ace0aae3df8d6b0f79022e1ef83bf1b563cfc2d989d72586469478b8f1b25ae41a407e861b011600dc8c881e90f821efc72c883d0fc24dbc22e82ab055a176421e86a5095516ce1ef8dab00c60eac0208db5005209042d94db5814216ce6da92c3234a4b5c2d991c29b6b3cfc4eb4dab87c246226d4c02f053535866b092f49b3f090405580289b231a142614d8d8ec2068a000c29b268a00045714d89805e30fc8e38c4084f716fc13d447fa33a0a148de416b87560f540b584c308fe158a6c3c0391b0715ac2c38e009aff1d743174d77a5ea37a48d54d719012202c6b5c76d26de38942d045258ad603f42924d6181fa41d26aac7270e6e18ba13dc46f04f6029414d4d4f99e64d0a6a2d1790c3e462269fd05725160aa48a94d3d88a62c3a69dd35926c11da60b18769273934de2fe8db89a57037c14d4d258b7e2502690c22b28091f4e2f485d58eba175238ac02f0c5113863488e84871f476c16b90b085fb138424442fb8fa637ba143c3cf0a05022e8c887bf0fc21f043c487bb264615cc01b80fd0c3607a405b82ab055a1c54004808b011a0a1c10f838f0a6e16ac12582fb05fa4f4a3bac77528213466a6084329a2f093414d444588ca1c6c2224d0b82c2588c06b41bb83120d740dd4d019c764d8267cc5490ab219b22d9c573050a186c2d94b5f96c62dbc5af4cf58c8a19b2678c4991a8533a6158923a997b1484a664cbb81be04fa64fc1532069324615284551ec50cd61378334991f4cfc0aa4b2180863d0256fc37f02c21eba424d427094a21244354aa781a649b226fc52f29d6137a500c76507310b6e16d914093e31d9475549e984ba18ba4eec02f0c5d25ae2a385530cd912c61ad84b0916b1a1c35948af854617cc3aa939308ae3b82455cf051e9122862448db291371194ad8485182fa0894a7c48358e6e4154187480f8e5e131a3fdc42126da10a23d6d50f01711e362bc856d24e5149629280b88f0b0a6c6b24777a5364a7c216929c8c7f10b431f429d84820a723bad3510fa11c861c381691cc21c76343830c8e2f00d40d680ba8e2b15cc3bb91908baf00dc73787c08b5308941148a1a8aaf1ff445288530f3a0c94116845b0ea24e740b193ff047a56442b4805515bd14e68dd9017036240fa08ece1f1efa015c5378f150a723cec1ef8d3d10ba1efc9b7811d081e3d7c69c85a88a73015c08e8a6f1e2a103c7af841b1f723df46f28e2a823b362438a8f15023a3d7c2068fb923221efc9b78f831cd616bc2b985d71efa186c749411d823a15b402b411d9b12024429c8d3d0e2a3c5401b8237248200142ab87c107be3cec1d18005023a1dd402d80728e2b362401b857924821f0440783b70e2a3eec75f8f95092a001238ac49f092637347618f948def544444d45399b1200dc74980f70dee3d7c04880b70a721e1237bcf831cd6095c2bc85731e2a10347dc45398a42148c02980550a711b4e2168a528c7f3ba46bd45a988363ee22abc2ef1f75047608f811d1d724ca47ca45158e9a0c8445087fd296e1fea0bbc74b02ed13062b6885d297e374a25fcad302822cea258c6bf05620c5c258867911463f2a25dc7650c5112c63f487f11a01117e27f82212a85116e9c9937b276d116627a88b4888b13dca8f44078d0a12fa1ecc7150e26119425884dd06c7216c42841f792d605ea0f9c3890c0e) (q (ReplayFast.packedGroup 6 0x4fe7cc884682370d5c72b40679be61172015c22109e61ea2012c3570dcd00060158001002b1d844ee4001802a359400a8001005600941f080631ea608cc9d487010f2e1cdc3f282ac802b00ac000875b023600941f08063075654e4156879726ca15ec375870100ce4ea41cd808703fe080c00a81f31935019e1f0802b0236395406f819f0535000608d813f00ce395401280df000104fe6b280678056046c01283e107061d8c09f85bb00cd028e1d583d52c5a3642033cf532502000405180668b7716ec012413f804a04fc2ddd2811f8904fe0318025046600ac3b1813f12a60e0c02c85ba92a71cdc2c883db0fcb0384a3d45bb804a00ac1f087630d5611fe2bd85ec827f0094015838307c21d8c29080a38d0a1aac2bd85ed00b316e42dd87428057046c01283e100c60eac54c847f179202046888897027e254c656802b070608cc0888b1101ba016405187e480b304fc54c8bc9195a0162015ca99027e2efc09f8a99023601b41df8be117922b4c01583250ed22f6465687e300b132b608d8bc9027e05ac351c6a31ac905ae3af8eaa827f00942f48ba117920f84012802f295e2e7456382270c5e1c9c2f090eb010201b41df83ab12623e643b48847173204fc0b580dc98f7058418e9590979311fc54c811b07be0f845e4802f295e3b5c1418a391ac232b42b68c7b01fa419c70790369793291ca008f53050654e45ee8bc908a6358465682a920d931ee6b0906d257e15ac01c8ecb1aed11fe0318041010e009408d81071b5255dc1f08c7b171a3e6423f4c7b95322d6e01794af173d2c7e1b28c7a95330f7c1f08d4514de4afc30f92d08fcb4a041ed46a39caa04ce0178d2a823704cc8a486a30fa6046c72a41b983724d4208dd1490d461f4c0318133010e010400993f7004a16543f295ff2756046c5468b1f15312a363808ee482371d7c08d83988d47452454685ff0c5e1d8430680630266021c02093f707c21a8a546c0630266021c02093f7004a452414183df07c239541c58a8d15d230fc0a48b5a97c7197c5f14a8da2920efc51c8b9d1746115c67685bd082217b45cb857b09f62a32676c45704561d5499e8421172a13b42f880d319c5330e14694db08dd32b67e4917899374f0c2b185bf26751a8e8a486a328722e7a5f1c4fb02ed1a8e3518a391f0e415c07e927c8d472bac52f86a3029236220dcc1b926c12a660998e5502664fdc8a4828307c20e2c54c8b5b16ff39d40a58ac496b7408488882a9210d2a6609993f707c22a645708b7f02821a8e87f80fd204119365bf8cad19ca1b7467645b397ba2f4c5698aa1167504ce1d58063047e57fc2ca87e5010202143e8914901be112c01283e1026608cc75593ad0e521054a28933d0b661dd2225d4dd045e085c08880bf190d04ce0a98025010a1f4404083e100c604cc225868719c1112e03183e1004a0204042914914d61f442ca87e5047e0eac01794510896321c2378d97061a1a2c2b18f990041112e3e891490b2a09d40559535089634ec3ba41338fa2452411f83ab005e5144351936126a21934099802904ea0b12351d4510b2a1f9411f83ab2822112ca9a80ab082a365c0148c871a220de43514a6b8b7216fca2848b5a89a2b4a423cb9d17262cbc36e8ba284e309c452e478f8c5629722eed5350ee9138622995a0897b28d414f8b5a8557052453440a389c204cc9a8402b844e2f72012c62b0556028c0128085005628445358323269e3c82015c0250bba0992012c3e100560f3c25e87750fa24d84099914905560094315806307564d6472a8081005209d40179450897b00ac15583df07c21f8c5f1402b8556009431583df07c2018c1d584bd00560994009801f17c6523c2c883db2a72359225ec0a3055618ac1ef83e1097a324c3c7934d17c11e163818428897b12f42eec24d01460aac1ef83e115ea1e3a25ec08501460aac31583df07c229ac50883230f1d028e1f083df0146021464984bd055618ac790824d01161e3a2d0c31f1515028e155862b0bba12f43e8914907c21ac41238073033e018c04380df28a2028c11787210b41028e25e914900c6021c06f80a2897b0f841ef82ab04ca0eac012802b003e211a051c0a3004b08fc012802a81470f840cf80a3097a1e1445a83e1033e028c25e82ab07be0eac01588478026211c5f1c62b19264cac3c748b587c2067c155862b075645243e8933b0b92395413f80811b2e321c38e478587c2067c05184bd05561e1445a48c18d661d6c33647858c5616543c248b587c2067c99c82ab0c561e1403183db07c20eac3e8877526c204cc01485dd8102395225ec3df0756004400f802b0b2a45244608cf326ea4cea0cfc7370e521aca051c3e10d62099412380730b2a57fc1558085046a3a849dd83df0756067c051875b087e1acc20287370d0e1a1422595fc833f09942ca8ea107c24eec35883ab033e152467c875b0d661a1c34295fd22265042220cf3f1e8a45c42b3916e887f198433185628147007c21f80a317ee027c20f851309d612f4b18443f8852108c2018512833f09942ca8ea1010a020c1f083df00c60eac014819f0ac650849b28c2d087e57f4a348440833f0eac03180831d4200a41f086b104ca0aac04283df0cc6067c21f44418a26558c214443f875650443429059098611f42898cc2833f4eec1d583cf087e) (ReplayFast.packedGroup 6 0x241c1d583ad075e0644238899713a226320c8c1910236259411884ed0d7e26ac1ab835129890d5e3b286550e8e395c372822b117221c43fb852928e610bc75588e082371afc116811a86370d5c18d8eb286c71b9c4c289611a8907ae4b086e7130a07ac2cd89eb1a7e27cc4d3813906c611622cdc6e7130a25840f587cd096226820f5c9e7130a1b9c3a386bf06fa0e7c4ef89d913aa267c4028191138a07ac400887b0bee263c48383570b3507ae43888550fee509c294947303d610b42594805889e358c4d5898f11c627849c985f3282d1f364f386e7130a0d6c46486770caa1d1c35f8e570dca08ac11688b311ce241cae68d63132617dc4e447a7845a1d44192943e8dcf02f44c3459b863620122c1c52d044e243a1aec0bd130e25b41d4835d130a19542af854d017a19941d78027034e005c0a89299064e0dda05ec83901790e7e4c283ab075e1b9a05ec971017a26141cf8d3f0bd21b0c28c875d064e0df41d483ad083e108c2768511015e1f343a985830b361e9a3e6c3ad075217a420f85110846277c0118017075e25940668d7129be054c01787031d350e7e4b685e907520eb46bb84ef130a1d444d585e90d8614643ae837d073e249449087cd120e246c2fb887710d223cc29647cd8ea247ec434859ba8f221da1cfc4ef130a08841cf8afe817b260405e897088d3088427e8cb7073f21ac9c58bfa817b02f41cf413988ca04e21cfc55f0a9a156c2aa8974817b27fc4c2839f08d2358c2cd85f10be627144c688c909de241c4ce831b23f602d443686130179166e2cd896c8dcf19dc33c86e68b3727fc1cf84690b3611446b186c30a320df44c284ef0a5221a44358877271635ac492822117f51a5e1d483ab1221166e6b1837d130a2714464899d0cf22bb46b5892088d31b0c28c837d130a0eac1d683af11c6232447288d90cf211a443b88691532114423888e088d317c42f988e1089e235a1cfc1910d8614641be89850456115c9c98869073e19dc34b8468873f4e4c4348519130a0eac1d7839f13aa36cc4cf867908d321dc2f885f31b9a27121cfd39310d2216422b822b0a321b5c27784df09ba11a44c48dcf11960e7c33c88770be217cc4e3844f13210e7e9c9886f113221a422b839f1c6e21dc3118ef90cea16b42cd87cc93134e4c43a886904560eac1d78e2d1c6e21dc33884c702b61ebc06880d3131138de2f885f31313267422789889c5b4e4c434822b0cf221dc2f885f31c5a241c18d845a9c5b0eac1d683af08e226324cbc5f10bee265a712d3331ba5387e2168e1e9c47441c24990e69c3f0ea41d590f70926439270ec3ab075a0ebc87c90fd085a43d270bc1411db505360a68af29c27089c7774e0fa756259257fc75115fd382e4668d63120937fe1d583af0cee37fa702c361064220126f3c3ad075e21dcae686bd1bcd0bc6178958e9a7f0eac1d786770cf234fa4f3c51b0a32279a6eac0d301a2375247fc3ad075e23fa4cec3ab075e26746d989c691b30eac1d788d89b130eac1d7816302c2362211ec75107560ebc34f823d1bff19e46c4498987560ebc4c48db3132124961d583af0cee19e44924ab1956221aa6f9c45f2a8623ce11388f2992317c464845839256160c4dc4deba25629bc8ef4de986f60e0448389949bcf27cc44589b89bab273422789949b9f0a94151890713213736227898e9b9727b4a6f88e493a317cc4e84dc38d0e0c2a6ddc907131d36d62168d79103e37da1a3c199068d36ae9b1923e9abb00c42b98d5c91bb113c46e4da98ec60e622c5c58b1c6d367e1d483af25924b4c88a84952601364639787089b1326b46d989ee9aef144420f4d718ebe3cba6b5c83900460ea428880c90ff5358e1d583ad1a1d333e1d683af199d34b627f82210e9634b4a75942693570eac1d68952920f241c4b294890aaa037c767829b003a0984ada896187560ebc6d984cb01a9244604283e6920f25944838911123208c42af82f7004e0b0c9d5839d130e261425889610f2f0d9c3cb4911920e259448888f891ef157c2a6855b0aaa23da488c9ab1ac642e49d589109ac74eac48e49ab91aa26ac4c38d632172257a6b1c95f0e8e088c1d583af1b6625244178946935724d485c891d13562816118839c920f259450281a70046005c066854d0ab60ea41d694390bda108a47fc907111623fa502c965140a358c46a844f0ebe157c2a6855b0aaa0eb41d79383073207ec1a886f309d625a44c0897112ea23dc22a8755031605040154d638046156c6938a0103fe0da413f94349ac30eac1d7816102c634fe4d38db313d5236646c8db311c92a667da88cc919f13f427788cf0336239a502c9651a7e2a624ffcd6113fe1d545024d618e9e1d444fd4d458962269a69fc23127560e744f1855f0a9a4eac118839d0cca066c013801702aa0ea41d7896d27ea261c27a89709a77114c22b89d0924b24746d9892499db0eb41d78e4a995b17c4745477d8ebe0da43be908897b307ec1ce4bc99792140427f89de9793248c27d892a8473132434282389533008c1d48017075a03342104839875a0ebc3658838889f18241d583ad01d6113a4e0c20503fa07824a9c5fd088d066e0cd953a8e471c8c46a47e587560ebc0b081630dcd1c4607587108f2f2704a0c46e7933e36cc4ea45bb962e4d640978158855b1a1c18681fd0739)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c2ad81eb12550ca60c288eb11f2088c6b089851a7e277c3a983250a8507de28c81f6830b054447c8d61012626e44c293d112560ca43a981848653054404989b912ca0c6e3af836927450b1e16384ef09fa249a163c92b09ee27ca140c3691dc908f622b845313c226ac4e241f7828607da0a8c23d14060c6c4c286550e8e08f4140851d02a2157c2a6866507560eb406a82c71bd234fc4d3890b063a135c45192e525b610d46f342c787560ebc7d4423d930a054418d823d09f60b1c43a880310da22944f180930abe009c1d683af1c0a259419482c306ae266c44589a32b7e1e5c48e43578cf20c5c26b432987560ebc6d9831b0abe15343328027002e132c0aa8d9e847b278c18d8151012626141d683af137a222c4fb84ef058e21b4452823d0646243a140c31b02a2157c2a68665012626141d483ad075e0a0496392f125f2123424a92fb1c460ca43a38357135e273444582c71392144c43581d71126108c2e686d086af0eac1d683af08e2132a194c3ab075a0ebc4de89d3111611c44fb846513dd0a0618d8151012626141d583ad075e195432c8281137a274c501888b089e358c4d5844713ee26644788a070bde13bc1518a19045636bc7d6431b812626141d683af073e26c44f2888b0e8e276428c86bd06360ca44e2880513bd0ca618d89e5075e0eb404989b11116276435e8519130a1d1c1cf815113be13c4163886910ea200c43b85f7131e3814483431b86f60e046dd415192da0ca41ae849506ae10c4217831b0abe15343328093004e005c1d583ad075e144c44589b906c626bc216815121ed0d761ab8431085e0c6c2af854d0cca024c1d583ad075e4b742168513111626e44d789ab1a1e0d721abc42f130a195449683af075a024c4de888b13ee062c194849f0926009c00b835702a238721abc92d00060eac1d6835713a627bc2278d0f0892266447880cf070208744878d8910ad10c621783290abe153433280270752005c1d7843108b212340a893f488b3009c00b83af2606126c0a8910c8863009c00b83af0932124c24f8151221510be22c858313c6066c18d855f0a9a19944c283a907560eb41d784311bd227cc210841f09ea495498981d50b9a4c0c4f5842f08e2166a218c4590b06278c0cd831b0abe1534332898507560ebc27d92df260610b4218859b8dc611944e4458387520eb421080c911e24c2450184531356274a22cc9e30636157c2a68665130a0eac1d683af08b24c0496e842d0996129c23886e288b31434194831b0abe15343328985092a116437084650b35116627683a907560eb42168f4721ee075c0ec84230b9a25c4217c42f0006135423284591bfe280c3a894170b05116600183ab075e1d1c36888b9116621c443b86791a7e114c22891fb11b22594a6f8dcb1b6626a2194c32908b214344f1855f0a9a19941d483af259a0eb41d592b70dc211944c2859b8b3626ac371459b930a166c371c9d3133a27340c889048b370eac1d683af1ac611c4472859b13d51b861d583ad075e27246b189ab08e227cc473859b88ae423222cc3290636157c2a6866507520eac1d683af0336278c96a92b7259a133c4e4843193564c22194c31b0abe1534332898507520eac1d683af065210c422c859b0caa24b445484f725964ad4232842d13de11c44e9459b87520ebc96a92cd099e249c28088a888b3157c2a68665012626141d489bd136a195427a92d48863157c2a68665012626141d483ab075a0ebc4458cc7137a26bc32a92b68653157c2a68665130a009c1d48017075e0ca49668655125a0544487814321d10ca62af854d0cca024c1d483ab075a0ebc19492b70a26222c4d789b906c7358c4d5835d91b6115c4dd435787560eb41d784a708e226744e989210dd22412194c31b0abe15343328093130a009c00b83ab075a0ebc32a8497137a222c4fb846513de11c44e981511c3d0c6e2af854d0cca0ea41d6831b13c64af218dc55f0a9a19941d683af0652278c974848d063614342af854d0cca0eb44f18329075e4ba4246831b092a43ec0eb83ab25b23da497683a908461734001898507560eb41d784cb1b6611c41ab874706c634fc4f9835d13990d8e4c2874706c623f44d182270da250ac2964363930a1d1c00180930cf2064448288ff06bb10c437186d0832319e40c843579406243c4d68751044e0ce2194c027002e0eb41d783290926127c0a890f88653157c2a68665004e005c1d683af25d212540a890fa86370ea41d683af25764b9c24992ee858f1d44294428187520eb41d792b909264b820f5c27d29b1046e1d583af136636cc4cd40bd8e5e1c2a012c025285647ea049c6e70d7e0d744c280931256248c5e4865506b637ca049c36301261b9c4c280bd12c212c44cf40bd930a1b9c2af854d017a199419380270046156c1d483ad075e195427d811b27ea258448382c7050249648e58329255e07542104191863a2fe2049c4ed130a1b9c3a386bf06fa2584049839f13be267c28b831b100a241c4e2898f0bee21ec4389427044e2b82049c4ed0a1a07ac4b089850dce0d8c049867912bd024e08d89070a1a13b40498191132617dc2f989c9135627d2049c11b12ca145c32a87470d7e0df41d483ab075a0ebc43d8877012621c445985290dca1b841a885cd0c2a11c4a0c84230eca032413841918236) (ReplayFast.packedGroup 6 0x1b6c2ec42db85b644a2415c2d723ad201632f84fb0dc90eae1d584228ff7139c3fd47f78d0a132473d47ef8e6218ba196c22906590ca611083288fcb15c46da445b845a116a3eac4c927f114e62b08538885f158421747cd8eb22bca3d4c5ff1a2d1e5e2ba8cf08b5308b42d447238d024d92374c0a10685000e0018dc08dcf000c74446e380063c1a370c0031a611b660018f7e8da3000c7bd46bd80063ac234bc0031cc919960018e0c8cb3000c6be45f780063e122cdc0031ea1160e0018f708abf000c7c5455b80063cc22aac0031ee9039e00b8283019e039a2a6c2210f51150e10d86d8871b0c5c1c645398d1630b226bc74d10bd11661b288d0889f086ca2544358e963bf2218c32526cd10be3458d8e875f0d4c5b743ad86323cda1d5c4290a1a10221d4d1f7091a47ca1b1cd112b790cc60709338865b0a7c1ca432b89f2556217fc353062633a214ecea11261064e01c8d9a819f2564067819326960d8c14e8453075223b20c9c959048608fc12095c9052a1cdc398820703260d3c750893d05fe24e2180c1ff21150bfe158802f23a50a7614e823f04824dcc4e740cf92b20a744e583a913f217c428e8243047e09049a595c9052a23a41b187370e521cc4067820703fe064c1a789a5136e0dfc17f89bf07360e741a8890913fa088c3a787ef056246dc1988d0a85ff0dfc121823f04820a943ab822923a646cc8cb832b065a0bfc18093d2875308fc120937286c7256414e83a906c623a21d4c959053a115c22a89ca873f451c8a882cd21050d8e22888de86bb08a4648429d81d6182414e4357a15e44fc16b91d885eb005c3b0940c847b1a9c35487428473161c2b685a283d715e42b5913c827300f409c419ba44a42941779134830b07fc103840b081e077a0a8c6830b2d047e01e811f02731f541db40d589ee140427e8cfa816314e48254027a0ba4a840d790d8804717f48e3401d97a22cdc5dd86dd17a9005e01380170472008c276815511ee00744f589d5016205240a8401d91ee005c011802702aa0ebc06a83a902c604e44ef814902a222ac00e80d50abe153433686ff219a1854867415181aa431209cc8f70472008c276801d016204e4a0f92fc827303541d483ab29ca5642058c01d07560eb422884571c1604e405888e31a1e271209cc9c71ac62392058c01d0eaa03541138163029250da011c23900460ebc1d68ced03360eac663888b003a157c013854d002e055c33680b1027211444e289211a96274a09cc55f0a9a19b400b802702ae277c5018d4b125502c62af854d0cda005c0138157058a2c92011c185003a05444b4844f004623ac4ca82a306b9008e0a88969089e0eb41d48421015e107c2e6801d0eaa02c4113802311c6263c11e8d9280470eb41d4841f0b9a1084057815112d2113c05883ab088e17bc00b802702aa0ebc0119084816300743aa88cd11f608ac22b8d92804700741d781490046115c47288e7119e11948854023803a008c34983ab027202c426090f282a3005c013815502a227ac4f9890b06ae277a0a8c1510039061600e855f0a9a156c2aa83ab075a343c4ba896902a3114400e875501aa25bc4b688f902c620aa09cc01d0eaa0354a508da102921f9200ec151047207ac06a855f004e005c1618155003a26a44f689e113f624340b3814905ea1e84503818521660ac44dd401d827207ac00e8555073e0d8a1aec017004e055406a890b13be052484d415182a20d741cfd45700450d761ae81390d2e1c8a1aec13903d600742aa839e82a304e40f5801d0aaa27844fd890d02a20d741cfc90706c7098c132435d91de07ac4d4823913da059c06a92b10eb2113c69d882a82a31a5c09cc01d03d61554130835d12aa24ec09c93e702a104e61bf80d50756344ca058945126e147406c8239129223d44a881630cfe564411389470f321e74427877910da04e40c190711296333c4ab435d80da05421abc14908ca38720a6c75902990bd606a89e113f605249e0936a83d724d434b82f5121a0eac1d78db313da058c0f5822507160354477815100da05fc3ce89fb0ffa1d64a50936b11ba34ea17ac1eb00461a1ca5682f504da23e40b1822501aa01b40bf879d0ffa021406a855f0a9a156c2aa872326d625d20f5c02312ca1d8c343855f004e1ab40f5855f0a9a0614336432989fa2fea163c465214d035606a88f883ef1d8435640d581aa008cada81f6847308e401141f7863e25920f5c2c5055903560118151063e25943b19383043207fc118806d00460eac1d680d5099211242af854d0ab6155446a896f12ea25b448c896902c6114c36c415184da24d208dc687061d024e3a594268047261447c809300460c940f54023875e0eb4049888b023623e40118227130a1d440a88923124a0b1c4c1852c82a325b404981512232157c013854d002e0eac1d7866b02aa0b0c7d48d9e8127046c47c8023044e26140a880931362247c1948839136a13bc296886d0f3a3bac47c8151130a0c94707411b930a008c3a888f902a2024c0fb89b1196e20e443689b510a60ca46d3831d1136046a194c8f9012605840b1811a83ef261447c81eb064a25b44c280230ea223e41d483ab29ca53520f5c151030b0a044b2402391f205444c289df1bd2358441c89f3030a23ac1118dd500460c8c0fb40238652241c04989b902a2)) (q (ReplayFast.packedGroup 6 0x124c1d28d6726be0c9c1b743a5845a37c40028e9f00e63b8c1778dad024e0144af2811c872708b4028811d00e63b8c6f882ef10f236b2108c22d00e63b8c6f882ef1b5a001474f833b00a204740ec872b04064e0c1b74073845a001474f8051023a084439c8073048e0c3c98b83931be21c0c7cf857f14de3b32002c47505a60b44028811d074a00141e28d5688eb11d416b822d1be10aae1558a1088eb11d41d28051292a047223acdb100a2047400283c51ad10a860938174845b014408e8475091608b471782e1292a37d2116c475091608b409382e505ba3bdc028811d03b2055c0258a6f1e4d08b611682a11d8911d603984750e720844123830f0726014408e848b0e063afc28f8513074a069c0ed82e3059a355c70a8ded006a191c3368d8b058215fc714833b1bf6378c24a818e8917122c71782e71b31122e17182e51bb511d639c8211048e0c3c39584750d5a4f8439c8211048e0c3c23a872b0d5e1ce41088247061e1cac1018f8888eb014408e931708ea1ee46f682c91be90f0600c957087270e4c1e08dad05ba36c21e0c2e305d23b221c9cdf109163662150c2e51bd908b616782cb1c5d08560648f2884170c54641410d8086053a06ac5bf0e0217b202bc0f90ded0146028822d00e6091c39c8211061e082c7bc8153062a1eac1d24051842a015c02880d5021a1484766856b09961a4c6ac421581aa3c445378e1881ab0a841d282151ef2043406a820b0e7a35fc7bb8523028239d45be845116e10db60a08b7c8563241466042a18416054a10ac22d07c601cc123810d0416054c1d282692a362b32086c10d0922082c0a983a4821b08b475f820b021a3c3424d8214821b08b475f820b021a08560a98dc6821b08b410583c11d7e18cc1f18d351ee604346c0840f1eae10b41ee8f32821b0854101851f015e06bc07c810d146613bc518422d81aa13b4399872b0a42147c291870706da4db4206801f090a0ac41168fa1091a3c9a116c48f0459035610580d505422e0206ac51f01aa0e4c27784f517150e4e28f80d5170e13ec5c2436d84160ac41b683930a7e0f061e084f70c710e4e7b6848f072518e628f852316e613f4664453f885a14fc247848d1e9a3ec41ee8f2687273d5c76183928a7f14fc24c83931d863e4479983dd1e1914fe7d0953f1e990f0628f852316ea13bc5b9436d86da3dcc7618f8d072712741d2436d891e3e32158c20b1692147c61e84f318750a86105851f05423a945be42a18a3e14fa116c4991e19082e1c9822d056213d415083c106a213b439e82030416148c0ef80af0192296c6188c5906da308c5538d7f18a90e4e15083c1026e0754761863d000a3602178c31f15cd0ac637282a1845a0f0428f84fb09de0ac41508c5306da3082158c5210a3e3112150c22d0eb213bc1e083510a3e0a841588c510cba0c8417842b18a3e148c617873d05623d3c2288c4f0bd25322158c51f063e2b92150c22d09de13ec28f8c52845b147c61d863918860f0461e835109da085429082030416148c1b5836d181e30ac61c8c1d0d8608b43ac82b118020a840ef80af0192295422980d31176354461f8bed0f522e5a150c3c106a20db460e8521187230f43ac836b181e1b0c11682b1180213b439e873304221cac39c830d055e2c8c9ad87070fe217a43fc8c3f07260a845f69517172d18e62788c3c8783147c1e08639121a310c2788c3a921b13ec2778c52921721bc98c87948c7318e431ec5210a3e311c6268465187918e631c84ed0406082c0f08ec31ee518e61e084ed041656f431c86e50c7a30f2372c51f189918f627a8c588c73148c31c84ef09e233142298a9c8c73147c29183ef08a618e21f7ca9509f62aaa1e0c20b09da080c0f081e30e661cac386841b07810ac633f83130562396c1c843c18e661cac09b8005078257e41f744318cbe140437243ad875a0584123863d086124262f085e70ac5241e2f185eb11b500460089396920b114c22a8ce4912b0104a7e488f9c4a5782444c2ef216520ce36592f68657062c19547dba3e244ac16c91cc8f2b08ac081428b8eaa189203bc22b01a20a8c3aa85170be620cc41487db0f2a22549d7828b020a040caab862500a600b42d785670bb62224447933126461dfc3c48def1bb201dc6cd818915bd23fe2f98e8a91fb21c49c948fba162426416c90768f9705840b187ca91f30d4473c46cf8462349a240c6cf0902335a47bc75528b50d2e0d286d52b72121c1a548cb9196077a47ac8dd03bd23ce05585c904f923c6074802882ff07d40bf45418e0619142a0908889bf062c11084de91df115c115942891db56e4209888a91d7030408648e9809657623e5c7cb0b1516362c68ba4802f005c6c648e7802e326a225c017089510fe00b843e91cb005ca9e48e3802e2c820f6c01703d9160600b858091c3005ca06404d802e01320d1c0170345237e00b934291bb005ca6e46c7802e1b1a3bdc0170ef5236e00b942091b3005ca4748d7802e519a458c017116104f600b813c91ab005c66540dd802e0372468c01726d1233e00b93c2919b005c6cb48cb802e5402464c017282522e600b93fa9167005c9cd48a9802e4992451c0172711226e00b8c8690f7005c82c4079802e01e2014c0170051158e00b856290bf0d6caa74857802e02046a78110909f058c3ac94a09073) (q (ReplayFast.packedGroup 6 0x148e29186dd00461fdc04294111625148e36e8247041208fc3b089e90c561fbc6aa8a9d0a462f9a36ec9f1065e16865c98ac717462e5c2d08b9c8d1b1a3423a42db826e0b6a34ecaed0d3a30a2012d5950dba00945a1451586c21452590c645026909762ff825c818b236c1fb86eb08e902fe05f80c500512c4e66e83e693871d740178f2e8e9b2b9c6038c59187a08940b0874d0292270a585c7510cba25dc65b4aff8d9611d2579c7310e192bb61b0835f16a92b7e5c98ac706322e3a4f2d5b9090e279255ac2090a452ab66118c2715ba30a4a738c1c87ab0f541eb89a089cb01342724aab96d232a2554d5ad166d02b610280ad11350c461c3889b0052085c097831089031044240936c95471d2ca1646b38ec235543594a9d8ec2355400b857b0d592a665688bbd06322eba54acbbb06322eb20b9c63302e52a1627e84fb16790ad64588c328243048415a4a3d807a405251bc5ff20a928c681e91ed23be361c8ca4a11a32a47b48958a0323bd283689a90a505c64792504c29d087e1c22503d3b51af1280e01f8d828b3f35e42c2859e93ff2b2c5e58325177120ee2a3941c80cf019c9d043f388ba20ec1f9496da332485490d87a3085a25b204dc5b7013610b4b0b87a293fb2f7c73c8bc2868b0e1c0b8834526c127ee713810e93f344b490082ef213927de896890f23b918fe2db863e93eb1d742f281a293e715ac2b3920e80f3042403c4937a6ae24dc172910693df088c51949e393460c32433c041272e219c4f14079820e122c03c49e78e5e279a4f6c53b1a9912de28984b7111527ae02c85ec93cf172c4d149e58daa4a9a4f1c0411cda1f1a4b7c58512dd27863b1882c93bf17ac2f189a293b3067410b812b069d24161198383020e22c406080c9120a085a2aec55d0a9e17b24eaca3d062a2832200c4012671234e11388d28fdf1c943f748958ec62252482c90506ed274e26583e8939f08bc0ef46fd8a461cca379c6f30df909e613c81ff139d2746a1e8482939f551c2a88732939b177c3ae85e50de2272e4d1847493930dc415c8348938f0e2414b933b00ca260a007c019001d27169b8915a937f0f9c1f584c91b7126f63ad872a937717fc14180cf07121d8446d8474937303fc63d49838a460982105c20b1601003e00789828d1b32f43468562936f089c5f149b5954628dc55a8aa91a5a2ab24d9c4b7042d0fbe1f784ef09e22a724d8c227142526be21f9492857b0af41a786d5090526b65428451152d26ae09693d68dfb1bf423a49a9aaea2ca24d3c9a70936127493b49a7a4e2127c94949a58932432a4d1c68f0d16158a4d0c581133f0134274499d82924a922e2c5c508e9266e9b084ca84f709ec14b49998b7e158a4abc58512ad265e0a4817c932b1b940e681c302e522de45b93dc932739d45bf8ae093231bc437d8474931f236c356498d92ca17b24c4c2470412085c44d8732930f067410b498584c2237444d82169307006c46f41e1840e07fc0f049818e5e1c943564975894e132a4b8d07b05da456a4b7c03d12b1102605085c9279623b4204496d9bf211720b9c173042d25a693382ef2179259646d851e92c31bd439c495f8b0a25662b58e0092af15ac7034955846604424a8c2e722c913762918262812b0254a9144af9cf61ac42bd88da895b049c014438f90da21a44298859095a12bc38c81ef09b90b6e1c782da92970174a5549498afe33d24a3c8a30e0d251617182e7228124f637d928084030804109811089c71604271493b85c60b9c8c6493785c60b9c8c0438f85de0e3a49ac1a90a6a24da0d4c0fd006e06a449a493781fa024469489349073186c41c4935806e386a496c0c1005124ae2028028924f192c16149258b8a1022491d13921520b5c8ea492185d20bac858491f923e0b8c16590b4923f431416b923c923b45ec0d7902c9237409c8aa81af20f5246648791dd12230ba484d490f85ba0b2c8e74905833a00a2357c6af0d020b0a468c1690269232e32f84fb260d0d26684834884eb3ed49bd937c834309d40d094b3267501a60348065042d231e2288a1a80af00cc02b463180be01ec02e8630868b0d1410b41c18382085a268c04309a122ee36683690e1522ce2fe9339267a551a456c0eb274d029e0538216912b1a1c3564879846206641b381dc905b1a144164005800a53f23e3c00511291636002858c8f8b0014465423d800a08f23dcc00514111eae0028cc280b3001402c444b800a112a3d4c005191d07ce00281f28e4300143904743800a2c4a39ec00517ed1ce60028b0a8e670014987472b800a517a35ac0050d69192e002864a8dcb0014abc463d800a560a31cc00511a104b6002812c8c6700149f24293800a0a4a318c0050f8914fe00288ac8a4700149ed4521800a231a28fc0051165134600286308917001499f4475800a1d0a10bc005042d0ce60a1833887ef236c35743a5800a08fc37586f50bc64f6c2b143938a6e0fda116c6150f8d084619284d084071ef43b68de08057062c01541938aa619aa06ac57b01a904763e1885c80e7049c98f40518f06064a002c22d00e63b8c0028ec905d637c2002c22d00e63b8c0028e9f00a204746f882ef1b5a049c0ec820328363b32101c22d07263b7c39582032706084472e8051023a01cc7718df105de36b40ec851f0a42001474f8eb71da6) (ReplayFast.packedGroup 6 0x272e1c3868700b123ee9028a6f22690b6e16d88fa93372d94a658b5692571544535947c908f00fc42348d18eb6263a405c387139506b6950906f035a44023f2d073035a443a388cb6102e51936a1993cb0e21167e0178d651caa30fc6128ae918aa140ca28842908461d64a6a8b290a1a2d422b8d1ef207a477c8f291ed23c215c430a859e837300fc0dc422d861223444954067a3de40f48ef91e523da1f948f08039274215c430a85851012202c50380670eda4dbc215859d045a32e48d885c9165202ac21483ab0a1613b4326899b016a3b5246fc02f11be3d4a518c61523d926ce30a932a93372b145968b02924700e451e4847806e00ec80e482b987a115c61f40dd81ba25523e3d049246248bc90a921f1b0a44e23bac7370e62193c09e4753973a28e422b8b9e8e9b4ddc236474599262e7a0b9cc2518b62ba40b98c488d572b2c5d58319177116868ef909b092a479a270d12f226e125483b44b7a466482424c922c818b1d6c062447b834a487a21bc54b0bd90e465bb8a3508a62e22146c8cf053509268208035213d06e601c9024834b4e6413841738ea62f8a051d28b24f2161457b409baba2018412d80df0531009600993e2802f42b4415913c801f148c008829d0c56179c2f485e10fde3554012809b0822005cab8960b0bfe26ec9a2800f295e081c0ff820d010e0c3c0098afb0f8a211a00bc62b013610342088d550fde17842f485e70a46004414e81730ec2005c31785fd26da028c1f284c913ca16841cc94930e920dda051c5fd0ec20a7403183e11a6e1aac23d80a3040a1fea0b9c02526e618ac04d840d0fde17a429180110c1a06e41f28173034a52bc2fd85fd26da0a342068411096e1fea0b9c62b013610340dc83e5004a179c14e82490eca05cc0d1428d83f64584a624249804a4dcc0e9862b013610343068f99146106e6012937303a618ac04d840d0371026e0128d550fde18ac2f085e70a460044036809b2ae222cc4dd9345041a0c3c5d08ac714722e745ca84e1171d026e012937303a6026c1ef83e316e1026e012937303a6148c1248b690b620a3485290a3212a424404d90a0851b0b8c31f4249804a4dcc0e981b98c1a06e20e9c523005e52bc76b41b987c21f1a0d2ced703a505ce12484ca804b18ac291801127ee0094ab8846f051a05cc9d383d10fa200041f089090572248a0b9c62b037210442918061010e011400987ef2ba2355451b84750ec21d1400880252ae20a3423794af27ee17a42f3936d034a1dd4adc83e5096e154c12c8391046a26cc0b9439195f60694008829d00da07943e283510432199c5c08aad07221d343fe84370f3a4c840be8161134e3002318d12b21362dbc19d8b24896f4db45d289088373148c0308087008a004c3f795d11aaa28dc23a8761002218ac0129571051a11bca5793f70bc217a42f38421267206e41f2863104c2154c4cd8235096e069428944b782e612dc10b499b89da06642658c371702131c1a881dd83fa0772318c76104b2242415c899a80330064318433984360ce21d2c5eb074908b62b3822c89bf13cc26f4be3864a54aa5eac5012acd10c61b28430823f125408f48058e9620125e4c2271dd5239e14e88e6932f0c8c4cb4279851a09e203bc45700ed23ae06d88ea8a4b00e429248e5ab9223920c7c039031d2f0e110937e8343038c0d048bb8ebe22ea484c29d12112e2e22a9446956b091c55a40a381462e9a37bc0330ded2dce3a795a484770dfc68540978476025a08cc37f023118ee1ad863a83730f840dc40258a4628dc31787610e8a52bc9fb862b0bd21fbc2e68b7308222f0c1fe943322923b5c9d3820703fe2e2c0ef834d01623e645a78b55004a2d125e1c62b16e610442918061010e0ef451b862f0ec252bc9fb85e900222f0c76b8f99286a081c0ff81df108d2f0e87587ef17862f24a1a82072bda1fea5e4d41d04bd2f0e7cc8bada13644ac17791f0974b11ec2654b8b840e07fc0ef83788eeb0a742ca94110eea11ec4844b73946e2dcc2238b87a67a45225b9c52300c2021c1de8421146e18bc3b094af0c5617a45b98ed7286a081c0ff84ed27ee2e041a881dd0d392e067cc954515592dce2918061010e0ef45b983e1146e18bc3b094af1f3218fa5b9c52300c2021c1de862b0bc243ac1f281b98b2a50440dc87d08f8f48bc89c9209140646620e9cafb146107260e981c90f8d2dc690a91b5243e486c04d91988c7f44ac81e91df23c247948d891e3011e18fa175c2e905d643425b7d1dd122244aa4f6c041010e006405789ed10cd1f9681e91e523be47848f787e523c52da68989133223e44d404d91229687427c89782d723a12cf6895909b164b0b5c8e64b21926e571258cc64716412c4e0c4955893c70c34525889a8613278c11f83088eeb0f843ba4af7a4fa4a2c82b91e9087a454a566c8b90e55236652588d886430c8c657431386420c7c58c420b84160c7c1898af6952b04bc10b493f952a2b3249cc939062624fa352c00107c90ebe1d786a495db3e1c575831f184d23262f2875d1192228c65e49f18eba18bc4f4c9e90c55148ea4b852293d317ec14e877a8a4727c4291940b197627a4576824d027d2bb629189e9197627c457a8edd108d27a6a2b85228fef49bc36eca6f22a5148e76e862b0b9a2e8c2918ba113e22e4c56382250a29)))) (q (q (ReplayFast.packedGroup 6 0x23cc3184007801e001c0008a6b046e003c003800102a23444006806d025208bc208822d01de019c4e788470f1a044430f808116762b4c5ee815f177d04a60038001001e01b4094822fa52a167a094c00d000e00040a888971a221a94007806d082208bc2658175003e04a440787fa845f03bc4e78067108e1e34088861f17c22f7465c88b4822349cc82d9291219a1eb41da40818c3e12fc6df90be80cf455c813914f12361492003c151000e1a940338f990402225c6888b11045e003400783e12aea140c0a985c10c0a524c41a893907fa28f450a842880cf054400386a507c210acaba850320aa1d32003c6a502a2001c0338897001e02ac214808102ea054ca4a801f024e144416a8cf90755020611f800f1f320fc42648081112e0804006859d0d521a9c50e85b301be04441d1822f04b20c3421f8a3d090e100c27088cd05c60b741b9909c80cf3e6444b8d110402003400784c9082202ac033822d82ea054c00f812909020d8c3fd8a2d1301019e11f800f08220fc4040807b206a15ec54c8067003e0e8c12c842f108502ae51b8f9880cf0a7406f8029080602ac24294511c9a233c14c86470459001e0a880ef0d4a0034007806d23be07ac0dc83b5100e2044420878b0c62001c1f08066800f2ca426680ab0482477c2b88411008647ac03d802911c6049c8f38007239918c651a903c8ae318c49e541518d4a00941f08a070856003c46595750e2e05d42648693001a05442b883fd090a0c0427082e314de427a50ed47d0a8e154c55a86ed0cd9054601283e108561c5c0ba829d001e16f450e859d153228543028150942b28542ce4a99aba251f42a983a51b1528763a6947d0aa62dbc5168bac8e2f003c0368f9923be40f48f691e1007215ac2c283b5100e2044409878b10e60f1c2368009094e46549fb947d213628742a98a990e2e477254cd3b117591eb60d787ac8d4b1a947574a6baaea359251ec43f0a2528de08d83a2946b583c8d84a1d9f3247b489591ef2136185417481728e9b477c89591e1232a1d346bd4a158af610fc2f649ff8b3a2eb24edc75f15fd232e0009575147517161c188971a2208cc58883c28b6717042e2418592aa0004006800f07ca10342058c93030a054c9d5866918aa30fc4658c5c830b06142d949838002003c5038975aaea3d4a4a2c1af0a491f160e187c4928703844aa4937801e0f0a40ec00d103a0f943e3c40d0f8d20761ef8eae86032f445e984571485092601794511ac9066e366866c81ab2494644872a818b092401e8039202d003606a800d018a0c041f195b5076610845d494951641035600780d50002066c180c00d07c60c0440e800f084610842d88a3d126d2076180800d07c606fa360c1492a3511ee9638a6f2301035606a800d07c61b049109047240a486401c80910ad60ed4408878b08f644d417185b121491b0606280d5001a0f8c18095b50766108431fcba9292a16764a2907705ca42c2180c0c5001a0f8450384490602111a06ad1e501aa00341f0800f0335035600683e3084600341f083e3001e47b4895903d23c6478431f91df0ada35e42168807102611b48ca93f721360ba45d680d523b90bb61769140818b031411bcf81158d031600683e3018a06fe935927f13b645420bec17d044e06fa062c00f018a000472a819b9a1e0f0a062c0c50d820032062c00d07c608dc0cd875b018a2074a498981137a178c2f58939131d066e2ce8897046e003400780c503360f846878175024e1c7421094950746490a0cdc00f0336175e2bd8a368337167400683e11a1e08dc26480c5112e003c0cd83f11d36121c38e83a2818b167407780c48b3b08dc006800f07c216c42ce85d7103b1bfc21047a385d247722cec5b10b3a1e8c6c58647103a247c89a481d801a0f8400781a50892111caba820d106a022c54c845713a91e8e0078237001a0f842d885d7a926066c22381a4886f156421b459d801a08dc2d883e10992009434991df23ca47b481e91e323c218fc06281b903d60ed40488585085a201c4048813266e1db43d183f50b3a46542668457051e121422385a1198111ee07780b6846f00341f08f9923ca477c8f6912b1af6201c40991e10b0a478c2168975078d03168ef912b207a478c0dc80912a2235ea006c00d001e1d142eb400d88f608dc1ef800f001a4eb44aa80db2ae2343c07783c31d81003611b857d0bae003423d8201001e0a740178d6528a229ac06284768e471cac4c146aba43e486c8cc922f227248543d193330471175e11b847b07be343c00783c3243d031639188cf018908de35282368747022c3558451153108de23d80ef2092486c0489209209200e4917856b2a25003623d80ef001e00340008d0f07864bd48bc906d25c6175c21940dd9f32028a02dca6f257d003623d8eaf07be01146878a15243e44e482492152436466411b803701220e8c216805b0f4627fc4a1881d01ba045c0064a1588f63abc1ef8d0f001e0eec90f9215243610b44ff93ad28fa154c335923307e219745e549ffa436487c90a842d13fe47a223dc00f0022009423d8a15008a237a50ac6a508f5231e50e88c71429252e3b186871bb911ee51a8045001e021c4a5847a946b108c51a83e4905720ac52a4a358842003c51a8a3d8af61bfc51bccf90bd928d6031808700864202503c00f0349) (ReplayFast.packedGroup 6 0x24b205fc10702120184ae880410fa2452405f8169033e215a05fd149047e1cf410b8029033a04c42ee40ab800e02fc1ef83e3025201ec0848107027202ac9c1816b0e4e1ca4226852301de0f7c003806d02a23904498819a815708fc05f83e30272001c0948107021201ec29183df00da02ac017844d270605ac3938e41033700bc2918007048a1d12055c23f02720e0c0038129021201ec9c1816b0e4e066c12d93df0156151c2a9866713fd066e003810702120104060802903d2278a09cc139000e04a429180bf1f32106c0b9d34f173d04e60038129017e0f8c1ef813901de0546207841b243e48bc918861512d904e611f8139000e04a4083810900f601040a88afb04b6026c05580a102e600a20a8c139000e04a4083810900f602fc1f183df0082340c060842f135603bc20784190836487c9179231242a486c913922d0c2a16b421684cf07e503ee39b89e6817f001c09480fb00f602fc0a88001020e3aac394844d0a4601b472041519d561ca43928007076605ac1c18107021205442688377053227fc3a0883b27be34ac1168a2f13b105ce0f48b3c817f04a429180bf053a3e640038107021203ec02086a31aca00bcae8809b27be215c67985470aa2154c2c9812d03d209fc100819d02e6422454341738d464f7c03683510dd205cc290893d269d02fe7cc8007025239cc083810900f60104895819b23ba02fc2688910817f0a7473988dd017e085c09181e91231066e07d8f99000e44ac09491e523be47b47398107021201ec06080c909a20de40cd9195140618544ff870123dd066e003912b23be35ec40488371ce6041c08484d123ca47b4077819b0552063c22e412982520e0c008800710ce4f1cab1412982523e6473980070082021c433801916dd0a662a782430ac2199c16d4259956633fc2298cd4845f0bb483b40fb800e0104117829900f60c440038299020e042403d8523005e00041c3804100da3e646b286a3053a514442b8cf304b2261407d8169042e1eac0ce934f0e210a661c38299025108be0038041045e01ec18083119d5605ac1d9872714962412180c29d000e3e64895810702120e1c020844b09a2426c3d18387000e041c084804108960dbc06088b1130e00a2154c70113fd08be00383870082021c433822f00323e645b74299800e0104008802510ce558ca6388de84af122c268829d017d091608381090a460e1c0209281018222c40148311042e24aca3e819d04fe5142117c007070e010414e8011004a021c43395631136017400c9419046218f43938fbf162e4d6485d84cb210108b611680068157041c08483890c7202aa116c0411259080643d84c307c2131a0f4c12b1529066e21591e5020e0424020823f0fa2026c01491e1025a10b420491e2831f18548f74185a6a20f846d941518192001a09cc38715f639ca094c0070082021c030805d022339549a28ed6821b02ac1c486a9005e1ce4695823d27be171c2a3819b04fd03ee1a28d0081eb4a3c49d911481e715ec02c86eb0bd903762b6824481b7427c24690a68157026c726408d862a2eca033c2e90019003e0c791b0801b0b5c8e7400ba25a36fc8f94007800e002c04683e300ce56d40c2400780160f8c00780070016019c0468897001a0f7c0368c9301ba2b4c5df8bdd174e2e6418f884e811b019c06d800a80cf20741f1800a801b002c206800c8017019c0058007001e02346428b9e811b0004537917d205a38f44ab917481030b8c873400b8016020400693ad01de001c05592c322ce41942b68257011902ae9d680ef14de45f4816856b00720ed4408878b2c1e23cc892408d91e64702005c0670102001c006800f1ea60004012801107160fb4141957526da05d420884cd00164b0c95991671e06419496090e70ada0aa42198585108e06bc0f4861d0c261eec3e080fb01e6204c3c480bb001202341e6887301ea35b40b18ad080170004537917d1c1240b48ba908322f615ac01c8585123a126c1da880710222034409878b10ca02e405d85050a1203cc004800b011a1d2c1e68d9d0271016e02d9178810302ac03380070101028e3ad86ac810300047cc86930146459c8be902d22ea15ac04040ab800e06fa040c03901020ed2051ca6f25864acc832856d0b0a3462040c8090b0a1db49e2406791f6001e00780a300ce171400380670402225c1ef80ab0101019e4c1806681b701140078011004a237a051c00707be0f8c05140ab8a063e6439b87292bad02060078f99015601841f183bb033e1ac49dd87230eb619b42a986470e3a4f7a033c00707be00341f187c6800f001c49b8943001e019c000897480cf001c03386a512860f84040800d001e0ff406d84290b6204343b18399270616741188b08821b51ac1918ac681b70094008829d001e104406d810d0ec620b41cc8485060216742708a2d05c60b2c3239098821b0a7400880250822036c2ce8a8d0cd1036e1c1810d04621f149e34081aaea250c21591df207a47b48f080390ad60ed4403881308da46549fb947d04b641542a38551089a07fc1069383073a0c243af81ab1759019e0038067140e56d41d980810c7e10a2040c6a5000e019c503895501b63aac392800d02d656d4688841126da1fec265866908fa05d42ce4067800e00348ef903d23da00e42b583b510221e2c50380ef275a)) (q (ReplayFast.packedGroup 6 0x1cb61ac8b908e431c849e3872382a604e2390c7211caa04a2390c13905aa049c0ba826c835b2cfc1518b50804f009c0d647178246131a388c3e104d9015e8ef903d23623fcc8f8805723c902b6056830c8def2d145a78b5108b62892379ca5b18aa0a9461146e99e5204a212cc22704b104be16182c1025e4f3a148c2912a8d1a9612687e285d7154c345816c85c30a8c538413982721a94170895120f90b8617082df211d04e609c82eb12e112fe39384be8d570f8c13646a585c60b7417290e28d470f4430284468d3f15b40d4469b854a318a2d8d33d229216c20d8c525027a4ce2013c1b1004d125e91490ab092e48d2333d10f260e125c97f463989f621221f7c3ef0c71003684e800d225918ce0e681c30c6518762c28da28987130c537861c870b149422642018402132a15fc385057d10060148525080115c62b88a7e8c7f021400045718ae229f20d9c3870c96557499c41b1836206cc80f463d94de423a31dca8509d518e654b8aaf09ea2a92294c90b0a5118c63a8869e8c3b481c908848f241517769298491250d171e00486f680cf0b4c03391288b8b0d4c59945b3992e0d645b345b18892111c0748f1c8b4b12d4a08459f8f0e366a2ced13b14de482a1d7cb5f16c60eba2b8c45108ae29d22b0c4551945153e8738dbf210514f64638b0d08aa2c9a02bc57500ad142628484748a4b0394478406580ca113205ec727017914862288a2a8a132ad43054057811e015a261c509098645a48b94509a31e460c8b644eb95522f4226dc72709b513865e8814d1775136e39787370d191346537924889871264246918489830e44519845516e912fe39787370e761a32242c58d0ac5074e0e983150646302a240c63b172d11b6134816888bb160427544538a022ce2225d4f1290910ae3a88e4f0ea21a6a053c0a5014d10260098e488807049c3a1426ba6ba415a046c26b002a0232135c08d04d6370c3b086870d5a191c1f9c29d07832a74315426b84d618341e08adf14210f06315808d053a0e0c50083c113d21dec3418990878318ac500808d0ec24e0c11881ff268a07ec1bb8761053a35543178a9d0d5a17f49dc83c1137d0fc65d7831515a10eae377823c87472ef41b08bde86e738fc5c9436f95720c645a043639506114c65343458e962ac40494317a71e25740824311973a05345c94301969e28942298b46855308ac04941d395b20c5c57541bf95ce2bac55c853d15c902360df808d04d63e62046c76504d606fc6aa8ddd011906fe306826b055206fc9b981d323be3fcc8ca91ed225600c46c142a984d6148c0e48a38837f09ac31585e10a46105445982a9037d0a6614c8b9c85ff28fc7a78a4485db269c85f89a521a102b610680ac85532e7451c829988a62e52147cb931cf22e7212dc21d1435096611582211415095e6e18ade848b402c1778fd884734984537914c8337066c91e422d97262e3c17f8b9082670da45c84129a62204a40999200842f2e745cf8b95165e1e945cb41dd95ce56bc57441c598ae071452f41c9a77a390c8f2418f970e50420b4c1691ece400c0c78523147249f407f91e8838b114c61a419d85960554093924e831f2b1c5cf81691ece400c8a9928b10ba2e845ce87bb1026063c5cc95e124f20f3c1e1927c831f089c3a7882f172d02360468ad5062e2b22046c323011905a6349819f277605a4945900322a6217426087bd24f21db411c919d0fa225f44de818f1725066e94182d922a1063e5ce8ba315162e5a0b9c2cf225105a611b87630e5605465638315171d04e64b4914c82670b948964129a6224772088d5b924f61f72086c2330ec60e6a084c13d088d041e95692ab0c2a4a7a05fc259017e2abc22a8cd0817f114422b8a908157058464540058086073c0e2800481371b1c23a408789922e9a03dc4511959018e37a86eb1015017e0c584da80bb114c60d404d840a0772020c18f23d9004602684ea800f231c22b8d3c8003004405595b50022000400380258a4604cc6b24007804a0f8c1ef80ab000e0004349809a804b004403d8007015e009402085a51ce239cc16587348083041c0848256804b00440038107021201ec02080af1a9a03040128931005100960f48237167900660e881c7042d00460038041010e017403180010156043408880bf07c6004400c872d0e7e3a1c226862f034900460038041010e017c08d805d021a04440089563004a02bc4f68d4d039204a46af89fe82532cf448c8b43127e41dc24d913a821b0044003956307061d8c1188867073502fe0038041010e0174000811100c602ac34983e50137103c35540018156001c0208061010e04241ce80070082018404381070212148cae880ab01363594017885719e64cec245812d03d200041f1872127be2b7c2a385510b2609fc086819d027222ac9a78c3e8003001c0208061010e04240838523013635940178857000202ac1f2841b0e422b7c0b9409b8156001c0208061010e041c08485232ba208fc05f83e309920f84094825b01364f7caba80a1051e151c2a885530b2600a413f89ab03d206744768409019204e420f85130de6422209cc4771322422205fc0ab000e010403080870a46574405f83e50d62067c9dd857f0e461d6c09c809b08ee47a490f922f136648c209cc0ab025301840038041010e041c084823f0e42) (q (ReplayFast.packedGroup 6 0x1a747a7423bab6a2d1404d8b55169e18945a4422382322d4404d8b4f00a211445a3828701c22c14acb411980a204648e38b52842314045a441198aae2d3c04d8b5502322d2c19182270cee051208cc1190aae2d145a7809b0d3a3c2208cc55700a20e0c3b28b4f165e1f7c5a093610fc6192c12a89090975037e1df85028137026c1088b45165e037c18f86f681bf037c4f88b5281bf026c06f8b4f169208445a287cd10ea200c43688a50eb228940288915064a1e9c1968b4b167e0e242ea85df0bca232426d82510231084602894af165e026c06f8a25169e1b5c1138b510eaa4e4c434886f27224c6444c8211168242e459f81ad029a17ccaab88a7115e4ebc2b38dd90b5e39443e44211969e026c5128b49272621b43ce816582c20c545e4414d967e06b4a0440df944a2d3c02884571afe2d4204dcb4f0a462d443aa8b49044e01440b2853110ea200c0b58b45165e026c5a9937d0ed634ac123824d1155026e5a2831f169e089c2918b510eaa14c45a28b2f0eb6021443687eb00a224540a6876b0712037c6958545048e2d040b095b7060a026c5a541658a462d445a7805108a22d1c14380e109de2c145a6415d800205a208cc6b528a501460288ab8812f0594aab4051969e025c0288b52812f2d3c017809716a217f42ff82a9168e0cc459f4097805e0844512939308ae21bc04b9319023253a2028c0511691025e55c8223168e182459f80d10bfa2d4401785ef122e244c28b8fb51d1622bc434886f0b324e4498c93af114e1e54082808f0b5e00b402980bb05f61e0c9918767012e092c159823a823300bc1158301271e00b406987510a2e17bc48b89131a4235b44348091272220a421d8055157202ec3c193230ece05741c7831d0232384a1c7cb2f005e17bc5a0858b2172229c59f4301a63221bc7da8ab880a3014434982a90b022d42154c5230bfa0c02028c2270a2e00bc2f789170bf22d4429185fd0bfe10fc5128b47167e2d5428080d307021d2c1548aef0a521b7c6b6886900aa00b49c888a71ede0e3c3e585b70ca21de4595809700a221222fcc6930b0316045128211965e17e42918b51005e11445a380e112ce2d143008b53064a084405a8b4b079e375c46f46018a462d442288b4712ce18043028b49168a00bc48a89af16aa189634e957e8bf300bc2fc8b532b6a2d1418f814c8bf300bc39482751d562d122c0c2270eaa00bc2f789171226115c9c98e8b10d221bc43a939110524c6444c86250ace059459f8609168e1b7c6b68a1729d201c40488dd3294e02ea0b2c56708ae089c28b838101a2229c9d78795020a014c2c385af005a023c2d1887f26461d9c04b956102ca1eba21fcb4f005e245429185fd0bf217fc2fd8301168e2cfc1988b53087e0e3e39b81f68663148c51287511a421b7c434806d27222cbca4e8610850f2d3c19883fd169a155c5a8875508ae2894281828715720efc5a58227284e0e3c2328b4886632d3c1988a2508ae2d442abcab90a460c045a78581079e155c5a545818bfa52bc5a28d7f0a46289422388ad07fa2cfcacb829f0d3a4fba2abc523060217f4a578b45169e289411583bf238e2d4c19285570ed203fc9be43bb87fa1084a9786a30776160246fcb4d09de2d2246ed48111a70004087425784ae3e62466c847124513ae3948af282230d9c088445388a613aa465c65512ee41c2032d5fd00ca098a463d44308dd230655c8b4f16824f745a948b58a221c3a459c75111651f9645a95990fc922d686d905f035e4aa2459c75518b522c66118d0518a922ae2918b5116a62d0455c88b7169d1f1e37d86f10f8d1e1e1ac835f18191dae3b58b448b4f169c3c348a19b7a132a419c833124a1c1a44dcead0b4521ee39487310e1121ce2b9946d232112ae25591c890cf230435842498a46092242bc8a126c11dae3b58b508a03140427e84fb16a9136626c8c3e909f08fc03580288a0331642808b4e8e5b1cb45974841881e1eaa0c9c547032520ee365943c906f30f473c8c1c897f12fc263439f923e0e7a3c3cc0d06b22d12079c72f0e4a03ca233d59708cd16a62d48786903b16a440e822314f920d65d184ff173904d610681350a49096e10d825a8e6b1cd4597481d8b521e1c580480f97362e742788ba29013315462d8ae92b1630220f5c1eb225e15b490644a998b212a453042d185a242623fdc02f1a2e3ca23e3c5e30d191dbe0178f29071211d22b8c3cf021115862b8876f08ae15823c3c22b1361033614e80290f0e033215fc2bf124d121602c8484829f070c0a7405d80ba308a1d4cc1107511f165608abc8c774be48bc82e524f9114e31d845317bd07ce21f88db03e51eb655a82628f570f7422447a584a2099238bc1552bb21c5a3d1c8db03ed1e361f3914901191e1e46e81348ef70c8c469428d853a0a32098c487026103a607494f6832f030c0cb474d86ce4f322e1c38313b50a161b4828484f3081c13c42918b860a42256c2430959090612089988e8b08fc4c445218eb6282215ec9f50c5504c609882bc89f34ce4138446798b2313427c8b4e8563119c15889ac8803148420047438bea11ba03fc13900fe0b52290c3d3070909c61388f0114b6115461844c188420f7422343918722130422b83910a42130239fc29b04f6081c84442b188ae0ac239dd281086e239a39ac3651745) (ReplayFast.packedGroup 6 0x1ea21c3c025070d18ce0128632865b009419647c7804a1f1a242c02509091f2601289cc8a1300942844403804a100a1d5c02507550016012800483d300940f447c5804a27aa079c02501e51efe01289aa8033009400c47bd804a2642346c0250d191eee01289948dfb009437e47b9804a25823d7c02512c91e9e012898c80d30094034458d804a163211ec02504791de601287b880b3009402c473d804a1cf239cc0250e711cce01287328ed3009458846e5804a1b92096c025025914fe012853e8a3f009428f448b804a122a23ac02508e9032614e80c3019603243b48e551bd51da62f385e1011a0f9c03585950fa21d9e21785628eb30b940d4471786b20b7a097c12f27f90a36a18828c89bb00941608d5f0d9a006c23a88cf09b90e9601283a48e0f20ac41b46f7919e514236fc0252c3a03b43d4407980f20002345c2af05590ade00982b713c514de54d8ceb08ae339a148d57511e60a4216fd0df21b241f416f8fdb10ba0b7c34590e11fb641f430a87bd0eda31dc29b8d5c85bf0b7c86983e321b51a7630a8b9e8d17436484e868b083a104420b901b21ae434c01c80fd012202dc3c58811235e437a345c68b0d3a1b4e31f8cda8d3b1a2c84e90dd21b21a747ed83df21aa00bc20d840d2036435c22380fd0da51a7607f841b03ca014452a84fd14b51a2e86982df94de41f2053c025014d0b2616e82c905be41e233bd223208e44d48d98573806e15cc108464b8e0a3b9231ed29714de457a312cbb122a518062b9856d246d17e6a6983e68bab2b840a58ab68437086c63e87c48b8f0d6453845b78b5e21ca2d4c053006615ac2c3889a8b3f1914aee425d847e22e42ff82eb04b916662bd84af117208f2221c4430849162e2928448841f16dc9d98825041d16263158a468b030f742ad457981fe2972055c1630155155e333849d09224c02287d3cb11e61f744d444f7a3ba04a4896890f05c62c8c84e439380aa0e4a111c50f091101e601280788427084c111411989ee046213ec4fb04f915461d888cc89eb16a440e425b8442096a0e0c1cb004a0702056ca4b015906ce34581b280cf0d4403340638af6018a13ec2270125029e053827c843f012c98e421b8436087410f8a12887b18fc21e938709ea3b745c98b9d158e01440af8b968a8b107446e42559316158c12a82c289eb32ec21ed57711b90eb61d68c0887df144492240bf856202fc27d84f507de332422a8cf6835306a431e90f086ef15ac21e41a983520ddc7ee4393812200b407c8393222d06a6858911b0352408c20d911d220e423c42e87bf26de34e42a241a9a23602bc07b806d0352441c087846b8c3e297221ec5c71ca506a621e863d204643c4858911b211e15b4883862b0352103487d443d8c7a2c6c8784377a16211ac43f8813223618f487883df21ee1614883908f087a0ddc811932d085a151620790fa88d7446c31e90f107be43dc2c29107211e11ac858453385960402294c0f9118502c60f280b0804f009c02841df840e07fc0ef43cbab8223d21c9d33710260154216839307950c2ea08830a8a0731e46724501a4121234913438983ae1c3a1c3d4d109d6147a1c1cb6d0d3628a2104c7270e5e1cdc19640258a020e1c1c18adf0412091c1c48383004a39ca280d5290411126e854849b2459088e05282228207040c90144db952e512453b44d1812238c2148c4470522112225dc96b2829053e092814e88a3402c16c8ffa86ff0dfc1bd8bfc86ef14cc23543718b0e37143de876d0f764c8c2bc8e111b921622080d14b24ba15b425d837724be04048ed925101fa0dc21bbc1012296476c92e84d108a2492c92880fd1c56414c6f2837688a31144268c4d1229512ee4eb92488203452c26881011ffa0f8c92b4101a2964974080924b08a30f7492b42038ada080c42e443f8ada080c3cf438f8e2e274a1bbc40f24990dc620d9052804b009476b436f8ebe1d7472a422f93f22484117434389f62e5a198c0c911a50cb623a823d29e622a2190c0911a82533ca5d431395c20c4c190430d90f60222182c7271b210c06184826101190ad633088e085671b348dc42a98aa21524a7989468537091c10486ef29e61422007d1ef207a003c8ef428784ca0002125c9810e0d08ee01b95ef1a8d088e1a1829108e908466cd94cf1a4502c60588050835b0ddc3678370829b09b40b4411fa4f656e4aaa4119831650ea081d0a1023e484a04dc02f29923ca204bc5ff15c50216123953880a32ae40288b2f02062d4c04286872a2e025a042cb4f02322d440428a2508ae026c5a0814d168a0a941b78211117905360818b53169e04645a88085144a115c11380510ec620b45a5934910da1fac04b839d03fe0a6c12383152b6d025e5a7822702322d440428a2508ae4d244378899263221a49c888750206026c5aa874b122e244c59f81ad0be6025c4574103969e04645a88085144a115c59781030fbe2d02081cb4f165e04645a88085144a115c7da886f263221a49c8822705ee42e459f81ad029a17cc9d788a701a222bc0388dd90b3e040a042cb2f01362d3c48a8085044608ec5a9824b04660e5c75587df0e4e2d04a4088eb16f60ad4063830d112200a2125c22304762d4c5978119169e01445a282750ed634ac123824d118108ee59795b5168a021408c8b4f013608ec3b5854506de))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c1254129821602ec1b593ab15ea04a40ea95490a22023c0c6c4290d5631aa094d3ab15ea1444047881d02521aac4ff87e1254a19749474129975a0bb4952410ba756042c57a80bb06d61bec3bc829d0bd61f1c2658c6a821702ec3de829d120d02ee40e8720814b17a40858088814709c433b408fa75608dc051881d031a028c12e82bf06d6029437d822f03b204a414e81a723d646c489591f1207a023c01b85e901761e2c408879723be1f6c025812708060be4073852512b50afe09483ef04b904a6051822f103a4eac0ea818d0251097611781cb275608dc9d5881d04ba0afc11781a7225647c481e91b10aee023c09486e50a4e4c7c8ef42bf9caa50d476b425d814608bc40e829d275616fc12e86cd22320dac09381291caa00bc1b785e5057d09760518743045d0296052846e8397011c0e587a884270a744ef40e389de2962051c8b5045e044440e93ab0dae069c1b580a30eb60dbc7cc912b23e247bc81e80370aee15cc8d893cb23c613449a040a3845e07649f993ab01c6028c7cc40e3a7562074117811106d607649f98213039a0d440d3884d27e600040b4825d041a038c474824b0c52132c7548a810349038e6f58ed7084e50cc071883284bb122c99d931f1dae003c8f891eb0932477a109c1d9039a4f2c109848b263e109a117c22f06d6207414e93ab04ba395476b802f06de1c5437887c90f7a09ec4e38593118d0ad672a836f0e29097615a825d18790ad6117836b056a4d6416d42b58a22123a12ed3ab183a08bc1a8944f0ff21fc416d836b181e0d44157935926b62f0461d422f916a08bc40e93ab031b17a472a40db8bba036c929411183aa0e2206bc40d0c4d02163a88a0f044e058418e8679010a0634436852d09da044453093ab00a205040bd949b0f3219443f488bb277e035a088c52d09da0bdc5e184f100a2296408884b1149d06363a8822707190216528818d14c21d44113838d0ffa21b49be87cd138602120c6c67909ad021652e8f2904e2021445b411d8ec60d441cd4117804a1d84331829d0569009614e8039022e19842ef86eb0049045e359829d078200e42bd87610d4e016420d86430e72191c4dd8979022e0974000808c822f1d8439c802f0c8e190c136826500c22fac15689c9069230644fb4039a926471a001c2d90ab6063417e85550cca1b6401c800305de160c25a848705ae1af201cc2fd0db219942aa81170072167c08e83c50b06123436842fd8dc2155416c83e10ab50bbe24a8473074104762b58033076e047440842d985b21b8c36c8e9d1026201c6bd866485b3045c36c8e9d0836103c40b85f705b2166a08bc11714de19920d7c0f315c608f47634117822e1964371800305de0bf436881af007215fc28e85190a36145c1de8b7512522e145c183fd07aa331a17ec0030a3a145c17e8b750296330217ec40b007215fc17e83cf088e11c414e864502790bf6001851b0a2e33645c1814316390bbe0d380030aaa0bf436883e30dc20bbc4308813106e1602177c0390a32145c28385050dae124417742fd8072102c286851107ba252428e85190a36145c664847119dd045e32c8117031b1b8c1ee8554822f156c01c85190a36145c37186d91d3a206440b877310ca208c4318d950bee166c2b3840b0da2045c0d385070dae155433483e30d26223c37041178096146428d821f09a6055c2c186bd022e0632177c9490b050b664118f24807300e42af865905b20bbc17e858307721b8c24f8d1500050ee601c865908320b6217ec49305f90bbe16c80390cb20bbc17ec4190dc50bbe16c855f07f617dc2b780390cb2199401f83b7100e4cdc79284130b350b662af83fb0bee1b4416c82ef0dc60f24432880d11110bbe01c86590da20b641fd85f70abe103c41f859a85b30fec2fb855f0db615bc01c865909321b8c36c840f0b36174c30b86e68073157c1fd85f705b21b44332803905de000a01cc5550db6207c37185810072160c28e95db0db210cc37042d98abe0fec2fb80390b06199417e86e307720b642cd43b98ade147423c869685fb102c1dc859a85b30b6417e43b98a3a37dc413878b0072160c01b82ef2be215d4001403980721b8c1dc859b108a102c36843b980721b8c28e8df7104220542aa86d907ba3a742ad403980720ee22bac1a7043d11e62b7847888672a2442e43fb8abe0fec43986e30aea19646a4859b08221b4421986d890e70fec2aa83dd0cb21b642ad8e9d102e208c431c40d1b2a166a219c79710221f0c2198664903f146428b87970932218a34bcd95103e350a17ec2fd0d790fee2af8873082a107420d86970b361b8c36883fb09324cdc40388899b4a1992439d5770a3a146420a933d185e349420e9462906f147428d9422904b08a498545c78b8e28a21b6c36d1629207631f8cfc8fc73b745cb431998020c6457047dd86be01423d7c9af0f5d127605788d2892f0d64589405d80ba2942101d1e123de47947f991ed22561854101448f892e1274853848f03511f46017933b1e510e4e86090c50726430a15fc80b057d0a36128828c8f9742bc89f82ef2471199e4e2866703520b5c080466785b2222219bc189066d083e84b90cb218e406410790c28aaf155c33381a9091e442224ec497092212749154599978a2f4c5dd8aa71485009601285988413009410447a9804a) (ReplayFast.packedGroup 6 0x1a44794826527ae036c2cc40c98e6e2ffca8a829481870124323800d08120b0c51087030df21bbc121866b0e56235c20f81ed137d012600680a508124c3432382c306d20cec37c86ef048615fc207804901f606c43b780bdab5609c485240a5801a191c20482c4813b1be4377872b11ae0352047c647048610a4644857f027901a614e88b880b30a0c06788ce801b0034000816900b20034034881d2756023c052862b013a0d4414e83ab11ae069414740a58df21c5472a408fa756003402c881d056a4eac0068059011e02767cc831123de47b4315869c811f01643ad808f0a220aca047d3ab00b21d6c9c084f71822144489d82dd23d5016603487010dfe016498a81e5001a00042bd86eb0dea0a749d58169065a16e404e866103e60e94047811b164608b204ec0690e02003400081690af64eac265956926c244641164059801a00049d580591f32018e20d80c880b30034000816900d215ec37586f5053a1984353841b090a0f9a006c05900c6072c0318059014a01a40068701103a4eac04e8aed0bd21f445b7409d8cc20e94132406380c6016405294d900d2003438086ff103a4eac0ff820d03c2027402385e90bc6105410a91592ba615ec38086eb0dea1bfc14e86df115211d446b80bc80c7016405294d900d200342bd87010dd61bd437f881d053a4eac20a915900c608340f080eb2ba617a42f188a90ede02f2031c059014a5364034800d0e021bfc40e81cb01850166034800d0e021bfc922806300b21cdc99d8069001a1bfc38081e501960162066c26504da01843d640cb8c821cdc2bd86eb0dea19acb0e82650e561eb202cc069001a1c0437f806329b24c5437586f5275611d401780590c8a19843a480bd817a132c38884c680b301a400686eb0dea11d402c857b053a158c2c7826480c701a400687010dfe4c540f2857b053a16fc0658647262e090403189a30b1e0c3a065c00d0b7e44642fa827e818715ec14e89c103c24cec75a88cf049e030c06586450c8e0332075c57b0dd61bd414e85e303e50296034800d0af655dc69291190c8e1e94120400380065482044c0030f61019e00187b28033000c0fc4013800621da007c6f90dde11d2006c00f0112144400780690ca220749d58067014a003400983510df211d4136867100da006457684f5254a1f8465c8d75184629446128add08ae51ba009c0a527562bb403494f300ce1444007881d053a53440f281e101d63ca43fd87d119e6250488c86471abe49ec335801304da080401040eb814a4eac00c400da75601a4a798193103a0a7437786cd114607940f0857f12821f44006935901b64a8c38340a580ce14440078069103a0a749d5875b0cc6198415980eb0dde1b2445181e1051a3ca4331872f19c2099413683e3160e113405240eb8a221d6c159806900ce003c40e93ab08ea08f4395868304ca09b43bc806104c603acabd864d04e20e7a075c7f71d5e312c04540bda45a30448fc40a38a0248b2033c26500d2207400793ab00ce3ca43d285f52c3a144414e824d262e446413680a30eb6198c416851f070e08243dd80eb04e2324c045927c814701b479494f315da09fca198271269e2022033c0690a224eac00c875b05662c8c03386ab23d24754165913880cf3abc28893ab00d200643ad82b3001e20741d593812ba623ec2ce83a91055006657691e90d5637aa007c0670032003c28884eb08524c7c22186e4801f00640348067005e003c05180bd0e06003205ec069053a191409e80bb8afe10a2051c223265e4d62007c29d00d2019c46b802f2756003c323813d0afe02ea007c06900320a7403388d70c124eac0d3911910fa028c0178aed001d028e0178aed04da0f8c8f4401980ce01a4085854b0afe0444051801903aa02f200cc111014607440ed829d263600643c0812d0f7e45640b781ed04d90446304897929b20b14095851109d64c6c00c40bd853a01a446b802f2756028c0ed80db0179042e14e80690c12181446b802f275604f432286470146076c0ea81c703a2042c06d8049081e04d406187ab0e8a0a1c236410b8c8e00bc05ec3131679028e01784eb03ae0032033d3ab04da019c051802f275602ee5768dea81472074051802f00d2045c052c27111f5028e01787310e5201a414e93ab0dae069c132826d156a14449978db700ce11040518aed0cc227c433188cf270a109a051d1df23de46c481e81b90421019e01787290e6e575c1f18aed23d1003e2d0800e801b003403382d120ed01a62888068811f53642fa957080d3028c2f48069103a02f49d5808e814701a405e881d27562134044808f9e5227fa034d3ab00d220740d386d7017a029479481110e1e0dac04784252796028a047c0690e1e0444047822f109a4fcc9d5824b04da010c08584ad01762bd40c6410b80860a7400f8400817712b44f14069817a023c14e810b025252c405d86fb03860734378826504da1bf40348ab50086084c02c85eb032e1d9a125c63304d902ee05280ba8253029440e836b0e41042e05e881d27560294047829d0dd209942f186fb03860734378850913be1bf205ec08f217202f4a4980bd005e4eac57a91f1011e18242ff881d23ca334c32e82b0817b144405e810b025247d49aa4129817a17a408540bd8a22023ca8b824d27e602f41b5827a821714440858129045f)) (q (ReplayFast.packedGroup 6 0x38a027c06d009d014e2c391e900a64a342b38341110e1f0c6fe915280a7454c03691e900a615b44618371019e09aa09ac6730d72194c3a380131ba1001e003853c825b11447f0412ba01e10b4806412985ca14ca08fc6c514a1045e30d85788217178425740df821642fc06f909a82231bd423a410b94de41ea06fc0df1fb20f8c86440df81be433486280ff00da187c081826d0b11040e76e800281bf106c206901907260f74864406382a606a2001cb9d00c6000c3b181030c1a00bc06f8b8f2b6a0e741568da90e563d4c51c81ff04620abc1a8833f2676115c0288b9104de0cca06fc06300062b1c3b1802f05ee054406f8b990d0a11d4085866f0d9a0442085c2f7158e05440858b9b044e040c3aa8b91022e0034028872d028213cc4b9411797362e8c40795a710bd037e017810300c6000c563822702c219fc06f87ed05ee1d8c0a88bef06062e44157866f0efa044602884591745037e3aa860d10e221549c98531096628e406f83c28217040c3aa806300062b1c3b1810b0d0e2e3cada93ed1472014422b80988217018c0018763005e11d494285c30d6e2e445d1834306b6018c0018ac7044e040c551861b26f22814028400380c6000c5c8810b05022e8a085c10b0206044451c8b9d272621b4452860d04562e8432b8f670d42341c1a183448217000c5c8810302222e7451c845704562e84031871905022e8c7b381448007040c0888a39173a4e4c435938b00061afc5d1800d00a20ca45cb40038006042c1be8103022228e45ce939310d21fc4306845704562e843a78f530026183c30985f108562dcc5ca82cf066a50ca001c10b0206044451c8b9d272621a43f8860d08ae3d4c017871928ba000c0c48051001a12045d1410b864e1cb41ad810a8007040c0888ba10cf22e3c38c867114722e749c988690456018c0178117001a2e8c1ad8002822f0c9c435938b00a21cb457c8ba30b862b1c70b8b9a8223018c0b58ba3173a2e845638233072e0d447b394fa821700345d1410396b6018a062c469187d018e03187e3158e2e4c0318523173a00046b28e3902be0142031ce551dae00bc8e387d30c563e640008a39027e018c0e4404d809a0324122404d9fc233347ea4023a6c20f6c2c8830a802f005c3678aec802f042c3678523053a183400681a70ec218ac2e6802502220fcc2a985590a961a044c786510e72191c3218645004600bc27a811716f61c749b083db197e0134276850d082e0d440628a0d023e04a40f5801716860c7c4ac8585020504a66558cb1160232d40a482c6823f05dc9f78362822f515c3b080cc8223042ca2b826d00861d8414e87ef078217d429c80cc821718ac08587610d9e2b7c34389cb03ee15ec34381f7053a1fbc1e089bb0c8e0baa085c6cf1f3104060b18e2081f7229c123894a819f106c93740978c06181c14180cf292626bc2bd809681db1ef439040eb8aa6190c149826281b706a408082cd0ccd035e20386451f49035636085d48197126c904408594be29340428a5a81930b8c3ac40c3896a138a023c04704a605c49b0873d095902f6048823b2be214d469440a18142558a05dc4890a8102a634d8a2680934e2c044401b80362cd41ac8bb480370d7c2e2400f8e061c0400d800f0c7e0124214400f8036003c1f5401b801e1c0400d809d8c7e0532047d2cf14de461a007c6ef0df2023c04e872b001e1a44265409d8df21c0c04e86ef0e02023c40e80bb02a618fc054866311421f8c01780da8153191c121813d119e18fc31087370a460c3c55a80a88177090c2bf83e3065a1aac1ee8eab005e08dc101409d8e020272047c701013a023c32380bd0e021c0c05d866a811f38d432382c3017a1c0419d80c3003e0dac1938703023e49ec98b86ef047a56ac047820e818738d41b486f90c8e090c57a8adf0cc61a9c26e832e817b191c71a836906760dac381811f262e1be438086ef06a2090c0578049017a2bd456f86630dee033205ec0bd047a56ac017909a817b014429181bf0282431484d90cf0c36092462d83ad1849027600d80490f09006e02487030c8e090c2bf801b058a0b042dd801f0cd6027421240a587fe042200dc01b0c8e15fc12188b90df218b200dc0a5024e0cec2bf86f90dde0034121801b001e0cb445485cb07fe09c4ad590fe8037191c052801b003e0da42bf800d0486233c09e80ed046a07a2052c6470afe012438186f90486109405288b901ad029638180490c8e0b0c21280a50afe0cf40068243018600bc09e808f02b2087c05e40c38e06191c161857f0df21bbc121872b0552202a052c57f0092191c38186f90dde090c0618ab50149030e19d857f00921be437786470486030c2c6868f0b2e00bc45c813d0dae09c48239223226a16dc8d940c38c8e15fc0248703048602962b1840508490126323800d08120b0c37c86ef04860124052866315990296024864721d619aa024c00d014a1024510836906761c0c121930d00920324a1994651e52122406d80c3172e032c13340c380921c0c00680a508120cec06494330186151c510824304be032c13640c98186198c024800d014a10249868647058628841b4833b015e1c0c37c86ef06a2090c0648307053654643b780cb02d2166406d85a50bf1032e0f6841e81931024986864705860da419d80af0e060d44064800f052e) (q (ReplayFast.packedGroup 6 0x10441fe84152502024c03e8083053a11340ff88f52aea0994032885701ca3ca41bc80b081cb0e7426540db80520f941f3800b088e024e01789fe80c3199c06d82e5032500a614e857d081a1a8c99e8449088e042407287370e5200bc1de829d01d200a4344844903fe081c148842f0e661ab42658b70806713b401980610a160414057809311a628e2049cba3173a0144110800308ae0a645cf83fd02ae1a8c4a985fd077e0f3c5cc809310da21d44298803290a347c5c78b930eca06cc4849346820b2e8c5cb8b9d00a208840828a3905320ff4049886d10d6212c9c581bb1722222c2318bd4820b2e8c5cb8b9d00a2148c56383c3028609f41fe80e110d6518431f938b02d206f42658351021a377a030c033173a000c2768061172651242858dde80c300cc2858061147200cc2668051173a08844978933000613b45d1874b1a3621a4435886f272220a49c5889326320d949bc813b172e10c432f814b0f221c6c35d843515b607c40c380b3020a04645c6818328d22e520c1c43919c60fe402a950a8233229ca43828880c30144119811917462e742918b9f0eaa03bc5638051044213b41b2844f0282153405781ef0306225c3b48b9700c2197c2a183770c7104665ce84ed0a462e7c47b886b27162b1c24b831b172100ce02884ed173600cc51c8ac7172e2e742918b9f0eaa062c65b886b27161274740403380662e745cf84570171040608c8719020100ce5ce800309da00cc5c993ef0fba2e4a019c5130bd21d740199347053100ce0288513172e052c2f4860d1736062c5ce8221000613b40db81b9158e14ac434886b10de4e4442c938b2632046430c8b9906a207045d08751039e072c43d85fd0bfe3d9c3288b95062e2e345858849006618420e7c691060a2e3c3288338839717a43ae84750dda0c320e0c3510d0a1cb429f86cd0d6a17ec29041b98296088438986c309aa14bc5c8886d050a212c32884a2836f052c2f4875d0316088449881b7015e06e429784df0a9a21b443486b70e360d4442588590e1222fc3288b991ada12945ca83b10bfa131421183ff0d1906e611087130d2a22020dbc18b044223140db871312c504a60948daa8353040c0d4410b86b2042a0bac365065500ce0198d82806b154401a401f803e0ada09bc5230371049611f825480c3000c10b400b82a6003402195d907c217d40ba8fc10016048c0e0853b026e175c16a400b8002010c1f1826500c20f84005829d0052049409184ad2bb2003409b85d7039628144c0871d04f20d3c6868c1900fe27da0e5c00d053a01842eb80430052048c25683e12bb21c842658185098e09e4393872f27da343209bc29d0bc2179c3f781b9097e04dc265400b853a00a424584ad2bb2054c00681cd039e08c421085bd0a1e0d1c60c8239002e11fc03f84c30015064e16782e720f1055e1fe85b0826f0a7411e87a281cf41147e7904d208641442b48de12666347203fc137086e175c794800303960b5403f812701ce1fea09bc0031e52055c126813682af00bc0e588e5024e1cfa09bc5e30bd6003410d80511e52000c01781cb026e0a740ab84d3254a049439f9089048e09443c387a715ea1f840c986f282e71f6c09481732281074613680028397000c021826c839304a40cd41c78842108c08b8512806b211c814803520fd070e35386a90f8906fe34388d8837317fc2fe938c826b04d43db41b18a4656d462d4063ab56018a0d4ceed15d1065e0a99100832713f429694071d6621b40f78bfd0fd6566a04ec16b001a02720c6c00d01c505be60c84f682170624aa640bf9c6639fa05ec4470b16049c3ba40b980060542013c1e5004d00de05f80b9081a106c1ef83e302a6069c82f929d0eee457c01b80bc820f161406e40b987be0f8c8fc92ab255a4a7c94d8567111a220c9b78d39253a221441e8789020e102c20792a920be05bc2ec883901fa16ac05c845f08c102fe05f81390afe55a40b040bf85be0f7c1f1829d033e064c0cb80bf08361034223810b036102fe1ef82df032e0f8c0c980450d6215fc9dd819f0c7e53240d4840f088e06340069477017e4aa20d4c19f29921ac414e8425035206c4226838507fe081c10688db1632219a0d8c1e505be063631f8391031a0ac20d4c2df032f4574171926283270f8c1ef84170832317a0c6c143000d05be94f929b255634bc956416185be31cc17182cd2289057e323800f0cd90566006815282a3054485291e511f6012c89a82cb1f82474a0a8c1371419019e03387d70511051681a93e9098504fe38081450cc204fa0a2c5eb0223178c14e813d0ac6079c088413f801a3b9404e41118dd6044208fc153153e037a08bc5110e0a1bfc39140e3ab56033e0a980de813b054cad5805395da037a027c67d272500863fb8021013a49f48f4862b01fa013a010c05324fa0084138404f8836415a010c02120060f7c14891bd24f2033c027928c819f4a2c93e85af1a5d027604e86dd24de014c945927d23d200bc30f8a5d295e18bc3f7875d14b6103408f8a6100a2105c944947709e2296204ec053251649f494686150f1d014e010863f2005013e20d91e9013a415c93e80fd08d64a2a010d28b013a49f4010928d23d218ac08b402180a64674036927d009e415c07c809d07d60fa4206806b0b2a08fc0108a5b077a105c52a92891342) (ReplayFast.packedGroup 6 0x229a055c02d0156115c3aa8ae1272621b4435886f0f3a4e2c98c80f1179a058c0bc80fb01ee054207dc0030f2903c60f881f502f203c40da88c506a20d6427684f3176e0d2c5e740ab88ae2b8407d8bed1b5242e4055939310da21ac3ce938b02f205441a880f7180606d40c4810b06d2310a07dc0df08ae1d545708693070217cc15180d111fa1f6444e88a7275e03ec311828b0b5e159c2c381191b3a061c0c482730b461db43e74119862a322a07dc895054617cc3b188a7048e046c6e181fd0736057c44a857f0a9d00660a98ae1005a2df40a080df062a2f4464690b917da140c2f980fb02a62df4570814101be2f4418a8c8d21722fb406883810d0e33640b187630fb200640c4818b193a337c00f9285112a58c444582810b8225ac1fe860a821731fc0a0831501bd03d6a57942517d503a609f802881b70f3c06d40a78b7e029a066c0e9079502fe12d825913dd02c622a938e815b07b431a40638cd2018a011c0ff019a4e0c3b287631d8e008c05f80f4804703341cb93830ec61d9407f8ec7086e4a04393801d02ba206c1368083029e054c0ec874d05f2008c206857d04ca11dc05680b080470574041807d1d8e05741329281003a0f9405889e32afa008a058c7332a6a02c2084c765034503360ae81ff01fe0a7408480cd0bc212bc33440cd8af63b1c079873b0ec625f40664109846203fc358806281ff0a7400685eb0bc62a34772875f0de203fc0a989ff005e038c40581d280c702fc03140ff8ec60fda072c725073103161b380a9973a2b1c5cb8ba301522e42061c0031fae3fc416b8fde8153197c35f835b1ab502761c180a9097901265328c67053e29ca019c617008d007631f826d0092148c061921d0afa0074208841d013a1434019409d903a071a00ec5230092030c90e857d003a3b1c21b809d0c7e148c02480c3243a15f41f38169003a132c1eb88a10aba159421080c709c9030e31f8169003a148c024855d086e030c2be83e70a8a03140728415018e50f41eb899e81cb18fc73188a109cd03162a280c30afa0124291801d1d8e10dc04e40c38c7e05a400e85230092157421b92810bda16f436980c50c7e0f9c07280c32879039631f841d1cc6228422e40c58c7e1b4c2918049003a3b1c21b82a7013b000c0a28b96803b012431f85231dba05a400e857b0385007631f8cdb0a8a56d431f810f00923b7440e863f02d2132421e809d06ea2794291843707ce000c20a80c7018205140c781bf127e007204ec81d0e45012604e829d0eb6178c2f5863f0a4623443d780f30b1a27ea016cae901fe312462a8227005a1d444178c3e805b03fc6248ae918aa058c62d80e50ec60424028802d18ba012460a8369018a13b42858c3f189e062c1ec8cb710da21a4429885902010316366805115d203fc624870b0cc230fc59581530696120c5498c4e8093316c084805103120df407280ff18922ba462a822702c605041ac80c50f3a05ec18a8c09173e06c485c8a5d17ea30fc06884fd00921e42062cc5b021201441ac80c50e2603943f9810b066e1a2c60440c598b6042402880c518a900b662d810900a203945748c55178613fc435938b092e305407f8c4915d22f0c435938b10d24e44436879d09fe1d8c1138163008e25fc4bd814102ea0d9422c955902f206f4627813b062a07c40c3802d0daa30245cf872b1d5642e42f7949314ba2fd41448651023216bc0bb410981ca04163b181050cde3052082c0e515d231540848c5d020a1afc08e83151812060444a411d95d203fc62481630f4230fa084d3ab01c9041607282310239039608280e502ae3092082cc2518aa011c9f780e5001a041462e40e598aa01440ca8c25008e03949f740ff81fe2ba2082c4fb187d03fe0c98c5b0646315407f819b04e20f3c61f815b028e0424036810507cd051e27d84ef18ba52946274105876231540ad8105184a051c9d58c5c828f064c62d8c55044e03fc0cd8271079e30fc296886d1096064432a9509181104260ad8109033603fc13883cf18aa064c4598c5b044e06446b984fb20e219544658c090cea05f44368db3028e212c2318959094103fe5cf8c550326316c7da88692722011c13a8c2503362974113815b2756317407f8c3f032235cc60486710e3e05c418786a5048e060a07fc19301fd066e40e815a832731540238c3f105a1d6c3b18c5d184a0d84abf4183914e2fd20b5c4c926a1056e02881530282011c071832318b613248544047808e315207fc32318b5011e61f8183008e1a4c0ad87631b5206c41ce8a0506a2297410c8ae900a220b4624816302d603dc07f919329c505ae0a1854302f203f43cd938b29c5056e6128e450325011e62d81b3036e309461f818315d2011c52e83b302d60d443bd8c5c808f30fc62d818315d2089c296886d0f3a000c023819b1811011e61f8c5b03062ba4113852d10da22943ce81b3036e30944598003064619745e48149105e265c071863102b6037c624806d278e08c4a4a8671061e011c80241b78716040e0818f288367316c61f818302062974115852d10da1e7400190b918122ba40cdc9b90fbd064e0828c3f030713f427d810900a1041675981051c8d055e1b08109801a3172082ceb3001a1f72072c7dd184902c61388093833607247ce406580520f941f3800b0052036c1f383e50002)))) (q (q (ReplayFast.packedGroup 6 0x7a039c1fd02362b7a035d40f29c5019e08f80b501f5015600e80530c7e03bc02a8615200e467c8b1927280930274534804902961c5a030c61f005900c60138b9e801300c407c80090a51017693a80ab23bd015602a927480af0c6457083151901015631f80ef2012458c8d040538c7e07440a8404d8b9e04d2025c0230de5001e000801d000d00fe013802c807312ac016403595ba309cad08bfc804f0004315400b803a002a012c417004d005e2bf815e80230e04033400180221fbc02585e10bce005c012803500021e344dd8056806b005c0ae4025802e00440ae80250096000403040178bc20a740088711004612bc57680208023012c291860d07ce0f9400580170022104420a80350072013401f909f2142257c856404da3c247b44af91de807f00fc1719130807f055c4af82e3227900e601a860d002e005401794af00a6148c026803f14de45dc8158945007100fe830803f24d10136291860d009a29bc21f9069007e49ca026c5230c1a00e44af914f007e40a201cd157007e40c200bc08114de45d48be896f2105004602583e707ca0004041826500fa148c00587ef0bc217a42f3829d009a00943b08015007212ec2108d6f1f3e004459e8017147901364a9804b07ce0f94000826500fa148c00585e10bd2179c14e804d0eca4e0c5009439021203d44ee81fb03fa06b44ff8b19024a0c22026c5e90a46173427a81c50952145402e404b8bd2179c02580391f3e0152025c04d04da0f8c03e804a809b17a4291800302a219a4206804d02b9015e2f085e7053a02342ca856300d617a426584b90e220c04001826103560ae44ff81530bea11bc00b805680c3132c25c826d0bc2179c14e808d0b2a158c03585e90602000c13081ab05761ed44ff404d800e0f744a983e30836183413680031742013407380f91482290c90b8a48800f018400380e907ba018400380e907be05a403080072af603a2003c0730e521cdc030807507c6575c547800700420c9407f856080e700a4039840d09f200a40308417083610342be820703be5114244807907be0f8c22382b10722155c0af87e480f3178c03c87b90c9203b203cc29d0ac61a8c03ac26d03490186030841b082e15f42f68ae3081a0a7413883bb098202dc22383df08ce175c3588021260a4c1c83990130d3203e44da853680c315f457183bd0836105c206829d04e2100406681270051012e0a68045082e1fbc14e840d0bd2106c4cf8021002e119c982922d25d641cc8c3869f25e500a602a802900c201d409d81608053015401481590bad00a602a83b105aa012c1ee801d012600a4138404b80960f7c0a6404b91d2015420682d5003a0a741d880930d62012c2be80bd151e04a43124055876201549218093073d015602a82d5140217a43348d8b238e025c085802f02dd015602a88e91aaa1fbc291829d0afa01e40b9864f11aa000c15e94af04da0de40058017004101e602587010cd205540a991c7026e1b9202ac41b00ea01540b040758592037c17482d3228501560308d550a461c04334896b0ec2471c0cf80972bae00bc355816d01862cf408c80f913a900fe07e8a1e807756ac502899d0351005600a803b008e00fc5378e3c807f0f9c00a80550c7e0f9401d8693001600fc01e807522ea18748be407594de00ea01fd103210643cc01f810680ab0f9c31f808a807700ec06e920d24061614040869303d644bc2d1887f110a204c3bf80791fea09b402a8e0300622e7c22a807480f30374082920d02ae427c01d808100f20f94005920f0c2a00b203cc10500023a8406e920d0d2607ac90185850b46221c3e18157213e44bc03c8d47208101e60608078820b03748ef403b81ba477c00b81530076427a06ec01507ce18fc040808b805e09c4226957503fe0e74794403b8076055c8ef403b8d260f9c143808b24d249cc01d914e81170f9c31f800101020374045861f05c645ba045c993020a022c12682aa81bb005cad5403b8b0a00ec06e415785c644ba0a7c3b108f629bc8be915122ea1a6430e414795be1cdc0b6858f04ad03ee0a980df01f60db20a2caed062a26f45fe4123a46e3fdc8cd85a9241d03ae32d90a8817323fc03d8c688127020405c814500e6024c11f804b0afe057c10481470d52054c98f814f0bea58740e6800d0246278c075866c828f15fc11f820907ba0f8c025838e828b020431d857f02be493c01082cb22f104ee5168701086d02e6040813b07c609a405c413b809600840ce9178810302040a8800302764b14136863f00164afa040d167010249aa09dc5cd02a24b0c3158032825b2e2caa893a48257034415188ee812313ec32f93d504f901260248c6505c2012464c404d87c6013409d8417081a0f740958fe11fda3f8c7f38fe51fde3fac34c85690b0a024421685a310fe204c99b83c707ea129c26684cf1d763fa2095c12b00e604b2095c13b07ba103417290110256403c49a8ff88277106c7e98fcd05ca3f4208eccf9095e175a08cd03b059a405a085c5590c86191c2da40fb82922f9205bc55907fe15c2004c009016d03c651d81508157186c023401994aa2b8450280bf005a278400c80ab16f22cdc9c98869272221b43f584570eaa2b840788b5d062a1dc4a8295b68157281457080bf14aa278400c8153028202aa078d0b912962fb412385f30546) (q (ReplayFast.packedGroup 6 0x44034805901ea17bc2768023001a1944025801500d6043402a876b003f0c7c45e4015817e05241af8041012e04a409e80bd015e1d54295809901b221b4434807319c6212c41483bf094610e423183ed111636cc00a801e80971c0c6d44039818e1984331801100d2016407a85ef09da003434981dd00962b0c5628abb157e08ac3aa812b143222bc06882a30071012e3308663002201a402c80f50e060d640258b0d1202240c5788afd009e2c3a025c6610cc60044034802d0cc2198c008805915ae13b43308663002201a407a81dd0bde1a4c57382a301a608743aa8ef90256286401cce8b19c6159c1d340118e0600443ad8398802300343ee86630dda1d6c23a80ff0d0a1cac37f87030046198400685a7025e09bc2e482770c6e026c0288be906fe030c3fa8bfd183e3084068816703160224008885b0889008e01c875b0046006439580570072008c11e80208047198c33080f5001600e43ad802309da1c3400c805900d213647ad8c3d11f219843318069005a30f401184ed003201645f680f50016003436b809d1556328403b8b8b142e0fb41df80871075008e00c86610cc6016403484d9005a2fb407a85ef001a1a4c36b80230fea3d6c61e9449026a01dc77c8fad19422e2c50b85670b5a374ca4f85da8047006400680230fba2d9a011c6610cc601a41af8022809319843318034807300e400cc027003100e600686cd0dde01241aa86eb0e6235fc01c404982a6056a01ac001009100ae0a480908053009c07840258a92156405240238032307200ac46500a5002e00a8151001600040a5400b80460094014801501ae00ac1f3800b13fd00ae3888022805300042bd81ae804b00940708023000200b40668755001a014465b886910b21734110801500f602d406b81170052108404a813f206900a606684fd07da0ff404588bf00be01e423184c9079e36cc0424025800200b400a802b000e049c22b8117005200940c6402b802a0542014c00d151a327a012c2f11845005601180010006011c0128029054600540068051006a115c27e802b035256ac025402b8002011c01586cb001a014427e8457054a050c025802f028a047a025c00d0c96065a01ac00d17e62b9c85c8c07062a038a015c001008e0a8c001939310da1e740158ae517e242e40b28c0480570004023939310d64e2c434885910da214c006805109fa115c1528003031600ac7728103035204047408c1f01ee132435280348057011c3aa805106a256ac0154015800609b4000802307c2002c1f180151d8e019408480811de2053a014c025000600bc011800103a20f841f18083002a132c06080850d4a06143488857020611f42e1812301ba3b1c084865508f500960008047000603f409380e1187a00641518c4117da42e460087df15c1008e00080a3004a008c07e40258146000c01286b100020084011810321722bd2012c0a30af601fc0258007083600a40af80248097028c03f83eb0af6000402586ff004611dc08194330212016a025c04b00020034546805102aa2a840d4404b800601f4041857b00024a0421b81070096042c486808e80ff000409d8001004601fa051c1510002042405380a301b600040a88007016e12dc09340db800215ec7638645022102de05180a702a2001c0008117082210dc76380db016e4f6477a40a3814e008c0a880070002028c08b8ec7016e3bd40008ec7024a07641bc40b780023b1c74781368147054400380010145029e0a880070002029c05b80a38146049a05bc6b1022e0472053c023000202dc08b8411086e4cf40cf87d52672120c9eb81ff041a1434053813106ea0ebc8fc40b78d6200042bd80f3027e11fc32285bd016e274206bc00702a1021e3428087020a1324102939f09d2035a0adca9f0b660b7a0abc6010f3d012614e82f4803b00740244085803a0212025c01d009503c600e80f08077007401d40b7853a02da08ec29d023902fe00e80be81b7007406d40ad853a02b200cc01d0031019600e806480ff007403f4155803a1bca0a5c01d0ea5026e00e809a814b0a7405240a1803a028204ac01d012904f600e85c6826f007429b4135803a136a094c01d0ac1049e00e882a824b00743904123853a0e1208dc01d0811046600e82fe82270074a934005803a0012087c01d1441043600e839082170a744d04109803a09c2083c29d1085041614e86c681ff0a7446d40fd803a4a9207cc01d14c503d614e813c81df0074ab140ed803a548a074c01d1471039e00e8a2281c3007452a40dd803a2982066c01d14b5031e00e8a0e8187007452840c1803a297a05ec01d14cd02d600e8a52815f007453a40ab803a290a04ec01d14ed025e00e8a7e811b0074522408b803a296203cc01d14ad01d600e8a4880e70074536406b803a28a202ac01d1465014e00e8a788083007453e401f94f6007631f826d0c7e043c06080c7015e0cc42918b9f0c7e05a400e801f270e0104070884107ce0efc1e791490fc6132c08681bf06a2110402a805307e201ac18a8b3080d71d5427e806a80a72b4455b8acf15921d542258cb68083014c29183c2803f148c02983c3003a148c5cf800300a6007c7cc8040803f18fc070816910820f9c1e983d1003a044c34980c1018e148c5cf800300a618fc077801f024601cc518401f84be098442795350d0e) (ReplayFast.packedGroup 5 0x3c00e81d0801f0074007402980622e4c7a78119142e2f1a013d33d005100961e78023aaea00a2010c879003f008400e801f0006003a010c15d003f007c1b3811b00421d8c01193bb17b200941a7897d1abe1aba012c0a104d9008e00e826c8043007c1b3836900c5007e9e3801f01da044c04f80e50699007e09c83991b521c9400f8281072e07ec1a68741145d007e0d080ef04d9004e06985f10eae0a94114837b10021fe43ff879310622264058843b280601bc2c285d10b9e58242d186b910fe004c409867b0799001e0038021003b00740058a6f07c6020400f803e803b00fc00e802300160022011c3e3227a002c64a401f990a4834004c61f001100760a8917d001600548bf401b844a0e543fe879d02fe4f22007c26d001e054200ac027006500460138046801f009c0a540098c2a44fc00780091fee010c8f782cb1f824762004c011209e44fc300923710ba1f043c4800902a10046036826d001e02546a9800d278e0dcc8ff400f86ae00443e5956b00221f2c2bf800f1f3e0d5a008c011227e42bc40887c302ad004690790af007a48dc4f983b4800300448ef8001004e01740404001800249cc03080808023001c1f18020800f40040088fff000e4024803861504da00c2008c3b11fc229bc7ff400f802a053400d800f075636a2007c011001613ac00a800d02b200bc007826d01aa037c83b82cb2131006e0058015003a09b40ac80110cc2198c006875b00361c3411e800f00b203540a380de803700541368003001a1bbc366801b09ed00760a68015801a004400a800b07c610a408d810f01590056024800d02a6004400586610cc6219ca68800f00460054065800b007603ac016401581fe0f7c0128109073d00463308663006a004437f8703004600340a982df09562dfa008c04b002a00e400680bf004605243308663002201a402c80f50bde1c0c27686510d261b5c00f835f06b204a4020852b10da21a43ce8853109620a442c8165094a128c231801d18e231946308c69025a285c1f683bf111636cc637810118d90076231852b10d220a40a980d1009e0a8c00e80f9194a10eca6583bf07da36cc4458cb2809f0344295886f263221a49c888a70f2a02cc7518c170059010636b8651001a008c27680110bde198c33080f500b201a401c8015003e0d7c60981290292054c28580bb0082082c027816b1961013e2858cb50046119487e404180b201a44588066803f02fc0a4810d0ed6007c5b58b5918ea2e241a9831f0eae2144699889f104a01c417d401f8ed60524295886d10d221bc42588292632129400f8b6516da02e44cd832129d1005601c86610cc6))) (q (ReplayFast.packedGroup 4 0xb2c0094015808a3f02009d25b007d003600283b100da000416582e307c642dc002806d0762000400b80c8800b29bc00e800500da001c1659246800b0a84537800b00da001c17190ef000a00548764005854229bc036800105c6427a001c0130006003402880c50026000c028800d015208c40cc801f0042078c007800502d1004e0068ba301d2000c0068ac700622e7441a8af900624e94435889310da212c3f3879d08ae069c58f8ba10e6a113c0a0802b0031000e001800d158e004c5ce8b93063e2e4c11280311d7a2004438803500ea09f405540138006003400983a302a2004c5c9800d0062115c1b0807480272e4c006803100262e7422b80752afe02aa009c03117262b1c11294590ffa214c0d3800d046e39e44fe84e10026009c012802307fa2f5c1df94f517b5004e08c803117261d5c00d80711cf225344a7822528b21ffc44c880110620dec0148bc7005a0d74553802f0be257c42e880130b0a00ca016c031005a0232006cac700722e4c18f800d01f62b1c01c8b93063e0034018803b0282116c073403b807200345638b93063e033a01ccb9d007204cc7724039801a00c43aa805108d22e5a01ac453274900ce02687828057197c01589b702ca201425286b9235229bc40382f3022a0482017c5f1264900b65c58bc6801f) (q (ReplayFast.packedGroup 1 0x40084003801600fc001800902a100060008e3c800744f4000c00304da0004036800f000e0b7401b863c800301b400283b10016003400a80930002) (ReplayFast.packedGroup 0 0x30016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35226 : (runProg 6 (evenMask 217) (s35226,get4 s35226 0) p35226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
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
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h20 h22 h26 h44 h76 h82 h86 h88 h90 h92 h100 h102 h104 h106 h112 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35226 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R (R Z6822 u92 92) u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z745 79),(R Z4718 u112 112),(R Z7521 u88 88),(R u79 Z745 79)⟩,⟨(R u102 Z1901 102),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2846 127),(R Z6200 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u100 Z180 100),Z3794,(R Z7044 u82 82),(R u100 Z180 100)⟩,⟨Z1075,Z4857,(R (R Z7671 u92 92) u104 104),Z1075⟩,⟨Z2128,(R Z5601 u106 106),Z2128,Z2128⟩,⟨(R u127 Z3045 127),(R Z6370 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z375,(R Z4089 u76 76),(R Z7154 u104 104),Z375⟩,⟨Z1356,(R (R Z5008 u76 76) u112 112),(R Z7836 u44 44),Z1356⟩,⟨Z2367,Z5882,Z2367,Z2367⟩,⟨Z3221,Z6540,Z3221,Z3221⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4304 u22 22) u86 86),(R (R Z7277 u82 82) u104 104),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5177 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6080,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3359,(R (R Z6644 u104 104) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,(R Z6896 u44 44),(R u65 Z29 65)⟩,⟨(R u15 Z762 15),(R Z4750 u76 76),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u15 Z762 15)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z5368 u22 22) u86 86),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2880,(R (R Z6222 u82 82) u116 116),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R Z7086 u88 88),(R u65 Z226 65)⟩,⟨Z1191,Z4891,(R Z7714 u104 104),Z1191⟩,⟨(R Z2157 u44 44),(R Z5725 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3095 u44 44),Z6406,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4160,(R (R Z7183 u44 44) u82 82),(R u1 Z426 1)⟩,⟨(R u26 Z1407 26),(R (R Z5047 u76 76) u112 112),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5991,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3242 63),Z6564,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4448,(R Z7341 u92 92),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5206 u20 20) u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6112,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3437,Z6672,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,(R Z6949 u88 88),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4776 u20 20),(R Z7577 u92 92),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,(R (R (R Z5401 u22 22) u86 86) u106 106),Z2016,Z2016⟩,⟨(R u113 Z2940 113),Z6262,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3882,(R Z7109 u92 92),(R u102 Z277 102)⟩,⟨(R Z1283 u90 90),(R (R Z4914 u76 76) u106 106),(R Z7750 u104 104),(R Z1283 u90 90)⟩,⟨Z2237,(R (R Z5819 u106 106) u112 112),Z2237,Z2237⟩,⟨(R u63 Z3138 63),Z6444,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4212 u20 20),(R (R Z7214 u82 82) u88 88),(R u26 Z471 26)⟩,⟨Z1481,(R (R Z5075 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u49 Z2520 49),(R Z6020 u116 116),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3262 127),Z6594,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z702,Z4544,(R Z7446 u104 104),Z702⟩,⟨Z1782,(R Z5266 u20 20),Z1782,Z1782⟩,⟨(R u113 Z2738 113),(R Z6143 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3495,(R Z6706 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,Z6992,(R u65 Z117 65)⟩,⟨Z967,(R (R Z4798 u22 22) u86 86),(R Z7633 u92 92),Z967⟩,⟨(R (R Z2056 u36 36) u38 38),Z5432,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2992,Z6314,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z335 79),Z4020,Z7126,(R u79 Z335 79)⟩,⟨(R u26 Z1301 26),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R Z7797 u104 104),(R u26 Z1301 26)⟩,⟨Z2326,(R Z5845 u106 106),Z2326,Z2326⟩,⟨Z3198,(R Z6490 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4268 u22 22) u86 86),(R (R Z7245 u82 82) u116 116),(R u15 Z518 15)⟩,⟨(R u26 Z1513 26),Z5135,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2538 113),(R Z6047 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3295 127),(R Z6619 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z720,(R Z4664 u106 106),(R (R Z7503 u88 88) u92 92),Z720⟩,⟨(R u100 Z1853 100),(R Z5310 u20 20),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u102 Z2782 102),(R Z6174 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3547,(R (R Z6752 u82 82) u92 92),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R Z6827 u92 92),(R u1 Z8 1)⟩,⟨(R u79 Z749 79),Z4732,(R (R Z7526 u44 44) u88 88),(R u79 Z749 79)⟩,⟨Z1923,(R (R Z5349 u22 22) u86 86),Z1923,Z1923⟩,⟨(R u127 Z2852 127),(R (R Z6205 u82 82) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z194,Z3810,(R Z7049 u82 82),Z194⟩,⟨Z1153,Z4878,(R (R Z7678 u44 44) u92 92),Z1153⟩,⟨(R Z2134 u106 106),(R Z5625 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),(R (R Z6375 u88 88) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z390,(R (R Z4106 u76 76) u112 112),(R Z7158 u44 44),Z390⟩,⟨(R Z1388 u92 92),(R Z5030 u76 76),(R (R Z7846 u44 44) u116 116),(R Z1388 u92 92)⟩,⟨(R Z2373 u38 38),(R Z5942 u116 116),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3225,(R Z6544 u104 104),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z621 15),Z4320,(R (R (R Z7284 u44 44) u82 82) u116 116),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5187 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2606 49),Z6088,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3378,(R Z6650 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R Z6907 u82 82),(R u65 Z34 65)⟩,⟨(R u15 Z766 15),Z4757,(R Z7553 u88 88),(R u15 Z766 15)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z5372 u22 22) u86 86),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6228 u82 82),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z238 65),Z3863,(R (R Z7090 u44 44) u88 88),(R u65 Z238 65)⟩,⟨(R (R Z1204 u20 20) u22 22),Z4896,(R Z7723 u44 44),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2203,(R Z5733 u106 106),Z2203,Z2203⟩,⟨Z3109,Z6414,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z441 65),(R Z4174 u112 112),(R (R Z7202 u82 82) u88 88),(R u65 Z441 65)⟩,⟨Z1452,(R (R Z5053 u76 76) u112 112),Z1452,Z1452⟩,⟨(R Z2475 u44 44),Z5998,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3250 127),Z6570,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z680,Z4460,(R Z7363 u104 104),Z680⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5236 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,(R Z6122 u92 92),Z2700,Z2700⟩,⟨Z3452,(R (R Z6680 u44 44) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R (R Z6954 u44 44) u88 88),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),(R Z4783 u20 20),Z7596,(R Z940 u20 20)⟩,⟨(R Z2025 u104 104),(R (R Z5405 u22 22) u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),Z6280,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3886,(R (R Z7113 u44 44) u92 92),(R u102 Z288 102)⟩,⟨(R u26 Z1289 26),(R (R Z4924 u20 20) u76 76),(R Z7754 u44 44),(R u26 Z1289 26)⟩,⟨(R u100 Z2276 100),(R Z5828 u112 112),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3152 127),(R Z6452 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4232 u20 20),(R (R Z7224 u82 82) u116 116),(R u26 Z475 26)⟩,⟨Z1495,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1495,Z1495⟩,⟨(R u113 Z2526 113),Z6027,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),Z6598,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z706,Z4632,(R Z7482 u44 44),Z706⟩,⟨(R Z1787 u36 36),(R Z5289 u20 20),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2745 113),(R Z6152 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3501,Z6712,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R Z6998 u116 116),(R u65 Z128 65)⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),(R Z4806 u106 106),(R Z7643 u92 92),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,⟨Z2089,Z5456,Z2089,Z2089⟩,⟨(R (R Z3014 u90 90) u106 106),Z6335,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4034 u112 112),Z7131,(R u79 Z344 79)⟩,⟨(R u26 Z1305 26),(R (R (R Z4949 u22 22) u76 76) u86 86),Z7807,(R u26 Z1305 26)⟩,⟨Z2345,(R (R Z5849 u106 106) u112 112),Z2345,Z2345⟩,⟨Z3203,Z6500,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4284 u22 22) u86 86),(R Z7251 u82 82),(R u79 Z550 79)⟩,⟨Z1530,Z5143,Z1530,Z1530⟩,⟨(R u49 Z2543 49),Z6060,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,Z6625,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z726 15),(R Z4678 u112 112),(R (R (R Z7507 u44 44) u88 88) u92 92),(R u15 Z726 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R Z5316 u22 22) u86 86),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u102 Z2793 102),(R (R Z6180 u82 82) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3572,(R Z6758 u82 82),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z6868 u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z753 79),(R Z4736 u76 76),(R Z7530 u88 88),(R u79 Z753 79)⟩,⟨(R u102 Z1958 102),(R (R Z5358 u22 22) u86 86),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2865,(R Z6210 u82 82),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z201 1),Z3817,(R Z7054 u88 88),(R u1 Z201 1)⟩,⟨Z1171,Z4882,(R (R Z7682 u92 92) u116 116),Z1171⟩,⟨Z2143,(R Z5643 u112 112),Z2143,Z2143⟩,⟨(R u127 Z3063 127),(R (R Z6383 u44 44) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4124 u20 20),(R (R Z7164 u44 44) u116 116),(R (R Z403 u88 88) u104 104)⟩,⟨Z1393,(R Z5035 u76 76),Z1393,Z1393⟩,⟨(R u102 Z2394 102),(R Z5964 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3229,(R Z6552 u44 44),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z634 15),Z4348,(R (R Z7290 u82 82) u116 116),(R u15 Z634 15)⟩,⟨Z1629,(R (R (R Z5196 u20 20) u22 22) u86 86),Z1629,Z1629⟩,⟨(R u113 Z2634 113),Z6095,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,(R Z6656 u44 44),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,(R (R Z6914 u82 82) u116 116),(R u1 Z38 1)⟩,⟨(R u79 Z787 79),Z4763,(R (R Z7559 u44 44) u88 88),(R u79 Z787 79)⟩,⟨Z1983,(R (R (R Z5393 u22 22) u86 86) u112 112),Z1983,Z1983⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6234,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z249,Z3869,(R Z7094 u88 88),Z249⟩,⟨(R u26 Z1236 26),Z4901,(R Z7730 u116 116),(R u26 Z1236 26)⟩,⟨(R Z2212 u44 44),(R Z5739 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6423 u104 104),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4190 u20 20) u22 22) u86 86),(R (R Z7206 u82 82) u88 88),(R u65 Z450 65)⟩,⟨Z1467,(R Z5060 u20 20),Z1467,Z1467⟩,⟨(R Z2479 u44 44),(R Z6003 u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3254 127),(R Z6575 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z690,(R Z4488 u106 106),(R (R Z7399 u88 88) u92 92),Z690⟩,⟨Z1712,(R Z5244 u20 20),Z1712,Z1712⟩,⟨(R u49 Z2712 49),Z6128,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3462,(R Z6688 u44 44),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3718,(R Z6958 u88 88),(R u1 Z90 1)⟩,⟨Z950,(R (R Z4788 u22 22) u86 86),(R Z7617 u104 104),Z950⟩,⟨Z2038,(R (R Z5410 u22 22) u86 86),Z2038,Z2038⟩,⟨Z2965,Z6290,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z3986 u22 22) u86 86),(R Z7117 u92 92),(R u15 Z308 15)⟩,⟨(R u26 Z1293 26),(R (R (R Z4933 u20 20) u76 76) u112 112),(R (R Z7760 u44 44) u116 116),(R u26 Z1293 26)⟩,⟨Z2301,(R Z5834 u112 112),Z2301,Z2301⟩,⟨(R u127 Z3163 127),(R (R Z6468 u92 92) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4240 u20 20) u112 112),(R (R (R Z7231 u82 82) u92 92) u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨Z1500,(R (R Z5085 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u113 Z2530 113),Z6032,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),(R Z6603 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z711,Z4640,(R Z7491 u88 88),Z711⟩,⟨(R u100 Z1797 100),(R (R (R Z5294 u20 20) u106 106) u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2764,(R Z6160 u116 116),Z2764,Z2764⟩,⟨Z3521,(R Z6719 u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z152,Z3762,(R Z7020 u104 104),Z152⟩,⟨(R Z1046 u22 22),Z4838,(R Z7648 u92 92),(R Z1046 u22 22)⟩,⟨Z2104,Z5461,Z2104,Z2104⟩,⟨Z3018,(R Z6350 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z354,Z4048,Z7136,Z354⟩,⟨(R u26 Z1311 26),(R Z4958 u76 76),(R Z7822 u104 104),(R u26 Z1311 26)⟩,⟨Z2351,(R Z5857 u112 112),Z2351,Z2351⟩,⟨Z3212,(R Z6524 u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4296 u22 22) u86 86),(R Z7255 u82 82),(R u79 Z557 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5165 u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2547 49),Z6067,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3322,(R Z6631 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z732 15),(R Z4694 u112 112),(R (R Z7511 u88 88) u92 92),(R u15 Z732 15)⟩,⟨Z1887,(R (R Z5322 u22 22) u86 86),Z1887,Z1887⟩,⟨(R u63 Z2814 63),(R (R Z6188 u82 82) u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3589,(R Z6793 u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R Z6889 u92 92),(R u65 Z24 65)⟩,⟨Z758,(R Z4746 u76 76),(R (R Z7539 u88 88) u104 104),Z758⟩,⟨(R u102 Z1968 102),(R (R Z5362 u22 22) u86 86),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2873,(R (R Z6216 u44 44) u82 82),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z212 1),Z3829,(R Z7082 u88 88),(R u1 Z212 1)⟩,⟨(R Z1179 u88 88),(R Z4886 u106 106),Z7696,(R Z1179 u88 88)⟩,⟨Z2153,Z5660,Z2153,Z2153⟩,⟨Z3086,(R Z6395 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4128 u22 22) u86 86),(R Z7170 u116 116),(R u1 Z408 1)⟩,⟨Z1400,(R (R Z5040 u76 76) u106 106),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5975 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),(R Z6558 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4368,(R (R Z7315 u44 44) u88 88),(R u79 Z647 79)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R (R Z5202 u20 20) u22 22) u86 86),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2652,(R Z6104 u82 82),Z2652,Z2652⟩,⟨Z3432,(R Z6664 u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,Z6936,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4768 u20 20) u22 22) u86 86),(R Z7566 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2001,(R (R (R Z5397 u22 22) u86 86) u106 106),Z2001,Z2001⟩,⟨(R u49 Z2921 49),(R Z6248 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3878,(R Z7104 u116 116),(R (R Z271 u22 22) u38 38)⟩,⟨Z1274,(R (R (R Z4905 u22 22) u76 76) u86 86),(R Z7741 u104 104),Z1274⟩,⟨Z2224,(R Z5747 u112 112),Z2224,Z2224⟩,⟨(R u63 Z3125 63),Z6436,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z460,(R Z4202 u20 20),(R (R (R Z7210 u44 44) u82 82) u88 88),Z460⟩,⟨Z1471,(R (R Z5069 u20 20) u112 112),Z1471,Z1471⟩,⟨(R u49 Z2515 49),(R Z6012 u44 44),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),Z6587,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z694,(R Z4500 u112 112),(R Z7424 u92 92),Z694⟩,⟨(R Z1737 u38 38),(R Z5260 u20 20),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2727 113),Z6136,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3467,Z6696,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3733,(R Z6978 u92 92),(R u1 Z103 1)⟩,⟨Z961,(R (R Z4794 u22 22) u86 86),Z7629,Z961⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5414 u22 22) u86 86) u112 112),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2979,Z6298,Z2979,Z2979⟩⟩,⟨⟨(R u15 Z320 15),Z4000,(R Z7121 u104 104),(R u15 Z320 15)⟩,⟨(R u26 Z1297 26),(R (R (R Z4939 u22 22) u76 76) u86 86),Z7775,(R u26 Z1297 26)⟩,⟨Z2315,(R (R Z5839 u106 106) u112 112),Z2315,Z2315⟩,⟨Z3184,(R Z6480 u92 92),Z3184,Z3184⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z4254 u22 22) u86 86),(R (R Z7236 u82 82) u92 92),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1506 26),(R Z5098 u112 112),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2534 113),Z6038,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R Z6611 u44 44),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z716,(R Z4656 u106 106),(R Z7499 u88 88),Z716⟩,⟨Z1808,(R Z5300 u20 20),Z1808,Z1808⟩,⟨(R (R Z2777 u22 22) u38 38),Z6166,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3542,(R Z6736 u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z173,Z3767,(R Z7040 u82 82),Z173⟩,⟨(R Z1070 u86 86),Z4853,(R (R Z7655 u44 44) u92 92),(R Z1070 u86 86)⟩,⟨Z2109,(R (R Z5490 u106 106) u112 112),Z2109,Z2109⟩,⟨(R u63 Z3025 63),(R Z6364 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z366,(R (R (R Z4060 u22 22) u76 76) u86 86),Z7146,Z366⟩,⟨Z1343,(R Z4988 u76 76),(R (R Z7826 u44 44) u104 104),Z1343⟩,⟨Z2358,(R Z5864 u112 112),Z2358,Z2358⟩,⟨Z3216,Z6534,Z3216,Z3216⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4300 u22 22) u86 86) u112 112),(R (R (R Z7273 u44 44) u82 82) u104 104),(R Z587 u44 44)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5172 u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2551 49),Z6072,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,(R Z6638 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z741 15),(R Z4710 u112 112),(R (R Z7517 u44 44) u88 88),(R u15 Z741 15)⟩,⟨(R Z1896 u38 38),(R (R Z5326 u22 22) u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2834 127),(R Z6195 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3614,(R Z6805 u88 88),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R (R Z6824 u44 44) u92 92),(R u1 Z4 1)⟩,⟨(R u79 Z746 79),(R Z4720 u112 112),(R Z7522 u88 88),(R u79 Z746 79)⟩,⟨(R u102 Z1906 102),(R (R Z5346 u22 22) u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2847 127),(R Z6202 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u100 Z183 100),Z3795,(R (R Z7046 u82 82) u104 104),(R u100 Z183 100)⟩,⟨Z1129,Z4858,(R (R Z7672 u92 92) u104 104),Z1129⟩,⟨(R Z2130 u106 106),(R Z5604 u112 112),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3049 127),(R Z6371 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z377,(R Z4091 u76 76),(R (R Z7155 u104 104) u116 116),Z377⟩,⟨Z1364,(R Z5009 u76 76),Z7839,Z1364⟩,⟨(R Z2369 u38 38),Z5890,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3222,(R Z6541 u104 104),Z3222,Z3222⟩⟩,⟨⟨Z618,(R (R Z4306 u22 22) u86 86),(R Z7279 u82 82),Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5179 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,(R Z6083 u44 44),Z2594,Z2594⟩,⟨Z3372,(R Z6646 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,Z6900,(R u65 Z30 65)⟩,⟨(R u15 Z763 15),(R Z4751 u20 20),(R (R Z7550 u88 88) u104 104),(R u15 Z763 15)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R (R Z5369 u22 22) u86 86) u112 112),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2883,(R (R Z6223 u82 82) u116 116),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R Z7087 u88 88),(R u65 Z227 65)⟩,⟨Z1192,Z4892,(R (R Z7715 u104 104) u116 116),Z1192⟩,⟨(R Z2159 u44 44),(R Z5728 u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3096 u44 44),Z6408,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4164 u106 106),(R (R Z7188 u82 82) u88 88),(R u65 Z434 65)⟩,⟨(R u26 Z1410 26),(R Z5048 u76 76),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5994,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),Z6566,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4452,(R Z7355 u104 104),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5207 u20 20) u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6116 u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3439,(R Z6675 u44 44),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3699,(R Z6950 u88 88),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4777 u20 20) u106 106),(R Z7581 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2019,(R (R (R Z5402 u22 22) u86 86) u106 106),Z2019,Z2019⟩,⟨(R u113 Z2943 113),Z6264,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3883,(R Z7110 u92 92),(R u102 Z282 102)⟩,⟨(R Z1285 u90 90),(R (R Z4917 u76 76) u112 112),(R (R Z7751 u104 104) u116 116),(R Z1285 u90 90)⟩,⟨Z2238,(R Z5820 u106 106),Z2238,Z2238⟩,⟨(R u63 Z3140 63),Z6446,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z472,(R Z4222 u20 20),(R (R Z7215 u82 82) u92 92),Z472⟩,⟨Z1482,(R (R Z5076 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u49 Z2521 49),Z6022,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3263 127),Z6595,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z703,(R Z4621 u106 106),(R Z7450 u116 116),Z703⟩,⟨Z1783,(R Z5267 u20 20),Z1783,Z1783⟩,⟨(R u113 Z2739 113),(R Z6144 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3496,(R Z6707 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3745,Z6993,(R u65 Z118 65)⟩,⟨Z969,Z4800,(R (R Z7636 u92 92) u104 104),Z969⟩,⟨Z2083,Z5440,Z2083,Z2083⟩,⟨Z3002,(R Z6322 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z340 79),(R Z4024 u106 106),Z7127,(R u79 Z340 79)⟩,⟨(R u26 Z1302 26),(R (R (R Z4946 u22 22) u76 76) u86 86),(R (R Z7798 u44 44) u104 104),(R u26 Z1302 26)⟩,⟨Z2342,(R Z5846 u106 106),Z2342,Z2342⟩,⟨Z3199,(R Z6492 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4270 u22 22) u86 86),(R Z7246 u82 82),(R u15 Z519 15)⟩,⟨Z1516,Z5137,Z1516,Z1516⟩,⟨(R u113 Z2540 113),Z6050,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3297 127),(R Z6620 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z721,(R Z4668 u106 106),(R (R Z7504 u88 88) u92 92),Z721⟩,⟨(R u100 Z1859 100),(R Z5311 u20 20),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u102 Z2787 102),(R Z6176 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3551,(R Z6755 u82 82),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R Z6828 u92 92),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R Z4733 u76 76),(R Z7527 u88 88),(R u79 Z750 79)⟩,⟨(R u102 Z1955 102),(R (R Z5350 u22 22) u86 86),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2855,(R (R Z6206 u82 82) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z195 1),Z3811,(R (R Z7050 u82 82) u116 116),(R u1 Z195 1)⟩,⟨Z1154,(R Z4879 u112 112),(R (R (R Z7679 u44 44) u92 92) u116 116),Z1154⟩,⟨Z2135,(R Z5632 u106 106),Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R (R Z6376 u88 88) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4108 u76 76) u112 112),Z7159,(R Z400 u88 88)⟩,⟨(R Z1389 u92 92),(R Z5031 u76 76),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u102 Z2382 102),Z5955,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3226,Z6547,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z622 15),Z4328,(R (R Z7285 u44 44) u82 82),(R u15 Z622 15)⟩,⟨Z1606,(R Z5189 u112 112),Z1606,Z1606⟩,⟨(R u49 Z2610 49),(R Z6090 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3380,(R Z6651 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3682,(R Z6908 u82 82),Z35⟩,⟨(R u15 Z767 15),Z4760,(R Z7556 u88 88),(R u15 Z767 15)⟩,⟨Z1977,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1977,Z1977⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6230 u82 82),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3864,(R Z7091 u88 88),(R u65 Z239 65)⟩,⟨(R (R Z1205 u20 20) u22 22),Z4897,(R (R Z7724 u44 44) u116 116),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2204,(R (R Z5734 u106 106) u112 112),Z2204,Z2204⟩,⟨(R Z3118 u116 116),Z6416,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4176 u112 112),(R (R (R Z7203 u82 82) u88 88) u92 92),(R u65 Z446 65)⟩,⟨Z1464,(R Z5054 u76 76),Z1464,Z1464⟩,⟨(R Z2476 u44 44),Z5999,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3251 127),Z6571,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z686,Z4464,(R (R Z7378 u44 44) u104 104),Z686⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5239 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2705 49),(R Z6123 u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3456,(R Z6683 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R Z6955 u88 88),(R u65 Z70 65)⟩,⟨(R Z941 u20 20),(R (R Z4784 u22 22) u86 86),Z7604,(R Z941 u20 20)⟩,⟨(R Z2027 u104 104),(R (R Z5406 u22 22) u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),(R Z6282 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3950,(R Z7114 u92 92),(R u102 Z291 102)⟩,⟨(R u26 Z1290 26),(R (R Z4929 u20 20) u76 76),Z7755,(R u26 Z1290 26)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5829,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3153 127),(R Z6454 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4236 u20 20),(R Z7226 u82 82),(R u26 Z478 26)⟩,⟨Z1496,(R (R Z5082 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u113 Z2527 113),Z6028,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),Z6599,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z708,(R Z4634 u112 112),Z7485,Z708⟩,⟨(R Z1788 u36 36),(R Z5290 u20 20),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2750,Z6155,Z2750,Z2750⟩,⟨Z3505,Z6713,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,Z6999,(R u65 Z130 65)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),Z4811,(R (R Z7645 u92 92) u104 104),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨Z2095,(R Z5457 u106 106),Z2095,Z2095⟩,⟨(R (R Z3015 u90 90) u106 106),Z6336,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4036 u112 112),(R Z7132 u44 44),(R u79 Z346 79)⟩,⟨(R u26 Z1306 26),(R (R (R Z4950 u22 22) u76 76) u86 86),(R Z7808 u44 44),(R u26 Z1306 26)⟩,⟨Z2347,(R Z5850 u106 106),Z2347,Z2347⟩,⟨Z3208,Z6504,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4286 u22 22) u86 86) u106 106),(R (R Z7252 u44 44) u82 82),(R u79 Z551 79)⟩,⟨Z1536,(R Z5144 u112 112),Z1536,Z1536⟩,⟨(R u49 Z2544 49),Z6063,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3319,Z6627,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z727 15),(R Z4680 u112 112),(R (R Z7508 u88 88) u92 92),(R u15 Z727 15)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R Z5319 u22 22) u86 86),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u102 Z2796 102),(R Z6182 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3575,(R Z6760 u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z6874 u44 44),(R u65 Z21 65)⟩,⟨(R u79 Z754 79),(R Z4740 u76 76),(R Z7533 u88 88),(R u79 Z754 79)⟩,⟨(R u102 Z1959 102),(R (R (R Z5359 u22 22) u86 86) u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2866,(R Z6211 u82 82),Z2866,Z2866⟩⟩,⟨⟨(R u1 Z206 1),Z3823,Z7058,(R u1 Z206 1)⟩,⟨Z1174,(R Z4883 u106 106),(R Z7684 u92 92),Z1174⟩,⟨Z2144,Z5646,Z2144,Z2144⟩,⟨Z3071,(R Z6388 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4125 u22 22) u86 86),(R Z7165 u44 44),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1395 26),(R (R Z5037 u76 76) u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R Z2397 u106 106) u112 112),Z5968,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3232 63),Z6555,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z643,Z4352,(R (R Z7291 u82 82) u116 116),Z643⟩,⟨Z1630,(R (R (R Z5197 u20 20) u22 22) u86 86),Z1630,Z1630⟩,⟨(R u113 Z2635 113),Z6096,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,Z6659,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,Z6922,(R u1 Z39 1)⟩,⟨(R u79 Z792 79),(R Z4764 u112 112),(R (R Z7560 u44 44) u88 88),(R u79 Z792 79)⟩,⟨Z1984,(R (R Z5394 u22 22) u86 86),Z1984,Z1984⟩,⟨Z2912,(R Z6240 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z258,Z3873,(R Z7095 u92 92),Z258⟩,⟨Z1247,Z4902,(R Z7734 u104 104),Z1247⟩,⟨(R Z2214 u44 44),Z5740,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3122 u92 92) u116 116),Z6426,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4191 u20 20) u22 22) u86 86),(R (R Z7207 u82 82) u88 88),(R u65 Z452 65)⟩,⟨Z1468,(R Z5061 u20 20),Z1468,Z1468⟩,⟨(R u49 Z2509 49),(R Z6004 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),Z6580,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z691,Z4492,(R (R Z7404 u88 88) u104 104),Z691⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5245 u20 20),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2713 49),Z6130,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3463,(R Z6691 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,Z6970,(R u1 Z91 1)⟩,⟨Z951,(R (R Z4791 u22 22) u86 86),(R (R Z7624 u44 44) u116 116),Z951⟩,⟨Z2039,(R (R Z5411 u22 22) u86 86),Z2039,Z2039⟩,⟨Z2966,Z6292,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z3987 u22 22) u86 86),Z7118,(R u15 Z309 15)⟩,⟨(R u26 Z1294 26),(R (R Z4934 u20 20) u76 76),(R Z7762 u44 44),(R u26 Z1294 26)⟩,⟨Z2302,Z5835,Z2302,Z2302⟩,⟨(R u127 Z3164 127),(R Z6472 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4242 u20 20),(R (R (R Z7233 u44 44) u82 82) u92 92),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1501 26),(R (R Z5086 u22 22) u86 86),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2531 113),(R Z6034 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R Z6604 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z712,Z4648,(R (R Z7494 u88 88) u104 104),Z712⟩,⟨(R u100 Z1798 100),(R (R Z5295 u20 20) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2774 u38 38),Z6162,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3524,Z6730,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3763,(R Z7027 u44 44),(R Z163 u36 36)⟩,⟨(R Z1048 u22 22),Z4846,(R (R Z7649 u92 92) u116 116),(R Z1048 u22 22)⟩,⟨Z2105,Z5462,Z2105,Z2105⟩,⟨(R u63 Z3019 63),(R (R Z6354 u88 88) u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z356,(R Z4052 u76 76),(R Z7138 u104 104),Z356⟩,⟨(R u26 Z1313 26),(R Z4963 u76 76),(R (R Z7823 u44 44) u104 104),(R u26 Z1313 26)⟩,⟨Z2352,(R Z5858 u112 112),Z2352,Z2352⟩,⟨Z3213,Z6527,Z3213,Z3213⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4297 u22 22) u86 86) u112 112),(R Z7256 u82 82),(R Z562 u76 76)⟩,⟨(R Z1549 u90 90),Z5167,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2548 49),Z6068,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,(R Z6632 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z734 15),(R Z4696 u112 112),(R Z7512 u88 88),(R u15 Z734 15)⟩,⟨(R Z1892 u38 38),(R (R (R Z5323 u22 22) u86 86) u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2815 63),(R Z6190 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3593,(R (R Z6794 u88 88) u92 92),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,Z6890,(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R (R Z4747 u76 76) u112 112),(R (R Z7541 u44 44) u88 88),(R u15 Z759 15)⟩,⟨(R u102 Z1969 102),(R (R Z5365 u22 22) u86 86),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2875,(R Z6218 u82 82),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z213 1),Z3830,(R (R Z7083 u88 88) u92 92),(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),(R Z4887 u106 106),(R Z7700 u44 44),(R Z1180 u88 88)⟩,⟨Z2154,Z5662,Z2154,Z2154⟩,⟨(R Z3092 u44 44),(R Z6396 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z411 1),Z4132,(R Z7171 u116 116),(R u1 Z411 1)⟩,⟨Z1401,(R (R Z5041 u76 76) u106 106),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5976 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6559 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4424,(R Z7318 u88 88),(R u79 Z648 79)⟩,⟨(R Z1656 u88 88),(R (R (R Z5203 u20 20) u22 22) u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2658,Z6106,Z2658,Z2658⟩,⟨Z3433,Z6667,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3692,(R Z6946 u88 88),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4769 u20 20),(R Z7567 u92 92),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2002,(R (R (R Z5398 u22 22) u86 86) u106 106),Z2002,Z2002⟩,⟨(R u49 Z2929 49),Z6250,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3879,Z7106,(R (R Z272 u22 22) u38 38)⟩,⟨Z1277,(R Z4906 u76 76),Z7744,Z1277⟩,⟨Z2229,Z5750,Z2229,Z2229⟩,⟨(R u63 Z3126 63),(R Z6438 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4204 u20 20),(R (R Z7211 u82 82) u88 88),(R u26 Z465 26)⟩,⟨Z1478,(R Z5070 u20 20),Z1478,Z1478⟩,⟨(R u49 Z2516 49),Z6015,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3259 127),Z6588,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z695,Z4504,(R (R Z7427 u92 92) u104 104),Z695⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5261 u20 20) u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2731 113),Z6139,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3488,Z6700,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R (R Z6979 u92 92) u116 116),(R u1 Z104 1)⟩,⟨Z964,(R (R (R Z4795 u22 22) u86 86) u112 112),(R Z7630 u116 116),Z964⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5415 u22 22) u86 86),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u26 Z2980 26),(R Z6302 u92 92),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u79 Z328 79),Z4004,(R Z7123 u44 44),(R u79 Z328 79)⟩,⟨(R u26 Z1298 26),(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z7781 u104 104),(R u26 Z1298 26)⟩,⟨Z2317,(R Z5840 u106 106),Z2317,Z2317⟩,⟨Z3194,(R (R Z6482 u92 92) u116 116),Z3194,Z3194⟩⟩,⟨⟨Z512,(R (R Z4256 u22 22) u86 86),(R (R Z7237 u82 82) u92 92),Z512⟩,⟨(R u26 Z1507 26),Z5099,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2535 113),Z6040,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),(R Z6612 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z717,(R (R Z4657 u106 106) u112 112),(R Z7500 u88 88),Z717⟩,⟨Z1817,(R (R Z5303 u20 20) u112 112),Z1817,Z1817⟩,⟨(R (R Z2778 u22 22) u38 38),Z6168,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3543,Z6737,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3769,(R (R Z7041 u82 82) u92 92),(R u100 Z174 100)⟩,⟨(R Z1071 u86 86),Z4854,(R (R Z7662 u44 44) u92 92),(R Z1071 u86 86)⟩,⟨Z2121,(R Z5491 u106 106),Z2121,Z2121⟩,⟨(R u63 Z3030 63),(R Z6366 u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z367,(R Z4064 u76 76),Z7151,Z367⟩,⟨Z1349,(R Z4989 u76 76),(R Z7829 u104 104),Z1349⟩,⟨Z2360,(R Z5865 u112 112),Z2360,Z2360⟩,⟨Z3218,Z6535,Z3218,Z3218⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4301 u22 22) u86 86),(R (R Z7274 u82 82) u104 104),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5173 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2572 113),(R Z6074 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3351,(R Z6639 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z742 79),(R Z4712 u112 112),(R Z7518 u88 88),(R u79 Z742 79)⟩,⟨Z1897,(R (R Z5340 u22 22) u86 86),Z1897,Z1897⟩,⟨(R u127 Z2837 127),(R Z6196 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3615,(R Z6806 u92 92),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R Z6825 u92 92),(R u1 Z6 1)⟩,⟨(R u79 Z747 79),Z4724,(R (R Z7524 u88 88) u104 104),(R u79 Z747 79)⟩,⟨(R u102 Z1907 102),(R (R Z5347 u22 22) u86 86),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2849 127),(R Z6203 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u100 Z186 100),Z3799,(R Z7047 u82 82),(R u100 Z186 100)⟩,⟨Z1130,(R Z4876 u106 106),(R (R Z7673 u44 44) u92 92),Z1130⟩,⟨(R Z2131 u106 106),Z5605,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3050 127),(R Z6372 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z378,(R Z4092 u76 76),(R Z7156 u104 104),Z378⟩,⟨Z1366,(R Z5010 u76 76),(R (R Z7843 u44 44) u116 116),Z1366⟩,⟨(R Z2370 u38 38),Z5918,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3223,(R Z6542 u104 104),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4308 u22 22) u86 86),(R Z7282 u82 82),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5183 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6084 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3373,(R Z6647 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3668,(R (R Z6903 u82 82) u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z764 15),(R (R Z4752 u22 22) u86 86),(R (R Z7551 u88 88) u104 104),(R u15 Z764 15)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5370 u22 22) u86 86),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2884,(R (R Z6224 u82 82) u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R (R Z7088 u88 88) u104 104),(R u65 Z232 65)⟩,⟨Z1202,(R Z4894 u112 112),(R Z7716 u104 104),Z1202⟩,⟨(R Z2162 u44 44),Z5729,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3097 u44 44),Z6410,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4168,(R (R Z7195 u82 82) u104 104),(R u65 Z437 65)⟩,⟨Z1413,(R Z5050 u76 76),Z1413,Z1413⟩,⟨Z2468,Z5995,Z2468,Z2468⟩,⟨(R u127 Z3248 127),Z6567,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4454 u112 112),(R Z7359 u116 116),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5211 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6118,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3445,(R Z6676 u44 44),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3701,(R Z6951 u88 88),(R u65 Z65 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4780 u20 20) u112 112),Z7587,(R (R Z887 u20 20) u22 22)⟩,⟨Z2022,(R (R Z5403 u22 22) u86 86),Z2022,Z2022⟩,⟨(R u113 Z2946 113),Z6272,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z284,Z3884,(R (R Z7111 u92 92) u104 104),Z284⟩,⟨(R Z1286 u90 90),(R Z4918 u76 76),(R Z7752 u104 104),(R Z1286 u90 90)⟩,⟨Z2240,(R Z5822 u106 106),Z2240,Z2240⟩,⟨Z3149,Z6448,Z3149,Z3149⟩⟩,⟨⟨(R u26 Z473 26),(R Z4224 u20 20),(R Z7216 u82 82),(R u26 Z473 26)⟩,⟨Z1490,(R (R Z5077 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u49 Z2524 49),Z6023,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,Z6596,Z3264,Z3264⟩⟩,⟨⟨Z704,(R Z4624 u106 106),Z7451,Z704⟩,⟨Z1785,(R (R Z5285 u20 20) u106 106),Z1785,Z1785⟩,⟨(R u113 Z2743 113),Z6146,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3498,(R Z6708 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,(R Z6994 u104 104),(R u65 Z126 65)⟩,⟨(R (R (R (R Z1018 u82 82) u88 88) u92 92) u116 116),Z4801,(R (R Z7638 u44 44) u92 92),(R (R (R (R Z1018 u82 82) u88 88) u92 92) u116 116)⟩,⟨Z2084,Z5443,Z2084,Z2084⟩,⟨(R Z3012 u106 106),(R Z6323 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z341 79),Z4028,Z7128,(R u79 Z341 79)⟩,⟨(R u26 Z1303 26),(R (R (R Z4947 u22 22) u76 76) u86 86),(R Z7802 u104 104),(R u26 Z1303 26)⟩,⟨Z2343,(R (R Z5847 u106 106) u112 112),Z2343,Z2343⟩,⟨Z3200,Z6494,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4272 u22 22) u86 86),(R Z7247 u82 82),(R u15 Z524 15)⟩,⟨(R u26 Z1519 26),Z5140,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2541,Z6052,Z2541,Z2541⟩,⟨(R u127 Z3299 127),Z6623,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z722,(R Z4672 u106 106),(R (R (R Z7505 u88 88) u92 92) u104 104),Z722⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R Z5314 u22 22) u86 86),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2790,(R (R Z6178 u82 82) u88 88),Z2790,Z2790⟩,⟨Z3553,(R Z6756 u82 82),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,Z6855,(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R (R Z4734 u20 20) u76 76),(R (R Z7528 u88 88) u116 116),(R u79 Z751 79)⟩,⟨(R u102 Z1956 102),(R (R Z5352 u22 22) u86 86),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2859,(R (R Z6207 u82 82) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z199 1),Z3813,(R Z7051 u82 82),(R u1 Z199 1)⟩,⟨Z1167,Z4880,(R (R Z7680 u44 44) u92 92),Z1167⟩,⟨Z2141,(R (R Z5634 u106 106) u112 112),Z2141,Z2141⟩,⟨(R u127 Z3061 127),(R Z6379 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4112 u76 76),Z7162,(R Z401 u104 104)⟩,⟨(R Z1390 u92 92),(R (R Z5032 u76 76) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u102 Z2383 102),Z5956,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3227,Z6548,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z630 15),Z4340,(R (R Z7286 u44 44) u82 82),(R u15 Z630 15)⟩,⟨Z1617,(R (R (R Z5193 u20 20) u22 22) u86 86),Z1617,Z1617⟩,⟨(R u113 Z2632 113),(R Z6091 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,(R Z6652 u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3683,(R (R Z6910 u82 82) u104 104),(R u1 Z36 1)⟩,⟨(R u15 Z768 15),(R Z4761 u106 106),(R (R Z7557 u44 44) u88 88),(R u15 Z768 15)⟩,⟨Z1978,(R (R Z5391 u22 22) u86 86),Z1978,Z1978⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6231 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z244,Z3866,(R (R Z7092 u88 88) u116 116),Z244⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z4899 u112 112),(R Z7725 u44 44),(R (R Z1208 u20 20) u22 22)⟩,⟨(R Z2210 u44 44),(R Z5735 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6418,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4188,(R (R Z7204 u82 82) u88 88),(R u65 Z447 65)⟩,⟨Z1465,(R Z5055 u76 76),Z1465,Z1465⟩,⟨(R Z2477 u44 44),Z6000,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3252 127),Z6572,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z688,Z4468,(R Z7390 u44 44),Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5240 u20 20) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6124 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3458,(R Z6684 u44 44),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3713,(R (R Z6956 u88 88) u116 116),Z88⟩,⟨Z948,(R (R Z4786 u22 22) u86 86),Z7611,Z948⟩,⟨(R Z2028 u104 104),(R (R (R Z5408 u22 22) u86 86) u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),(R Z6284 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z294 u86 86),(R Z3976 u76 76),(R (R Z7115 u92 92) u116 116),(R Z294 u86 86)⟩,⟨(R u26 Z1291 26),(R (R (R Z4930 u20 20) u76 76) u106 106),Z7758,(R u26 Z1291 26)⟩,⟨Z2295,Z5831,Z2295,Z2295⟩,⟨(R u127 Z3154 127),(R Z6456 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z481,(R (R Z4237 u20 20) u112 112),(R (R Z7227 u82 82) u92 92),Z481⟩,⟨Z1497,(R (R Z5083 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u113 Z2528 113),Z6030,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),Z6600,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z709,(R Z4636 u112 112),(R (R Z7489 u88 88) u92 92),Z709⟩,⟨(R Z1789 u36 36),(R (R Z5292 u20 20) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2753,Z6156,Z2753,Z2753⟩,⟨Z3517,(R Z6714 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3760,(R (R Z7017 u44 44) u104 104),Z141⟩,⟨(R (R (R (R Z1022 u82 82) u88 88) u92 92) u116 116),Z4827,(R Z7646 u92 92),(R (R (R (R Z1022 u82 82) u88 88) u92 92) u116 116)⟩,⟨Z2096,Z5458,Z2096,Z2096⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6340 u116 116),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z349,Z4038,(R Z7134 u116 116),Z349⟩,⟨(R u26 Z1307 26),(R (R (R Z4951 u22 22) u76 76) u86 86),(R Z7811 u44 44),(R u26 Z1307 26)⟩,⟨Z2348,(R Z5851 u106 106),Z2348,Z2348⟩,⟨Z3209,Z6512,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4288 u22 22) u86 86) u106 106),(R Z7253 u82 82),(R u79 Z555 79)⟩,⟨Z1542,Z5145,Z1542,Z1542⟩,⟨(R u49 Z2545 49),Z6064,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,Z6628,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z730 15),Z4684,(R (R (R Z7509 u88 88) u92 92) u116 116),(R u15 Z730 15)⟩,⟨Z1871,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1871,Z1871⟩,⟨(R Z2801 u86 86),(R Z6184 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3578,(R (R Z6761 u82 82) u116 116),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z6884 u82 82),(R u65 Z22 65)⟩,⟨(R u79 Z755 79),(R Z4743 u76 76),(R (R Z7534 u44 44) u88 88),(R u79 Z755 79)⟩,⟨(R u102 Z1960 102),(R (R Z5360 u22 22) u86 86),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2871,(R Z6212 u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z207 1),Z3826,(R Z7068 u88 88),(R u1 Z207 1)⟩,⟨(R Z1176 u88 88),(R Z4884 u106 106),(R (R Z7685 u92 92) u116 116),(R Z1176 u88 88)⟩,⟨Z2145,Z5650,Z2145,Z2145⟩,⟨Z3073,(R (R Z6391 u88 88) u116 116),Z3073,Z3073⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4126 u22 22) u86 86),(R Z7166 u44 44),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1397 26),(R (R (R Z5038 u76 76) u106 106) u112 112),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2401,Z5970,Z2401,Z2401⟩,⟨(R u63 Z3233 63),Z6556,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4356 u112 112),(R (R Z7308 u88 88) u92 92),(R u79 Z645 79)⟩,⟨Z1631,(R (R (R Z5200 u20 20) u22 22) u86 86),Z1631,Z1631⟩,⟨(R u113 Z2636 113),Z6099,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3399,Z6660,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R Z6925 u104 104),(R u1 Z40 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z4765,(R Z7563 u88 88),(R (R Z810 u76 76) u112 112)⟩,⟨Z1989,(R (R Z5395 u22 22) u86 86),Z1989,Z1989⟩,⟨(R u49 Z2917 49),Z6242,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3874,(R Z7100 u104 104),(R Z269 u38 38)⟩,⟨Z1261,Z4903,Z7737,Z1261⟩,⟨Z2217,(R Z5743 u112 112),Z2217,Z2217⟩,⟨(R (R Z3123 u92 92) u116 116),Z6428,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z455,(R (R (R Z4192 u20 20) u22 22) u86 86),(R (R (R Z7208 u82 82) u88 88) u104 104),Z455⟩,⟨Z1469,(R Z5062 u20 20),Z1469,Z1469⟩,⟨(R u49 Z2510 49),Z6008,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),(R Z6583 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z692,Z4496,(R (R Z7406 u44 44) u88 88),Z692⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5247 u20 20),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2717 49),Z6131,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3464,(R Z6692 u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,(R (R Z6975 u92 92) u104 104),(R u1 Z92 1)⟩,⟨Z952,(R (R (R Z4792 u22 22) u86 86) u106 106),(R Z7625 u44 44),Z952⟩,⟨Z2040,(R (R (R Z5412 u22 22) u86 86) u112 112),Z2040,Z2040⟩,⟨Z2977,(R Z6294 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z3988 u22 22) u86 86),Z7119,(R u15 Z315 15)⟩,⟨(R u26 Z1295 26),(R (R Z4935 u20 20) u76 76),Z7765,(R u26 Z1295 26)⟩,⟨Z2312,Z5836,Z2312,Z2312⟩,⟨(R u127 Z3166 127),(R (R Z6474 u44 44) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4244 u20 20),(R (R Z7234 u82 82) u92 92),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1503,(R (R Z5087 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2532 113),(R Z6035 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),Z6607,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z714,(R Z4652 u106 106),(R (R Z7496 u44 44) u88 88),Z714⟩,⟨(R u100 Z1799 100),(R (R Z5297 u20 20) u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2775 u22 22),Z6163,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3536,(R Z6731 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3764,(R (R Z7028 u44 44) u116 116),(R (R Z164 u20 20) u36 36)⟩,⟨Z1063,Z4851,(R Z7650 u92 92),Z1063⟩,⟨Z2107,(R Z5484 u112 112),Z2107,Z2107⟩,⟨(R u63 Z3023 63),(R Z6362 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z364,(R (R Z4056 u20 20) u76 76),Z7139,Z364⟩,⟨(R u26 Z1314 26),(R Z4980 u76 76),(R (R (R Z7824 u44 44) u104 104) u116 116),(R u26 Z1314 26)⟩,⟨Z2354,(R Z5859 u112 112),Z2354,Z2354⟩,⟨Z3214,Z6528,Z3214,Z3214⟩⟩,⟨⟨Z579,(R (R (R Z4298 u22 22) u86 86) u112 112),(R (R Z7258 u82 82) u104 104),Z579⟩,⟨(R Z1550 u86 86),(R Z5168 u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2549 49),Z6070,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R (R Z6635 u44 44) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z735 15),Z4700,(R (R Z7515 u88 88) u104 104),(R u15 Z735 15)⟩,⟨(R Z1893 u38 38),(R (R Z5324 u22 22) u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2821 63),(R Z6192 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3596,(R Z6796 u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,Z6891,(R u65 Z27 65)⟩,⟨(R u15 Z760 15),(R Z4748 u76 76),(R Z7545 u88 88),(R u15 Z760 15)⟩,⟨(R u102 Z1970 102),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2877,(R Z6219 u82 82),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z221 65),Z3831,(R Z7084 u88 88),(R u65 Z221 65)⟩,⟨Z1181,(R Z4888 u106 106),(R Z7707 u44 44),Z1181⟩,⟨Z2155,(R (R Z5689 u106 106) u112 112),Z2155,Z2155⟩,⟨Z3093,(R Z6399 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z414 1),Z4140,Z7172,(R u1 Z414 1)⟩,⟨Z1404,(R (R Z5043 u76 76) u112 112),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5982 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),(R Z6560 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4440,(R (R Z7338 u44 44) u92 92),(R u79 Z656 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R (R (R Z5204 u20 20) u22 22) u86 86) u112 112),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R Z2668 u36 36),Z6108,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3434,Z6668,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,(R (R Z6947 u88 88) u92 92),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4771 u20 20),(R (R Z7571 u92 92) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2003,(R (R (R (R Z5399 u22 22) u86 86) u106 106) u112 112),Z2003,Z2003⟩,⟨(R u49 Z2930 49),Z6252,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3880,(R Z7107 u92 92),(R (R Z273 u22 22) u38 38)⟩,⟨Z1280,(R Z4910 u76 76),Z7747,Z1280⟩,⟨Z2230,(R Z5817 u106 106),Z2230,Z2230⟩,⟨(R u63 Z3127 63),(R Z6440 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4206 u20 20),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u26 Z469 26)⟩,⟨Z1479,(R Z5072 u20 20),Z1479,Z1479⟩,⟨(R u49 Z2517 49),Z6016,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3260 127),(R Z6591 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z696,Z4512,(R (R Z7429 u44 44) u92 92),Z696⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z5264 u20 20) u112 112),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2732 113),Z6140,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3489,(R Z6703 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R Z6985 u104 104),(R u65 Z115 65)⟩,⟨Z965,(R (R Z4796 u22 22) u86 86),(R Z7631 u116 116),Z965⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5416 u22 22) u86 86),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u26 Z2981 26),(R Z6304 u92 92),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z331 79),Z4008,Z7124,(R u79 Z331 79)⟩,⟨(R u26 Z1299 26),(R (R (R Z4941 u22 22) u76 76) u86 86),Z7786,(R u26 Z1299 26)⟩,⟨Z2318,(R Z5842 u106 106),Z2318,Z2318⟩,⟨Z3195,(R (R Z6484 u92 92) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4262 u22 22) u86 86),(R (R Z7241 u82 82) u104 104),(R u15 Z513 15)⟩,⟨Z1510,(R Z5120 u106 106),Z1510,Z1510⟩,⟨(R u113 Z2536 113),Z6042,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),Z6615,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z718,(R (R Z4658 u106 106) u112 112),(R (R Z7501 u88 88) u92 92),Z718⟩,⟨(R u100 Z1846 100),(R (R Z5307 u20 20) u112 112),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6170 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3545,Z6747,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3773,(R Z7042 u82 82),(R u100 Z177 100)⟩,⟨(R Z1072 u86 86),(R Z4855 u112 112),(R (R (R Z7668 u44 44) u92 92) u104 104),(R Z1072 u86 86)⟩,⟨Z2122,Z5506,Z2122,Z2122⟩,⟨(R u63 Z3031 63),(R Z6367 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z369,(R Z4072 u76 76),(R Z7152 u104 104),Z369⟩,⟨Z1350,(R Z4994 u76 76),(R (R Z7830 u104 104) u116 116),Z1350⟩,⟨Z2361,(R Z5869 u112 112),Z2361,Z2361⟩,⟨Z3219,Z6536,Z3219,Z3219⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4302 u22 22) u86 86),(R (R (R Z7275 u82 82) u104 104) u116 116),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5174 u106 106) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6075 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3352,(R Z6640 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z743 79),(R Z4714 u112 112),(R (R Z7519 u88 88) u116 116),(R u79 Z743 79)⟩,⟨(R u102 Z1899 102),(R (R Z5341 u22 22) u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2840 127),(R Z6198 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3616,Z6817,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R (R Z6826 u92 92) u116 116),(R u1 Z7 1)⟩,⟨(R u79 Z748 79),Z4728,(R Z7525 u88 88),(R u79 Z748 79)⟩,⟨Z1911,(R (R (R Z5348 u22 22) u86 86) u112 112),Z1911,Z1911⟩,⟨(R u127 Z2850 127),(R Z6204 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z188 u76 76),Z3800,(R (R Z7048 u44 44) u82 82),(R Z188 u76 76)⟩,⟨Z1136,Z4877,(R Z7677 u92 92),Z1136⟩,⟨(R Z2133 u106 106),Z5606,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3051 127),(R (R Z6374 u88 88) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z380,(R Z4104 u76 76),(R Z7157 u104 104),Z380⟩,⟨Z1382,(R (R Z5029 u76 76) u106 106),(R Z7845 u44 44),Z1382⟩,⟨(R Z2372 u38 38),Z5922,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3224,(R Z6543 u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4312 u22 22) u86 86),(R (R Z7283 u44 44) u82 82),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5186,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),Z6087,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3375,(R Z6648 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,(R (R Z6905 u82 82) u92 92),(R u65 Z32 65)⟩,⟨(R u15 Z765 15),Z4753,(R (R Z7552 u44 44) u88 88),(R u15 Z765 15)⟩,⟨(R u102 Z1975 102),(R (R Z5371 u22 22) u86 86),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6226 u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,(R Z7089 u88 88),(R u65 Z237 65)⟩,⟨(R (R Z1203 u20 20) u22 22),Z4895,Z7722,(R (R Z1203 u20 20) u22 22)⟩,⟨Z2189,Z5731,Z2189,Z2189⟩,⟨Z3100,Z6411,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z440 65),Z4172,(R (R Z7197 u44 44) u82 82),(R u65 Z440 65)⟩,⟨Z1447,(R (R Z5051 u76 76) u112 112),Z1447,Z1447⟩,⟨Z2469,Z5996,Z2469,Z2469⟩,⟨(R u127 Z3249 127),Z6568,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,(R Z4456 u112 112),Z7360,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5219 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6120,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3451,(R (R Z6679 u44 44) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,(R (R Z6952 u88 88) u104 104),(R u65 Z66 65)⟩,⟨Z917,(R Z4781 u20 20),(R Z7592 u44 44),Z917⟩,⟨(R Z2024 u104 104),(R (R (R Z5404 u22 22) u86 86) u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6276 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3885,(R Z7112 u92 92),(R u102 Z286 102)⟩,⟨Z1287,(R (R (R (R Z4921 u20 20) u22 22) u76 76) u86 86),(R Z7753 u104 104),Z1287⟩,⟨Z2241,(R Z5824 u112 112),Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R Z6450 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z474,(R (R Z4228 u20 20) u106 106),(R (R Z7220 u82 82) u104 104),Z474⟩,⟨Z1494,(R (R Z5080 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u113 Z2525 113),Z6024,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),Z6597,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z705,Z4628,(R (R Z7469 u44 44) u104 104),Z705⟩,⟨(R Z1786 u36 36),(R (R Z5288 u20 20) u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2744 113),Z6148,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3500,Z6711,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R Z6996 u44 44),(R u65 Z127 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z4802,(R Z7642 u92 92),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2086,Z5451,Z2086,Z2086⟩,⟨(R Z3013 u90 90),(R Z6331 u44 44),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z343 79),Z4032,(R Z7130 u104 104),(R u79 Z343 79)⟩,⟨(R u26 Z1304 26),(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),Z7804,(R u26 Z1304 26)⟩,⟨Z2344,(R (R Z5848 u106 106) u112 112),Z2344,Z2344⟩,⟨Z3201,Z6495,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4282 u22 22) u86 86),(R (R Z7250 u82 82) u104 104),(R u15 Z531 15)⟩,⟨Z1529,(R Z5141 u106 106),Z1529,Z1529⟩,⟨(R u49 Z2542 49),(R Z6056 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,Z6624,Z3317,Z3317⟩⟩,⟨⟨Z723,Z4676,(R (R Z7506 u88 88) u92 92),Z723⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z5315 u22 22) u86 86),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u102 Z2791 102),(R (R Z6179 u82 82) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3566,(R (R Z6757 u82 82) u104 104),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,Z6862,(R u65 Z19 65)⟩,⟨(R u79 Z752 79),(R (R (R Z4735 u22 22) u76 76) u86 86),(R Z7529 u88 88),(R u79 Z752 79)⟩,⟨(R u102 Z1957 102),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2863,(R (R Z6208 u82 82) u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z200 1),Z3816,(R Z7052 u82 82),(R u1 Z200 1)⟩,⟨Z1168,Z4881,(R (R Z7681 u44 44) u92 92),Z1168⟩,⟨Z2142,(R Z5639 u112 112),Z2142,Z2142⟩,⟨(R u127 Z3062 127),(R Z6380 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4120 u76 76),(R Z7163 u44 44),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1392 u92 92),(R Z5033 u76 76),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2384,Z5960,Z2384,Z2384⟩,⟨Z3228,(R Z6551 u44 44),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z633 15),(R Z4344 u106 106),(R Z7289 u82 82),(R u15 Z633 15)⟩,⟨Z1624,(R (R (R Z5195 u20 20) u22 22) u86 86),Z1624,Z1624⟩,⟨(R u113 Z2633 113),(R Z6092 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3393,(R Z6655 u44 44),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R (R Z6912 u44 44) u82 82),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),Z4762,(R (R (R Z7558 u44 44) u88 88) u116 116),(R u79 Z786 79)⟩,⟨Z1980,(R (R Z5392 u22 22) u86 86),Z1980,Z1980⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6232 u82 82),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z247,Z3868,(R Z7093 u88 88),Z247⟩,⟨Z1235,(R Z4900 u112 112),Z7729,Z1235⟩,⟨(R Z2211 u44 44),(R Z5736 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3120 u92 92),(R Z6422 u104 104),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4189 u20 20) u22 22) u86 86),(R (R Z7205 u82 82) u88 88),(R u65 Z449 65)⟩,⟨Z1466,(R (R (R Z5057 u20 20) u22 22) u86 86),Z1466,Z1466⟩,⟨Z2478,(R Z6002 u104 104),Z2478,Z2478⟩,⟨(R u127 Z3253 127),(R Z6574 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z689,Z4484,(R Z7391 u44 44),Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5243 u20 20) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),Z6126,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3460,(R Z6687 u44 44),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R Z6957 u88 88),(R u1 Z89 1)⟩,⟨Z949,(R (R Z4787 u22 22) u86 86),(R (R Z7613 u44 44) u104 104),Z949⟩,⟨Z2029,(R (R Z5409 u22 22) u86 86),Z2029,Z2029⟩,⟨Z2961,Z6288,Z2961,Z2961⟩⟩,⟨⟨Z300,Z3980,(R Z7116 u92 92),Z300⟩,⟨(R u26 Z1292 26),(R (R Z4931 u20 20) u76 76),(R Z7759 u44 44),(R u26 Z1292 26)⟩,⟨Z2300,(R Z5833 u112 112),Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R Z6460 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4239 u20 20) u112 112),(R (R Z7228 u82 82) u92 92),(R (R Z506 u76 76) u90 90)⟩,⟨Z1499,(R (R (R Z5084 u22 22) u86 86) u112 112),Z1499,Z1499⟩,⟨(R u113 Z2529 113),Z6031,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R Z6602 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z710,Z4638,(R Z7490 u88 88),Z710⟩,⟨(R u100 Z1796 100),(R (R Z5293 u20 20) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2755,(R Z6159 u116 116),Z2755,Z2755⟩,⟨Z3519,(R Z6717 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z146,Z3761,(R Z7018 u104 104),Z146⟩,⟨Z1023,Z4835,(R (R Z7647 u44 44) u92 92),Z1023⟩,⟨Z2102,Z5459,Z2102,Z2102⟩,⟨(R (R Z3017 u90 90) u106 106),Z6344,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z353,Z4040,Z7135,Z353⟩,⟨(R u26 Z1308 26),(R Z4955 u76 76),Z7814,(R u26 Z1308 26)⟩,⟨Z2349,(R Z5853 u112 112),Z2349,Z2349⟩,⟨Z3210,Z6520,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4292 u22 22) u86 86),(R (R Z7254 u82 82) u116 116),(R u79 Z556 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5147,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2546 49),Z6066,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3321,(R Z6630 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z731 15),Z4692,(R (R Z7510 u88 88) u92 92),(R u15 Z731 15)⟩,⟨Z1886,(R (R Z5321 u22 22) u86 86),Z1886,Z1886⟩,⟨Z2806,(R (R Z6186 u82 82) u92 92),Z2806,Z2806⟩,⟨Z3579,(R Z6763 u82 82),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R Z6887 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z757 79),(R (R Z4744 u76 76) u106 106),(R Z7538 u88 88),(R u79 Z757 79)⟩,⟨(R u102 Z1967 102),(R (R Z5361 u22 22) u86 86),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2872,(R (R Z6215 u44 44) u82 82),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z211 1),Z3828,(R Z7070 u92 92),(R u1 Z211 1)⟩,⟨(R Z1177 u88 88),(R (R Z4885 u106 106) u112 112),(R Z7692 u44 44),(R Z1177 u88 88)⟩,⟨Z2146,(R Z5656 u106 106),Z2146,Z2146⟩,⟨Z3082,(R Z6394 u88 88),Z3082,Z3082⟩⟩,⟨⟨Z406,(R (R Z4127 u22 22) u86 86),Z7169,Z406⟩,⟨(R u26 Z1398 26),(R (R Z5039 u76 76) u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5974 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),(R Z6557 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4360,(R (R Z7313 u88 88) u104 104),(R u79 Z646 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R (R (R Z5201 u20 20) u22 22) u86 86) u106 106),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R Z2645 u116 116),(R Z6102 u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3420,(R Z6663 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R Z6927 u44 44),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4766,(R (R Z7564 u88 88) u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1998,(R (R Z5396 u22 22) u86 86),Z1998,Z1998⟩,⟨(R u49 Z2920 49),Z6244,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3875,(R Z7102 u44 44),(R (R Z270 u22 22) u38 38)⟩,⟨Z1273,(R (R Z4904 u20 20) u76 76),Z7740,Z1273⟩,⟨Z2219,Z5744,Z2219,Z2219⟩,⟨Z3124,Z6434,Z3124,Z3124⟩⟩,⟨⟨Z459,(R Z4196 u20 20),(R (R Z7209 u82 82) u88 88),Z459⟩,⟨Z1470,(R (R Z5066 u20 20) u106 106),Z1470,Z1470⟩,⟨(R u49 Z2514 49),(R Z6011 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),(R Z6584 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z693,(R Z4498 u112 112),(R Z7416 u104 104),Z693⟩,⟨(R Z1736 u36 36),(R (R Z5251 u20 20) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2719 49),Z6132,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3465,Z6695,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3724,(R (R Z6977 u44 44) u92 92),(R u1 Z101 1)⟩,⟨Z960,(R (R Z4793 u22 22) u86 86),(R Z7626 u44 44),Z960⟩,⟨Z2050,(R (R (R Z5413 u22 22) u86 86) u112 112),Z2050,Z2050⟩,⟨(R u26 Z2978 26),(R Z6296 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z318 15),Z3992,Z7120,(R u15 Z318 15)⟩,⟨(R u26 Z1296 26),(R (R (R Z4937 u22 22) u76 76) u86 86),(R Z7766 u116 116),(R u26 Z1296 26)⟩,⟨Z2313,(R Z5838 u106 106),Z2313,Z2313⟩,⟨Z3177,(R (R Z6476 u44 44) u92 92),Z3177,Z3177⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4252 u20 20),(R (R (R Z7235 u82 82) u92 92) u116 116),(R (R Z510 u90 90) u106 106)⟩,⟨Z1504,Z5091,Z1504,Z1504⟩,⟨(R u113 Z2533 113),(R Z6036 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),Z6608,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z715,(R Z4653 u106 106),(R (R Z7498 u88 88) u116 116),Z715⟩,⟨(R u100 Z1800 100),(R (R Z5299 u20 20) u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6164,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3540,(R Z6734 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3765,(R (R Z7039 u82 82) u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨Z1064,(R Z4852 u106 106),(R Z7651 u92 92),Z1064⟩,⟨Z2108,Z5485,Z2108,Z2108⟩,⟨(R u63 Z3024 63),(R Z6363 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z365,(R (R (R Z4058 u22 22) u76 76) u86 86),Z7144,Z365⟩,⟨Z1341,(R (R Z4987 u76 76) u112 112),(R (R Z7825 u44 44) u104 104),Z1341⟩,⟨Z2355,(R Z5863 u112 112),Z2355,Z2355⟩,⟨Z3215,Z6532,Z3215,Z3215⟩⟩,⟨⟨Z586,(R (R (R Z4299 u22 22) u86 86) u112 112),(R Z7261 u82 82),Z586⟩,⟨(R (R Z1551 u86 86) u90 90),Z5169,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2550 49),Z6071,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,(R (R Z6636 u44 44) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z737 15),Z4708,(R Z7516 u88 88),(R u15 Z737 15)⟩,⟨(R Z1894 u38 38),(R (R Z5325 u22 22) u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6194 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3613,(R Z6804 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3661,(R Z6894 u104 104),(R u65 Z28 65)⟩,⟨(R u15 Z761 15),(R Z4749 u76 76),(R (R (R Z7547 u44 44) u88 88) u104 104),(R u15 Z761 15)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5367 u22 22) u86 86),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2878,(R Z6220 u82 82),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z225 65),Z3832,(R Z7085 u88 88),(R u65 Z225 65)⟩,⟨Z1190,(R Z4890 u112 112),(R (R Z7713 u44 44) u104 104),Z1190⟩,⟨Z2156,(R Z5694 u112 112),Z2156,Z2156⟩,⟨(R Z3094 u44 44),(R Z6404 u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4144,(R (R Z7174 u82 82) u88 88),(R u1 Z415 1)⟩,⟨(R u26 Z1406 26),(R Z5044 u76 76),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5984 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),Z6563,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4444 u106 106),(R (R Z7340 u92 92) u116 116),(R u79 Z657 79)⟩,⟨Z1659,(R (R (R Z5205 u20 20) u22 22) u86 86),Z1659,Z1659⟩,⟨(R Z2669 u20 20),Z6111,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3436,Z6670,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R Z6948 u88 88),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4773 u20 20),(R (R Z7573 u44 44) u92 92),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,(R (R (R Z5400 u22 22) u86 86) u106 106),Z2015,Z2015⟩,⟨(R u49 Z2932 49),Z6256,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z275,Z3881,(R Z7108 u92 92),Z275⟩,⟨(R Z1282 u90 90),(R Z4913 u76 76),(R (R Z7749 u44 44) u104 104),(R Z1282 u90 90)⟩,⟨Z2236,(R Z5818 u106 106),Z2236,Z2236⟩,⟨(R u63 Z3128 63),Z6442,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z470,(R Z4210 u20 20),(R (R Z7213 u82 82) u88 88),Z470⟩,⟨Z1480,(R (R Z5073 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u49 Z2518 49),(R Z6019 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R Z6592 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z697,(R Z4538 u112 112),Z7445,Z697⟩,⟨Z1765,(R Z5265 u20 20),Z1765,Z1765⟩,⟨(R u113 Z2733 113),(R Z6142 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3491,(R Z6704 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,(R Z6987 u44 44),(R u65 Z116 65)⟩,⟨Z966,(R (R Z4797 u22 22) u86 86),Z7632,Z966⟩,⟨(R Z2055 u36 36),(R (R Z5417 u22 22) u86 86),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u26 Z2984 26),Z6311,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z334 79),Z4018,(R Z7125 u116 116),(R u79 Z334 79)⟩,⟨(R u26 Z1300 26),(R (R (R Z4944 u22 22) u76 76) u86 86),Z7793,(R u26 Z1300 26)⟩,⟨Z2319,(R (R Z5843 u106 106) u112 112),Z2319,Z2319⟩,⟨Z3197,(R Z6488 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4264 u22 22) u86 86),(R (R Z7243 u44 44) u82 82),(R u15 Z517 15)⟩,⟨(R u26 Z1512 26),Z5127,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2537 113),(R Z6046 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),Z6616,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z719,(R (R Z4660 u106 106) u112 112),(R (R Z7502 u88 88) u92 92),Z719⟩,⟨(R u100 Z1848 100),(R (R Z5309 u20 20) u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2781,(R Z6172 u82 82),Z2781,Z2781⟩,⟨Z3546,(R (R Z6750 u82 82) u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z179,Z3793,(R Z7043 u82 82),Z179⟩,⟨(R Z1074 u86 86),Z4856,(R (R (R Z7670 u92 92) u104 104) u116 116),(R Z1074 u86 86)⟩,⟨Z2125,(R Z5591 u106 106),Z2125,Z2125⟩,⟨(R u63 Z3037 63),(R Z6368 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z372,(R Z4076 u76 76),(R (R Z7153 u44 44) u104 104),Z372⟩,⟨Z1355,(R (R Z5005 u76 76) u106 106),(R Z7833 u44 44),Z1355⟩,⟨Z2364,(R Z5870 u112 112),Z2364,Z2364⟩,⟨Z3220,Z6539,Z3220,Z3220⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4303 u22 22) u86 86),(R (R Z7276 u82 82) u104 104),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5175 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),Z6079,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,(R (R Z6643 u104 104) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z744 79),(R Z4716 u112 112),(R Z7520 u88 88),(R u79 Z744 79)⟩,⟨(R u102 Z1900 102),(R (R Z5344 u22 22) u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2841 127),(R Z6199 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3617,(R Z6819 u92 92),Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35226 ok35226)
