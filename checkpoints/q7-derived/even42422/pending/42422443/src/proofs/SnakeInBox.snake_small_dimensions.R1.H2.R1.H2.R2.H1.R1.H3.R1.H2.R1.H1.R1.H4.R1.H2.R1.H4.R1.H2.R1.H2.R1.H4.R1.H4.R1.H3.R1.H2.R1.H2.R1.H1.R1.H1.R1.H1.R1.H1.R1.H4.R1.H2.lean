import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s37303 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539297) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 9298239996915272777818) (lf 10805813393) (lf 10805813393)) (node (lf 15101190289) (lf 765686706665242632) (lf 15101190289) (lf 15101190289)) (node (lf 62129722695729) (lf 1062947375842476080) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2885804043) (lf 105562780467216) (lf 2885804043) (lf 2885804043)) (node (lf 96218744414351) (lf 1004413777510744084) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 828753600296828940) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 9002857882564526833714) (lf 8389615675) (lf 8389615675))) (node (node (lf 1812111379) (lf 113260972589096) (lf 1812111379) (lf 1812111379)) (node (lf 12416630952) (lf 909832140035276850) (lf 12416630952) (lf 12416630952)) (node (lf 12839492372788973043740) (lf 6936741465019331723284) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056865) (lf 9002893916859104002108) (lf 1056865) (lf 1056865))) (node (node (lf 14698111123) (lf 119861129461846) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231151776) (lf 1004418179181199434) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781959) (lf 1098959680724238356) (lf 16577781959) (lf 16577781959)) (lf 3178801))) (node (node (node (lf 73733) (lf 3441009) (lf 73733) (lf 73733)) (node (lf 100616656707719) (lf 105015709597704) (lf 100616656707719) (lf 100616656707719)) (node (lf 118211795902611) (lf 7231925392399170682888) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679251) (lf 1044938474622779440) (lf 7852679251) (lf 7852679251))) (node (node (lf 1206973497100812292) (lf 92369446043676) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 62126769446953) (lf 1004406082137194534) (lf 62126769446953) (lf 62126769446953)) (node (lf 8191327264458147414166) (lf 76971988353036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366077) (lf 1098976173398655026) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1220629) (lf 116559910174766) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 107764958822468) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450662432) (lf 828760197903564820) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3227907) (lf 9002902928456405270596) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 8265105211006091182126) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023109831) (lf 122610042765400) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957033566376) (lf 1044936279760633894) (lf 131957033566376) (lf 131957033566376)) (lf 3350935))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241161) (lf 1004396184787566604) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995625029) (lf 882780299929878536) (lf 51132995625029) (lf 51132995625029)) (node (lf 958579) (lf 1098987168514752560) (lf 958579) (lf 958579))) (node (node (lf 5301723143) (lf 7822284264148849655836) (lf 5301723143) (lf 5301723143)) (node (lf 133053122240658) (lf 1004410480452206634) (lf 133053122240658) (lf 133053122240658)) (node (lf 123159866687700) (lf 1062950676525318156) (lf 123159866687700) (lf 123159866687700)) (node (lf 1153060609606975676) (lf 909835988728627270) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 450583) (lf 105565599039546) (lf 450583) (lf 450583)) (node (lf 8389140541) (lf 882810542942093372) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 7231970434992514236436) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 9003056050843736145988) (lf 3457297) (lf 3457297))) (node (node (lf 221207) (lf 8043735284817523802176) (lf 221207) (lf 221207)) (node (lf 14698504331) (lf 5460866824533992112136) (lf 14698504331) (lf 14698504331)) (node (lf 9224444023324234301610) (lf 101166478655530) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260743))) (node (node (node (lf 1122313) (lf 95667175669776) (lf 1122313) (lf 1122313)) (node (lf 1342104577880973322) (lf 1044940126306500620) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 102762974726248130400632852) (lf 1044909887320719368) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986667575) (lf 129749620588592) (lf 7986667575) (lf 7986667575))) (node (node (lf 26939175837705) (lf 9298167905236374257692) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107957927) (lf 122608834625584) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126021967331868826) (lf 9002956940865608237068) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056439) (lf 118759604584536) (lf 2056439) (lf 2056439))) (node (node (lf 1261056276323024916) (lf 1687630) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 516143) (lf 107764958068804) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 891794096254402580) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 9002984000946279481426) (lf 3490079) (lf 3490079))) (node (node (lf 1564823) (lf 123159932829786) (lf 1564823) (lf 1564823)) (node (lf 12322920488879339946054) (lf 7231790284410349322248) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1957999) (lf 8707746001783609655338) (lf 1957999) (lf 1957999)) (lf 3424597)))) (node (node (node (node (lf 155659) (lf 3260771) (lf 155659) (lf 155659)) (node (lf 15100813457) (lf 122608163479612) (lf 15100813457) (lf 15100813457)) (node (lf 1974417) (lf 801715503818473480) (lf 1974417) (lf 1974417)) (node (lf 13577380161132323242032) (lf 108863999754288) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10403029131) (lf 9298023783451228373008) (lf 10403029131) (lf 10403029131)) (node (lf 855780147877691534) (lf 1004421474092253204) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215151126) (lf 765688905688498188) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599003) (lf 8707746006181656166450) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422773267) (lf 123156577386536) (lf 3422773267) (lf 3422773267)) (node (lf 33539064487979) (lf 972882534818578482) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 801722100888240148) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 7969939299124273365052) (lf 8657838145) (lf 8657838145))) (node (node (lf 8043618171440365453450) (lf 123159932829786) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 178126521409540) (lf 1044946177043005514) (lf 178126521409540) (lf 178126521409540)) (node (lf 1908841) (lf 101166210220070) (lf 1908841) (lf 1908841)) (lf 3375413))) (node (node (node (lf 4630618117) (lf 3539313) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 1004411577682149384) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605092909203) (lf 9002812823478508863496) (lf 133605092909203) (lf 133605092909203)) (node (lf 111830139851395719213236274) (lf 909834881834975280) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 86321394720907) (lf 102265050841116) (lf 86321394720907) (lf 86321394720907)) (node (lf 11216124835161333678120) (lf 1004418176765280294) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1777753) (lf 7231925394598193938444) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658288700) (lf 909830491170488380) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 172037) (lf 131953073193006) (lf 172037) (lf 172037)) (node (lf 9224227824150620029098) (lf 122609103994954) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 7969795161945964691476) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 9002920942854914785348) (lf 3326211) (lf 3326211))) (node (node (lf 103914654638229) (lf 117659958689846) (lf 103914654638229) (lf 103914654638229)) (node (lf 126457663250566) (lf 1098997069152944216) (lf 126457663250566) (lf 126457663250566)) (node (lf 8255266891) (lf 9002857875967457067046) (lf 8255266891) (lf 8255266891)) (lf 3473729))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 57727649128457) (lf 1004400582834143244) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734814781461) (lf 8707754990291166740488) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566549) (lf 1062960569982206000) (lf 8389566549) (lf 8389566549))) (node (node (lf 11745239183) (lf 119857237147676) (lf 11745239183) (lf 11745239183)) (node (lf 4094058517) (lf 1004421475568648234) (lf 4094058517) (lf 4094058517)) (node (lf 15034163412) (lf 846753701934104588) (lf 15034163412) (lf 15034163412)) (node (lf 1056887) (lf 1098987173078532166) (lf 1056887) (lf 1056887))) (node (node (lf 5838921751) (lf 119859250413626) (lf 5838921751) (lf 5838921751)) (node (lf 139101174472891) (lf 1004418178241675324) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852597349) (lf 846758099980615700) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 8560199086184591867974) (lf 3424537) (lf 3424537))) (node (node (lf 516119) (lf 9298239982621621616704) (lf 516119) (lf 516119)) (node (lf 1663117) (lf 6567671468958578475016) (lf 1663117) (lf 1663117)) (node (lf 1639371844329750628) (lf 909820588183650346) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3244363))) (node (node (node (lf 9740061023700435124228) (lf 1179664) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102816082649227) (lf 1099000914021089292) (lf 102816082649227) (lf 102816082649227)) (node (lf 134704470319301) (lf 9003074032256896827400) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 1099008059235991600) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035244966473436872716) (lf 102265856147496) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 135802102669479) (lf 118760074313776) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057755) (lf 1044912086343974924) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 127555697705052) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 1835104) (lf 1269787) (lf 1269787)) (node (lf 1564847) (lf 1062957277017636932) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 8560199058696801173524) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 1062968266563747928) (lf 3227941) (lf 3227941))) (node (node (lf 8191210140627507527822) (lf 138554572243056) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16040714443) (lf 8559955857719852957704) (lf 16040714443) (lf 16040714443)) (node (lf 16175194347) (lf 909820589391822890) (lf 16175194347) (lf 16175194347)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 127558314950719) (lf 1368103) (lf 1368103)) (node (lf 50033618214931) (lf 891787497708060680) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194349) (lf 12348784688) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624270987) (lf 123154966773776) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 1062972117538930708) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 801717702841729036) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250203) (lf 9002920932959310135346) (lf 16846250203) (lf 16846250203))) (node (node (lf 10403094675) (lf 8855392010868080934952) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 1044940128856637490) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 891794094777827348) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 8707836083671761879100) (lf 17248952545) (lf 17248952545))) (node (node (lf 51129237020685) (lf 138553498501216) (lf 51129237020685) (lf 51129237020685)) (node (lf 15369674949) (lf 1099000918181838922) (lf 15369674949) (lf 15369674949)) (node (lf 13282160193960349040680) (lf 972868784883105830) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3424567))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981128999046) (lf 1044940126038065160) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1089988771796639890) (lf 1098979473275912200) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16443662515) (lf 1044942872669356080) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940485) (lf 116558702215196) (lf 9731940485) (lf 9731940485)) (node (lf 3959840787) (lf 1062972118746890278) (lf 3959840787) (lf 3959840787)) (node (lf 6510288983) (lf 9002812825677532119052) (lf 6510288983) (lf 6510288983)) (node (lf 139105067245757) (lf 1098981675520393276) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 117108525670533) (lf 1490998) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548349) (lf 122610043519064) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 846777894948012052) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 9002956971651933814852) (lf 3293449) (lf 3293449))) (node (node (lf 720662262378037388) (lf 123157785346106) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1486246157188972619) (lf 129755190755420) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16846266603) (lf 8707745999584586399782) (lf 16846266603) (lf 16846266603)) (lf 3178821))) (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160329) (lf 882810539720867852) (lf 128105521160329) (lf 128105521160329)) (node (lf 51133264076821) (lf 8707773004689676255240) (lf 51133264076821) (lf 51133264076821)) (node (lf 138554908754148) (lf 1044950569250865200) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11745222791) (lf 8043735265026314502172) (lf 11745222791) (lf 11745222791)) (node (lf 499733) (lf 1099000916034355242) (lf 499733) (lf 499733)) (node (lf 51133398278171) (lf 7969876222341210996748) (lf 51133398278171) (lf 51133398278171)) (node (lf 1007711) (lf 1044946176573243466) (lf 1007711) (lf 1007711))) (node (node (lf 14429642887) (lf 1572928) (lf 14429642887) (lf 14429642887)) (node (lf 138551351550138) (lf 1044957721713770556) (lf 138551351550138) (lf 138551351550138)) (node (lf 7315693637) (lf 7305793440084505690132) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 9003074066341757288518) (lf 3391773) (lf 3391773))) (node (node (lf 1319055) (lf 117661971955796) (lf 1319055) (lf 1319055)) (node (lf 1941701) (lf 7969624018563054534664) (lf 1941701) (lf 1941701)) (node (lf 139104396091627) (lf 1044928579018031146) (lf 139104396091627) (lf 139104396091627)) (lf 3457359))) (node (node (node (lf 79174032212100) (lf 119856431841296) (lf 79174032212100) (lf 79174032212100)) (node (lf 128655344124075) (lf 122605479002132) (lf 128655344124075) (lf 128655344124075)) (node (lf 119311307415701) (lf 7231790286609372577804) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872528069060857757784) (lf 972878686527881266) (lf 13872528069060857757784) (lf 13872528069060857757784))) (node (node (lf 9731956877) (lf 117659019165736) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925158) (lf 127556167467056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 9003056020057410568204) (lf 68725718605853) (lf 68725718605853)) (node (lf 1827007) (lf 1099005864776204392) (lf 1827007) (lf 1827007))) (node (node (lf 3959644171) (lf 123159127523406) (lf 3959644171) (lf 3959644171)) (node (lf 96718788228421268288176160) (lf 909835989198389318) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047274535) (lf 8707809040083765051412) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 9003074076237361938520) (lf 3211559) (lf 3211559))) (node (node (lf 4362346525) (lf 8855419056655101018196) (lf 4362346525) (lf 4362346525)) (node (lf 16040714383) (lf 828753600028393480) (lf 16040714383) (lf 16040714383)) (node (lf 16040943823) (lf 101167015542832) (lf 16040943823) (lf 16040943823)) (lf 3293533)))) (node (node (node (node (lf 80273610948740) (lf 3309933) (lf 80273610948740) (lf 80273610948740)) (node (lf 10847144912192706764806) (lf 860280996443275272) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12470512451469814947858) (lf 74772965097480) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 17248952553) (lf 882808885621522480) (lf 17248952553) (lf 17248952553))) (node (node (lf 7453250302387237781643) (lf 8265105194513416765456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416622097) (lf 122606686961702) (lf 35737416622097) (lf 35737416622097)) (node (lf 135804116164807) (lf 891789696731316236) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 8707836078174203740210) (lf 2072701) (lf 2072701))) (node (node (lf 14161207443) (lf 102266258800686) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393267) (lf 1098983324385181746) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450695256) (lf 81370034864148) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3162371) (lf 1098981670956793916) (lf 3162371) (lf 3162371))) (node (node (lf 85837127537679366701088780) (lf 9298023799943902789678) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 47834057990151) (lf 1044957723190165586) (lf 47834057990151) (lf 47834057990151)) (node (lf 1080992019110461608) (lf 9002812839971183280166) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359035))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 2751782921) (lf 1098983321566609416) (lf 2751782921) (lf 2751782921)) (node (lf 51133264076883) (lf 8560136001704948105224) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315699) (lf 972886377069330480) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 138548935098396) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 1004400584847409194) (lf 133603213631667) (lf 133603213631667)) (node (lf 729173) (lf 945857086213472268) (lf 729173) (lf 729173)) (node (lf 141304224653501) (lf 972885284000301124) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 954848892909928580) (lf 119858981978166) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094124061) (lf 129754720993375) (lf 4094124061) (lf 4094124061)) (node (lf 1925349) (lf 101165002620948) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 9002983993249698086980) (lf 3293453) (lf 3293453))) (node (node (lf 846764701413179532) (lf 119859653066816) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 14698537163) (lf 1062977068226936936) (lf 14698537163) (lf 14698537163)) (node (lf 16040943787) (lf 8560262118987189125158) (lf 16040943787) (lf 16040943787)) (lf 3293509))) (node (node (node (lf 11208417415) (lf 7822122127965194256400) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279962468488) (lf 1004418175020449804) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327672045637) (lf 972852292477452296) (lf 64327672045637) (lf 64327672045637)) (node (lf 138554908639444) (lf 1044953867785797680) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 1187857) (lf 8265123215508996046876) (lf 1187857) (lf 1187857)) (node (lf 1387172460931465236) (lf 122608163455024) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 138003407855771) (lf 8560181039900245147660) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105591) (lf 115461069701202) (lf 2105591) (lf 2105591))) (node (node (lf 5972877333) (lf 119859653066816) (lf 5972877333) (lf 5972877333)) (node (lf 1564735) (lf 909834889686761540) (lf 1564735) (lf 1564735)) (node (lf 827461) (lf 882786896999645204) (lf 827461) (lf 827461)) (node (lf 3359007) (lf 9002983996548232970314) (lf 3359007) (lf 3359007))) (node (node (lf 1269903) (lf 119861129461846) (lf 1269903) (lf 1269903)) (node (lf 129755929673868) (lf 666607514862911496) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177957) (lf 1044936280029069354) (lf 16175177957) (lf 16175177957)) (lf 3227987))) (node (node (node (lf 92368641532036) (lf 7822203192758487072784) (lf 92368641532036) (lf 92368641532036)) (node (lf 1433647) (lf 1004406080929234964) (lf 1433647) (lf 1433647)) (node (lf 972894631594852500) (lf 8559955859918876213260) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1693423836555182168) (lf 7969840214434912895026) (lf 1693423836555182168) (lf 1693423836555182168))) (node (node (lf 10805715085) (lf 138549740404776) (lf 10805715085) (lf 10805715085)) (node (lf 106115288719529) (lf 105015709941810) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725718556701) (lf 6936723450620822208532) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067569) (lf 7748515319844572790844) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361547) (lf 119860995244116) (lf 10537361547) (lf 10537361547)) (node (lf 141300197728417) (lf 122608834805830) (lf 141300197728417) (lf 141300197728417)) (node (lf 15638257863) (lf 8707836061681529323540) (lf 15638257863) (lf 15638257863)) (lf 3244331)) (node (node (lf 794657) (lf 8855446079352376918102) (lf 794657) (lf 794657)) (node (lf 1843407) (lf 747672311108517896) (lf 1843407) (lf 1843407)) (node (lf 16040714415) (lf 945853783786012720) (lf 16040714415) (lf 16040714415)) (lf 3440993))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 155653) (lf 155653)) (node (lf 12953329821) (lf 9298240000213807661152) (lf 12953329821) (lf 12953329821)) (node (lf 16174932113) (lf 7748398197666958622728) (lf 16174932113) (lf 16174932113)) (node (lf 70926084186161) (lf 1098976173398310960) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5033385995) (lf 7822284257551779889168) (lf 5033385995) (lf 5033385995)) (node (lf 131403384971431) (lf 945860935041040404) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106587207) (lf 7748380185467472363532) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255135803) (lf 7305793456577180106802) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422724115) (lf 116559507521576) (lf 3422724115) (lf 3422724115)) (node (lf 105565532897448) (lf 1004413779524010034) (lf 105565532897448) (lf 105565532897448)) (node (lf 12839492374438441811996) (lf 7231889370199221420052) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1056833) (lf 7969903270327254335548) (lf 1056833) (lf 1056833))) (node (node (lf 12550627467) (lf 123159664394326) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119008) (lf 972888583004946506) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781927) (lf 8707908119275567382548) (lf 16577781927) (lf 16577781927)) (lf 3211569))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 127005875314855) (lf 860290892048072712) (lf 127005875314855) (lf 127005875314855)) (node (lf 133605361361107) (lf 7969795155348894924808) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986896979) (lf 1062952873400696880) (lf 7986896979) (lf 7986896979))) (node (node (lf 1206980094371930122) (lf 7822176177757792567324) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 62125695639569) (lf 1004410480183771174) (lf 62125695639569) (lf 62125695639569)) (node (lf 9076798002144061571222) (lf 1044912086343614476) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329235005) (lf 8707908135768241799218) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 172051) (lf 117659421818926) (lf 172051) (lf 172051)) (node (lf 138001260109979) (lf 122608701341764) (lf 138001260109979) (lf 138001260109979)) (node (lf 17248821465) (lf 6936777493816350752788) (lf 17248821465) (lf 17248821465)) (node (lf 3252619) (lf 7969903274725300846660) (lf 3252619) (lf 3252619))) (node (node (lf 103914386186389) (lf 8855401021365870575662) (lf 103914386186389) (lf 103914386186389)) (node (lf 118211393151111) (lf 1044957723592818776) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 1098979475289178150) (lf 1925227) (lf 1925227)) (lf 3375425))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 3288670217) (lf 105012756086796) (lf 3288670217) (lf 3288670217)) (node (lf 64327672045651) (lf 8560172030501967134728) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389566549) (lf 972888576092618800) (lf 8389566549) (lf 8389566549))) (node (node (lf 5301985295) (lf 8265006121918684200988) (lf 5301985295) (lf 5301985295)) (node (lf 133053390676114) (lf 891817740988891178) (lf 133053390676114) (lf 133053390676114)) (node (lf 123159866687700) (lf 1098979473544347660) (lf 123159866687700) (lf 123159866687700)) (node (lf 1153060609606910140) (lf 972886383511928902) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 712727) (lf 1523770) (lf 712727) (lf 712727)) (node (lf 68723839311901) (lf 1004410481660166204) (lf 68723839311901) (lf 68723839311901)) (node (lf 133056612319460) (lf 7453331363877431509012) (lf 133056612319460) (lf 133056612319460)) (node (lf 3490065) (lf 9003074065242245660740) (lf 3490065) (lf 3490065))) (node (node (lf 221199) (lf 8855392024062220468288) (lf 221199) (lf 221199)) (node (lf 1053962173398212746) (lf 6124949611188743929864) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1941613) (lf 846770192460939306) (lf 1941613) (lf 1941613)) (lf 3293511))) (node (node (node (lf 1140924423) (lf 100065222246416) (lf 1140924423) (lf 1140924423)) (node (lf 1342130966965370923) (lf 1044957718492545036) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 119311307530437) (lf 1098953083654471688) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880279) (lf 134148203970608) (lf 16577880279) (lf 16577880279))) (node (node (lf 82208726765350394861289480) (lf 9298239962830412316700) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 101717107957911) (lf 111063492804656) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126021967331803290) (lf 972854491500707852) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056431) (lf 1044953873154637912) (lf 2056431) (lf 2056431))) (node (node (lf 1261056275651919880) (lf 1736788) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1581247) (lf 122608700588100) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 8707754996888236507156) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 1098993765584699474) (lf 3522847) (lf 3522847))) (node (node (lf 1826967) (lf 138553095848026) (lf 1826967) (lf 1826967)) (node (lf 12322920488879339945998) (lf 7453151213295266594824) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211023) (lf 9002893906963499352106) (lf 7584211023) (lf 7584211023)) (lf 3359063)))) (node (node (node (node (lf 1161938600137375748) (lf 3309923) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15101075617) (lf 107764958093380) (lf 15101075617) (lf 15101075617)) (node (lf 131956429406352) (lf 101164196954120) (lf 131956429406352) (lf 131956429406352)) (node (lf 13577380161132323209264) (lf 111063023042608) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 11476770955) (lf 116557896908816) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 122605479362580) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215052822) (lf 7748398199865981878284) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980598971) (lf 9002893911361545863218) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570256915) (lf 131952670539816) (lf 5570256915) (lf 5570256915)) (node (lf 67624059232299) (lf 1004421476105519154) (lf 67624059232299) (lf 67624059232299)) (node (lf 778327) (lf 101165002260500) (lf 778327) (lf 778327)) (node (lf 17249050865) (lf 9002956967253887303740) (lf 17249050865) (lf 17249050865))) (node (node (lf 1286173) (lf 131956025983066) (lf 1286173) (lf 1286173)) (node (lf 178127595151364) (lf 1044957722653294666) (lf 178127595151364) (lf 178127595151364)) (node (lf 7584161895) (lf 846767993437683750) (lf 7584161895) (lf 7584161895)) (lf 3391797))) (node (node (node (lf 172037) (lf 3539315) (lf 172037) (lf 172037)) (node (lf 819750800968704134) (lf 1004418174752014344) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 133605361344659) (lf 882806691161735176) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577896691) (lf 945863679390810160) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940491) (lf 105563585773596) (lf 9731940491) (lf 9731940491)) (node (lf 11216124826914795094032) (lf 1004421475300212774) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332287348821) (lf 7969795157547918180364) (lf 53332287348821) (lf 53332287348821)) (node (lf 114852675792889672121417788) (lf 972880885953790012) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 696341) (lf 138550143057966) (lf 696341) (lf 696341)) (node (lf 9224227824150620029082) (lf 115461540216914) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 8560090972305744085012) (lf 876645) (lf 876645)) (node (lf 3457287) (lf 7969939303522319876164) (lf 3457287) (lf 3457287))) (node (node (lf 103914654638221) (lf 123157516910646) (lf 103914654638221) (lf 103914654638221)) (node (lf 126458200121478) (lf 1099000919121363032) (lf 126458200121478) (lf 126458200121478)) (node (lf 8255266859) (lf 7305793449980110340134) (lf 8255266859) (lf 8255266859)) (lf 3506497))) (node (node (node (lf 79187223900077411688054791) (lf 3383707) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 101716168335497) (lf 105015709630476) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327135158293) (lf 7969903241739952013320) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576213) (lf 1098989367538040880) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13892722831) (lf 123155772080156) (lf 13892722831) (lf 13892722831)) (node (lf 417813) (lf 122606955757610) (lf 417813) (lf 417813)) (node (lf 1794139) (lf 8560136003903971360780) (lf 1794139) (lf 1794139)) (node (lf 1056879) (lf 945866984770912330) (lf 1056879) (lf 1056879))) (node (node (lf 12282159251) (lf 123157785346106) (lf 12282159251) (lf 12282159251)) (node (lf 139100906021021) (lf 972882535489667132) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258181) (lf 8560136008302017871892) (lf 7047258181) (lf 7047258181)) (node (lf 3490073) (lf 8707773038774536716358) (lf 3490073) (lf 3490073))) (node (node (lf 86441664369572614215221262) (lf 116562057658446) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15906463941) (lf 6936606350433440595976) (lf 15906463941) (lf 15906463941)) (node (lf 1639378441600868458) (lf 945849385739485226) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3293515))) (node (node (node (lf 92918464454791) (lf 113259361976336) (lf 92918464454791) (lf 92918464454791)) (node (lf 129205167055019) (lf 1004393986301149204) (lf 129205167055019) (lf 129205167055019)) (node (lf 117112149942421) (lf 666609713886167052) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 846777896961278002) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035244966473436872712) (lf 105564391079976) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 100617327796375) (lf 122610042732592) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555816989) (lf 1062926485121892364) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023615) (lf 129754720993372) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 1966192) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 1062972120760156228) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 9002920916466635718676) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 1098997064119582808) (lf 3309861) (lf 3309861))) (node (node (lf 1318945) (lf 8043735292514105196622) (lf 1318945) (lf 1318945)) (node (lf 13893197967) (lf 8707529810309797806088) (lf 13893197967) (lf 13893197967)) (node (lf 16175194343) (lf 8560199070791429079082) (lf 16175194343) (lf 16175194343)) (lf 3178845)))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 1138823) (lf 1138823)) (node (lf 56628003266567) (lf 860264503768612872) (lf 56628003266567) (lf 56628003266567)) (node (lf 63228026183699) (lf 909801896485978120) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175194345) (lf 127555697705008) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476885643) (lf 138548129792016) (lf 11476885643) (lf 11476885643)) (node (lf 35737416622121) (lf 1098983322371915796) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804250415303) (lf 101164465389580) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250171) (lf 9002956961756329164850) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013707411) (lf 9298113868637915480104) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 1044957721042681906) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 909808493555744788) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 9002983988851651575868) (lf 17248952513) (lf 17248952513))) (node (node (lf 51131384569877) (lf 138554572243056) (lf 51131384569877) (lf 51131384569877)) (node (lf 14295801989) (lf 1004421478253002834) (lf 14295801989) (lf 14295801989)) (node (lf 132506789404841) (lf 1044926379994775590) (lf 132506789404841) (lf 132506789404841)) (lf 3473719))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 1044957718224109576) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1089990970819895442) (lf 7231970428395444469768) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16577880275) (lf 1062957271447273520) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537279629) (lf 119857237147676) (lf 10537279629) (lf 10537279629)) (node (lf 7718002739) (lf 1099000915765919782) (lf 7718002739) (lf 7718002739)) (node (lf 729175) (lf 846777894411141132) (lf 729175) (lf 729175)) (node (lf 139105067180221) (lf 891820490707484740) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85771907383428) (lf 113261912113206) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362575931) (lf 14966784092) (lf 4362575931) (lf 4362575931)) (node (lf 942187) (lf 882806691967041556) (lf 942187) (lf 942187)) (node (lf 3178765) (lf 972885277826285636) (lf 3178765) (lf 3178765))) (node (node (lf 846764701413228692) (lf 113262583201856) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1486237360290619402) (lf 129757338239068) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 15906726091) (lf 9002893904764476096550) (lf 15906726091) (lf 15906726091)) (lf 3195205))) (node (node (node (lf 13355786375) (lf 85771570872336) (lf 13355786375) (lf 13355786375)) (node (lf 101166412513416) (lf 1004410478438940684) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327403610181) (lf 9002920909869565952008) (lf 64327403610181) (lf 64327403610181)) (node (lf 138554908754132) (lf 1062964968028782640) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 13892706439) (lf 8265096193911231774748) (lf 13892706439) (lf 13892706439)) (node (lf 958525) (lf 105015306240048) (lf 958525) (lf 958525)) (node (lf 51133398212635) (lf 8560172032700990390284) (lf 51133398212635) (lf 51133398212635)) (node (lf 974959) (lf 1062960575082758218) (lf 974959) (lf 974959))) (node (node (lf 14429905047) (lf 113262583201856) (lf 14429905047) (lf 14429905047)) (node (lf 1135012671898730652) (lf 1099000917242314812) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 893029) (lf 7453367392674450538516) (lf 893029) (lf 893029)) (node (lf 3440925) (lf 972888576361168970) (lf 3440925) (lf 3440925))) (node (node (lf 1564833) (lf 119860995244116) (lf 1564833) (lf 1564833)) (node (lf 1613965) (lf 630578720796672008) (lf 1613965) (lf 1613965)) (node (lf 16175177963) (lf 9002812842170206535722) (lf 16175177963) (lf 16175177963)) (lf 3490127))) (node (node (node (lf 756683911430455428) (lf 123154966773776) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128654538793098) (lf 860285395295158292) (lf 128654538793098) (lf 128654538793098)) (node (lf 134704738771093) (lf 7453151215494289850380) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693423836555280488) (lf 101167015886898) (lf 1693423836555280488) (lf 1693423836555280488))) (node (node (lf 9731956873) (lf 119858042454056) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 129755190755376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057749) (lf 9003074034455920082956) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445859000902036996286) (lf 1099008063799459948) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107389979) (lf 131955220676686) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705503264) (lf 1004413780866187334) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 6912794663) (lf 9002956945263654748180) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 1099008059235991644) (lf 3309863) (lf 3309863))) (node (node (lf 6509830173) (lf 9298140914424935563348) (lf 6509830173) (lf 6509830173)) (node (lf 131405532717255) (lf 6936723444023752441864) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943791) (lf 846774590507466800) (lf 16040943791) (lf 16040943791)) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3342701) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 105012487651336) (lf 100617059377319) (lf 100617059377319)) (node (lf 12470512453668838203410) (lf 1044909887320358920) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 1153054011731837160) (lf 945859281344233520) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1155085) (lf 8855401004873196158992) (lf 1155085) (lf 1155085)) (node (lf 62126769446959) (lf 1004400584578973734) (lf 62126769446959) (lf 62126769446959)) (node (lf 118211661586583) (lf 909804095509233676) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926889492573) (lf 9002983983354093436978) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12013756563) (lf 105564793733166) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 1098976173398679602) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944728738600517664) (lf 1044916484390125588) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3187075) (lf 8707908141265799938108) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280084) (lf 123156980039726) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1468229559387799623) (lf 1062972121699680338) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1080992019110461608) (lf 909828290939273254) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3391803))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 7046766631) (lf 1099000913752653832) (lf 7046766631) (lf 7046766631)) (node (lf 48933972369477) (lf 7453367386077380771848) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309182643) (lf 108857825738800) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 100066027552796) (lf 3154255887) (lf 3154255887)) (node (lf 133602945163411) (lf 105015709876266) (lf 133602945163411) (lf 133602945163411)) (node (lf 794713) (lf 972878683977744396) (lf 794713) (lf 794713)) (node (lf 139104664527037) (lf 107764488306756) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 116558702747780) (lf 123157516910646) (lf 116558702747780) (lf 116558702747780)) (node (lf 8389107771) (lf 129757338861676) (lf 8389107771) (lf 8389107771)) (node (lf 1990885) (lf 1044936278552674324) (lf 1990885) (lf 1990885)) (node (lf 3326221) (lf 1062957271447470148) (lf 3326221) (lf 3326221))) (node (node (lf 270359) (lf 123158187999296) (lf 270359) (lf 270359)) (node (lf 15772278987) (lf 1062977070374420584) (lf 15772278987) (lf 15772278987)) (node (lf 16846250187) (lf 8707908129171172032550) (lf 16846250187) (lf 16846250187)) (lf 3342661))) (node (node (node (lf 13355901063) (lf 92368640737296) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962468488) (lf 972882532268441612) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995510293) (lf 8560262102494514708488) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 1062968266563715120) (lf 2023543) (lf 2023543))) (node (node (lf 9346855575561) (lf 8855419025868775440412) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 107764957872176) (lf 1499191) (lf 1499191)) (node (lf 138003407790235) (lf 909804096717406220) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105583) (lf 1044950574619754578) (lf 2105583) (lf 2105583))) (node (node (lf 2214764553) (lf 123158187999296) (lf 2214764553) (lf 2214764553)) (node (lf 532543) (lf 1004413780731969604) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 8560172037099036901396) (lf 15906709733) (lf 15906709733)) (node (lf 3408159) (lf 1098989367538188362) (lf 3408159) (lf 3408159))) (node (node (lf 1564827) (lf 123159664394326) (lf 1564827) (lf 1564827)) (node (lf 1695823) (lf 6567707497755597504520) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 1062950678538584106) (lf 16980517101) (lf 16980517101)) (lf 3277139))) (node (node (node (lf 1138699) (lf 7895990169053459496976) (lf 1138699) (lf 1138699)) (node (lf 26941189349415) (lf 882810540257738772) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098997070630109332) (lf 8707529812508821061644) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1693423836420964440) (lf 846774592655032370) (lf 1693423836420964440) (lf 1693423836420964440))) (node (node (lf 10805715081) (lf 95668786282536) (lf 10805715081) (lf 10805715081)) (node (lf 105565532897448) (lf 882810542271004722) (lf 105565532897448) (lf 105565532897448)) (node (lf 12839492374438441861204) (lf 747678908178284564) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658067553) (lf 7969876248729490063420) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550643867) (lf 123159530176596) (lf 12550643867) (lf 12550643867)) (node (lf 869299194305118368) (lf 1044957722384859206) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638257831) (lf 9002983966861419020308) (lf 15638257831) (lf 15638257831)) (lf 3309867)) (node (node (lf 4362346513) (lf 9298167937122211463254) (lf 4362346513) (lf 4362346513)) (node (lf 1974479) (lf 8560036922513145774088) (lf 1974479) (lf 1974479)) (node (lf 8855513644349823500462) (lf 972875381952888880) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473761))))) (node (node (node (node (node (lf 90119) (lf 3195235) (lf 90119) (lf 90119)) (node (lf 15100813469) (lf 122606687084582) (lf 15100813469) (lf 15100813469)) (node (lf 1974497) (lf 8560054936911655288840) (lf 1974497) (lf 1974497)) (node (lf 13577380161132323242088) (lf 103366441533488) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033517067) (lf 7896071233846752313360) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971407) (lf 1004418175557320724) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426781003847) (lf 8560036924712169029644) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599027) (lf 882803389674061874) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570207763) (lf 117659019165736) (lf 5570207763) (lf 5570207763)) (node (lf 12886417576) (lf 945860937054306354) (lf 12886417576) (lf 12886417576)) (node (lf 1826911) (lf 765693306687799316) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 909830484996472892) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698111115) (lf 131955757547606) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 1004421477716131914) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 9003056024455457079316) (lf 15503777959) (lf 15503777959)) (lf 3244337))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 127004935774343) (lf 882810539452432392) (lf 127004935774343) (lf 127004935774343)) (node (lf 120410819158163) (lf 801715506637062152) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255332435) (lf 1098981670956531760) (lf 8255332435) (lf 8255332435))) (node (node (lf 1206980094170578948) (lf 95667980976156) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 62126769446929) (lf 1004411579695415334) (lf 62126769446929) (lf 62126769446929)) (node (lf 9076798002144061472918) (lf 1062926485121531916) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68726792364093) (lf 9003056040948131495986) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 237589) (lf 119858445107246) (lf 237589) (lf 237589)) (node (lf 138001260044443) (lf 108864470450246) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101272225) (lf 7231925398996240449556) (lf 15101272225) (lf 15101272225)) (node (lf 3285391) (lf 909834883042984004) (lf 3285391) (lf 3285391))) (node (node (lf 103914386186381) (lf 9298239972726016966702) (lf 103914386186381) (lf 103914386186381)) (node (lf 126458200178887) (lf 1062968272133914712) (lf 126458200178887) (lf 126458200178887)) (node (lf 7315742795) (lf 7231970444888118886438) (lf 7315742795) (lf 7315742795)) (lf 3408193))) (node (node (node (lf 4764803079) (lf 3506557) (lf 4764803079) (lf 4764803079)) (node (lf 7046832169) (lf 122604942131212) (lf 7046832169) (lf 7046832169)) (node (lf 51132995624981) (lf 8707745983091911983112) (lf 51132995624981) (lf 51132995624981)) (node (lf 1024117) (lf 111056849027120) (lf 1024117) (lf 1024117))) (node (node (lf 9731956875) (lf 113260167282716) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376620322962) (lf 1004411579963850794) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14564376788) (lf 7231970430594467725324) (lf 14564376788) (lf 14564376788)) (node (lf 1139548161054703804) (lf 108863999934534) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3691175955) (lf 113262180548666) (lf 3691175955) (lf 3691175955)) (node (lf 8389107741) (lf 1004411581171810364) (lf 8389107741) (lf 8389107741)) (node (lf 1876069) (lf 7748479269057321205780) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 7969903275824812474438) (lf 3375385) (lf 3375385))) (node (node (lf 778267) (lf 8855401031261475225664) (lf 778267) (lf 778267)) (node (lf 1663173) (lf 6272523563778688778248) (lf 1663173) (lf 1663173)) (node (lf 13429788193594314408036) (lf 882798990016774186) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162443))) (node (node (node (lf 1140924421) (lf 102264245534736) (lf 1140924421) (lf 1140924421)) (node (lf 1342130966160039946) (lf 1062954524816015372) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 134704738771155) (lf 8707908112678497615880) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880247) (lf 1062977062656868400) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035172900632860393480) (lf 95668786282536) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669491) (lf 122609103093808) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 8560262104693537964044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056415) (lf 1062968271664152664) (lf 2056415) (lf 2056415))) (node (node (lf 1261056276323024904) (lf 1753174) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1564859) (lf 1044942878508122180) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 9002902902068126203924) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 9003074072938827055186) (lf 3178789) (lf 3178789))) (node (node (lf 1564815) (lf 131956428636256) (lf 1564815) (lf 1564815)) (node (lf 12322920488879339913230) (lf 7748299118475156291592) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584210991) (lf 8560181056392919564330) (lf 7584210991) (lf 7584210991)) (lf 3424599)))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (node (lf 1008911880453062800) (lf 122608834625599) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1728595) (lf 846751500763267080) (lf 1728595) (lf 1728595)) (node (lf 13577380161132188991536) (lf 115461069619248) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 13624254603) (lf 117657408552976) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 1044957719029415956) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441748167) (lf 8560054939110678544396) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315739) (lf 9002902918560800620594) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570453523) (lf 138549740404776) (lf 5570453523) (lf 5570453523)) (node (lf 94902964506261946789871642) (lf 105015306584114) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778319) (lf 846758097833033748) (lf 778319) (lf 778319)) (node (lf 17249050849) (lf 972880879779774524) (lf 17249050849) (lf 17249050849))) (node (node (lf 51129505521677) (lf 138553095848026) (lf 51129505521677) (lf 51129505521677)) (node (lf 1459221260487139332) (lf 1062960575552520266) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7584161893) (lf 882796790993518630) (lf 7584161893) (lf 7584161893)) (lf 3359031))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531660455) (lf 1004421473286946824) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1089990970954121427) (lf 972878683709308936) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16846332147) (lf 972885277557686320) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537246859) (lf 1277980) (lf 10537246859) (lf 10537246859)) (node (lf 1466419) (lf 122606687322150) (lf 1466419) (lf 1466419)) (node (lf 5973401685) (lf 8560090967907697573900) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792886373586534460) (lf 103366441795644) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5704491029) (lf 102266795671606) (lf 5704491029) (lf 5704491029)) (node (lf 9224227824150619963546) (lf 122609640865874) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 8707664924895688933396) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 945863680062013508) (lf 3178761) (lf 3178761))) (node (node (lf 103914386137229) (lf 131953610063926) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035945575865442438) (lf 127556167467100) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7181262891) (lf 7453367402570055188518) (lf 7181262891) (lf 7181262891)) (lf 3522881))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160359) (lf 122607895674892) (lf 128105521160359) (lf 128105521160359)) (node (lf 51133264076869) (lf 909801897694150664) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104664461525) (lf 972892974139195440) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11745222795) (lf 131951865233436) (lf 11745222795) (lf 11745222795)) (node (lf 958515) (lf 1044940128319766570) (lf 958515) (lf 958515)) (node (lf 51133398278219) (lf 8707709956493916209164) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056863) (lf 972888582535184458) (lf 1056863) (lf 1056863))) (node (node (lf 14429642899) (lf 131953878499386) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472861) (lf 1004421476776607804) (lf 139101174472861) (lf 139101174472861)) (node (lf 860261) (lf 8707709960891962720276) (lf 860261) (lf 860261)) (node (lf 3244315) (lf 8707836089169320017990) (lf 3244315) (lf 3244315))) (node (node (lf 1319067) (lf 117661569302606) (lf 1319067) (lf 1319067)) (node (lf 13624713357) (lf 7231754255613330292744) (lf 13624713357) (lf 13624713357)) (node (lf 1639378441399517284) (lf 972870983906361386) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342667))) (node (node (node (lf 92918464454789) (lf 116557896908816) (lf 92918464454789) (lf 92918464454789)) (node (lf 129204361715851) (lf 1004396185324437524) (lf 129204361715851) (lf 129204361715851)) (node (lf 134704470319253) (lf 828743704692031500) (lf 134704470319253) (lf 134704470319253)) (node (lf 1112522164304265398) (lf 882806693980307506) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10035244966473436856328) (lf 1376296) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 135801968418983) (lf 12818546736) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605909) (lf 1098955282677727244) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 134152767570012) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 2064508) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601584) (lf 1098986074036666436) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7986815079) (lf 7969939277134040809492) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 8707908156658962727000) (lf 3326245) (lf 3326245))) (node (node (lf 270365) (lf 8043744303011894837332) (lf 270365) (lf 270365)) (node (lf 16040714439) (lf 9002677715489687502856) (lf 16040714439) (lf 16040714439)) (node (lf 16175194319) (lf 9002920928561263624234) (lf 16175194319) (lf 16175194319)) (lf 3244381)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (node (lf 10846928735012546469894) (lf 860268901815189512) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12470512453668972429395) (lf 945830694041813000) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16175177961) (lf 129754720993328) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624369291) (lf 8043735258429244735504) (lf 13624369291) (lf 13624369291)) (node (lf 26941189333009) (lf 1099000914557960212) (lf 26941189333009) (lf 26941189333009)) (node (lf 119311441649815) (lf 846753699786522636) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 972875382221635634) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161191059) (lf 8855446054063609479208) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 1062954527366152242) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 945837291111579668) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 1044938474623041596) (lf 17248821441) (lf 17248821441))) (node (node (lf 51131384569869) (lf 7822284274044454305838) (lf 51131384569869) (lf 51131384569869)) (node (lf 125358554259588) (lf 115461539463250) (lf 125358554259588) (lf 125358554259588)) (node (lf 132506789388457) (lf 1062940778772693030) (lf 132506789388457) (lf 132506789388457)) (lf 3506487))) (node (node (node (lf 13221568645) (lf 3473785) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 1062954524547579912) (lf 1384489) (lf 1384489)) (node (lf 1089990970954113170) (lf 7969840191345168711688) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16577880243) (lf 1098986069003108400) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246853) (lf 123155772080156) (lf 10537246853) (lf 10537246853)) (node (lf 63225878470707) (lf 105014769352746) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510288981) (lf 891813890684928012) (lf 6510288981) (lf 6510288981)) (node (lf 141304224719085) (lf 909834889216999492) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 116558702747794) (lf 116560447045686) (lf 116558702747794) (lf 116558702747794)) (node (lf 35738222026781) (lf 127556168122472) (lf 35738222026781) (lf 35738222026781)) (node (lf 1594336947366314084) (lf 909828289731313684) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3244301) (lf 8560262135479863541828) (lf 3244301) (lf 3244301))) (node (node (lf 846764701413228684) (lf 116561118134336) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1486246156383641610) (lf 134153237332060) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 15906726059) (lf 909818390368567334) (lf 15906726059) (lf 15906726059)) (lf 3227973))) (node (node (node (lf 11208351879) (lf 7084252365015470014480) (lf 11208351879) (lf 11208351879)) (node (lf 127555698237606) (lf 1004411577950584844) (lf 127555698237606) (lf 127555698237606)) (node (lf 48933972254741) (lf 7969939270536971042824) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706416615636) (lf 1098993765584617520) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 13892968591) (lf 8855392004271011168284) (lf 13892968591) (lf 13892968591)) (node (lf 7852236821) (lf 122607492284464) (lf 7852236821) (lf 7852236821)) (node (lf 104576584825608357357961242) (lf 8707745985290935238668) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138689183988937637950) (lf 1098989372101787722) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 963870385950048390) (lf 116561118134336) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138551150198940) (lf 891820491177246788) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564549) (lf 7748515297854340235284) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 8560262138778398425162) (lf 3490077) (lf 3490077))) (node (node (lf 1826977) (lf 123159530176596) (lf 1826977) (lf 1826977)) (node (lf 1941645) (lf 8707493781512778776584) (lf 1941645) (lf 1941645)) (node (lf 16980484331) (lf 909828291207708714) (lf 16980484331) (lf 16980484331)) (lf 3539279))) (node (node (node (lf 92368171745412) (lf 131951059927056) (lf 92368171745412) (lf 92368171745412)) (node (lf 128655344099466) (lf 1004400583371014164) (lf 128655344099466) (lf 128655344099466)) (node (lf 134704470204565) (lf 7748299120674179547148) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693423836555280472) (lf 1098979476094484530) (lf 1693423836555280472) (lf 1693423836555280472))) (node (node (lf 88520417976457) (lf 123156577386536) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651826838) (lf 134153237332016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555767837) (lf 747678905225494548) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105473) (lf 7305793462074738245692) (lf 2105473) (lf 2105473))) (node (node (lf 85232590957988797898440714) (lf 138552290541646) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115557171361) (lf 1004418178912763974) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040927463) (lf 972858889547218964) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 9003074085033454960744) (lf 3162411) (lf 3162411))) (node (node (lf 270353) (lf 9298167936022699835476) (lf 270353) (lf 270353)) (node (lf 113813078204559) (lf 7231871349203642138632) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 882803388063301680) (lf 16040911055) (lf 16040911055)) (lf 3375457)))) (node (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 96218610196615) (lf 860285394489851912) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410953392339) (lf 1062924286098276360) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 972880879511109680) (lf 1990771) (lf 1990771))) (node (node (lf 15944059559947) (lf 9298239956233342550032) (lf 15944059559947) (lf 15944059559947)) (node (lf 62125695688721) (lf 105015709843494) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116164759) (lf 945832893065068556) (lf 135804116164759) (lf 135804116164759)) (node (lf 70926889492541) (lf 1044932977064902706) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14161240211) (lf 1425454) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393259) (lf 1099000916571226162) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095537184) (lf 1062930883168043028) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3195139) (lf 7969885260326791331908) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736280076) (lf 138550143057966) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1468229558850871302) (lf 1098993770618060882) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 128108541542568) (lf 972878685722574886) (lf 128108541542568) (lf 128108541542568)) (lf 3440955))) (node (node (node (lf 882786900221427845) (lf 3219847) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 26940786663433) (lf 1004384090159480844) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327403610195) (lf 7748515291257270468616) (lf 64327403610195) (lf 64327403610195)) (node (lf 9224480056519836713138) (lf 1044943972181000240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301739535) (lf 102265050841116) (lf 5301739535) (lf 5301739535)) (node (lf 102266796662930) (lf 1004406082405629994) (lf 102266796662930) (lf 102266796662930)) (node (lf 123709622509781) (lf 101164465750028) (lf 123709622509781) (lf 123709622509781)) (node (lf 1153060609606975724) (lf 1062957276547874884) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1237015) (lf 131953610063926) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 134153237889140) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 1062950677062189076) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 1098986069003305028) (lf 3375377) (lf 3375377))) (node (node (lf 270351) (lf 131954281152576) (lf 270351) (lf 270351)) (node (lf 13893197963) (lf 1099005867393450088) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 9003056034351061729318) (lf 16846250155) (lf 16846250155)) (lf 3162439))) (node (node (node (lf 13356032135) (lf 92368640737296) (lf 13356032135) (lf 13356032135)) (node (lf 127555698237576) (lf 1004421473555382284) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327672045589) (lf 8707836055084459556872) (lf 64327672045589) (lf 64327672045589)) (node (lf 974935) (lf 1098997064119550000) (lf 974935) (lf 974935))) (node (node (lf 26939175854093) (lf 9298140883638609985564) (lf 26939175854093) (lf 26939175854093)) (node (lf 11437512784544503578646) (lf 122608700391472) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1126021967331868874) (lf 8560199054298754662412) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105567) (lf 1062964973129269330) (lf 2105567) (lf 2105567))) (node (node (lf 5972860937) (lf 131954281152576) (lf 5972860937) (lf 5972860937)) (node (lf 516155) (lf 1004418178778546244) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 8707745989688981749780) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 9003074068540780544074) (lf 3440927) (lf 3440927))) (node (node (lf 1826971) (lf 131955757547606) (lf 1826971) (lf 1826971)) (node (lf 61028197556295) (lf 828743704423596040) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484325) (lf 7453367404769078444074) (lf 16980484325) (lf 16980484325)) (lf 3293523))) (node (node (node (lf 2885787659) (lf 9297942718657935556624) (lf 2885787659) (lf 2885787659)) (node (lf 61026184060967) (lf 1004410478975811604) (lf 61026184060967) (lf 61026184060967)) (node (lf 1098995421161226388) (lf 9002677717688710758412) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056315) (lf 8560136024794692288562) (lf 2056315) (lf 2056315))) (node (node (lf 720655664502898824) (lf 105564391079976) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 105565532897448) (lf 1004410480989077554) (lf 105565532897448) (lf 105565532897448)) (node (lf 12839366271999406669852) (lf 9002758786880050085908) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658067521) (lf 882808887232200764) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698127515) (lf 131955623329876) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231151800) (lf 1062972120894373958) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 1044916484390486036) (lf 16040911047) (lf 16040911047)) (lf 3326251)) (node (node (lf 6509830161) (lf 8855446081551400173658) (lf 6509830161) (lf 6509830161)) (node (lf 1695889) (lf 8707610875103090622472) (lf 1695889) (lf 1695889)) (node (lf 1974385) (lf 97862709297200) (lf 1974385) (lf 1974385)) (lf 3490145))))) (node (node (node (node (node (lf 155655) (lf 3228003) (lf 155655) (lf 155655)) (node (lf 12953329809) (lf 122607492390962) (lf 12953329809) (lf 12953329809)) (node (lf 1843345) (lf 8707628889501600137224) (lf 1843345) (lf 1843345)) (node (lf 13577312605488510992432) (lf 107764488110128) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9597722763) (lf 8265006115321614434320) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 972882532805312532) (lf 131403384938639) (lf 131403384938639)) (node (lf 47834326425623) (lf 9002758782482003574796) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599019) (lf 8560172053591711318066) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570224147) (lf 119858042454056) (lf 5570224147) (lf 5570224147)) (node (lf 1531963) (lf 1004418177570586674) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 9002776801278559600660) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 8560199080687033729084) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698373275) (lf 138552827412566) (lf 14698373275) (lf 14698373275)) (node (lf 178127595274309) (lf 122609103241290) (lf 178127595274309) (lf 178127595274309)) (node (lf 9076870068535266164902) (lf 9003074038853966594068) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309873))) (node (node (node (lf 106501) (lf 3506545) (lf 106501) (lf 106501)) (node (lf 100617059360903) (lf 1004410478170505224) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605361377491) (lf 8560090965708674318344) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 891820483057057840) (lf 7718199347) (lf 7718199347))) (node (node (lf 1206980094371930116) (lf 100066027552796) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 11215908654132681310224) (lf 1004413778718703654) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9076798001593970114710) (lf 1098955282677366796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419772) (lf 9003074055346641010738) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5704491029) (lf 123156980039726) (lf 5704491029) (lf 5704491029)) (node (lf 7010609527555859234970) (lf 122608835559494) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564909216) (lf 7305712375291212873748) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3318163) (lf 8707773037675025088580) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 113261912113206) (lf 88521223348365) (lf 88521223348365)) (node (lf 117661570228358) (lf 1062972122102333528) (lf 117661570228358) (lf 117661570228358)) (node (lf 7315742763) (lf 8560136018197622521894) (lf 7315742763) (lf 7315742763)) (lf 3440961))) (node (node (node (lf 4764852231) (lf 3539325) (lf 4764852231) (lf 4764852231)) (node (lf 7046766601) (lf 860285394758287372) (lf 7046766601) (lf 7046766601)) (node (lf 64327135158341) (lf 9002893888271801679880) (lf 64327135158341) (lf 64327135158341)) (node (lf 958549) (lf 1044946171204288560) (lf 958549) (lf 958549))) (node (node (lf 9731956871) (lf 117658213859356) (lf 9731956871) (lf 9731956871)) (node (lf 499763) (lf 972882534281707562) (lf 499763) (lf 499763)) (node (lf 15034163414) (lf 7969840193544191967244) (lf 15034163414) (lf 15034163414)) (node (lf 1153060609204256956) (lf 1062958376059502662) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 3691175943) (lf 116560715481146) (lf 3691175943) (lf 3691175943)) (node (lf 106115557187741) (lf 1004413780195098684) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315726437) (lf 7969840197942238478356) (lf 7315726437) (lf 7315726437)) (node (lf 3408153) (lf 909835982554611782) (lf 3408153) (lf 3408153))) (node (node (lf 188431) (lf 8855446067257749012544) (lf 188431) (lf 188431)) (node (lf 1941707) (lf 630578717843881992) (lf 1941707) (lf 1941707)) (node (lf 13429788193594314408036) (lf 891806189405732906) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195211))) (node (node (node (lf 2751602697) (lf 105562780467216) (lf 2751602697) (lf 2751602697)) (node (lf 1342130966965346314) (lf 1062972117002059788) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 119311307530389) (lf 9003056017858387312648) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781975) (lf 1099005860212703280) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035244958226898321416) (lf 100066832859176) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 101717107859607) (lf 122609640030256) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555817045) (lf 8707836057283482812428) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056383) (lf 1098997068683182168) (lf 2056383) (lf 2056383))) (node (node (lf 1261056276323008520) (lf 1785946) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1564855) (lf 1044957722250641476) (lf 1564855) (lf 1564855)) (node (lf 1099008067021611204) (lf 7748542319452104507412) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3195173) (lf 1044953867785830488) (lf 3195173) (lf 3195173))) (node (node (lf 1826959) (lf 138553498501216) (lf 1826959) (lf 1826959)) (node (lf 13893198023) (lf 666607517815701512) (lf 13893198023) (lf 13893198023)) (node (lf 7449731119) (lf 8707755008982864412714) (lf 7449731119) (lf 7449731119)) (lf 3539287)))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 1138821) (lf 1138821)) (node (lf 160535408869380) (lf 122610042732607) (lf 160535408869380) (lf 160535408869380)) (node (lf 50033618231379) (lf 882780298319101960) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192107241) (lf 118759604551728) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476787339) (lf 119856431841296) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 1062954525352886292) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804250415315) (lf 9002776796880513089548) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315707) (lf 8560199075189475590194) (lf 16846315707) (lf 16846315707))) (node (node (lf 10134659219) (lf 7822347321140702724136) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665770) (lf 122607492628530) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843423) (lf 882786895388868628) (lf 1843423) (lf 1843423)) (node (lf 17249050817) (lf 8560262131081817030716) (lf 17249050817) (lf 17249050817))) (node (node (lf 33537050976269) (lf 131956428636256) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459221260487139332) (lf 1062972121162809418) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7584161833) (lf 891803990382477350) (lf 7584161833) (lf 7584161833)) (lf 3408183))) (node (node (node (lf 565253) (lf 3375481) (lf 565253) (lf 565253)) (node (lf 1035923583082487942) (lf 122604674056200) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 981902380739747986) (lf 1044936277747367944) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16443662547) (lf 107758314094640) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321394720901) (lf 113260167282716) (lf 86321394720901) (lf 86321394720901)) (node (lf 3959873587) (lf 1044957720237375526) (lf 3959873587) (lf 3959873587)) (node (lf 6510288983) (lf 8707664920497642422284) (lf 6510288983) (lf 6510288983)) (node (lf 139105067245805) (lf 1044938479991849020) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 117108525670547) (lf 105565330604086) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227823600260169882) (lf 118760075100248) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 9002812830075578630164) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 8707809066472044118084) (lf 3211529) (lf 3211529))) (node (node (lf 6936696433977169445004) (lf 105565599039546) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663051) (lf 127558314950748) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 882796792604295206) (lf 16040960235) (lf 16040960235)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402121) (lf 1004406080392364044) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327672078421) (lf 8560199052099731406856) (lf 64327672078421) (lf 64327672078421)) (node (lf 1135041812513980628) (lf 115454895603760) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13892706443) (lf 138548935098396) (lf 13892706443) (lf 13892706443)) (node (lf 7852154901) (lf 1044957720505810986) (lf 7852154901) (lf 7852154901)) (node (lf 67626206978131) (lf 7305793435686459179020) (lf 67626206978131) (lf 67626206978131)) (node (lf 1007735) (lf 111063023190090) (lf 1007735) (lf 1007735))) (node (node (lf 12282159239) (lf 138550948364346) (lf 12282159239) (lf 12282159239)) (node (lf 105565801365660) (lf 122608163717180) (lf 105565801365660) (lf 105565801365660)) (node (lf 7852630117) (lf 9002857866071852417044) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 8707908146763358076998) (lf 3375389) (lf 3375389))) (node (node (lf 1319063) (lf 123159127523406) (lf 1319063) (lf 1319063)) (node (lf 15906463885) (lf 7748263089678137262088) (lf 15906463885) (lf 15906463885)) (node (lf 1639378441600868452) (lf 93464662769706) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3359055))) (node (node (node (lf 756683911430455428) (lf 117657408552976) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102266259726474) (lf 105013292957716) (lf 102266259726474) (lf 102266259726474)) (node (lf 134704738771141) (lf 6936642381429482881036) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852597337) (lf 909828291744579634) (lf 7852597337) (lf 7852597337))) (node (node (lf 79724190736521) (lf 116559507521576) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968418967) (lf 14966030384) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133398294557) (lf 8707908114877520871436) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 1062977067757174888) (lf 1958079) (lf 1958079))) (node (node (lf 3959644179) (lf 116562057658446) (lf 3959644179) (lf 3959644179)) (node (lf 11806492703664705601568) (lf 1099000917779185732) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274567) (lf 945837291782946836) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 9003056061838852423768) (lf 3162407) (lf 3162407))) (node (node (lf 2214830097) (lf 8265123246295321624660) (lf 2214830097) (lf 2214830097)) (node (lf 13893165199) (lf 747672308155727880) (lf 13893165199) (lf 13893165199)) (node (lf 16175194287) (lf 9002956957358282653738) (lf 16175194287) (lf 16175194287)) (lf 3277149)))) (node (node (node (node (lf 1204363) (lf 3260781) (lf 1204363) (lf 1204363)) (node (lf 10847144907794660253702) (lf 1004393985495842824) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12470404365078758055954) (lf 972852292208689160) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 17248952557) (lf 134152767569968) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624500363) (lf 8855391997673941401616) (lf 13624500363) (lf 13624500363)) (node (lf 62125695688745) (lf 1004396186532397094) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804250415255) (lf 882782497342357516) (lf 135804250415255) (lf 135804250415255)) (node (lf 9298289549712696230074) (lf 8560262125584258891826) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013723795) (lf 100067235512366) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 1062972119552196658) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 972858889278455828) (lf 1843297) (lf 1843297)) (node (lf 1157563658807279808) (lf 1062952873400959036) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 85835946946058649289785356) (lf 7896071250339426730030) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 122609640112210) (lf 1630279) (lf 1630279)) (node (lf 131957033582820) (lf 1098969576328527910) (lf 131957033582820) (lf 131957033582820)) (lf 3522871))) (node (node (node (lf 10000375941) (lf 3506553) (lf 10000375941) (lf 10000375941)) (node (lf 3288670247) (lf 1062972116733624328) (lf 3288670247) (lf 3288670247)) (node (lf 1744981) (lf 846751502910849032) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 909835981346619440) (lf 16846315731) (lf 16846315731))) (node (node (lf 702640716170477700) (lf 131951865233436) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816619585683) (lf 122606955397162) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510288981) (lf 909828289194442764) (lf 6510288981) (lf 6510288981)) (node (lf 141304224719037) (lf 945863686236028996) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 116558232961156) (lf 117659958689846) (lf 116558232961156) (lf 116558232961156)) (node (lf 68723839311931) (lf 127558315606120) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 972878684514615316) (lf 1892581) (lf 1892581)) (node (lf 3260685) (lf 8707836088069808390212) (lf 3260685) (lf 3260685))) (node (node (lf 846763051944411276) (lf 117660629778496) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1486246157188947978) (lf 134155384815708) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16040943819) (lf 9002956955159259398182) (lf 16040943819) (lf 16040943819)) (lf 3260741))) (node (node (node (lf 13355835527) (lf 85771570872336) (lf 13355835527) (lf 13355835527)) (node (lf 127554691580040) (lf 1004413776973873164) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327403610133) (lf 9002956938666584981512) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513980628) (lf 118753430536240) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7600842263877932630150) (lf 9298113862040845713436) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 958485) (lf 12819300400) (lf 958485) (lf 958485)) (node (lf 138003407855819) (lf 9002893890470824935436) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 972892980581695570) (lf 2105595) (lf 2105595))) (node (node (lf 1543675913) (lf 117660629778496) (lf 1543675913) (lf 1543675913)) (node (lf 138551351550108) (lf 1004411581708681284) (lf 138551351550108) (lf 138551351550108)) (node (lf 958565) (lf 7969876226739257507860) (lf 958565) (lf 958565)) (node (lf 3522845) (lf 8707836091368343273546) (lf 3522845) (lf 3522845))) (node (node (lf 1269911) (lf 131955623329876) (lf 1269911) (lf 1269911)) (node (lf 15906414733) (lf 9002641686692668473352) (lf 15906414733) (lf 15906414733)) (node (lf 139104396091621) (lf 972878685991010346) (lf 139104396091621) (lf 139104396091621)) (lf 3162451))) (node (node (node (lf 92368641532038) (lf 138548129792016) (lf 92368641532038) (lf 92368641532038)) (node (lf 1053944579064422538) (lf 105015709696020) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1098997070630109380) (lf 7969660049559096819724) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1693418338862825560) (lf 7231970451485188653106) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 9731940489) (lf 131952670539816) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 134155384815664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 828753600833699860) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056893) (lf 7453367414664683094076) (lf 1056893) (lf 1056893))) (node (node (lf 10537361555) (lf 117661971955796) (lf 10537361555) (lf 10537361555)) (node (lf 141300197728441) (lf 1004421477447696454) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577798375) (lf 8560262109091584475156) (lf 16577798375) (lf 16577798375)) (lf 3195179)) (node (node (lf 532513) (lf 8265123247394833252438) (lf 532513) (lf 532513)) (node (lf 8781650092016033906830) (lf 7969741112153366380552) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 909824986230177840) (lf 16040911023) (lf 16040911023)) (lf 3408225)))) (node (node (node (node (lf 1409359877) (lf 3375473) (lf 1409359877) (lf 1409359877)) (node (lf 127005338443943) (lf 1004400582565707784) (lf 127005338443943) (lf 127005338443943)) (node (lf 133605092925651) (lf 1098953083654111240) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255348851) (lf 103360267518000) (lf 8255348851) (lf 8255348851))) (node (node (lf 9887580933094851559428) (lf 92369446043676) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737416572945) (lf 122607895887910) (lf 35737416572945) (lf 35737416572945)) (node (lf 9076798002144061571270) (lf 972854491231944716) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329366109) (lf 1062947375842820146) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161436819) (lf 113261375242286) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 105015978426428) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695200) (lf 1098959680723877908) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 8707755023276515573828) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736230924) (lf 8855392014166615818286) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1468229559387742214) (lf 1099000918718709842) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 131957033582760) (lf 101166210580518) (lf 131957033582760) (lf 131957033582760)) (lf 3522875))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 57727649128487) (lf 1004393985764278284) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933972369429) (lf 7969876220142187741192) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 1062958370958917680) (lf 2007157) (lf 2007157))) (node (node (lf 5301723147) (lf 105563585773596) (lf 5301723147) (lf 5301723147)) (node (lf 133053390700723) (lf 882810541734133802) (lf 133053390700723) (lf 133053390700723)) (node (lf 123159866687700) (lf 1044936278015803404) (lf 123159866687700) (lf 123159866687700)) (node (lf 9445872513900345131196) (lf 1098986073566904388) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 188435) (lf 138550679928886) (lf 188435) (lf 188435)) (node (lf 4362575901) (lf 134155385372788) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 1098979474081218580) (lf 1990887) (lf 1990887)) (node (lf 3440913) (lf 8707908145663846449220) (lf 3440913) (lf 3440913))) (node (node (lf 516129) (lf 138551351017536) (lf 516129) (lf 516129)) (node (lf 15772377291) (lf 1099008066416705644) (lf 15772377291) (lf 15772377291)) (node (lf 15772246187) (lf 9003074048749571244070) (lf 15772246187) (lf 15772246187)) (lf 3211591))) (node (node (node (lf 7305658333200028598407) (lf 7822176171160722800656) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 122604942491660) (lf 1400875) (lf 1400875)) (node (lf 64327135043605) (lf 9002983960264349253640) (lf 64327135043605) (lf 64327135043605)) (node (lf 974903) (lf 127550328897584) (lf 974903) (lf 974903))) (node (node (lf 26939175854089) (lf 8855446047466539712540) (lf 26939175854089) (lf 26939175854089)) (node (lf 11437512784544503480342) (lf 108864469516336) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 999919527894007962) (lf 9002920912068589207564) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105535) (lf 1098993770148298834) (lf 2105535) (lf 2105535))) (node (node (lf 1261025489326342152) (lf 138551351017536) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 516151) (lf 1004421477313478724) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 9002893894868871446548) (lf 15638241477) (lf 15638241477)) (node (lf 3473695) (lf 972892974407680082) (lf 3473695) (lf 3473695))) (node (node (lf 1237135) (lf 138552827412566) (lf 1237135) (lf 1237135)) (node (lf 43435743043599) (lf 6936642379230459625480) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135039063399416036) (lf 882798991627550762) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342675))) (node (node (node (lf 5033271307) (lf 100065222246416) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122137102) (lf 1004411578487455764) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098997070629994644) (lf 747674507178983436) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8389615707) (lf 8707709977384637136946) (lf 8389615707) (lf 8389615707))) (node (node (lf 1204243) (lf 7822284270745919422504) (lf 1204243) (lf 1204243)) (node (lf 12886417590) (lf 1004411580500721714) (lf 12886417590) (lf 12886417590)) (node (lf 12839492374438441861148) (lf 765693303735009300) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056881) (lf 8707746011679214305340) (lf 1056881) (lf 1056881))) (node (node (lf 12550627475) (lf 138552693194836) (lf 12550627475) (lf 12550627475)) (node (lf 9445602264933595545760) (lf 1099000917913403462) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911015) (lf 1062930883168403476) (lf 16040911015) (lf 16040911015)) (lf 3359023)) (node (node (lf 6510092321) (lf 9298167939321234718810) (lf 6510092321) (lf 6510092321)) (node (lf 16175079631) (lf 9002758780282980319240) (lf 16175079631) (lf 16175079631)) (node (lf 62129856946281) (lf 1044932977064558640) (lf 62129856946281) (lf 62129856946281)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p37303 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeb2828c15d1a65413e0428264a09b155c2a98f42a09708e46c65049823e10d216ec35f05b91c8e39187b2a0370d6c80d504780460e2a822c05701aa0eb2821c2e11f390aee00c814b05760bca820c5131f4200640bb81e8a07f212c3bf503d847233d20ccc5070a3e066481dc7f72073210c3a850378d0e1a142a1503586c60e0a819c6890d85108e346842309c140c628381ff2036147c815c7ab0ffb1ffc3fe501b83fe0dca80ac037022200620b9c68302e60c42349c3650d2640362f486f28a4f143c2934ffd8a220d9434a86f29fef082c1c14ff58c76047c1604fe98192081c07e41b98c5619520dbc1b7039a06e27f0c5351fee173240ac57300920e7a3bac0930a7a09dc0bf80188edf08e4397c20f0e4f01a43b38723907a1cba38dc0f700e5098e29d85450ede3b8c2ad855d1dca3b9c3938fe105a63aac80682cd1fd239c43d887b505861c6c3918307062a1dd440a8dd70b4e098c2e482971c1d1c9e3b587270f723fa63b78ee30abe3ae42ae855b1dca3fd465d802f1dce151416b82d3059a34dc7558e71022600dc0d68139086e0e3a7f0c76f1dc6157c75c802f0a8a083a3b7c76f185a091c010901b1d9a15147f085631dca169410787690e4620547fe8fe90b8d3ff67f085631dca3ff480a8ee69fc31dbc61682471ffa3b9c75c902b05ae0b4c1668d371d5639c40898fe1197640be01b902d835a04ca815c76f185a3ae401085451ffd40a63d890278c8e0e32812c68b0de5408e38586bca037406c1e28eb8a04340143b4501ba0361ee4393876b070a1dbc6168ffd0b12159c12383cf1fc232ea80fc6890d7940760c58132a03715141c55019848e083a809c69f0b993fe639188150b913f663de87b08edf1dbc7ec8ee49fd709141074fd98a8a3ff477385631d723f643dc87270ed6404c7fc4fe78a6e0ea23b7c5c30ede3ff42c485671fce3faa7fbc8131076200a7f5c5890b863ff42b3876f1dce3b340468cbb004e3fac3ba871b0eca3fdc1668e709fd71dbc76680971bae169c2c485c31ffa159c03d8267060e3faa80bc6010b91405634f8ee0a02316942e4476f9ffa3b9c3b7803305ae34da3b7c76f1ffa3b9c00c900d85ae0b3469b81131ce13b0e2d385c88edf1dbc8088eab0a722cbc598802719763b0c6eb900d04e93b0e3b780511b3a08ec8098ee500a63b0c2b7803f1c1e09ec7d48fb0a027158c0178eb8a0233ff4807c2d31dcd400605b81a1034e07a23b7c76f20014036027804d001a400c805c31b03d140261c585cd200f1ed4802c82d1029400e0d580f5016d40060288d9d0a8a08ec107476f807e014c76187650e361dbc0288d9d0ade08ec10b90011bae09ec707500180a63b0c2b780511b3a1d9438d876f007e08ec10b82790a7209ca7fec5450aca3ae40178ffd1fff1dac39387b907153ff62b28eb9005e15147fc4fef9fde1dd27fdc8130b913fe610782451c1d3fde2af8ee30a8a14ec29b8b2f16620b5c1078d37046a091c11d82d30076044c6168d9d05860b04755805105d608bc18b8019019a07a40d481329feb170c0138ee70a8a14ec1c285671fea0b5c7388d3705a6044c1618eab060e0c546eb807d0b4e099c3ba871b0f62204c1c786490b993fd62ae8ff3859a3b9a7f8c66b02a60bca3e2c7c51fdf20ec3d84fed985a03847074feb8a76005c2b28ee7059a0b0c7384fe78ac63b942d285651dce151429d807b002e3f9c69b8feb1dc21a7c7dd88130e361f141db84cb099a10cc76b4feb8ac63b942d285651dce15142358ee11dae1a7c2668fab9f763eac1db4fe98c02383a7f3c56505ae3b9a7f2c013001e01c27f1c7c510761d927f0c0291fbf15641074fdd8026003c7edc0f700e13f661c384591dc13f5e2aa802d08be0e3a7eac6390d2a0b0a7e9c66b02a6128a7e8c191014d3f3e0a1865d02ca19e47e6c74b0ffe20da7e5c47302693f260e881cf051e1ba417a4fc78bde0a3a7e2c35f0282197c16f86791f871e34425882e82771a2427041358276004409a4079811602da03bc079001a01da7e0c57b049a3efe17385cf80b208c22e5c5cf0a56172a7dec11102653eee2d285cc9f7314bc2c841118222043c0f44fb786d20a32363c5150bf20fda362c6c50dae1b1a3e1c7f30f85207e425881e9f6b20ec3e247bd8e361ef27d9c83b0ee91f1e3df87c69f5b169c7d64fb1800237762d38264901f02dc00b81328fb7169c2d28ddc8e4b1c943ed471f8e3e203a3dfc71f0f7d3ebe1fc84c88fb31f2441687d89f5b204c2e6477b8f961dea7d5c7c51076204a7d4cfa9042d1dc641e877085130da414447cb8e4e1f2a7d4c771107a1dda7d3c47107293e9641d876e8ef320b43bc45c58df61c142e24fa3822a119c09c4741904a1d027d0c14d02a200620a5c14f029600621c0c36307013e7e344817d09c13e7602e82309f370d1c101838086e30d6c1b84f9982260b0232cc06b00da0062329c6590a76194a7cbc28104dd25267cb83331292252c27389469f2f25544ac84e712b53e567ca8439089a3ada7caceb908823b5a7c9c1131f2318c41604f8f839e075c0da4f8d83a207640da4f8b85c20bfa7c4c53f057208ca7c3c2cd1be53e067c08f8585a60b1c73a4f8385a6385a7c0ce6b059a3ac27bfc05500b207a27bec03702713dee21d844d1add3de6010802b004e2f027bbc1ff06dd) (ReplayFast.packedGroup 6 0x592888c0b5026206c2887c289051e17cc13a510d8eda1eea885c0c307c943a62f190e8a2130a6405d837186e243cc07450f78bca0a6c87b8847905218223abc757108d441e028822e8d571aac28f51058af608ba881c17d09c544061dc84e2a1ff1aec23f50fda042173287dc3bd013143e61dc86cb830e1a54271460d8dd21292303c60d0d96181a87bc1f121eb1c1c1b850f38e861eaa878c0c91f6d43be3848370a1db177432686bca1d740ac28f50e9817a0f8a873c55d0b394396405860aa1c740ec28f50e18d12138a414c7ad1051437e4138520a18f1d2c3d550a78a3e209e3fe8826a1131f3c39e50858bde3eda83bc5f91f6d41ce2f3827ea0c3157c2bc859ca0ab1c943db44d58cfe1352355c6ab209f20243fb438386c60e0a825c38b0f721d62818ce151b82381c7f78c92a0531ca43fa5013840640d2806c04d009e07a2801c55b0b31201e0e58806a0031bec27b851c9fef17bc1454feb8f3e20027e8c79906213f3e08f863b05853f262aa90289eef0da48634851806e400215dc3670575213e1b39088909b0da483b419983e606623b7c0210edd212e2598fce909342f485348438486412a420c70120c120f60128fd09077153c809483386b640c2416c02320e520ae343900c904b0d84842482386b6415240ec5ad209d20360e98fc88fff1c447fb47f38062400a3e9c54d1fd50dce1ad83728a3f141c28f42df86be0b7a13fc36104fd0c3e1ae830e8f5f0d6c7bb436f86b60dba1b6c35b06d90f8e28683e28e9b1ebc3a647ad8f5e1eb23cfc7af0f3d1e5e3d7879683971ffc0e547558ffe1d523d0c7ff0fa51d0e3ff87428e971ffc3a5400b8f42002a3b6c7a10ed91cee3d0873a8fe31fcc3f847398fe61ce23eec7f30fb9012e412804a9017209441147d1904a1f423f0c8330fc11f9641987e49013210c42047e990861fa23cdc8430f351e2e421878a9007212c401472990961ca23f1c84b0fc51f3e42587ce8f33212c3cc478d90961e323f7c81d0fdd05d641681748fdb20b43f647c9905a1f223c2c82d0f091cd641687348f0720f43c1475f90761d7a38cc83b0e311f5e41d87d68dab214436a4807909e1b52402c84d0da9200e42486d48c5320ac3144535901214d23b1c8070a691d8640285348ebf200c29a475d901a14d23acc80b0a69072e3b081ca8ea31d7c0e5474d8ec6072a395c75d03951ca63ac81ca82eb1d340ba404b8e56012a005c72900151c86390800a8e3b1c7400547198e32002a284c1f30a0e147c3fb88430ea205ac0cd88410d021aa43fa884b0f320b3c188430d86ba0c32188c35d06210c4e1ae831289ab142426a44898a161222245c50b09150f8628683e087cb14341f2451d8a0e147228cc5070a31146e283851a9ef711547bd50c183fe4302859c365216504ee288813aa11b0d8c846438384160e0a847c365211d420e0599082a0871614821501b8e12406a824c63b2091437610285269fcf014c7f3417386ba05ca211c51108453f1e1b48fc69f4f157c7d3428b86d20a2a148c36905210fde28a83f689bb144426e42f186ce0bc217ac36705e90bde1b382f6865f0d94197432986ca0ca2193c365064d3e5e0478f96894f144c25344a58a261292251c51309450bce1b382f29f370d947cd449f8a26127a250c51309410df61b1837c86ff0d8c1bf437b86c60dea272c51109c9138628884e089bf144426f44e38a22138a82cc20320b13f4e2898fd29fe30d9c7f850db8aba194286cc16121af1fe43a4c8330e910a3611582310afe0a3286ac11502711d6e3ad81caa1a700b41c650d18aba1664867c53f0ca11e464198790a19b01540f450cb8bde186a864c2030701431e379828703d1431602e85850759430e06880cd0031430628387090a3942fe68c8e1f031e328285ed0bd087a115c2298d54a17b42f422584471aad42f66b6845f1e5542ee34486c0a173112c79650b78e0212d427a8be703e642d6400819b0eaf1ebc3ab50b38d160ca2290c5070a4142c601a8394a15f15ec2ce50ad8bd617a42a150ab8ff220c6419883097cf141c0f984f50a392f2e5e58be7032606545e04be797ce063c5e94c378af616625e5cbdf1796064461b50a980a201be019806ea14f357c79c843f1e6142966c08f3d08923d8a851c6d90dc21af284fc63b213d42866a78f0b08923c0284fc11f086142762df854286570d94195477d8f421df284dc11508654266289850f0985425e0288230a12b1444289842ca127160c2bf86f2a1230454218508f8d160caa806c70b20194236387837e8e631fcc398508b806601d2844c2f5029e01d2843c5790751207e2bd822c8eff182c40f877ea10b02ec13f508384020d2c83f432d86ca0cb2840c3650d160cb283fc17b036941f62df809704e941ee37b86450d510a3e1b4828ea0f30d8c101837a84c301f41305077851641d62fb85f30a85099e03e826687071c541c150738a960e32838c3e9078541be6858c0b02ba383a836c029071d41ae1b2862d0c620ca2834c6530c5e11e21c7c551071d3fbe2a885a700fa00a41338fef071d1ee63f987b8a0cf158435d8650a0cb14f429f86969f3b16147ce50638dce1b8c370822905ee077c1485061896a147282fc3630e2a082c1bf505d8e1e1b0a82dc71504160e0282cc34d20af1c3c1c050558dfa0dba829c5150a26)) (q (ReplayFast.packedGroup 6 0xda440f9299805e08d42ac92979ffe083a94ac6150b2d4a4e2fe85c8a4c70d941b3836904e2498c13752918a9a15645b2528f91ca0a644754af184862bc2946c0f723454a2e0a191d925133f340b04995854a0a744ca52858466014412e526d8a7e08b2813c5410ca128761b283632502287457d9283058e2db490b8b40963f18bc08a846d086128761b28363204e2874163926d250a0d4458f5287801a005409b52858d762c7e9158b1e9623092c9074b05846a0d9c1b18b0505f62cd2582c245048e286a50ed28116322c445828235048e483c50e4b05805e083c2b0876b0f720e3421b86550c5e2c142208b0ca04f00bc94082cd15f2484411a820f0ed61ee48135283859a2bea93ad275041d4a061b2836706d249fe15f82bd0a7e49f600a8232a4f70d941b38b6d247e2bea93cc07d014149de38f8590a4eb1dac3dc9046a4e70d941b492718b7e025c13b526f8c021642936c36706c60bfc59e512da25a1642935c5ad076944a6894879493ef12ec4fb4b2b8e4a1f02592cb2509062caa44cc4b30976226238ec7bf0e3949a63ee876aa4cf0d9c1b492658b0a017411952638a7a004c119526180fe4724052525f80fe494a92ec48d24b7014c1d55259810a16b41db525780fe029292ac7950e960582929c76b0e720292928c62f0c9d493e1b28367023e18ec162524d80763e9a2e3d0050b8d492e39a80a0a493154c2e4524787aa186a916c36506d248b2922c36506d24472921c1ad069d49062a39016a47f18c415f523da27a029291dc07d014948e600b8136a46f169c13347358e6a1da291ac03b22bd48ce2af8394a46318bc917c55d0ca948b6045826e856b0ad43af522b86ce0d8c17f52298ade01141cf52278c4e043420c5225806611b4911c115026d48862b2846f2161457e2b2915e953b0d9c1b182ff1539487e1b283630b9a029434c818b06a5487623a921b80760e5290cc5652161485e35d8350a42b157c85852138c5e426a908c36706c60bea907c36706d2014411551f1896647c2906c35d0d02200a905c70703f60a941b85209805e44361c3910d041d10a629f83a90852129a31ac6390c69481e325864d20e944de0619136a40b1b64374861aa33f07f405e919f0a41480e0599201840206d28ffc1870d2a13828cac6fb232947f606280c7003147ee8798372a3f31a0418851f78cd20bda8fac28f221e1b6c7cd51f389ee06728f8c1430cba12227e4c75f1f9147be732824318c947b62ac838c8d5b413c35651eba3d6091c1218e12a3d7302c1228c2ea3d314848f28797100140560459014a3cf13c427789f4a3cb050416fc65f05bd478e777866f1de5478625989da98ef064c0ca8c76a3bf47744c684eb1171477627484f71165476e0a984a6a22707e488946ab8cfe1aaa8ecc65d0ce9475e0a08143126d47560a091ca823b047408c81e8a3a7050c8e551d1806a01d28e7c1b520fe05e413a51cd801e004c03a51cb8e0207e425d9112a39313c41db51c78682208a8e2c36502f607a28e1c17b06594446888919d003143ee0bc80cf21f5460e0a49182a38306a408851bfa3363e028dec08b237716d4139514986964522877c1ff21dd46e60bd908ea36f11d432a51b58c6219522d0c20520fd167e2cf85370b411d4668c81ad19411d060688227051d1cf63a880e882b307f428380eb0e7a1d0439487fb02b21482814c031016d1d4e28384b1028640a429040df82d60d740f780df032e0374070872b0e92057a06fc7530e9e1d2439480df02bd46968d28181057946ce2b08650a363010c10c51878bf2461a8d7c1df05ed46967fa91a5057d46b62de8274a357066c0e0815ea3530b3460f51a785863f5431d84e0a34b18e427051a3806601c28d0d00d00e1467e1f187d18fa21fea8cec177025e06c28cbc4f303f2465a8c9c1492325466e08982bca333054c2525197896e465628e904f0d51464e285835d0cc20abc8c8c2dd0f2e1b528c7c43508f91aae37d86aaa31b0a3c10e82270601462e861828ea3131b8c147518781aa0a3a8c2c63120cd460e33082dca3030f040c284e2a2ff00cc038917d802a04ca324c649025a36023eac74d0fa945ee17c90350db21b6c8ba517987c60ebc2714079806e01e28bbc037016d142627b8508a2e7086c14582890dd245ca8bac21b051e45ce0ef82f4a2e3161402e83aaa0ef035483b516f8e761eea8b6c71f0f6545ae06a840aa2d30184108858904b5459e37386c2a2cb025c139513586ca44d28b1c033201a00628b0cf131a8e117c77d51018d1244028a1c1f3096e049c8a18be6a2bf11d41ca515d822604da8adc1130655456629c85410ca9455e886838ca2ab1f8c3fa8520a2a7089c15b8018a2a305dc0bc8658a08302bc820431382d60c4a8a7c17702f20062189c33d062545361039056a29705f40da47518e821d428a4c17b2101451e0bb812f036545162909143a1ae059a8a0c6d90dc21b0a89fc5cd227b1cec40d513b8e1a1a2c36151398cc61bca89bc5e707c544d6347832b0c6b18d43795133840644c63898380a25f080c83f512d8e3e1d9a895c7ab22531ff429047cb8f961d62893c05300e144962de8276a24713dc890c6fb0a3d447e371832c86271a04189511d8b6a09c288dc5650729446640487a4a22f1a240be9100a1bf437c30451158b860f62889c52121ae) (q (ReplayFast.packedGroup 6 0xf545dd511983fe1c2433f84e90682471c88c86a8a4cf143c28991e189764782524ca630a96498452e8a4924ce49ec904529385b60c02948c05100e949ee21b843b24ea2962933d26714c5419e08a8434949328f452482d714d1293e17082fa949328f493d8a4f20ce18c41658a48a4f70b4451e52758a26144493752738c5e4252937c115085d499e1228a44a4c3143c28984c694ab29548628a3ea49f014c1d3521f95de2ebc5b1920f8a96091490451ed8e1a43728dbc8d7236313a44684a218b4a154451048418a0e13cc3218841215619d28b6c469216140963859024a21b149407d840a9fff152c20585fd1ff30e1c5e6d16d0b212ee6124926e97630b847c482c0975b012410b4b8d8af62b7a5c4c65f23212dc63cd831096c30b3416b8bda96b314cc20d4b55862a41f23f8c44b0c42041441d881310321f5c3f884190286112c0c8869f2396140a59ec31505c20af2003c419000e0e7a58ac68909b92c463b2820e961b1a642e54b0580fe0282580c5710086085a57cc31505850ed603f83b495e715bc022839c876b16941da4adf85c208c2566c68b0d7d2b0e2b891b08ee31dc41074a9d85c20b02549c66b23b52a3e1a585a09507009c0108bcc85fb0d9c1b182fc94ef41541c64a73846e083a3b8c7710ecd29be01791ec94c320e433a42fd846a0bf2528c36506c6485a51cc73d14722bec1658a7a94731cf45288a6114712996317865494c30b2c9158a7694a315640178a5122ae2982523c10d148d29862ac802f06ce0d8c107823505fa29da528c2cb0ab200bc1b38363071a1eec3b6820f046a0bf457c4a478c4e106a51cca7308b62c3251ac5a70b992896381867506e620e63d6883894471c0c1b94a1d8a82193a50cc57924b9285626689788eff3e9410b473d855a1cf42ac855724f51cf63bf873d1432493c50a844908be282c5ce4a15943a0b5c1b28367142928861c690070b9128761b3836305fa00bc11a910c9433493c5418a0b1526111c537802f01b608dc8864a15a47e2cf2509c55b2529282e1b28367247d1dfe39e8a7b05ae0ab493d473d86ca0d9c8cd44d3a00a134a37cc5a71075036e54e928101b50d6603f84cd076d036e39e80db0df215341ac877f252e2bea3bfc35901b62b4c39e86f90a9a0f441e2820f162a2c043b486010b4a3fe21acc0db005e009c57d83d3148d042681085c881b7036c1e98a150df2153454e926702121cf410783590ed22b7c80292410b4e1694561927316e11cf637c8a9d046a09141238a3886b31be42b78109142a153410787650ed61da43b38fb50e72401438f926f0212036c50a86f90a9a290c1e28ae306b22bb2269c3b7014a13c47dd43599f76169493041098212299454e80db142a1be42a68af3048a083c3b58739078a2e345d8807f0142029406c80e1032228d49528a8e82130f4406dc4d3142a1be42a68a9d24ce0d6439e8061048e083c3b2876b0f7a1cc43dc904714162d54528929b0ade4a7c1cf806903ea050c38c80db021204343a687e723e11cf62698a150df2153454e836506ce0da439e820f143a08d4163822b045a483c5098a23002614f45128277071628643dd87b50b4e01f439d9005243d1cf62698a150df215343b587b907161dac39c8a9d14a2289494f80510142029406c8b610322468c53d44d3942a1be42a68a9d1442134c512920f046a2b6c1078769200a0f543bf44d38df22a749338b550ade282c04d854d06b2091c022820f0eca1dac3b487bd1f6a1cc4802839f073a01a40fa8143017a0f541e48b690efe2d645b0873d0b4a134c04183b69443285437c854d1442091c93a4a21942a1be42a68a9d1442083c11a82451473483c50d4a218df215347ff4a1d8df215345108a9d041e08d450e920f146928c69518764942b0084017801b059a28c450a8a2522be28e2518ca9d06ce0da40288b1104662c849498b3d0a6e14fc8db4a1394262c44525477f8df215345b490170b4e169494e46f994422a7437c8b1116691be65108a310df229845668b65208e1eec3b6877e959b0f4c37c4a6194424a442a983d717711be651086f917722b345304af1a496083a566ca2107a24a42530ca210df22ee4518802114c22c141074a6194421dac3dc904707a22d92412c07f07691be65108a61146200842a992a90df22e2403f88250eca1dac3b48fb50e7240141db80a50b9a13c45d648259442154c3bfc0210efd1be651092a914c2154c518802124e62b3437c877f95e2083a37cc07d0eca1dac3b48fb30e72401413280a10b9217342f280e10df21dfc41252a98b4e1694566927317114a9e2b78590a54b01448d152a39f6a0ed294dca25008a2d523e3c7c7076928865108a9d06ce0da440f824d25274a0453b82cb15f12856015802114292c962ae846f072928861b38a9d06d2207c126824f164a28827d3c5a525252c960108b252536155c1b38a9d06d2207c11a824d24ea2c82592cb2506ce2a741b4881f049e09345104b258dd60d9c54e8369103e09342bd8233001a3e9c0f081d3049e499c252855f03ca0f4c1ca80fd08d62cbc56b8a4b164a038444652a18d3e402294dc367153a0da440f824d0af608cc006929b002a2cf423a8136a5374a6c54e836706d2207c1268b20a5374a6c54e529f80fa01fc94ecabf24e62d62391c023071a1c8c034529b86ce) (ReplayFast.packedGroup 6 0x1db43e98a708fe32a2c04d81d503ba06c454284cd0a1e14444598989032a477453c86bb13191d6e107824514e11a6e2668a4689a701fc21b80470a8e169434d8a8508d229f4014838d0f621eec3da8fb50e76134a34dc5a5008e0d647da88130b4a151c80b8a708c4b18c4311c113058513f62368475086e011c288854d004e487c27e838d0f761cec3b6820f046a091411d824715ce2b94311896689fb14445ae8b5b07bb13344b340bf804e15343d887bb1f6a1f5c39d876d041e08d411d824709fa01fc05280a101b20f745a78b49099a02fa27ecb47058e13f2311c07f099a02845178aad01b242a205fc63f148e02fc27ecaa716522c0c27dc2e11f2502fe523807f076602941db80a10a6603640f780bd0836041c08580bf07bb065451790a9155902fe2828a0905b21e2c3ad404789f64aa45b380bf14c600a43f88437008e15641ee818b09fa2a342368b99071a48243d887d7148e2c4c7c98113166e0b844fb813289fb04941eed2a916ce156405f8a6300521fc421b838d017e13f45d78a8d25522d9c53180290f761cec1ee80a5159e01fc95144fd89f64aa45b380bf14c600a43f88437008e11b42398b99175e2e8c1c487b10f761edc3eb873b0fde029427e80090962105a27dc4fb175d17163188af889f71fc427d80470a2614442668b99209211b458982cb151913ee5c58baf017e298c4038acf00fa4aa45b380290fe210dc1c487bb0e760f7454684fb177615442d380a509e2402227dc0bf14c6201c567807d25522d9c01485110a2a16cc1e180a5001e005c80e43dd817e298c9548b670052064491d43b1a47645bc1c740bf8fe2011c4c38ba3175e11945cc83c9171613341e48b8b25522d9c02387f1130e2e8c2398a8d005a10dc1c487b10fae3ed4519814308ca2e640828a110a1e1414288841b0a66188c1d880bf076e020c1ee848b0fce27840fc874c87bb1fc421b8047130e2e8c2328b9925522d9c2398a8d005a2ebc1c487b10fae041420d87bb14660ec41cc800b0c4a14b42998a110a0a020c93d87b5200a1edc3f785c509fa13ec0f6869b07b917160fc85c507b90ec63f88437008e261c5d1846517324aa45b38473151a00b41c487b10fae041420d85331f6a0ec45bd4a3394662dee1e48b8a96a319c4418880494674aa45b380470fe2261c5d18473151a00b45d784651732041421b84cd082e1c943db8388930f2ebc3f88437008e144428a92bd0f621f5c4c38a3316a211b401b8b9909062dec958813296a312a495487f10a2614445a84a33930e12c495e87b70fde12a495487f1086e144c288818b09fa140c5198b51951a11e482482cb162528ce3f8804708da06b45cc8b51099a1a945c583cf1775261e95e87b10fae3ed43f88437008e28cc236803717322ef409981ad130e0f3c5c584cd082e10540048533076d2ef602387f108da2e6421b80ff02262ef24c3cbbb0dca1b742898b510d861a944c352bda5522d9c3f8843714dd28ce28884a925521fc423c8513008e18bc21a8015151a05745198fdb80623f6a954c3d30fe2011c2348b9908de2e8c23a8a8d02ba28cc9618b7b09062ebc28981d503ba298c0d88191118d1fc602387f116ce159496080470fe22d9c2b29099174605748588a328fe3011c9398b990fe211045d752a3900e2e2a1cec0490ae60e725decb130c4e10624fbcaaf006608e451947f18a1e144c26089d1257a2752060c4cd0d3e278a023c0c1008e0f4c5b340c1977a011c5b380c10fe227dc95183c517154a8e5d785130a2213345cc904925764b4458947f194c6143c28981d503ba1444260846308e22ebc5cc8a8d036206443f88b8b13f7133446447f18a1e144c2608471151a118c5cc8baf00c2201c1e58acf1776169c3f840c181822e2c02383c516cd03065318a33008e2d9c0ea81dd0a222ebc060909908c611c45cc8a8d036213340c888c881832e8c4fb815d099a2a3495d8b98808f2ef402384370181011e0178bbd05ae011a3f1d0ab0cf1011e5468bbd25a6188420692bf0aaa0e343db87ef0f621f5c1c28a110dca1b7428785130a0a144428a8645175e13342688b8b100e2b3c9518503031607b409a84770952011c20c89fb01fe1af42ea92a90265011e0a1865d082205843a287e30e52122c04080470e314a8e287851309764a8a969cbbd0a2614445cc9049059a2c4a95fcbbd0a26144495f8b9920922c4c4fb92cf25a30b3c54652cf88ce49d24fbcba30a1e144c28884b313ed4afe5de8555071a1ec43eb8621082a4b3c84c92bea59f10341c292cda4c211da965c05320a5030622f844701822a32964c5a5099a0ec284ac42f212a004429d8394a58f11a493952c58aca11bc90d52c38a26145492752c1a4362a3295fc50f0a2227bc95ec4af17454aee235927493eb118c85848d78a1e144446b89f309d627d2403c5110a2a121e04b85bf07850f7e31882c287bb121c24283df07ba201a95cc013016d030693a8b98817f02fc0608718a5370a9494d52b7862a0d4295ac5130a224122959c5130a2214541d283a70a7a004c1e152b1802e00540899053162614f452383c3099a2e2a957c315069d4ab617b82fea55700ec2388136a553003c1e152a3898e2e8a94fc5db08154a762ed861aa5371c1c2f181fb21cb43941b94827904e182a94ac70706d9439687287a8a4f7)))) (q (q (ReplayFast.packedGroup 6 0x1d642b8856f14aa011c3ac857115ce15bc280875b022600dc524902d0dca0774196919b05c22902524c0470ae215bc28085b5157a022c13a831514830b4c5504759808e15343ad8113256a2b9c51b86ed03ce29045348b9f006e0f3c5c88a49156608ec0998137035a10dc5db84cd0eb20a3c8de4759a56a2e7c37281dd15a20cb42d682c30c3a1d7c3ac87650fba083c001841a949300dc08986e503ba0b8455e8b6723352906520875b05c21b745248037166d29263ad8a370dba2924529803b166f466c08982ff1f3604ca55ec2e11f3215045c591bc94832dcc3ad81131686011c51b8b37157a29025a1c75b146e011c5248a53007604dc238866f14b92af608986e503ba00dc1e78133035a0cb4161861d07ae0b4c2a68b47168616b40178fc89483290401b8133035a0b4c55e4b378eb6044c0ea81dd0b6a46f41388273062a003c59b4b8b811609d418a803702261b740ea82e10702006410e82fa96f7022c1394b738dda079c1474b4f835a3df2573ca37169e0f545734b6b806e1b940ee81130c4a00640458b67a05a0cb25a7c75b0ac2487259dc47321312c4e236927495cf29245294ac580a24742560c2e1057d2ade017838a947b144428a808d07851d6e51b8a3d008e1d6c1e98a7c8eb71534017838b0f761db43ad4a9782c2431c1b74a01971e13345cd48e39402238a538cac5218a2a5a51bc0bf008e2c4c5388a91004e153455b8a37151a1dac3dc904715812ade2a68027156e083c3b587b907162b061e28b6a956f08ec59d89d1156129c65608ab714e12b76170822a8edf010c3b74ab7956e169c05f8ac1004e011c2a68b4f15ce4aec93a8add08da2bbc9508af6969f15340138b4f25662b825a7c5a70ade0f1456e8aef20120e2c220869f0f623fbc57b875f060e18943138ad4966f06d40994a01940213ac5014ab7817e201c5608ab69627009c023854d166e1eec1c58b12966f144405f85150b660f0c00b807b001e2b04013873b014a062c0998a70962702fc1e58add158302fc1e380bf100e1bb436e861b008e1f4c3b490050ed61ee4013854d166e2c4c5d983c521322b045d3844d07192cde3e98769200a1dac3dc80270a9a10dc403838d078a2b02589c50f0a22180480b85cb131e262c2d384e915952b065b58ac10b4e405a57cc11302651f4e01387d295cb0e348b780a4959f15c40218241042d2a362a6901894f31534107454996fa431455844d38b6a09d2209c71908261d7a05fc0bf09a62a2c5408549152a2a2c5468a79152a2a2c53e84590a22103423e89d294f3144c2888a78951b144c28884cd14f32a148248a75859a29d2531c5130a2a15c42b78a6b218a29fa2a4ca95008e15243378a888a9315243f88a850c4229e453f856f14c529e62898515074a15a4531c7cb07a2169454847f18a261444231909489a7134c05f87f114c64aec0238a4714f215243378b930c42011c5678a070ae22a32567c56f151b1f2c2d283d1174d29e6287851117562e7c26689e10a26144425789d894c7011c5c8866f170a291e23890989423144c28a85710ade2a9c8628b728fab1f541f140078a6614bc00347f1a4c21fc23e5c7cb06b1282628985150ae215bc4fbcaa3218a2d5a3f8c0bf008e1fc45b7866f16bd1fc605f84d3008e143c28a854b0fe227dc3378b31142215c45238a2d0482010c5044a4780660b3458592b5022611dc09b4a11808e281c55589d1145a28441248aea942301142b7854b0a1e1454504cfff01b21c8a503c5130a2a2aac8628b7693ef499c5d549d18066211612592908fe311642268baa8a03144c28a8ab3218a2dfa27ec5130a22419a269c0bf0a2614445db84d3172e41241668b0e89a702fc27e84d3081a4b32269c047176e11c426944fd976e011c84c84d38cde2e82208c03b0ac60e521ccc5130a2a15c42b78107955a43145bc40bf808e134c93987f1130e041c5cb8b63017e10ec27e40bf89a6011c3f8898713ee041c5b180290a9649cc5cb807f071a1ec47da87d707320edc52385ad161e2b2c3128315017d0e669398b970732144c4e8439988221c641cc8b79090613f684c8ba0873300fc2898515074d041e0838399088210e484c8b5e873349cc287851316ba11342608b92820f026c1ec89f700fe49cc08384cd16ba152c014838d0f761cec052818b032a13c45a486bb11ad042e2da85de820f27dc03f9273020e2d742a58029071a1eec39d84fd0149041e04d83d913ee07540ee8511020e042c0da8b43032a2342085c5110a2627b428a89eb0ac201fc35d8657004e14fc3188afd0d3604343ef800b007e0e648298b56820f145428889eb0a1e27bc04d83d90ac2170c4fb807f0c7e07540ee85050a9600a41c687b10f761edc7da87d70e761fbc1ac869b0a6616a420d8107021613f44688501013e06d434c86fb017a07f419886a70cae21143188a07039527de9398b81170e2d6c2a5802908820e343d887d713ee2e3c2b08a11148e2c0c31886570d7628240ca8b4694232e1c9398b8108822e3c5088a338a1e2752508cb8709d6194c504c09b03aa077435d81b5116127de04d9114930f159490d44fd8a2225e4287851109f91fc6939809b03aa07745458a8103622a14266850f0a2225e445984fd89ea2622269c047086e13f45458a8109a62a443f8846914fa152c014838d0f76) (q (ReplayFast.packedGroup 6 0x5f421384e0885300540a6842895c316bc2ad854295a315f41d44abd8dde1ba42898151094a2ac602b81e89553088417a4aa785a20b1c6944aa5826e06c2551c201018e07a2550c2a512a12a7e2b8821695372a6c16682cb1ac92a6e69382d71d192a6654c8ea505ae34aa54cc2cd05963612538cf21059a3a0a531c0db04762cd252cc0db047208dc50d4a5783ba076c526c6350585291e28a80cb03d129060fb8160947f161481b4a3da3b6054c23284a4900312bc40048c1824a04ac46042d9855e0b62515c5f10a8520ce3848832945302f42f183e4944f082c38a8526942f022c13a4a098db61b8c35e49fb82d60ce438081f309d614743fc87f50fee20c43cc90390cf605cc167819a93ef23bc033886c93db080c1bf481182da07cc0ce48018e0247623d6c8010f5a406a313cb91100e2b42146c50f0a22278446484f713c5055e38081f922aa47c2040c1d503ba16249308081258e055c1468a5d172628dc09081b10b1228dc5d081910a220f144fd8b84851b02042b2921d0b121d6c0408627070a0a340ae8a2e8c4f02fc0ab80810b122044241851303aa07744f688c70362048423a8a370c4e13341e28a5693db120c28785130a22276427589da9023055c04092c7000e162452c8a371022014401a89f7165920460ae8a2a8c4f144c2888483087227b20abc3d30103498404085891022152c0ab8a370eb62b9c5898a0924ce29745d38b93161600bc313904b0b46169451e8b849423120c9134a0d835a01e2504c58902ae1d6c5899261017e28dc0038f9305c22cc42898511165a293424183c913b22ca42668b328f6718bc21a41579022055c93092670f65281e02880708f67152c016838d0f661c7c3dd876d14122bac3008a07174d28260408591048a2baa503c3d50fa62972502c2cb161520b63188a9c902349845af8811105a057451349f7849601d2416c28d102349845af80bf0b1228dc3ad8a5316262d742418b630a2614444ec84cd07922d6a3f3c6310ca11d368db88d28a6313345ac8358800f001c9308aaa800f16240038aa30a621d340ae8a168a6328dc1e98a3e800f02fc25480810b12152c01787e7146e1d6c51f8007155249d42368530800f120c21d838d0f621ef43eb8007073e1d7c01f86210c4e2acc5b58a9a8fcf2ab401780bf0a96055c1c687b10f7a0484040850f0a2607540ee85110fce27644ed839f09d600fc02288c7142e06c405a80b300e11f9e05f85130a22120c554904905962a6a3a6c0bf0242144c0ea81dd155a19bc55985650e9a45b451f81b11552064424188c68e9b0f3455385130a221594556916d0a922aa2298cab30cde2aaa146c6f103ce0b5c16882cb0a622acc5a98b3f163a014412582e115be14fc1464531859614c49108aa316462bf4125856d85c20c02298d2670a61152624184cd13b114c616582d10dda079c5988aab169a2c2c12580510c620b8411582bf062a3eda0abc4372132055a280c7c30ed5055e21b815724e614045db84571741140622e84511755055e0ab8451088a2e4a0abcb97087e2e8205fc5310a0227dc05f8a29010216242b68549059a0b5c0ab8759153d15b6010854d1772281440845498a2614542a4453193ee02fc51480210b121d343ad85310fce11d42b6882d0f7628163b68a8c93ef144c28a8ae1218a2a623f3c5890dda1b743a680bf1452091c2988ae70c36144c28a87e7218a2df430089d68fcf162437686dd0c36095c558860112211d3693080bf14520574503456d8a2614544fb45318b121d6c2898515086e49d455e8531218a15b45ab844116f115b62c48a3714821d6c21b9275157a14542898531218a15b401b911a8adb14042218b788a6316243ad843724ea2af42988501087a291a298c5890eb610dc93a8abd146e290401b8531154611045564531886e446a05fd2c30b1202fc06c80f714822b843e9876b0e7228dc41e8b78817f143c28a840b2586153437686dd0b122b8430d83d507a20f1c5208b7916ae02fc01287d308b6455a146c2bf062a0a32268c1ad22ed0e661708f98810316242b485710ade020451492cb154a0e643ad89d1153d0e662b8856f010228a42b48aa50596055c5a38a9e8103091c2b8856f0732055c0408b370a52162416582cd146e1d6c2808a4109a2482450444d1806e457a1ccc56f0ae20e6454f448b802a0b021ccc08102ba15bc2b885690b121d6c1cc85011f260b845a143998cde02062b785710ad216240408501073228dc3ad8a41006e0b341698157022604cc0d68aa116890e662b7857101020b5c28041578a26145459340818ade15c45038a0d1412008c502856d0a5214c428985050a2a2cec5318b67086e11941c68399157a1ec408287d70832106c26684d11422201c0ad815709161f9c3a680410e3202045384b678ade15c4523d099140d28362c48a0d0ad22a842b7857105ae140423785650caa18c41658afe941b291c3ad4845806a2112502c5130a2a28348628a04968f092c0288ade96872a845524b378ade15c45a18b370a012d0e2278398966f10dc2b7857124e62af421c8398964f2bfc8628a9a957b144c28a8aa9218a2dd2514c5130a2a28a48628a169543144c28a83a4953f144c28a8b27218a2a7a52ac50f0a2223cc47a84eb113d29261668a9a9483144c28a8a548eb328dc02385130a2a) (ReplayFast.packedGroup 6 0x20464768297123a4cd411388ed01661b6c10383810662090c11b824501361b8c8fa8c2507922f6c99c8991131a1c140f984eb21c62042612c0b10db6081c1c092ed25b52f6e36d820707020d5406480b125b614dc37183c9184a4ce44c484f118c22fe42ae8fbf22f20c5c16b82cd25be2f6a99cd31d09c547d699a822711da02cc36d820707020d5405892db048608dc12288b511724bb4612c6db040e0e0496d85370dc60f246128fbf09c647745fc4c25862e061c8ee8c61184a157416691789d07081c36d92db01923efc8fa4227a66a101c476933512d6090c15092e512b63a0c965933b019214dc37786ed040202a405781a5069607a411393389d070a8497285f912a640b44af80b31d0622aa99dc8ab0e0a1b8c36d90ed228625527f1cfe3076d3a0e1a28e82a2f303dc6314e8396e61fdc81c87f50f9e026c37185e11d0620440e1816922f2256299cc5cf221d4cde015820e844f1bbc376814b238a07a48878177044e006299ad2f512d54cce25e90dca16f10748ff41bb8596309a0b3c67b106e1d2c0b1c1670376058a096c12d216d4cc663c860118f546ae0f784f716e6067c3fc87f701c21d2481c91aaa65f07040cd521fa0fa0f627dfc6e30dda1b6c3748fbf1eed067e27b8b732076067a472c8e511ee21d414a8928a0cf487c47b906710e9142637d8508a65b0ea40688288a2971c8402e914aa6573f9420585f904e54ca62b980490ee6085a993c17f0cb12a7e7d28a9ea64b101c263532380922a7a886c6ef0dda17e4041910d20194c3e044930ea6433f3c17b51a19fca00c49878fe50dde1bb401887f323414bee02784a6a5e3049445046ab83f21aaa976c0c906ea4a4497d472180ba08ba0baca27081504a641c836e82030334976408383b24bc414440638c8a1bdc05e850d03ea19d441b882f0e961e840e5920d100605840b283e30202020c33f81250252018c0ba8720a63b061c0be8354a60f0c5c161504583f212ec32f81410e024c7255ecabd260e411298fc41d08ed4c7629087f926131d243c88831263941162fc86ef0dda0eb4822801326114c765968161059e19d255ec5f915794c1e2fc86ef0dda1254568801301a24c1a8c9d19313094c6e32f87450e961e3441b82dd055e25341a4899326331bdc3228674a62f12ec4c75315a39a09ca989c051009e0bda988c70103f212ec29052b9801a4ae2987c1a5016d2396472829705462182407c037101d4c36906882ea617049480b530980b64c1e887900b05114c1635e896c957b2b441d2801301a22af4887831b05114c0620388688f8715cc024829d03ea4c023b9c7730f862052981c4a9144d4bee03a86ef0dda004c80692fb23e1239642d829d11c94c0610b87730f86212c40a52ff83fe44aa97ec3ed00ba0ea297dc31b221d4be610d82fe95432a8443452f78bf24b6297ac8ed054621a2391c0450e454bce20384c8a0e341c447652f18636024c88752ef863609d2970c1f725c14b6696c8868a5db022c14452eb824a4ba686c8520a5cf0d2416152e5a5ca0a6c15088e4a5cb23ac14b891aa5c705840e08196a5c312ec89552df8dde1bb40d68fbca5434a8496ec1df01f94306860902b0f5d44ae384912b0f5d4b6e1039034a5b30a7448e52d78c8a25fa407c1ad101d4b5600b80b6a5a7247414d8950a5a34b4414e829b10cd4b4648d82a510c14b2e0598356a5830a9443b52bf823a10d295ec12501bd1f8e3f18520a567054c958c21b05e94aa609588b0a5471ce458252a18a7214dc377916d01fa291c06485faa517038443440a78cbe19e2051c0a70002028a93dc053210d487e90f88670542216a90fc2a3054a23aa909d0ab0a4147ce1c79007173147c60648288a3cf19144af51db868223e23fdc7fb101618128dbc299125146664a8834112d9465e14185faa31b46341a08333129d46364a0833b12bd45b60e681d901f9457e08b82c0a2af08040d7515580a60ea28a5c5f915a145165e6838aa2470ff42fd511587da2b42884c4370ca543de300896aa1a715c42c850c787da3f9a854c20101f9425647c889f068623aa245c2e109162b7a838c2a112a11c6e01880510e35419e14f895ca0a720bc33a504b812609ca816c6e30db61b0a812c91d20370a5c4b550198a7614dc1708adf002a0b1280bc4b3251540260fc91448ea707e43a94fff81a246321b8c1fb06e13f262db90709f3f00a41c548418dee21025dcc54717711aae27486aa9e4315649044e8383e647ca6eec6fb232d359638390f69a4f07ec884464989f21922284c33b0a112d1e2298b4695c315d45704a578236295a408c4eb1021055e2578156977b009c1074bbb8a96434a5d7c36520492e8e014838c973315447dd4b9189d6479a55bc559156d2e3e1278b3495871c4c81a4aa9829e2aa251ec66b14792a360108a8c848309045614b8b8aca45b2541c02f15052dd6102914a96e707cc89147ff86c61ffa3d7c7090f5d2dae2369212955f14447cf4007800e2aba5b3c54b208d2d6e30088f696b301f46ee4b5388aa0e325a3c55507192d160888138968700cc09b4b3f8066457a59bc66b23312cd62ae90ae966715d42bb86f2908312d44204b2d8cbe0b723e8c08b010e3eda28fc51f0fa20f92594c41d164f05f42704b23806a01c2213c68d084d2c4e02d83a695cf075c0e781b0884f))) (q (ReplayFast.packedGroup 6 0x37496d8227007e036411a85e1168e0954108895103ee0d6c14d870701ee24746158283043618044988f27167233046ed865f0f1a1e443e987a3100a1d941b785ab06163ecc1334c2b8a7215147778cbf177a009c3b2876b1f661ce45ac8b051bb23b441419164968f1b6c06e92db044e00fc03086e90b12093c4a881f70e0e212c4b287c31262475428fc40712d100fe01f896a88034be412b403f81ba036411382350dc61b6c5a38401254207ac103820104122544456896905361c1c48e85f9007e450c4b190ed12da0d0c5b9902b06dd00fe2a291f512c21b8c36d85e10042083c3b587310e7201a4002803f008201140508ad10a3e333c27b85652609301e264841d098d2d1e06e80d9044e08d42a285370db64b6c12e82530b1215742af821125fa254414d8707123a086c4988b4723ea30aa5a3c021041e1dac39887b900d201147e28eb3168e3b22602c95b17ab0a6c4934b118902131a320c18702fe10ca200c22701ba1904126855f0aba14e429b8b110bf62474200829b14612c4606e80d9044e08d42a285f916222f5437186db23ea310435e8c4717fb1a7c4b64bd580421dbc107876b0e621ee4034803f008a2b448238daa96232c448fa8c4496231dbc8fa8db08ee31dc45d646418a7214dc3208279224528c64a887d592d21de617c90451261190612b80d9046a14e429b9123079214dc97e82110a8a0a0c32086010ef23014627881d1f661d94107802f07a6310a3bcc021041e1d943b58fb30e6201a40228de5103a3d22320c3c90a8a1f545fe8c4918ca31442d6856f103a3ecc3bc87650ec6083c0178c450aca190463447d58042083c3b2876b1f661cc403480451bce20747a5472780422a3402287268c0b12ec38081651f9a19d206ec2270c0a03744b547c382a60bd20a2d1e51265037655080dd028a094497b81758706102a0a2d2f70a8a08d406e855f1506083c3b487850aba2a841b585390a6e17ec13c8a09054e051407091f512da19146234145a3ea25b43228cd681bb2a8411a85390a8a05147f287c30c0618043ea8027177a1d943b587691f663ed439c878501ba0f6c2fc83e9076a09cc5188dea81bb0dac11a85390a6e1bbc37685e10bf6102c13c905b0706082c153824b01ba020c0ba900d095201c401a856707b218fc1d7867b106e1e841f18960946301f45ac829d01411f563008fe5046a14ec29c854516220f6c2fc83e904e6337464680850faa159401a8cf100e20054028825505f20b041668cac8fab169451887d49623431c66c82350a72151429b86ef0dda17ec205827920b60e0c105824b190a020c0248573201a085c0388fa500362c423e1caa1028a14dc5ea8061046a21a496c85f922aa102c7a78383049636ec37f87c297ab2f543e987651f4a2a840a2853910d24b6414e85f9180e00d4038804d00a20a24995905b221a05d2603c53722aa08d42a2840b070647d41258f1f264636c25eacaa1046a14ec2a292d90bf2102c1c191f505f233542b28cae828b2a8412e825705f205143018601042224c496c8fc50bf212a40ba41459542097460385650a8a08d45ea820f0eca095c10882f90a7632bc2f0886912624b6414e80e10bf22ff40a28960995f33cc16682d7195e3e649984c07a5ee151411a8bd5041e1dac3dc82570a7214dc2fd82830716301a669c035140d1f561078bbd005e334a3bfc77f0ec909865a18147802a01c20a2cfb3004e083c3b5873906be143440e807d04c248ec5ed816b03de02f43ea8145028e1c625eac021004e2f52603cde119aa31140708bda90d7254c152886a8c0b089c8c991a10c0a25aa5fecc0705062ff28d0c6db23423f948649028a5db0abc4324605a5b20f4c30286010c061b6c37185e10bf2102c1c1820b0a4e0be425492ed0aba1af4031c96110d224c44b6835f0cbe050403152ed8952095c2b382110c7e19ec417878d1e4f4794498460587920f4c96c86db0dc617842fc840b0706082c29382f909521bfc79385890aba181435e8821106219e433d865f0c8a24fa793c6ff04f208d42a2825704220a0c8fa89311f8a31146f08f2715194b7e37186db06961b0a8fac02f252d171e2e387689f63204c40d8fb30eda3ec41074f278eca1dac7d987b9103a2adc7934bad8ae62eb28c9caa112d545e649782a510c5089e99a82271d0625ac4768245040e4a8420389690e0a018425d81f92012148416b87f9106219ea871cd7705963a5a80cc11b260d3efe3c18767041d3a8e0f8834310453a0e838896a8fd31fa43d24d83823a10ca630d2e511ed2f6e0138bdb24f1309601380a317b71cd410748119d460b2c6c14227a66a101c113933511da090c122881117b6309406486db040e0e041a692db0dde1b8c37680b121da25f45a292ed18c12f6e99a8bdb184b14e429b912297b720444c7933511da089c4c986fb1d0622dc1218237048a30945ed4e838db6081c1c085390a6e1bbc2f08f9b015202bc0d2894d1d061a042fd8a4702963e848c9893c96c32d845f682cb1851204611386db266a081c1c08811069a23b414b82430dc643b47df88a5124e248438291429f7f204437186db21da4cd405880ab044e081c1c08349069a4b6c4768243048a1bbc37680c9221e2d1480c92ed0dc61b6c35e855d037706ec5f44c618dc61b6c1e986bd0aba3184621845b17d1) (q (ReplayFast.packedGroup 6 0x1a62408a3103f21c140a281bf046a17e413c85e106be0364498814118c2475432f84bb1f8a4ba402187f9003e20c40348679153e1cb2153c705054e24bc632878123aa029c7d28b0086bf07e4382850710d645e432f91d509760d7c0a08caf18c24ba43fc87f52652010c00f88310f9e200c51483e100d2029c33a861f0b521cb42c6858b0ebd28c60fc8705028a06fc2f985f7007e1ba410d895125c2150c518907112c928c60a982f705721f9619989428f0f18ec2a14731857a18f20a2c9690e0a1f942fc81bf101a0dac11a82790bc228c406c82a70f0e1cc4020d1e103f2475c88992e9003e01a4020804500860512518c7e523c206fc40686db208a1c140fc91d725d214843fc8831126e19748ec867905aa1804759480d85f245ec10d880c8fcb25a46ec86e9037e1f9436d836b0bf228c425d86ff03f214843fa87cf21b145a663091d522d2029a86cd04510c628a44994dd992d2120413c81bf046a4ca437f86e90fca3762518ca3125b51f9617c92b28913090c5b041498cc2052437186e90fca1e44244416583f212ec7e281650ff141c67e287f9106212ec0a191d905aa4ba2425c4b703f2049c86c8be6837f17bc0df896a8ef3091477141bf837e41c20abc4b70286055c8ec844b25d11d2e2a9820e8cf7107c26441678256059a0dfc67b0db64b6c01f93050e9625a498d85f912c2143447685ef12d61b6c180858f0dfe06fc98390dd12ca1de445641bf8db6178425484bd12ca19744258679037e07b44178803115a3e6c82c89430d0225b298dc24311d91d2e01f867b20ea17dc36d820707021d2c2f7896b260a4b6c0fc870511da0c042c784bb1f8a1fe441886790cba259420f8a92a60f3f4c20f9074a60b17bc4b588ed12c6090c095858f0dfe12e40b3c64702cd460e7d084a48d93091436444898912460c20682ad0c791b2611b8db88cf717bc99a46778cf61b2433b52f7883e11da97ac91d053221a2876d0ed10e54b9606b81e88a3319143808518a0a7197c82949138c8e19144894f499e9223d296bc64725ad146695485189e4f3c9c44f52a98ff21fdc41888090cea1b3c83d52a190da0a544774f1f9e3e23e2947c08f04e5483682288a6a3d3075c25351b78256228a8d5c83110122af63228abca297131c8a584c8a34309cc04780fc97f7091411b8bfaa2cb118c253429391da2544149891c8ef307b4425403f8ef2102401f514b883a2a4a895c64d141144a60fc8ddd9082190c3678ddc8ef321a43bc803f0bde44a248fc9530532247a894c95105322472886c92b0532257a875d0ed21d64b844a850ed92b60a6449350eb86822542829d20d20a5431e94486749e970c5413847799e961de401f8595080a17642f686e9218e0be45548ad1112212ec13184c709920e4451e8566a18f224443fd04510fd067e092819e9f8b12ec38085208ef31de47a54b898dee25c44a5893b0a1a1a04157814117111de601f86db080a25a47e288ad04061de481a4fc5807e10144b486e30db63f144b690ed12c63f3627a81f50e02066407091429f8b04941a291aa8333049425d870103324ba2430cfc51f9a219c14988609f9b216c7e2d28f053e0a5448d4f4f82a60bda7a5c8ed10d200fc2f782951239067e1a2819e9e9321cc14a89269e4f214c14a88a49e3f21dc14a892a8d5b1c0432284f716e60d1435641018202443a46ac12502562352777c125255105960a087491062059412480a69da3263c822893c9d6712ec0fc90450a42218c3fb88091bd6229c7cd9059125a24fc32286810d4d37ae0fc85210fee40e409292e9201207046f3c0e1032d379610d82549bc324d4822897a807f00fc4b54abd8d4e1b3c33a474ba2962af2113c93d116e050498d81ed044d00fe3a5803f25e9089e0928160807f101c3a5803f0b86178447689690b1e12ec1134db18c8a2642646c8ed052e24723a5cdb10e96323401f855b0db617846f0838304160be496c85f90a4e12a42ee80629bc301846f0896923aa24c26f0c2f904aa086c96c4ddb90e60a744934db1880e323436d87d525b51d2e6468ddb1b6200fc2ad82570422097417c905b04161b6c2f0886925b224c479381f50bf205043ca85270e9612a40b08063024a0d344564c27859a309a6edc03f0ab6095c1088c8d04ba0be437f89691bb331844984db1807e323410383d525413236646896a844f07e41134c8d9542101c6464aa5802e05e45524c8d9542323401f895101ee17744b4870700c212ec80492e11b62048419881b7115936ee0a091129b6307c44b684bb068644aa6d5c4bd0a4d3236646896a833307040cc4cf183ae0bda66ec14116593236646907099b31c2487587ae999f1c04630c1f918c132be3828520991b310c01f855b190b095c10d82ff04b931964ad81f912b624bc38291e898c3479425d912898a34b4443a8c4fa36e2572624cc6125ca2574149892898874b4c4b54c2b82a208ca5a3c08303d12ce6017838c900b04440aa47fb88e61312185c0b10295099e18f81e8844f1c143fd8520828b14843fc87f50f221f3c1f28144807f00fc4b540dd823607a201fc03f01ba089c133824b100a0a6c48e91f1080e25a429b85f922aa1ba403091cb23aa050c498830b12c9201611382671462101c06e45ab9f9a0592185c24b1526054c17b811f1f9e09a432c42678db6) (ReplayFast.packedGroup 6 0x41644c992d70dee04ac20388e510ea0be40fa86cd127901a60a48069044f10141f0804102bf313c203887480d30f8401f822700d225ac2f485eb0c222824325854280d3089c0a4820b07c21b6c39688ad0292416c1c1867b05f2101c1b0812503da17ac2f685e9008200fc374815f0dee405c4b2806921590d8609285eb0bda17a4020803f0c8a057e0f68331125625d449f887706c21434061814107ca05b439587290e921d3c6f3815e8cf707b40a48041080e3c7c3ab86f7261617ac2f680410dd219ec034886f11e20a5449147578c8a3c7a396c8b7132607b437b8645024a405c6d589848337066c3ab907a844f052420282268d9b050432f90c68cf717ac2f4803f0a85089e0a4905b07060f84020897d0972089c20388e4844f0be41134149829210241f0896a86670cfc19988a88a030ca4825832a89cb060c13944618dc61b6c4a54427a61a47621f2c543131a4c7421141bf8cf612920a4c14910d1055e0fc8fc5215613920a4c041037e109c87681f910c208d41f0803f0bc2313c2f6891f017a3f143fc87f510621f3c1f281570292139414c892e884f21a40df815705fd05260fc8fc50ff212ec3808917215a31840a4932882af010487683e1189e00fc366842702ae1184856910d0bb61cb2230c04121d5055e02083e1189e17b401f85e10a02055c198878682af01041f08c4f0bda12ec38081f90dc617847e287f90fea1f8441887cf0a02200c14c80bb12aa254c095864702ae467c1f28957075e0e5c5499103081a2524230480392320ccc48d450183f23f143fa87cf0ff220c425d870125c2246c4aa8953017604ac323815707ca402433b8a8d0a0248a23c3c6e302f60cac15c90ac8d9b12ec3808deb0a330cfc4a8442791560a6445241eb8672037a0dfc969037e109c0f544e589761c048b441eb8db60df419890350406073438083e1007e12ec40185e90bd607ac4298543024a1b345f341eb87c21b6c81a81eb039a080c1be8331100617ac2f685e90976073c380803f0dc61784374851910b637ac1a488af1152467c7e29045075e1fd4453879905e60ab43c3817309ca22ca42dcdeb1171146619887010dc6178434c8939115e467c28c83af26724772401c4bb0e0221d46f588b68d9b13ac4014427837e216c36d90c906623e6c82c87010dc61b3421382f91259109e32284bb03f2010401f88e50bd217ac21388650a861a048ca84e910e205f421144278082239401f90ad0c8a12ec0fc8fc50a321fe4274883110022c0414a88f3084e23c2580c925084e248a4fbc1cd0701216e020885b1e4e0be4906485b897607e438081bf16021b344fb82f910b60cc46f5886890b70f8442d8ed093ef010401f86e30db623942f485eb0a86192c4a5c5db0d79216e37185db20b91b360208f1f05f2141e822893e837f1b6c0df8203206a43241988f9b20b20f8402085e10a0e263c4938f49132217b41b082f91711141e380850705f227dc8948f1e837f06fc09a858d1dde132469b41bf837e163625c84bb12f506fe42d82f900821b8c2c68873124e22d449d81f501760d8409281bf02821b3437b816113221d143c68729165a05a40b582ad12960d24195458d8e022c6c45888a703f2163258dcde11f9a21fa4fbd2a11241216e0208f4909763c9c09281f30e023f1480487f913ee20c47e686470cee092442d49398dee07cc580486b87522a4a425d0d70a391cb637186db0c961af21f0c72d00820f8429f85fd0a82448a1f0c04107c221ac49b8041208a212c6024937922e0a6c49743e187c2212e203872c87c31b6c435803f10960f8482c8f9b0ca20afc36d8f9b20b201042f086ff16361bfc36d872d040e0e047cd905906621b8c496c4bb03f2148482287f9127e24b441886451652200449b492d927e24b449c86450d0213a48ca43e190d60f844b44eb3806e04ca6d8c5af0bbd0f86906893109761bfc1f0484b8db61cb41038381066221ac020803f0bc2212c82c8f9b0c9e0afc37f85071637249c4a5893b132236c41b082af0d02050432f8b1b2321141e25d81f90a0e25fc2c6893e8a0f141c3229129126a414c4a3484b8dfe21ac0df84bb03f2212c458858d114d212e36d872d040e0e0437f8331109637820dfc97b116a24ec25c81be8b1b050432f858c9bb316e45bd4c8da15619da632c6e30db61b02580c34516012f9e0f6851d0ff21fdc3a49039265e0582580c4f70c8a2b3e954851c954315d42cc486b90d601049694a9f8aea165a435c72d00821b6c4358c8c94630a6c4524a2b92420a6c4aa486b85f24b6a425c1f9024a212c27a8be7038242d2401c42310e11e062fa8a2a8e5b010496c4069897a01a2020c0410bde25aa2c5c1530b162a4a33acd790c0235da031c965095a258a020c041080e018a30fc4b912c506fe0a0865f03da1632031caa100824c0c02081bf0bf21784550896110d2203482d850d12620cc40a0806320b20d2445692bd12850a9e0fb82a68b53191480b41499062052431f91d88b1b04ac32390c68b1718ec17b43e1828207e4975435f8e660292020c04112d10a9e092833f152d051610d825680d3107c251849f02a20ea2020c06923c207e465787f9106228c48eb8705028a444c0df82350bf209e42f0835f01b20104153872d25fe3e941f08c61159e029a1f0c1f920e224da1afd04522f1))))) (q (q (q (ReplayFast.packedGroup 6 0x165a7e2c5390a823f129b3d3550b3d4d962bd8252a6c7384470a869f1c2d2c7e5578689163e1af29b0d171051e17e46304fc58d0e3f129afc019218601441474da1846e36824cfc99f12194d7629b83948f6711fc3d984788e6b1cd491d535ba3f603a29acc53f0ca94d5e2ae85970a7e48ba50ec561143a177a9aac25326a715ec2cb53518a7e165a997c86d12aa0a944be52e38fda140a6c9d32f25c6364a9a7c53f12454c8e9918e2f1cc6117c68c534d88b638aa481c9cb1116275c4da89030b1e4a6a9a5c5370a7a177a99dd33b1c25267e482885d133e23f24ccce2f1c9e112468c42dd8f4e1e8c3c8879913320b729a4c6e30dae186a990c153166e3f4c3909320a68f164c2ca9036908f0204023436d8e0e211c1b65345849a167a9a1c2430e954d062d2924093fb06440ca8d0c93931c1437d89c891bf27f450184f111bd2d4e00f8b529f3f15447cf51978b72465a8cac5c3232921560fa8854938f1bfc4e3458b8cd6162a885c5e7221510a63318428a5f71a2488147c38cd61f0a390c5850e4146e61a591b8995f014c97d4827904e32ba96cc60f25b14cfe029804f267b129c263533b8476362299ac57d0a854cc6008801500e94cbe6c9845308aa347a995c849217a115421d8d72a653396411d8d90a64f15f41f991548fdb1fb43da5323a646347c22c8d0ea647117422d8e34a6371bfc80b530d819203f2985c57f0459429e7078ee3049230b25fdc705214e18225f7cbfb17dd465e2bf9196a6132544419896897ef316c11d8bf6a60f4c0c8f7530591ce475447a5303848e3072935c57d07da17ea414c82921e9448e22c838ca227444c4dd48299052448a042c08524d54bf621f84511ec535be22b844f087a35ba886d10d12b9368e11c8da297f7090c5fd52f58a9a3dd2617d2fd25ea30ba97ec2470472368279fc54d0aa6156479f52f584762fc2975c5570ab238d2971ce5d08be345a6c9ce351c5a115c6874bef9b262fbc60d4d93848e08e46c94da782ba34625f7c24704762fba5f9cda7187208ec5f94da78472091c6d352dd982e08e46c852d98aea400a95eca93098d4ace60b82471cb14aa661682391b3912de25b89b4a54312ec48444b5920612d448452898506247a8eec43b08a6315a4e2c63b138947660158be0a38f15645ed519f8aae2f6a89fc5a700fa44fc05051958aa24132199c33312a1230e0fb88c2904f1c1441351658992459426350df8e0a07e486f48c383f2230a41cc70310720dca886d10d116d360e37786ed1b0546466b784471ab1460e64f8e591b9a15345ed517b8e0e0dca8bcc9971c5945a625291e0a2471c1c30451138e0a437a877c4bb137540ae0ff87090a4240ac877510f905243d2886c33512990c2e055830a89cb42cc272908ea1db12ec4b44feb89921084263431396e63fac18949c38952270a875c5610fcd200638084af242620023cfc01503111b561ae865f055e1b543cb879f21b32cb44ccc1c10621225e44b82a5133141ee32184b509e64652827d04f20f520e641c8676a1af3f9412b4b719f9e2a4a10cc049043116ae0a185ab23b11b466f5825c854f12cc15341eb824a0504157816b03d633743688b710f1d270e8c191e083370d140cd49a584ba0b9c12b499f8c8a1bdc0fd91c7107247624cac89d04ad220e4ca8883138521560fb81ed10a9225e4cc82991349220e14c899e90f3220c44b829b10f139ae69882cb1cd522260ff852090fb21f444450cd8dde1bb445290cd046542d60898eb28fc71c0432e84af0fc5271608f84329347248c253499993920a744cc49978ab247d244ec03100e10e8e1d1805e913707b409292e290fb21f414d889c910b183c5a7487b9136221443d489b91360a7414c89c49137265c15289a2910b221414d889a934312ec25989a0a157045423b50719f9e189423c5053986a0384663474b804e1d2a06ec6ef0dda045c06e4e9d9afa0b2c74e504b83064c9a805c2f304960bda7e6c4c904c518160fc86049f8b195435e49f9897612cc4fc4f4985c2095a4e3c7010e06271a793c2cd1a593c7e063805e9d2f15bc5dc46758cea0b2c74b472f80421cba452c05911493a5e74b86011d3137ae7c582569bcf2cdc8f04de18aba2a7a6d5c55f153d31862be83a4989f073c96e4b478a6e2d1a602c013001a08840a5805e97ab05440a988a4837f1ba40df8780918707b446142a782860a9a5c4c9bb17aa27925a7c55b153d2d1e29c85fa96370cfc46748a58dde1b8c37686db11492c067e483d8959f022404381e892af1bbc3768283050a2d1a49fc6ef0dda1cb4947900a925b046c18b82bc9247015c1d4491f8b7209ca459c115169d22be07e80c9189122a604981e8914b424c119485b897624e2429c47908fe18bc32847e188ee1e1e08a81328eaf107c263467f824a07b437b86450d99072e0b681ca833719fc278816d03351d3e3228701159d1cb62dc82708e57004c068910e8e5319740a192890cf106fe0df84a68cf7050432f93088bd313d45f344278d76195a1f0c3510369089e3d087aa82bf15f497e414983fa1482034c24317ed01060a4806900821b6c99990dd02be089a1b0d2f512a1057e25485e107c2416436d8f9b080a26144c9894d0a16197437b8645084d01060a48069080a0f84020836102bd0f9629f85410bf50d864be84b90706) (ReplayFast.packedGroup 6 0xda41b29271245a170c1c283d890530d941b382d7059a2a1c8cd8b089047144c89c48158a7e14ec2ce4805886e04d49914803854a20a23efc1530cd63fc43e0c2f704360c12212c181084a137a369c111026d06f61278885051d03b6019939481cf039c0de80ec8cf31bfc3d387a91062202c36986788f7f11442278d1e8f4b02f4905479d8d161c34547834b0f2f0f5436147938e260df23c4c68b20b91dfe2c28b368efb4d2c80147618d661bca19dc5370a7e195a005c33b00151d76137808f11511c6e11c8c0a8dfb20140f4409fa2de027a36acd251d160b2c6af46a99d723b5c2248d368d4f14f429c85988bcf14f429c8596835f453c0d7439ba15a186a184c0e101410b162a981090e950ad63a5802705334a8c3b5429396422b6c1b48363056a0a6414942b587362b6c353829b06ca0da418482710a820d9c1378017058a2bec2f38b690b46036c37786df16ca186c2b892410a8e24f44a682b510250a661b28adb061248b41cd86a705320da4138854106ce09bc00b82c515f607940e9825101fa219415788628d4f0d8c1848367125e0d944a0836904e215041378017058a1aa21cdc36906120d9c48b836504e215041378017058a2bec15789188613179c56d8abf07360c245a0836706d2245c1b289190d4e1aa61578afa8d4f1b9c1b286df06c6282c35e835086130da41b2891906c6246c37386df06620cdc184892b15f6282c35f45e795b60d941b483630bce49141cd88028ce7005c314c00f026517fe2bc8a128bcf2d045288b6d0bce0b5c53d45e786ca0d9c8cd92828a530f9c93d439b81b609ec55f431182222d0a187c9fd18d6064c64a426580fa1c620b7c47d0981041e24188148207040c08383d316c5043628985151f85041e0838a2f0ab205bc8fa41078ab200bc0838265252d041e2ac802f0206143c28a83c901ee102c30a8b870bfa2bbc5d985a50b92206c3b6820f14e608d438d8aac8207297c0818a2f06222d8c0838559004e0434132823507360364294830f0b36156c2ae8bb3176e41b43dd82d7059a1cec5458b0f014600cc089901c861f043418782648a53036452f85fd0a5218545d94529a0da28843dd8b870e76201c93c8aca8737143c28a840b0bfa2d8c52f861517660f6483688070f6a2b2c8028ec28623040c517810d046a00d4188840915de01cc11b805115590c4608682650abe08d42cd830f8af62bbc11b8aac821b04345b1830f078a2e1a187c10d16c60c3c2a983d117650c3e52f810d16c6009c107876b0ed21ce4802807f0a1e145405080d907a2102c7d38bb2838b093c562410d94be009c2ac820f0ed61ee41c681078a1e10dc0838bb724e62e5c21d84c91741041e229845f088e2e8454592cf172d040e52f80270a2614440838103176e155c0868b87100e2b2c03e816f041e1d943b587b9078a2d8c1c68719086e111c07f842f172d04360818bb70aae297c086816f84862bba086c07f004e083c3b5873901420384577410394be009c577824301c204345bc8727008e15740b78b8700fe265c5b180a1020e1ccc38c8103243a2a2a0b7c80715962f6c2ac855316c60f2c5d9410d8486041c01385130a2a4314556810d170e201c565827b02dd0436121810d132e2d8a086c07f0a2a144c8628aad01c2090c0838027258e2e5c05087330e723ecc38c876b271a040c0869343159628dc5878bb30b6a15e4318939e820f144c28a8043008a041a081c10502060712132c047048a2bba0e2cb0f256a2e5a0e1c6ed0dba0f4430d41738dfa208c3d391ab0f4905c6310841a82df01f40b7852b0a523ea4132416f841e012c3b2852f1f660992025c77f041d002e157865f0d021bdc32290d90f1220bc41f82d9263219cc35486a7005611442a393af0f3a05cc188830f038607040e2816f02e2169c59686d50f261e5c2ff856b225a091c11d84b300161f043df872500961d82005c00b0fbe1d74025c4170c51002e3be800b04ca012c2f3839aa25b00ac896820ea75f0abc3c88cdca75b1c4c30d50d98f1a1e6486c53ab8692423a2fbc3690bee1bca7e1c579074906160c28fc2811b00c404653a9840e0dea9d3c55d0b2d4e9623784c8a74718b43178b26a743061c34a832aa73f15942a14fc383020062053c0a71f863372346c68d0d22150a9cec5ed153d449e01a9126a73700ec2358394a73300cc893539780720e523e2c7c507150fd61fa8922a16b169c87e49cd835a42d2285c50d0a162732046c08d00314e5608a8018a7271ef491453918e1e0df29c7c5a5076d29ce2ac8a72a71b01f45ed827b0a56099266cc1ff19b1161602e85849eff3dfc1194d2585ae0b3469245858b0a0ea2994c6c926514e2e322896ca713199c25253878842430a8d6c31d23594e162f78fc726f74dec14553838a7a14e42ce53818c6a0afa9bfc013019a08c47e346378c6e18cc379537d8cc61bcc31b84a6a6f7033413a4fbfa10e15e4491805d1f8d0aa67df82a8a6f315ec11853778c5a18ac3795375849a42ba9b9c68b065d41ce097813121852cc60619072965f2cc459781e8a6e3156c2cb46098bc618229b7c1fb23f603aa8bdc2a522f5052638281488da71b4c3054a63840206c2181c3670606298a7f9cff31ce14db624d805b0755220e72e8e63089a38d243cc88310f131861d28c6126d7160437953699666)) (q (ReplayFast.packedGroup 6 0x13f423b4f2785ae3c9a9e2c2d718f54f0e2e985d90a854f061b187130c6d4efe12a80768cc7198c0a684a0a77b15743f34d2185ae34829ddc9fd05fd4ee664882cd194d4ede70b82cd1be14ed66ba8f7b1ab105b6278816ca35346a460443ad93fa0eb27d6d2591f6a3eb29d9c59704ad4ec668f82cd1a1141a63229068884f15842134ab18ab6177a02dc05b15614ebe8b181b0a73f453c0d8507b812e16fc1394ea38422424c2bd88468fd3034c00c44d583fa41ea0b6c16d09aa1fa4751429981c2008414c9342a72b11b49184663893e2cdc33182c08eef1ddc5ac538d8af615e402f80189e3f3c7c00c536b8076045423581368ee71dcc10c457d8afa4daa9b9c69f0b954dbe80885cb1e521a7c7924a77813e0e3225cc1db14ed059e25c816682cb1c040b2516f889e45ba34dc4410d353eae2f28faa94e700a41c4471b846e1c6a4abc02f14e50a9e38182a6927f255c49f486b883e21aa92dc17f24b53f7e0178fde91131c24444533b8bde072a417c555105d272638489c8957b1bdc55e41eb867207aa0ccc1f9033124fe2dc893e90d714fc435419f83da067a7d8c5531f610aee33282baa5fb115c97e50cd8afe4332995c70d20651e863d587a1226d4c66014923aa5d308e460652e5a6e60d3a967c0bd26dd4b0e4fe84c4a1cb163c872480383f6200a951c2510b354a5e092806702c539ee78c82cd1cf54a0e10281b0a4ef05ec1a881b68e9f12ec3a7525b856e0cba921c48d22e1487619583270b7a2dea520c4b114813f7694680f71fba013c0268850a42f184430b9376a17b279c46584f113c13b6e22d84491db1212668b87bf1a310f8e85e884907c63b6a8d5c03500e545ee7c38e24a2df114c21e8f2ca17f113c22684391e6127fe27784f909ea27fa187c30f217d439638390e4a2c31c1485a47ad8e121eb289cc3f7081544b638d8d88a1e71b8436044bf952612fa86cc1f722f51eb63d68888a16b07e4974508d8082186a834c1ff100141762638476a04f1c3c96d4a41828629021d8c0290761409606481ca96630844598443f887e3cb2401c5e31005407621c8d549fab265c7034fab8e0e0a6c3054f0b9e1610ec7804a7783ba1bca34dc02f0ab229dc34d4fa982f60c9a6bdc2d305a235ea7d3cfd509b9042601085530212083a7a7d3930f6101a611b8068843315cc10c4edb9af611247b04a7b94f64cea1f1c4a926550d6e1f1835a9daf0ba41184ec384060d348464da19bfa0b3473149f78e1e0d244fb908e99db265c6874c6399da318c0708e629a9f075c0e781b29a533d7c79984471ed51b1e06a86c69a4b350c6a484cd1a89348e1ef8fcf023604ea230c4610c352f3625e8782976f21a414f89509767091476d4ba987f616125d2d18715a20a3a5d1c6f309ae1d825d0c5611681100e201858507fa01da5cbc3fd0b09100e2018053230e2b4414780c900ed100e2018076970f0fec93d47618c6e10ca201c8ed0082100c390876116c64eb48124b6388122d8a3b0c721080629ec020876106092e0e2c0866b24b51d861b187610b022b3492d4761a5862e1c3b0853717052e1e29e8b8387fa45523b0c7610812177a3b0c70f0ec24532201c59f080649ea5bcc5bd063a09da5b8c05323a12db6299841496d316bc2d886f296c72d8c6244b65959e4b92556caad07012d8e833804114a12d2e6bd82cd1a512d0683a85430b6a3eda133c2eb04cd2cb62d785b521e12c8629c9026961f46b41bb86f284db09b42f990f09613047c7e94afb8c5e10ca577c7670a5e49da574d16115d235042298d4e95d3115422b8f0095b70e0436b832c959b19ac1804acb8e1e2b32563cd5f089e3562562cac51af2114c6c34ac588aa117c7b84abf870e15c45e6403f851e3f1c01f8db094bf16d452f4aad83a20a3a545c02d07152a1e2aa854b1de129ee1228da094bf134c138808f051d296e7e78ff094a303241474a2f8b6a285a510c70b2195282e476806710d127f63358f4e9153380c1658d1e8f071c3429347778eee1e0c155483f81f63f92414c3e70b091ea629f853b0b2d1826118881f00aa3eda286c3e707510f8e16682d305ae348a1adc35b05960b44740435b9a9e0b1c69741cb84360a3a074c0bd03e20d6c286917b25361eac0e587a910161eac3d08743054a1c1c0fd86090bc602f42a383e301d2169404e8faa81cf43cc073419d82d60cf40ce473596e23fc2393c2470e4d0d4e7b386011ed10bf6834865084270bf452d821307a60a4a17ecae906a62e9401382fd01b60d941b482370e961d943b58fb30e720acc563927124ae2e0a1a9c83f16960d941b1921710510bf641f8b4b06ca0d8c0c5834e856709ec5ac4213870a0acc1098a5b05fa28e2109c213174a0acc9228ac710521aec01780db06ca0d8c1a9818b15d21cd453942b385662c241638b4a907f0acc1638b08905320a45d4482f88b22e8a17ec36506c6490a159c36506ce282c5d482d723362a1a109c36506ce20a45d48213247e2c22109c213070a28e44178ac7005e15440f0836503ca074c0ed8363058e2d2c59781ad06a60bf434c82b1a16a083a109c82f158e169c2a880db14b600a403e82b1031648ec1098732856320bc5638a5b058e2d2c03e80290b4e154406d883f04273ecc91b8b5905660ac43af82130e3120fe1b28363102628d434c8352905f) (q (ReplayFast.packedGroup 6 0x1c35786b50baa424c2a141038b6a09c483d86ca800f001c0814343868633621b8c5fd186d0dbe8109010853f14fc14f42dd8ece1c7c953429f8a761662146c4b1136d09f60228264838715840e1423f88763c820f3c24d1719078e18a835483bb04ac43c41d5801a45f2083cfb50fae14c2003d261000d02fe24181071656489a003c00703ce078c287851303aa07748f08b2e810302cc628404784860422003c081000e084405f82dd008d043601981328103143c2898081047e47840908a37000e043493086e50dba2c2c5a68a5d0eb206b435e828c847f0a7c00382e1010215ec126919b021a498411f859b04fa1b741468f9b05f50a7e040829f2576001c086857b049a498411f859b04fa143c289851116162c1c1b78483095e276214fc007021a498404089d1053e11dc95a840f090a0dc41218514890b0b341b882430959103e51d82cd143d08fe14f853b047d0b76003824d021a498414f90af102a08fe2af84fc81034984003829f0102011c11f8007053e0e449ba427d8dca1b744a54081a4c2001c108829f0a1e144c040847b23c24ad4585423f88fe056e2ae9374821b084437886e50dba3a8c423824d21cd001e930810d24ce0b7411f8007053e143c289851116be28b423a92c715120f1458e815b13b21f8c4f0410da4ce0b7411f8047021a001c31f86ed03ce143c28985050a2209449308aab16be283c5bb92c717260a3c5758237120a241c47d8485099e09f45a8870112110b76287851323c20e14930829f086e2aac5af8559167200bc3dd876d041e08dc575423f800e0b7411f812103aa0774288840f024a23241e981b0881f4b1c14f846f0a1e144c8f083c516390b7611f8121053e498423c92b524ce281211fc007053e16243ad847508e6020411d840e838716d435d85de800f001c0e1823f05ba12ac2ad829f24c211dc27e81150a7e187401b80b302650a362878511217a0a3427584e9119d18760f381d508124a8c07e4515932e2dba256c99715f912ae255850f0a2a102a255c1c30c2a001a1b8caf7059a2b5216ec23f053e498423f423f87a2070e00385130a2a08fc0e18fc316fd070e11f81c30dba1b9435e8007053e0b741b8810d14fe2df4238869f06de2dda0b8d38f001205c21b8c5130a2a3f0c5ab42dd853e0e1411f8007059a4b342898515256a3f0c57f423f83860dc42559261053e11dc27e840d256a187411f8573149108fe2ab829f086e08fc59c82cd15f908fe2ab87b10ebe0b3411f85a50b4e0b744038ab88957070c1b8829f086e2acc5df8b6f0ae6465459c87b124c213f430e875f0b4a169c31343718dba1b9435e829f0a1e144c2558a91257611c45cd8ba709060dc41b744ab853e1b7437286bd0a22154c256847108c62a545358a850d3e15cc31089e3150a13345408807095629b2256c6dd0dca1af42878513095a2a545d592bb06de2e7c241837186e212be27489da895b144434f836f15562a242b992bb172618844f18b1d100e2b24255c5a71fc10dbe289836f095e277a1b7c50f13cd070e09081c3256a29d20e1c12103850b762898511160641245c0423f8a26144458b90491735070e14f850f0a26131c23d4007808e153400384ab0386198416e823f06de12b4529466189561a0c33082cd05a60b5c56a8ad9139a1d6a341c6ed0dba491a330c007008e08fc2878515081602cc07b825714a9070e1e981c305bb12b452241c38386011c25686e50dba0f4435e82dd14cd12b616b8a368957011c2a6850f0a2a2bdc12284ab16de070c1e98a69146e064461280d9081512ae122836f853e10dc90442dd8d3e18044f4429fa1320b7414f8847008e08ec1b7840fa4ce265c5af429fa1320b742ae91b5053e143c289813523c22814544436fa1320dbc16e856524ce2a248da8a0486df261c16ec6dd0dca0dbc16e86bc86df0a7c207836f11ad103e287851113fe103c27384ed11c1103e288850f13fe237427988d885bb103c33084ab24ea12b422e82dc895b2a5422d84ac8cc3110c22084ad87a22dba255cb9f08b20f445ae440f853e22c42888a3309d625e21b7c29f0a1e14441b791b111a50dbe287851109ee13c44f742dd85ba2a542218459150a1fc453e42dd889e2a2214fc4ad053e12ac27682dd06de0cc437286dd0a1e07540ee85150362026c059887312e22644207834d12b61e944c785db0d7a49cc542845b07a62d72256c2dd053e49d4207850f0a26260c256864717262cec5cf44ab8cc20b7614f836f0a2213cc273837105ba26341a6895886e3144c288898085bb0a7c255836f06624bfa14fc29f0a22274a14fc79712fe143c1b7897b0662079c28981d503ba14541a5834d128e25bc4bb89550d0607fc38482dd126a1ebc0d8809b016621b405e920b1a4e0dc44be8921053e4cec47747af86de0cc41a689550a1e25ec090851312ee1ebc3d3874914811e5e2748a3286df14441b7879714022d264bf84e912f1280627984e713191e5e3cb840f8a1e144c28889831312103c4bd479786de07540ee81b324ea06d42878b490cc20f241ea8a010d4a2642330c50f0a2226221b7c1d503ba06d437286dd0f2d0b7633082af05ba0dba583cb9f059a2c1a585cb0b17552d365a682d317552c765c284cd17252c2e1668b0a8287050c85a4a75963a29d454a4b1d85ae0b2c58e44fd88fe) (ReplayFast.packedGroup 6 0x19b2581c6270352068c581431b8636024c2694b7d9fd20bfa146c28d13752dde35986b9095d2dbe9a386c296db1f0c2634775874e455424a877503d12da632c91fd01311bbe36f86ef0c352d967d08b1296bf412c1964b5d9fd64cf25abceb11d5e19bc7554b518d821b842c39036969b45b48ab4b4b811202da5a2c5831dad2cee385908c9673084406d863505da1f8c2a14b338422036c0f4814b0dc92cbe118914f029607a2595c01526bd2c760ec81d103652c5e0648369015e05ec8dc861d22a626347d084228b37022c2cd9176961f014c2c28ba4961737843604b078006461c1278003080601ca2cdc08b0a22069c02c859a960705540f44aff9d620b5c6984aab8bae1c2c41586af15552bf6122824318712bde2ad935295d71ad43784ad58ade2b5256cc04121e12b562a59144959f08cc12b4ac985c2499255ccfe520512ace2828232955714142a14aa39fca0972550c11300312a5634f86a51c492a46095812510b12a262a6855319dd2a1681b86bc91531a3452645cd8f262b0c7f287f28ae7061427045338d1a1372211c11702a9000e001841384a228da1afc2d71151000e00182b5846a28da0e2ced9032232e2001c1c505ae000a0e2c1c5078a0ad21acc487213a47fc21192710b2e07647e342b58006485421b927b006a0ad4592846907a60f441ac8e0b1d82366c5428ecd1d9632dc769802b009215cc0c88483020a154c3a5804b184a1d9414e87d7058a14cc20c435980560d646608cbb196a32e465e8553090613342e6820e86b301fc01583591dba3bac0828191020e0d7a1acc07f0056154c2d2874b0eca1dac7da8739271e02940c88ec51b3e3b64024857308250ad676a8eed00560f4c1e88cc31de601fc3a5819124a5000e93d9215006a28dc11a8251049e0ad400183d307a20f145448d3506b231b2544c43708e211d42358ee71d923bcc6618edf1daa3bb4241874b099a173620b876480070ad451b824f04a208d490a927b078a000c1e983d10b9a31b45448d3c8b9b155c21b847108d6173476e8ee519823bac7638621099a120c013841524d2083a2e6ca89190232d465c85cd19792a262d280270e960b143b2876b0ed23e9439c9005160a20ec14e8ec5175a367a001c437150a3b046cd8d3507a60f442ab80490ae611c42358cb71da63b3476580270e96120c310804b0eca1dac3b487d70e7240140014a85878a3b3a540cfb50eda4e3c000820e8007106400193728b9b15cc0b84003853a000a1acc43706b2154c2968d7f1ac62c942348d791ae2120c295435980fe009c10787650ed61da47d28fb50e72401453580a506b21694808938f0b9a0a742788a8086b31f5c7da84371b0e35fc6b18b2508d235e46b88483099a0d62540cd61175a33ea53fc74b0fb340849b9452d8aa6155c6c3441b8a66168c20d84cb07850d665b683588a571334295852d06b21f6420a44179f6a1f5c9c78009082d29f67d084a094eb16d47a54a6b804e2c1251dc0ab00310ad651b8a6b01b2093c128823524f648541e983d1078a28ec23a8c6b1a3a0ad46894a6b94ea10145354a75a42a49ec51b823504a20f141e883d3049e102c2fe8a7508ea28ea53acc6b1a3a29b46894a3b886e342c2358a3a94db16941624a6b946e485412883d1078a29aa51dce091b1238542b98a3a94d710dc2af85970ad2342c70a847508d628ee70b8a3b1c2129a62d28fe294cf395c34f8e5c8f9338e46c885730f91297670782371b390996132873294ab4f146794a538c6a0b0226dc4db149b16ec1e144d989b212e2524c6a50b95291634684e2946f28dc03b4a419a2e0b2c6fd4a3b9c1605c47064a378812167a3e4ce5b1c9a390c72b81711cb91d8e0db8725861e22b229acfcf0d9641220b8c54f0b4a133431087630a6a1f243928170946747f400c8435015606141e08098945b0b441698d1e943f2d2c16b82cb1d35283e1658e7080e7157c5078035078a0ff41fb80d300e5283e2f68aa0940b090c4cb4309803a0c224f4c0cf018a102a4f1c2010c3927861348183223e3eda4efc8d70486091463349db862a3f3a4ecd0c30521274e1f390c4931b016402a81e8930f047c31d8a9c93070c7c0f44981834207a24bcc4a3029a04da4bbd151036925be01984ce92b325644b78d7308b235524b7c4410886357a4acd1911b01252e34583490d81251e1b182e905ce1e5c47dc09303d1235e7338247183d234e07c859a8c9f07a48a784ce8c5b193c464862b0c5a184c30c84ae91934d443274007800e4f0202dc00700b515f6003857c90a3001c9d74847800e3f72415c007242d201e00393808fe3001c5b247e3800e2da23d7c00717451d8600387608f2f001c5874267800e099a37ec0070df91b4e00386d28ebb001c3ae45f7800e17da188c00706211d6e003937c8eb3001c5264709800e4da2379c007159d18de00386368de3001c9bb46ed800e3182372c0071efd1b760038b448d27001c5514683800e2cca330c007175d18d600386348c4f001c8e0461d800e47122cdc00720290476003811c8b33001c8b14531800e44d228ac0072019144e0038f768a23001c428450f800e20aa282c007212513f60038692899f001c7de4111800e0442257c0070de507a600381e8895b001c31b92be8957001c0d08fbc890b001c02d83a88007002400180a0881f)))) (q (q (ReplayFast.packedGroup 6 0x112470648839106503c71684591cad503e229844f1c5d1efe3df884908ae398a86fc5e521bd503629d85dea037247480d88eca817383c709866f1c2d502683a828ea80f325c0128d0ea80b101c9e752639fc20bda8e9c5050a853a3e0db830f113f22dc2c7889e8e6f1fbc39b484fa522213a73ec40900ed0b5670e8e5d05aa345a695ce7d05a20b1c6954e7d9cfa0b2c6a54d699a360b2c6ff48f19d1e0b2c6b4477b903a1dec92c46c9a3c21b2447a91d311e1236e91d80a500fe3722469c51711b5166e931859a896303c4469440f8bba103a0a1c4b10285320622b8c809d830a0476054038aa628d2181c23506054f8e31c93e294071bfc501500183e64002039c0730005278606689e092971c3c4a554018a7610ca282c2110a091e5e1b18796952f07dc54b426786ce099a181c36306054c863359320a4a3119492853ff9a160b5c70b53fd85a20b4c69f516381ae07a2630c44d22c52b1e9fe8c61158d4ff67998f3908ba355a9fdcd0f059637d28b1c45322c54fe668b82d71cb94fde71a82d71a1d3fbe72d8e2d1b9a3fbc64f419b83da066a9bed31326f94fd60a582f2a7e7090c62d53f1a20a4b72798c125117d367e2228d9f1e612bc60138af090d7131c43584c89fd7131c7f58a92a7df3c8475c5169895245a29c6c5770af213242638fa1094e10849c653c1823607a266cd3c11212336447e53ed960a44f4808417f82fe3b12977c41f195d2a9e03a805325dd1dde13d877688530af421482be93cf2a9c6a382cb1cf126ae4d589e6a413499412b50b99f42128a467d0ad241122f603686591f42047425348bb917a233c00588baa14b024c13b4d9da14a367485c8958a7d711e408e87b280bf3e84246805ea7d304743b053e7932e3ae29f2c0fb01e607a29ebc95127ae4f2a411c823095d1f964a887e527950d7e090835e82e70d040b940dd81ba0af2974c931208a25a2896c9311b7625a26c5d2e91b152fc64b487ad12a11c6e896871b04862fc29f1c319057d4f864c6822e815f02a4057801897f3090c11b8bf8a5bb01a496e53df898e13242338a92a7bb0c643ac4f839f0638124f1c35713c60d429edc15120814f661218c2ca7af0cfc45653d583e20dca9e9c6f1245d36e634484ae97ef2fdc12382391b712c6e1a08b1aa7a3117c2258ef8a5cb4b941ab53cf898e19ac8b253cd92a240ac4b4450581b614129e3cb13278d4f2e4a892ff12d14f264fe872115254f1e39091f707494f162768988a17b477c85e53c1921a242427b88a0a75f06d40db8033229d4e260c284dea703075c04c814a813f00a404f8a72a6ff0cb40bf8a5306514df61b3814b003207a408d82f691c71a4c471475b8eb64e242a153778cce161a8d8c14d236110ae215813a8d37381c7058e111be21a6c70653699c6a0b346fa535186ca07a25cdc843181d237622d8b9a89cf139c46e533d88de194a977d1cd13854b3604a81850785369e6d38e56a58f406417b52bba576000a95fc5bd04e14aee8308072a56b16f425752a791fa40ac4844b6d860a2db23bfc77f13f94a8e8f08de70b0a27f24c1c36702a6260c7f8529d9c42091c606527d898e387293ad37f04e149ce68682d71c4949c623e84c8a4d3152c2a38e329b4f369c60c40ef81ea03ba933c66b098d495637984d0a3cb050492a91e4800f0d8c00386f108f93f060ef8fc1051d498604992eea4a7025c1ec51afa35e3f1a135c26b062a491e33282f69ae71bc46b952178cd60bfa90ac2031585482e33591e0a41317042a151c5a2ae094a8e0c09304e946c621084a094071c0437b8a0281df03bc0888658a32b15743588708a32315743788650a2fb163450f516398c23602391ca9b0daa1c8c5b051578af61b92888c55b26e24d2c35c86b30e11238e062911091b7238c27b84e911b51cc6248873096132c247f8468f8af24e2227ec365095e13f4347511f8dc2447a8a9c70b2539451637581e122d2084a89ac7e30bbd41060549040863b16f418e511f8b82199284cc36705fd424e7d081e8a02b131c0a981e8a01b1c2c30d4fe38ac22c842ef4fe18bba17543324fdd82fe07a408b832e9f7b1bc48d94b8580262e120cdc12503353dfe7f89170863b0c7413849b18c6e10c23a7c1f90e9d26ae4d8800b13553dde0e981e501f9296e52d8fd29e770adc8fe4edf85f2097276bc6e106320bda764c5050dc93b1e93e82c09d83498c0e88ec09d8b03e407881e89d834a3c29e86e49d63174438585d70d663abe33284ae9d471b8418c82f29657004c595494786ea251a597c0af165d39c62638a1e9bcf12a46f342318a0a08c2331cff50cc52e6e5cd8f729b3f116c4ac4d9d92b2117c8524d9b8b621a3e34785429657003459545078a0e279a411c8230cce150a420ce8905963572367c54104e913560fe84d50d9e21025c0c525097a2e026c4c4c50a4a125c0f44d738c6e11f26b1d0f10db64b6a6b0c11d086133ee67d845b08ba3afa67dcebb08be3bb2677c4591a71320622f845d1e65318622a845708a23cf261cc57d0751199633486650a851a363468bbf830a138a2ddc5bb095d2ebe28a889c97570e4c00c4ba7958a3cda5d1c6530caa0d2429c8a16973f1324263848f08f92e6e22f845d1e752e4e52f828a971b16d42a14b85802e05525c0c1e9098a1bf40aa811d08f92dfe257832f0c6a) (q (ReplayFast.packedGroup 6 0x2c4e3e183a51626160417a46098af6182288fc55b215d1d063a080188b9f157c61b4583a2e23f4c7ce849f0942160c2e7510791da43b413190a7215e4aa2871c0c9251d433e08d832ca01f403c755509788be0b0a82ed1ff1fea4e824e3c9c706e5139e4ff84f309cd40761658e769ef73a541658d74887f3dec21f8451203910fe7bd843f276931866308ac69df31eb44ae4e998a8250324dcc9bf137613a44dc4e7d89061dca656cc79059632b26cfcd7905963a62654cca9059a335a6cecf43059a3a2269bcf3d059a3a12657c2e3062e07a256cc2c71d152a9e229843d1df12a1e35a86af1d5d01ce03b80f700e529ee3588682941f06ac0d281e89307042c5bb908e92b31ba488f484f8a6e433a3f2c2c307ca1d62364cf211a1d117e08b93c08713160c5bb934a80eb4f0c2f5858680e701841c4840308be00cc03a87e500e647449b593312522013c9558a2709421b223f2c07506c6117c0198389080601dc8e69331252203cc07d942d0b32043409b81a302f6416c1c086d906024df431286231f9e162c82e46a985ce193a03ac3891cfa01d4a1391d080eb39f42cf8077080e117c0198075266204da03ac45f00660e2473e80750d52119c2638caf0dd24d7a354c45f006601d40278437060a0e242018e7d150e4d7c374916888bf01dc3f2845f00ee4744354804f006a4a441c4840300e601841c192db0db2459442794168fcb101c22f91d1009e00d49488389080601cc0308301279e2cdc36446a988be39f48e894270711117e03b840708bd19466ce895908ba367a22fc7e509921f941c48e7d0b3e260c180845f0b1a2a1c1318a650d51117e4c183011cfa167c3f280770712117c813865088bf163422f49839cfa167c3f280770712100c59b91e114f6194c4c18a871a6e283c84f86a893070e242018b371cfa167c030830513061c3c8a686c90d6214148834a7b8fca0e242018b3723c239f42cf807708be29ec8138779154d29ee1c48e7d0b3e100c03090e293070e242018b371cfa167c0798061229a0104364894715b1117e1828a871dce3ae422f8d368fcb01dc203933f227e01dc1c48403098e1f941b193a9204e260c328d3311cfa167c030930514f6425c29b853f0ca20b0495049839fe2054c549863b249d1f9699f84c7095244fc73e807701f603cc1c48041189243c497489830fc94cfe03b8407227e0e2421b8e7d0b3e4cfc8f08a86a67f0e242018b37227e39f42cf806121da1de4982513fa27e01dc99283011cfa167c03b8389080628f4180804125420b84990ca5120354a865b68a98a27f0e242018e7d0b3e01dc0308407227d493e80c93e4a27f0c04871cde7166e1b2417090e316db23b42c7896a954f244c7734a879dc6483c75c475f8ac21f8c35785de88373f843578041095d0e268e68388813f4ee404f936887132db4019807500a64cc409b8077154e44fc2338473255610dc086818b01b239f42cf8c931c2638247038e0d1c2e15bc54380290712027c31087b1001201fc1fe87d70ebe106c705513f954e2db403b8033252239f42cf8e0f080e29ec9504aa796da00cc9988137021a01d403b80fb154e119c182943d0346416c1c086d9267d2a9e5b69331021a01dc07980fb006601d4027861d060a0d8c28a81a3144e0e0436c8aa706023874989862505a63972747c689149a0f62720cd0f088234526e6c6cb1f9d2dc668882d71c812db603b8b6d16e242c420385650b1a13249fc4b7196da01dc979940716da39f42cf807701b24cc45b886530d323a3c79f84070b1a327c68b8e5b14820b4489f83df1c3a0c546e64e8f8ac2195420386310b1a29025b8cb6d00ee101c2c693f896db39f42cf8077280a2db45b8803523a211a49109291009e128420391e1265223b25b6d331280a2db47c8944096db4cc4a0280771d1e11945b6840707fa0f6426381530cd628f4657886b28612db6a028e8f08ca0d9c03b840707fa131c3358a3d195e44542c2886b16da50848d94e8f9cfa167c03b840707fa51147478de728713a3e1b3807701f603cc73e8b0f249e054c3bf932103d20c5c7475445a1da3962a0fcf910c624d4608d811726a20afaa02d40506024ffaa02d41f16e201dca0293ff060a4fe45138de6a83f507ca21c47d1fea4ec2a0fc47f06ce39f42cf807701f603cca0f8407098e054c0f493b108fa107c80c8e8ea8830c04a19543f9a16385c1678df09be70b446f954399c5a345c16589972872383aa1ec36304062142a1dc3b11b8150e699482e11bf537ce1658df2a86f3c8470c54358d764e42a16c363021a080ca169078a867342c1658df09b731c3c6dc54318752161429e91f7285f0f0c85b82c28b770f9437845b78b6e16eaa16c1a310a150ae02090f11891501ea03802d005231aaa14c6bb2299509e0208b2b1891509612289969097058c0fc884aa84737dc1668e4aa8432ddc8a6541f9a360b5c73353b186be4ec23adc60d0eb52596259896498e300bc6384b1b96362542757c3671d5d5076671818f1ae9506e83b907d0d8d501601a814b280935de79a8d7708be3dba9afd1cd26624d7c6244c71804e00ac63850a582f64292a0cc0532229181632f81410c093f6637486e30c7a1e021cecfd90739505e98290ed265146c68f091b10b1950562208f60a827158c85854118a9a3092a07ce071a16) (ReplayFast.packedGroup 6 0x21dc14e8992a8a7075c0ef94529b6331946d854e5996606540c98c6ca11f0a3c5c981d9211d3be677c898ea9c7246c3d68926a9c34d2c74c8b40a9bf453c0da54dd8132433e098812f00313ab616090cf057d1ab6356897a996734c475681911965536e08784a6a9b34e0417954d780822e4c62854d58b6a139488e547780820a2c6284d97a8ee365aa69c5b5223a4a3c95484e482370b0415f811b2101484e3368512a1771c3485d4285850a4a3a57fd3fd15fd213636c9212853f30dc14f884ca9a347ac61b871aa99f366c19654bb9f6a0eca7cec45f057935ee6bd8f9c813305e404c51ab86ce0b943f14f9da976351a424c05123551efe3df88491cba117472b422b9f3a1b1c11554cda7c624b476454cb9f160d6aa3bc2d719e9112e7278d190896398a7afcd751ed6112c7af526fa4de05f4a3b54c9983e30642218c14a98f3d8c17f54c5859a37faa61c11514f92b7e54e853f15bd4b0e96182fea983119c95e517d88fe45f24bbc0fb01ee25daa5fc1a903461452a5ec5230e2d52ee16b8f12828f00440a354b985ca0c642574f019a820b5c78054b79e4238c2a5ac365057952ce1fe884f22a952c6100939e9343268444c829d13f152be6ad82cb1d0d52b616b8d1682ff0d940bf54ab84ae0c12a54c3770e2d529e9969264a3d3131c60391e8a78f27f49e3489788ee42ac21a487d912e21f29b0c47d097a14d2996d07726594d3e9b080d101aa0e9a996d34f0b0a14dc99654a58fbe0bfaa51cc47059a3082a50cd970472307aa10c4bd231d30060d39420865f021460043179b360c5c15c832ea93f265c9fb405780ae035aa4ec55b109e165a93fc6af0d6a1c22855d0ab08fd315662f844718a933c67908292875b199415c8cf1211d0a1e0ea86230759037693f8807050e037266bcc4701c2335aa4dc36305f21b9412b48bb8a0e22ec42d89aa891312249d85499832206546a55497a1860a22a4ac1f30a41243648689090d5a2282a49d16d0dc952469a78720a4130be49044f0b9c6a277c4cb4aa7954e3c2a13bc61d04ed2ba621b813515d1523e7158e35088638ba9a6c999088a4d32a46c823098910fe21f89991c9a11047165415a82a45eaa45c58d22f110062008304a9130f1c36354879e4238b2a42c2e124fd520e2dd8654a9030b4ca3fcf211c6951f68b88fd324c951ee1e386caa8f33c847175477a12249bc29f8a44a8eb265c71a5163931a0b9c8b150c5891a43129a7d0770b0a21349a78288a8e73c8464b54719642491c17f546f83b207440d849f18422036a4f5cbef04ae24024e0c4391c5522564f588951382200c4f84ad98b1a2b6218bc1d7062e0bda66ccbef19b151b696b8e5ca8d7265c717530b9cbe091c60c4dbda47204dc0a5811305ed0c8e17182e5064612e40f44bff97fe0b4c63382391b792ffe169824704762ffa115c72104564c2c02a83f6a8d33e4c7fa8478a8b3516425747e9819e1fa2a2bc7e324d612ba73bd457132e39da879c6d921e5519e1d09376a8cb17941b6546385a20b4c6af5239801e48e2a2cc5050bf5514e04c8fa0a0071a0c8014ad9a5ae514a470c8e115b239ea470d45911c1518681b86c09cef39dc1668f008c73466c7cc863923850c8e0f48323212d517e0a582f699d3063c674545d8ab2155c2a68f40a3d347a426f545b932e3c02a0ac2c705a630a41238ea4a17f0af440382bf08be0fc41f24f2b8c6e4242694cf2b1a51113e85f844d089e3d0285fcf6f08b23cd2795d0bf282a11647955415a17e505479c4ad9a6a211342278ad8a8b35164226844f1e01516678984591df545be36c94589ec73f4c8f04d299a5245bc79e843b1ec523867868f1908a63bf246cc17d09bd13b647084ed11b144e61e39138a8b31b843748822a0ff06dc83f8622a8a7265c79c4e7ba8a639eaa2bc2c705a6265c7455455a8aa0afc1f28806a8ab0cb49bf81d907ca4aa2a29c2d3058e3a8273cce7926a30b4c1638e9a9cf33c4c1668e78a4271b8437486eb104542569a882c09e57110c79549758afa150a4a9c97512a60cdc4a24cd9a12a3362338c70124261c04338545187de121253dca7b21cd513e6c682191c4d331661980e119895136016802317bd512e02d81e9090a033c00c4b6f8e162dba47dc08f11f54b5600892d4a8931bcc8bb544782261d627f6cfed19754c162029304a88b4d1c81147af891e1ebaa20c01501ae117a8edd1db11d54d7e190935e867b22b419e8942a87b3894711869f1c3d0e8e0a883a2a56b16940234bc3978609ec5e24cfb987e038466843a381a60e8a677ccfb1a6633bc69f522da45a4ad450b5439985e096c476477781c21dda982d417098e1f0c20482530e364c12a18c48d26ee4f0a982ca0b26094e060ef9380a85b074483981b0a84f1a2c1a745878b0e13f2a10c12f0342016c00c45bf8b7e025c4548822a82f094c88349078c9619342a148fd921223f4450890709d620caa06cf211c0d3c267898efb088e3c22736ce6d059a3afaa02c3eb01ad4fe62f7918aa437157c90d47d98aa61f6410753c18b4a04222e3c5c7041d441e88393b5a3d623b2883c59f080a441a9bec1d10a4d240642e88fd1202200c485535f8b7a1a5a99fc50527c12c4e2c28b12a553117c16052a188ea0f62948c57907ed493e266877a947702c451d51d18d06150a89fc66505e9))) (q (ReplayFast.packedGroup 6 0x22c623883d88783101c12b83c1099216347c593512a550f0645883fd04ae101c02f82ff1f164a8c11083c127ad248617c8257116b0844a9e48b18166017c01b80f981e203e426745bd8b7a09ca1e0d0a9018a433a1c4c4af05d22aca02fc3890782017c5a684090bce1ea42038421040e0be41c08fe90dae22c2210d0ed27ad017e1c483c1080e0934210805e91633ab41ad405f87a602c402f858d1af522ae204812509e91a3e3478c7728391a3e6a38cc703223c321e0c3c10c870be420392e88bd322d433f893a89e716342f484f31dde35d22f4c97f126a19fc4584421899202c445543c1871210248888331071209342048e7122da313c20389210d1e3b1c1e0847f25c253ec6c9804114a22e243828a630bd10f061c48e7122da313c4908ec7007a1a3c2038331049a10841ec83c114c6190a763c68f080e0cc41e28a631d8d24861c48e71080e313c8b6824d081252a45318ed68d1f12a420384090b1a478423f868f0abe165a2f4c409124213d409385e91711108620384c9098e11f4210848d1e3d3b1e87086429ce34b2c0588389049a10243d485e7214628245288b7b25592df629b853b1d8d2b6e35c86b32a15190e321896927e622b2321c9692182254226dc64328e90e265be8f4909b60e2417f8409040e45341ea934b1fd22b6a5bec35b071339c426d840904ae45b453183fd07120be417482e106ae2ddc8cb92e4871339c426d8257081245b45be82ff040e2b6c866838896fb05145be8e7187aa136a5cbc2e121292b6ea498256952f2a5c8b0895a952f1c1c54b46cf85c61b3c0f44a9b897a271251dc9fd1ce1136e12b8b9729960be4103825701b228ec8b68fe901fa136c54d948515b60ddca664a3ba9960be451d905b25d128eea6582f9040e095c06c83771476533454d4a3ba996095c10e80f1040e54fc22f8a3aaa7f036454d44238cc6108aa9dc65108fa28aa463c4b3118d532e20394cb0662095c7c5953b276154f64988ccf12d126264c484f11321532ea658256aa774b8454c86012a592a6e5b08a990e4e2a6a4a0d0e126962912455c3d300bf03e4078847f08fa047402f433f86720cfc4a044f589ea22aaa9cd09705ed54de4b689310016250a02fc0f10156006402f932492431024490535f915a19fc49852c7892212b2956c2ff255a075c96352ad9d8a0b8c0a580a925c92a562488d608d471a8c54a8e688d4339843508e62a41b18d49af84ae91974834465511386561b84956436d86da444a7d6c4cd1f592556a9a83d8924301044aa897d14a20a6c4905535a03e293435e4ed785fe0d3c1ab8ed70d794b86204898f25c2257235fc6db0dc61afaa99c997294554c62a990fd0e953596456896b123a35944a8552f8e1a1afaa95c96912a2163497f542b8afa0eaa419c9b51066275221ec43d187949b629f901923ed47161d383a5001a4d7274fc2e124da2a7274ece9f0c023a72224cd0d1c36112470c4a31881250aa45cd1c504b922de96b8e2489eb28c445b44f3aa5613d427988b8945728ac4be44b9a6b2248a192c4b9064a48b2a96cf271d4e0b2c6c3504d8ab24132a95c99109f222d2a94c3c30a82188aa93cebb1db634e2a92c9bd20562792a91c6bd284f509c36253598a6e4d62a90c97b20562552367c093063e1b3c84b551f909a129aa8ed1590785546e8cb84aea2cf1b7c8b35519858e0b4c61445198a3222b2a83d1bb25c94c76a6a810a867b0cf44b644dd89ba1acc98e53f389d6259a959c3c307b11d7e37086d70ebd4aa62ab872e98cf4acc12293f2903f0b8440f4691a3fe41f413a869109b9309e6138c66915f10244574eada5524a3c7564e9f9afe0b2c74f46758cea2902443c1f703ea221a9d0c8f909ee23d2330c2e50cc13ff67fe82e527412fd6a838256973723cc47a84e911f1210e5cd8843046e2fd2a8bc98f127a4c5c3808dbaaa2b15642a68e30aa27005c21090b8aa23198c9d89239244629f2331cb370cc5543e1638d08839701040e58c50aa1b2f6416b8c1eaa1717544115509808231441b484aeaa0f05148b155058cde5312a5acdf31a19294ea5a8a52aa0739741668dfaaa03392c73184cd1ca925d63f18974a9ff11642208e54a9fb021c06b45f78cd217daa7dc95525fe25eaa7cc4451d6d53de4cb8d32a9eb1f8ca2c54f384460bfa62fcc5f059a308aa78c037026d537628282329be337c470282c91a15536e7c694dca3f73864686845b1c3d03960fa80e48b571bdc2d540e383f647ec0714ce399c6395aa33c7010285338e62c80e119c54f7609b922329b5393e72784471cc546fe5ef82471a9546561e384de9557174455544ab83b612aa897d1bf15fd31862548c60a1f71c3436044ed8dae13b2215c0ad21f506060c0842a9d830d1c8974db98bea519a501c51714052b2e1b18db88b730d2456544db83b23b02142c5b90509025604a84da86b315741ac4b2f84022cba3bac0530ee92dfe1b28b7e9b133624264405f801a017a58bc0a9162d2da60368b688e9b1adc8ca40078e26001a0b8c44302e1173620485cc8c5b157431644ab839a12aa2d5c4b30b5513b637193dc89cf1d3427384eca0ff3a6483f54ef9f1a1b4c0db54eda23a252c08552c18d961a248c084d2a4df49bc29d909092bf257c9608992a9d72bfc57c8f80a9d32bfc7cc8f80a27f4e0489f54e79256) (q (ReplayFast.packedGroup 6 0x1ba45c183f68dbf01cc125885103ae05ec48a8351170606dc6f381388937081486e830505fe1b6436f81471fca092c42881d703b224521cccef90bb2158c6eb83c70bba0f542b0855b0a7614dc2e18fab04ae0e6420590dd0dae3e2c17f9103028a1dfc6288897085a220c8cc92d72a0222521ccc25707f2126c0db919323320e648bd449b86a21b2c12b9193110620cc23f90ab08ee04c444b81a9153a1fa47f3861d09361b1a419c83313ab2d244ea4fe782f6095c10880db0dca0b9c30e950307de379a7d5cef9060a375a712c5dd0ab646642b08e251c4219bc70e4f6f84ae3c7e5f788ec9df317646eb855b144e1f5477c4dd78ab6284455d820521ba0f5436c86df07f23f9c0a38fe510a2075c252896504c536ee23f84331b212aee8768262949700cc1304a43806601cc5038254944b187c131432386464252245c53b0a6e122a508c25d220d183e0db868f11591746385855d0d5e17443078aeb23a1280e7fa91ff2349272620284c6926744cc2cf49158c3a54e2453c3630dce542452141c98e2243720acc1c7038207240ac484b83ee12cc32e8a248a3b01cc88343c180c243b448a82f921da0f042048a0303f2212c28e81250ff219ec453491584960104528806108122e244e488ab10951c164358073122a24cc06280c701921c12499c20706c603f405481a121252456103807310d624548fe8a1101f92456103891507021b6482d807302860d8c00a8111021e044c09780c90602478426182f7220a319a48ac143040e06b403980fd1fd2031c48a8933025e131451391e127e2319a499c073040e06b407e886b23f924560398207035a03f406380c51fd221ac382d1fd1542375a0a1c86b040e01cc38280fd1fd203140638aa1122a04546dd8142922b01cc10391fd01f9050e55d85170242050a382c705157621ac090820706c606b481789cd099e04540648dbb0a2e050e204891502862412382cabb10d6048410383630812242c3828143120a24cc52580f102a241042674933926601cc7f449339576102448587050242050c482886b126604cc57c8dd7822a36ee9e48300926721ac1038363126653ba55dc4071211245638086ff12292a5e2339222949703c42558ec494230d8c07c493380e621ac1038363025e47f407c80fc90d72844204859f10d52436233813490d724cc4868a1106c600cc01b916d040e313c5238fe9080e00dc18080330022003c006813521da3c7c43588b1098e53041d48a970a7a50ba508c363006600dc8b682071fd2003420482f900be284442793a7293528467f483630812453438786b115661d3412b490d80660d8c204890d00be50a47f1490d8812170c4998363006600dc8b682071fd20c04508934b0efa101c9f08bef1219284601980371fd20d8c8b68207189e291c0088409229a1c3c1a486b30fca4cfc9314933806641640988933126f0d8c329805e926704c40199059080e1024329858d0b3e13246338b6d12263dba464ca1120aa29ba3b8c29b221e3eaa35fc2931496471c55d41e195fe3e049018af8837b0ff4001840700e6093c12881bd098e1f0c2648437095203ec039806103c240d437a912c8d3b24cc89b891683c308d42049517281a01045288b890e0a36ec49b41bd87fa49ec00180f308121ea42038073049e06f487686be837b101c87683fd037a000c07b807304a208d406c869d0d32078234ec409080e43b434e83fd037a000c07b85e700e6094411a80d927de1dc421b8f4b11923fca6c8cd2912c51dc67728eb91976375c2a88bda8d3b0ff493d8407037a000c07980f708121ea4039824f04a208d403080d9275243b435f8ee527de3ae47558e0f197607845c4869d0aa2450c61246bf846a09e45289409008215147168d911c7200bc3b844f59bc21afa0f0cee51d7232ec2a8953117b616946eb907b1d9906f607d80f301ee10243d485e7080e01cc1278251037a2ac481381e104e24914841911120ba43b427a505da48a131c3e194d283c301cc12884090bce2ac481393710aee0f1c07981bd0ab60ff493d80fb01ee101c127806b00da44fc0f0911121da537c27a84c9098e514c2538ff508ca119c1ad44f59dc23aac7078cbb032a13d275dcf211d7507860ed81e1228a2d745b44f959c0e384470b84591e4123262ae88c89db3179c5584dff9f2a3aec76c843b1dc135de8708c5b8d960d52286cb472905084e1a3905c83cf01dc883415b8af2143209cc13918b6274499491788273104c8bc92dd02b6397410982d32a0638740f382e1130e044c496800d131a11dc0d4813898b7319c8bc49d7888229ba466c4af05ca201a2cdc2810b35231631b88230869228e1d084a4913f37fc1238c0890af233442b88c5100622fa116c2e90459216623f81b70d1e227c6bb8c5b10b2019c45149cb93ae26d44e5880311153c7e63388ec9df3282c5b690ed18b53b5e5e3824719453b1e5058b6d18353ab638685dd28c139c6292898d170125fe4bf898e9a8f12542634c7785d2546a54bc721278d25fe97f895c92774f7426049358ce6541a349ca971df10f062f4899080bf0f0420487a907fa101c02f80f922da313c49a86430d26486c84392030b1a132419887d505fe53ec59b90911a5124d620387d5084103e601b80b301f1238e198952a8c87313c8b6820111c642a21e0c6430781) (ReplayFast.packedGroup 6 0x25607f83c901fe47b4292870d071a06d436183f901290e3614882190242145c34c838d2a2a10149ab438d8316113c281802f07620e32281cc971c66371451a807d004e48f21d8c441193a372c72983b12805113e0c58e2f1cc2373c2278750876344f498c42918432048438685170d321b1435e81ad0d121a1484d829105e3523ca7f8e4e8523062c1d885030fde1edc40b829105e238d471986f91b890bc6836882f1cd10a466538c970aaa0e1a10cc0ff024247b4292870d0a2e1a640c58437266604c4097847108e6192454786ad069a068c83e86bf1412428c35e86e70eb2101c20283f92a6a3f94009809117020e9c16d856705220bc46288305046a0ec428187eb0fde3e943db944f14e6326410c8c7e8763062c7178e611b9e0ec43a845678d7a1b9c35486df0acd1bae70a8c932876381a2b3c6bd0ace2a14831822318a23b1a36fc59f046a072c7ca46bf878e03fa356c3c70d8919261e7860d835a1b12288c25500e512e69b493b9005e29da24ed3db1f1d0f765898a9281ff101c1fc92fb23da03fc0d683d5015a459c362914116d60f7423980371f42129c25c851087bb06b41ea91ed0ff61b12137c64111d909964b0895110d21e944b540ff8e1a0f7400b91ed0a4a101c008801529be062c3ce840501fe051c1a68265233a09bc37086e9093a17542ee948c893b127435e426f87f2101c1ee8017002a47b4292818b0e1a1e7420280ff028e0044a6f834d04ca044406b8279022a145c34c8285265a464c13744f3804e497c5de427d9f62500a137c49b09e6236c3998fb304de38dc6e4827d182509be40e826e89e732846448c9b249e327224dc02700422f1a137cc8904de009c39b88da850b46b414284ae84df372c6e784cd09fd09961b486eb01b6229c628826f004e286c55a88db008609921eec405080e47b4292870d03160f741b183690dd6076c4538c51036a009c5768ae300fe4aac05283d905261cec35d87bb105e2bd21eec3f925f647b438683dd08e64b145b583d90d7617542ee8f8f09e61ba424d84a709890f7682c840707f2101430683d907ba170c63283310a2725844a88869100625aa0aac1550a250e36971838c8c1b4aac8f643dda0b2101c202879d25f647b4292870d07b217542ee860d036a1acc56d88c51d5e444426282ff086e0f74320c23500e647aa1eecf211d763ad41ee8eb68c1b062c0ec81a323823edc628860d086e4fa4a47802f0c8208d47ef876b0e72236c6508441193919060398a0b29911836306823500e6282c314cc0d05a6307a306d47f1e420b4c70c44f388e61abca46449da58a0f6224dd28715a1113e2279318893348ec227d13d1469100e38990ca807f14ec2b085630bb200fc04f8403089e126c1e38a27081617e4363849d08fe42ac23b860d21f213cc44b849920ee09a43cb460da0ee18a426944f381aa17e451390ab051e2a748768e78893b113c1e3809f0bb2158c201849b144e102c36380d50bba0da401f83d50ac2156c29d85371b224db424e864121f207a44e2896306ea238224ec35509e60be409a849c89e7163409a807710b1126e04f803f0bb2464c2ee83571c49113e24d85d9007e113a24eca2708fe163434788ca893717742b1809f080600fc2ec85610ab614dc513849d05f2126c0ea91a3159d127603b88e5110612740ea822f1e3d127623f8962889f170c2ee8b1b1ac9100e04f85d90ac2156c201844f070612746288a1104aa4a949ff449d889e0e0c20185610ab600fc29d85dd06ae53a47c08aff0436044c0868258889f100c01f809f0bb2158c2b0855b0bba113c12a8a1100a2468c24dc47f09e5113e2ad85610ac6284412a80510b8637948d1847f27fe539c45686490d59100e04f81e68623239420186c683a7534c087c6cf29a9027e01f85630ac2156c04f8363040e289c0878a1101e625bc039902708fe08d456c410f813e14ec2ad85610ac6176401f8363040e289c08782f900e62db48768f671e6a319c2278f20821f0c0402f80f312de42548be409f821e426404f810f0ac20c0a04fc10f01b200fc2b1856101ee03ec0798073013e25bc125847f05fe187c3078357069e1ae465785271475043e06c803f0ac615842ad8a1101ee03ec079809f12de11fc512403f83a6036401f83d50ab615842b185d90bba0f1c087809f080e1c5c1fe82010a762844079839900e606c40da81e900da0954313835110a204dc5b486cb04d211dc18e8897093a53d2087c1d30bba0f1c1ea803f040203642b185610a76027c18180f3073207a40d881b5021e0c441a884770d9610d40a982fe8607017c182409f8ac6156c1b3924506060bfc35f403f87aa289c1b181d30402062c2ad853b1d820f840d881b5069a188c1e3849b01e6145401980730c4e00645b4813700f6447421b8abb01b2158c2b089d1007e027a24dc3630c86284449b870487c345b41ccd15100e5074e2ec85630ac214ec1ea83c7073222540e983630406289c20583e103ae05f40bb8dbb2346292c02988970c1a0fda1f0c5150dbd074e1ea8399112a177424d81db03a60d941f0489583b2074402686dfa34606c224dcdd705fe375c1cc80730bb2158c2b0824b0a760f5424d840b230e31444418fe5028e0f1c2ee87170dbe073c44a900b05861b2c5a4941900a652e48d181b696932cdc44b8832912b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ede876860e8f3b45bc24f47518c8215ec38d4737a702256417a45cf849a173a38cd29900e513e6121872e842f15e49d3412788ce4242091c03b08e24572076c02b00fe29ac39981230e31001670181271b3208dc3ce8e8b0ab2255c790876b0e721ee40028ea707aa0f1c65887511d223a8427980e113ae113422d818b18523a4c74d8d2f00663e8a002c1271b321e7474589570ed240143b587b90e721d947d28fb3046e3c8401787371d4a1edc1e48cb11d420acc4eb844d08b6374c7498e9b1a5e025c07685cb2a6214bc27c80a1000a085c3e0c27920f513e60938d99046e038414e8c29175a286474640ed96321a9427c8e8101460384614803301da52fc7d147b7824e36643ce8e8b12ae1da480282371e421cdc7528e9117321edc750845b0d4a13e46978e81035a22b23dbc1271b32255c3b490050ab23a44808876b0e721d947da8fa5046e32c43a88299076a0a7461483db175a49ec746479d824e366411b83d307a20f146588ea71d223a843bec74b0aa6169403f84f30eca54c47da91c88e6f049c6cc82370e6e3a2c1e883d3078a3a9c6588e910c0229b239bc1271b3208dc4cb41279c06049c75282450efa036439b86011d4e1edc65880e1185201441e88e8b1e423a8422d91a31a5d1cde0938ea50a9a380c122879d1d163f7c3b587b90efa03643e092a50e6d1f060938ea51c0609143ce8e8b1fbe1dac3dc8b6718511e763ce83d11d4d1ede1e987b68f3b380c3db83c51d2216940938ea5048a0b143ce47b79c06049c75282450a9a47d4745477d8efa30a4039824b1ce91e761e98cb08efb2c64030877d024e097402f88688efb380c0938ea5048a23b2093ce030efa32c43cb812718511d463a88cb08f2f093c039477d8efa0f4c745477d8efa093473a477d9c0601cc5028c2885bb153412382dd15191d465358e90824f1d4475380e10486049c1e88e8a824f15647908c25086e049c0c581351a5d1d4607082430042154c9a1876b0e720284002872e8e6f2a2c69746ef849601ca255c1d5009a003425581a70a291bb60c884f28dbf169c2d28dec8d7f06aca288a0e8d5b2d8c43046a9904650aa32dc70f0e16419a214cfcf152610a2324ca2d24e518ce4c693788b8f0c042b3c5410e260d8c204804100e63ef42b38bef05c2282c1228c268acf18542a0d34b0a820f540398f7722da159c2e386331fd23a0a319cc49040e140a2e3c041146243c410393e08acf0104990454191da4d2c2a093710c8115062b388e5078e4d2c74c877d08160c44363918701aa410c5d08a0b0a81159e472836920ce3a64020871520b60e0c3be8fe30ace0d545b68301297201cc5058c268acf419c1c1871511ca01047cd8b9300e6282c560854196da309a281c5b5237a468227fc1b9095d039e15280e721b1130e3208fd483b70c140ed44ada62212ec646444fa8c63c021a6c409069910b62c68fcc869b42bc03b930483b747842618262812b101404a41798aa6171a0bbcc51276102561fc817907a605dc0ed8a0902f21c34227834b012a47b429281b114ae076435e8687085a0d342038fb707624ec20edc179089e47b40bb80950a4a1c3423786b10aca0f4c1e2839503622b9c97d800d0022076c61c8afb098a3f14a8f444f812a0f4c0db442d812a47b42928325942e13fa17bcd591aba354c6aa8fad1a050a4610880db0d624564a2c417982f21c340bb86c30d0a02548f68525036607648a091671a9e0bdc48a81b7205a05ec52b832520b20bfc14842f7812a47b429281b3036e02d48a780510b0a076417b905904c90bde8f68177012a14940d981b7205a45043868ec3064a05ec0ec8a5705233edc0408df084cb0bfc602830482f30d341988177012a47b425485250e1a101c8c9826503620f640ed817902fa0f0ca9a85b722b218fc32d933312a20a4442589dc85231c1c530929484cb47b40d2842d089e101c05680b504ca0d341a581770a4a1c3417f8305029612b41488a0921461af491682f6895b086c8b142f785ee0a2c27680150fe10a463a68bf484cb101c04a91ed0a4a09940d8817d02f20d340bb870d0316464c1ec8291078654d429c85410caa10dc3754265880e0d3404d833104c9113e29280f7175d10b604a8a3882ef02541e88a39080a113c1a683c725f647b4292870d02ee01045bb85030c6e123c21a84ad085a464c078919c8a07113c02083d1080a1aec1a6834b012a47b4292847d0ca254ec9978b2d21e228bc27fd261036105de1e8844f012a28e420286b307f247b4292870d02ee15f4376848509260c6c996945682ef02541e88a39080a113c35d86b3069a0fe41e392fb23da149438683d50baa17740d88ae702ee13fca10847d1ae60f9431d86330a061f04179450385fe50fa27fc4c5104621342538433138a0f943ef82ff19de258a227c09501ff0f540db409581fe0f1c04a438d952a07a204ac0ff078a101c07f809505231c3410c9033069641f210cc3f9090d025604a8291155e416410c80ff0e1a01041d890771f6e0e34048951d0d790ec62028c50871b41dc7db809114990a4610c870d05222dac84d86850d790a46020811520b2086407f870d23da1a2458f86bd091e1ebc9ca86ef2a11025610c81210e1a145c34c818b052202545b581150c5e132c81981ad0caa04dc2a2801b089e140c1c587ed09fd) (ReplayFast.packedGroup 6 0x5be1e385b502de1b2c8e08c07232905be11890bc823303ec064836904d2412c32c88bd27ca0464088816e83c308c40e985b504ce09cc88e907b001e005c365840703c2140c2a29314878322b435683c08a8b42f41e08e6305ae04cc68c45038b6a09cc009934b156249140e98503102e081c1178cd883c316d4139801304ce4d2c83d810b0ac6101c88e86cb0126005c74c8ab10462074c33981e113e214441198153231e13020f0c5b504e6024c0078503040e0d5c0f044b984ba156c192d35504b9099e2da924504e64474009868b04ce06f420384c7064a12e435c8f4b1fe228b225cc32504ce17742da8273239a06f488e80170026535428884979f12150c11182c0864b099c20384c70b6a09cc8e681d3223a252c1258325021f06f417f80fb021d0c967a593ba84ef53946598cbd031e34e2133c1d3046244744a5826709524f5a133c2090a05043e2da911d29aa4a3c1b3810f04ce1442118c2770462420c88e42318462032413b9245012a08042da84b924c24052118c27720b20324922820103a616d424b84b90d661ae41a58f9d05f641f42698325001e004c91c8471152e08c45b1869a8973032413b820103a616d48e78c65145e2c5c1474497892e08045178b17069631945284497a0b2032492282010b6a4c348e78399037a01ac0f48a631606125c5bb82ff0506144213bc5b504ee12e493080c9016642a406483690166298c31382010a2a16648458269080e0d4440692e8897308042da80b3239d09de2da90a5237a480413b8437237a062c0e980d90b6a042c7a591bb223a15142b1807b068e310c25c4277880e09da1bfc3dd098909de52c85b5098209dc1bf4a59801e46ea13bc2010026031c0a8827686ff453c8de82010b6a491494786d314c5074e2b0810b06fe15842da81d3120e42c42a18073046a4914575840700821324a4541d38ac214fc35a86af0a0a28ec1bf81bd038616d4922928f0a2203ec0e9437f94b252741bf4a5986fe4914465437f86fe070c2b0810b229a23f60e1856105fe0c140a28deb26390dfe1ea81c30ac2042c35a837f080e45b41fe83c72406250452c8041232e096c61788fc94b31ad435792450ac216d45758823081e131c42c4a3b81925022516cab30a2127b62ee9037104517ee2d785fa938306f43c2c5850a21160625184a10b020ea2397c01b016e3de2296d3bf04b513c612b88ec85574bf47af40a18142347c121824514c102860508a588493453451840a1878a35ac6c083d11b0e0f4c63e80a10a5a13c2050c24914762fb42af80a1046a08e461b8cfc84930aac51683d11b0e09243a587651f6a36142a689ec849309245268bec89e301fc3a58a690b4a13cc27895308493347c12482ab87a631f2124cd8504920f446c342498c02151c070801d27da28b2050c72f17da347c4e08c7d01c200741248d870bfa090c29693430ed61da439c8785055609e40238bdb0142168c683807b04e513e602284f893831cbc5f68d1f048609242968021041e1da48028d870bfa27048088d6a938327041e68d5e93831cbc5f68a051a3d092668f89c1046a1cbc5f6823d049233f488f8d849383270463e83d714b3265c6af49c18e5e2fb420489c0945b0f146b5472f8e5e28ec6c2854d1a3e29ac52c8c7d1abe1f4c3b28fb507a228b46c34a6b94b20f4c6af4a59932e1cbe51d8a591b090b7612380450042083c39782dd03ea1d9437f9017272529865f68a3b1b0929661228d1e949b08d40394a3b837a01dc1288d3e94730fec0014a2d878a35ac4f6c5a500fe13cca9883b709e236024e0d28b1a3d1c76022871d2451267e388908c81b7084406d86b31ae6474a4abc34f06aa0d8c5bb48df909a131a469cff116721f0a423c473099204d404a86528e7b131c7d0951e89a3234c46f43a3874600dc00b8133015a0e8e149884708e612a48bb84d10342069c86783d50d8a26341d18405097a148c4ab859f0e7a27b4617899e92af45dc14990cf0342069c4c6884704a600dc1d19177080a0a4c867847307aa13443628c01108e255c132907318a22626350896c92af0e8c268905a87470a4c8bb90cf0342069c4c680371802134442383a3260a530489982fe874745dc86782930342069c4c6884707451cf6268917721920c121d1c4c70746102a356d1df1311021e14981d103be021c06990cf28911a8e54f92910b2d1a86a1e86a30d4117062e089c11c591706220844d1c99111e1e485c085270f4c39e86ad05262bd41668ad285271ab44ab8bb507a628e4149803719e210dc2238a2c92af0f4c1498a390d5a036c4ab876b0f7200dc67889d7086e11649118b9c947308d40398a58946711c426446ad9466484406d821106d20d8c3568ad6946748d494c8292945b488c5ca49f1837a4f944f88510944b11c409a4937926e11c49794a0194024f144c84a1b8c0225fa49bc147255523860148ae491b722740288510919715842e8927e918b37842ae862f2159229e453845b08aa395a453cd17089a346244ac08f050918e603f923c864f05ec31c832690b30964883484b8b6a23ec13a481780be09723f0c7e108fd0dfe103837e9007047451943238c6a0c8a0c2c1850865074e0e9810a8ff7009c925874a83c7078c57f47ef824a46da3f6cb8511f51fae3348300845b1b8436c850504591f7e36c82e514a5)) (q (ReplayFast.packedGroup 6 0x2982534c1910931299612892ba94c348ac56b4369831604d21b1c36906c60a020c7c18f1159297e38393d494b30bc4a904a4f837a01c24ebcfdf0ed61da43dc9005149e275c68294031afd293e6b88b991acd11066a08d491a8a11047904a2f80824eb2516c46914c9063e0c78d4d18f606546bf4a2b8c32184c8c8418f9456064c0c78cea945733340c88f16942b28540c98191199528566748f1493e332ac0ae8bc893db0f641fd848693d74f4485042ab85564bf422e84451ec1278e01293ec93072b1c6408c6108b63daa4c0c54b157d150663c8d7d293222b2124c09f081209242a0489586aa19cc4ab89548f9710244b4896b21be2472395cbb711d90f5e6058e071c12384c7a78b66879734644fa8d15244202849d8864927fe104c4228d1b19ea15c41e58c6b079a0f5c68981711a390f2e67a85710aae188401a88951a3a0f2c68987cb0b5a33fc04f831514ea1cac038489582e2106e1e28d1286cf150c81b87e30d85075e0eb81cf03be117c171908105790a4e1b3841a81df0a4c07741e583ca2252043c0cb010d03e614980f889570a4c255493f8aa240421b2c3651fb924d60eb926c92070044a8948a38c2a2dba258c2930961221e386901e8fbf1ba43ef478986921e22333c66711451b9e0fc888689db1b9c276409f8812027a05bc037016e069c149898091fb1f9ca3843178a760c5a45ec4a9298d212e1b391628fdb08d4a6847e1a41209723d7c03718011d6e3d789b08e831adc53d473186ca4dfa20dc6b508351ab63578e8e8ac712a48d84545a3ba315206ed28101b912561988df2887f0a4c92a442f8ac22a1a1cdc23519d90a0e5898b3685030d842048c4284e72ca444741c3a6921c2c35e864b0735046613882751f8223ea081c1190bba040c25e81c307a2149413980411b6224fc24882f112c509ce0e183c72582040c29283f907a212f4087870d0bba491404f85b510462b6c4f684950d16416c21f827123260bc410f8902838749142da85dd109a1c3435784af0386040c25e810f012a416c32a8041038618c409a88fd1be104662ee8103023209cc83a82810c961312140c11904e617e414186e3021e1c3404f85c30d820cc421789ea84e7046402086e3021e1c342ee8103013e16d42e191bd04e60fe48cb828129da1b0419889ea8503025404f81c31f96435c1878bef1141046638685dd020649142da811904e644743458eaf0a4a1fb208cc5dd020649142a2852502320a042b1868b206e134c11487ec8ac70f4438685dd020649142da86c1095e3abc9308e711b1104662a2934f021e1c342ee85b514be2d441a4868b062a3abc08c4545821e177492285b503862a1c575905b05fe103ca1c44958e1a177492285b5104627b49bb868b092a149442545039536412221fd2450b6a465c31b85430a0a1a2c4258f97258d10be0818525248a1c342da86c1021e177404f834929da134c3f6880d1d5e01047634423900a272a08cc2ff013e097483393b6821f2d3c922870d03c22bdc9b886830d162e4a081d245021e074408185dd0e1a04640f08af723121c22133c5dd0e110786922911d0d161a0c9b8411982060f1c96083f907a21c342ee810f040a073c513811903c108c672b8e43087e285472641e1a48a027c2da8273223a314400980170ce61a2c61c875b0f6610bc0e9c43f12c504662008a10821f1e0c081c03f0215027e2038103013e042c0f0811903a6043c876823104ce09a60208e0e84cf1ae435985b524c2491456d8eaf170a4f92118c4d3062a3fca0f0c11903a6040c2da90e3248a0f541e8807301f6473c036896f0a89043e04f810b020604640e981e1229a01cc1258db114a2043a0f0d2450b6a498435986b900e61bbc036806b07fa0f4407d93e51872078421182ff13ee41642698a5f0fc21fb4020951083c33abc1718de70082540a04fc119013d040e08c85b521c607841349261248a074c11881cf0402278c1a785dd0d661ae418a826704e6040c49a800f0026005c1fe83d10fc230e43ad842f1a5228ac9d8426783c216d487182690462073c4f185dd04020d3c1338503050609aa133c1190b6a438c13481d3248a099a134c207046107860f0914d0ac616d48718269248a04640e982678b32099c883459980be0bea2b1c5b504e6005c871826902320784a6a914d05820bfc3d48a1084d307848a685dd0232074c2da8231039a080413483d11b62140c139800f0ce615163f0858d0c1d140e08c828f04360c1488342699fc2177492281d3237a28bc04580b118ca260c15b874084630f5407e41e18232027c085416f9bce0bfa08cc407046205bc08c81e10192010414783d51fd2313c2ee83fd0ac63a0a118c5b503a607841b4811902de2ac440b854082df04640f0807301920104147821b1169046613481190dde078407d80c906d208c40e9896f27fd046613480fb00e601ac1e8816f03c203241b4823103a629445d286e90dc6177451d81190a06134c425880d002e1cc43f642698a8a09a22b1c5b5043e16145a084c9098e107ca8f454584ce0782134c16f07aa09a40f082831fd20da40e985b515ee177446f8b7711da190452794148a070d3c632426983c2294496c8f1e84cf0da40e9805f097105be0f083690462074c2da8ab102de099c40b930b11d9099e731807300da368416b8af91a31) (q (ReplayFast.packedGroup 6 0x1fb61b193e48fcb0d8c411474d86c61d323f1c3631ae51e561b191908f170d8c7de477586c6455a3b0c363165d1d761b18ec48eb30d8c888474786c63b22384c36315551bf61b1898c8de70d8c3ba464f86c6193a378c36312dd18b61b1862c890b0d8c242405b86c6016a2bec3630af91b961b188508dbb0d8c41546d386c61fc234ec3630fc51a0e1b187608c8f0d8c37e463d86c61b4a31bc3630eb918d61b187588c4f0d8c38445f386c61bca2d7c3630c6d14561b186f08a1f0d8c372450b86c6291a278c3630db9139e1b18682899f0d8c31a44af86c6189a08ec36302390e6e1b18514871b0d8c267411186c6044217bc363095d07a61b181e885d30d8c1c642bd86c6408c287890685770aec2a142b189ce2e444ff89f309ee27ba13ec3c90d95067627b81f316e640ec0ce40d181a20e0a116c45b1039082e32380a08303005c8ac865503020f0a0c6c46f2235037e1b187e5002e510206dc553056103461b1905b0692082c1fc8783012a1014203871501a2167c2f39111049a1d3417c8a092146201c08c828b01b60b641b1874d2761036e407924d1129034682d820b07f21e0c04a8405080e1c54068827d01b61b8c0208a090bba037c0c6831100824ec48bf84f0831b0d8c2d780410dc61ba4a2c90750c7a24349d840df8692037c15e82f91345037e1b18fcf002a044c61c847d0852131206dc36304fa034482d834907f20254203871501b623343ac86b3002e4b544aa40db86c609f4068905b06920cc4105878309520fe42038095080a08b41ea85d50bba255c56d866501b6048409a917f086e0c0411a8257042222b40c6850b10d2250c8eb80de831b51e49dc8931031a479206dc715069213141b1809512ae19946b980db06021d54456812505d10b6648e8869053a25aa116c71507f2416c068827d080e428c1a48095045a203c44a422d81a21c5435e8685110e09f41058783012a101c11692d5284210cc3288962845b034438a86bd0d0a221c13e905b0692082c3c183f9012a101420383d92a6a005ca1082d9045909f6068905b0692082c3c183f9080e0254202871507a2289435e888714121a1434382f707220e6c4568a9904fa0494050439b86c60d249738ac10646005c00a875501ad0bde35e8685214628941a4822d098a0b6497393e31f9e0b8c008801726ba1e5216cc8ad153209f65b682f927623c9c300893d129a07ac43a422d9dde0282068c36320b6082c3c183f9012a1c5431f86bb0d62211c068846f244215941ca84ff001a010461c8eef02c7344468d8bd914e60b72068c36320b61ac435d863f06920cc4105878309520fe404a8405080e1c5413e86f1095e034417b84bd045a0be4336850504ae435c030902907b20ebc456812505b2058a116c22d0622143217bc0d104161e0c4238095080a101c17b88e513450bde77782e885b31d143a387cf0f161a7416c8865129a43a44a242e9923a21a44b5829d073503461b1871520b61ac413e84af0de21aec79f820b0f06211c1fc80950d3217cc7db828b03b203340688505168a0ba411a866d179a123c8ac813b1dde0f0c4eb82f68be70d8c82d87150d6209f4257820b0f061bc435d863f06920254202840720fa0f645d187d1142e12f4814853d0fda19b40a2850d91422174485890525e207bc98d427da0b61aec1a4820b07f2101c3c184050082143490385f304fa1e7e50b921e84fb09e442386bb012a1a644d182351dde347413e8cfe8a1b0d8c020884706921c5428684370f3e268e0398ec68f3f010411a82f9247e1e6e79093fa8f2b0d8c3c784a703d21e7c1d4478f83be268a3aad37b2811103e1b1840e861b41d487840ef81de01ca157d1e12795065e09282af19ba0abc19c816b0f2a1e3c3aa878b0f36065c16c919f06192ab619c889a9537251c8a6428586c61c4c2f78fc7155a0334142434389ee0d0a547d3d927cd1fb611a85390fda1a9c7ff8b4517dd2a2e1218be8919f158431890eb0a861abc35a850487670f244674311846a01cc5f742b3872211da07fca8b1a820f4c1888d4b1516350407f8d4d18de2a3c5ef800325760f6c6868235049e2c1c3a58cf90eca3ecc7da82b3076a0eca547ca8f04863432547cd491516350407f8a9b1a990c465458d4101fe35342c48311237e35245478c6f15371df41e28d42909314bc08443119516350418880ff1a9a0f4c1e28c6f1a8635243be82350476212467c4a8f95160f4c6a04a8b9516352ca128d0c95172a2c5ef84131a612a2e5028d0c903b1164050431186223504686881d1a9606f45028bde903b343418894251a810ece680907b1a850c46204896b1a1a03fc6a686011a9606f41e98bdf18de0f1414c8d4281ff0f4418883b31a9225a42ed896d09ee03fc45643b3880a0c46686831120b60ecc3e6c041232643c414043b39a1a0c4482d809f23250c4640e8d411a920f541e3840b18de06dc6a183db00fe22b418883b309d625a2188cd4300fe34343e6873b0eda0c245ef8311046a3f7a543c4f31fbe3c843b284ef297520761b18d411a92343406c809f1a020f541e38c6f036e350c01492790e661cec7d98fb50f76207492c882f04f6132c69280a119f218bc20790bc94f700ec57c4499804e154c24c4a77932e3bea539c5530a9a3992535c25d04ae1f8456492e494c30f141fb436386c6) (ReplayFast.packedGroup 6 0x1024876869287c30f84531451ba46a06c2109d2ff12a105866308ac7130608b46ba41418e0212ec0fc81410cbe14ac33d87f9042621dc82c88ad024a058486387450c7e1e344a592ed19b9084e28d82db200213a445688710426002c432467b8e0212ec0fc867a8a57219c38084bb03f219ec3fc88888a5325a445684f712d913f621d8e1a876f46347d48b1a847b0e8ca7840018a5208f42d283b7000238bc2fe8047170e3102000c529047a0edc2bc85fd00020fec8aa8fc30b0a123442184938b4a154c02385c9187a204c40d84cd150100062d284931026206c7da876d0aa615e427e8e2b099a4b249c783db000245542c28843041d13f69218a191b1a2dac60744938bfa49221dbc5790c2618642e185fd0abe49341e98a3920c208d41fd90871f8616147df800d002612042468493031a0e5417b84fd150a10dc89286df0eee1dec295807f0b4a22a4399873b1f663ed440d83b710761be45ac950104f636da41dc83b1bdd22a645483091b9522a600e923b0612064468a477b8bfa1dec6708c83193a322c34f827b13391dee266841710264dcc6538c87191e09ec3bd47778eee2f1c5e28bc3249e2f3a3bbc52b18ae2f94601854f0d3e0094534452b8b4a133429584171ff51b7e2d282c502122f4a35fc55d0a2a150a2dec1a50d7d08f629485790c2618642fe83fb210e45547e185851f7e004c24982f70b7a0f4c7148f25187636b411e855302122dac3ed876916f240145248ef68b7b184c30c85c307f6421c006852907b2157c926818d20c208d42bc8fc309260bdc81b908700263efc2c291550b7a17f445486df17fa336c7228db50eee37a236fc6df058a337a454cc5305ae2f8a294c5790c2618641e2815b0a520f9c41480131f86124c17b8843115216544764b8188ca194a5bbcf7f294d2dce10290d496df045401b90d50342069c05791fd02a207a25b5c0210472083a5b1c46524612d4620284c8969f232ca4e4b498ac21ad42ea857d0a852d168d1825c96831614549442788da18bc2134b39949a1d2a597c55d0c32139c2ce4b2d82fa4a0a58fc4ab25192c661cd8070962f08d43be4b078aa613e23bac1bd261a1dd2514c6a3253d06ce0bd83470365089e86c822714512bae0fd935a941f1c4430d4a0780b6421a04cc3c7013124462648d16921f4b5c05048f3881206f402f859e8e6f167c18844ef82f2367a135c55321fa083a01cc40515d6243c203809501a21c3401c84ef0a4e0fe41e983c507a2073c0e887370d6248d451682ff060a3f4c11a826b159e2594474ce5b193e395c3be8e4284d70bfc7e9834f141e4abc1358c5112ca290239bd2350d8640b4343868b206e1cdc13a8271002e0bfc31a822923ed1cde567876289df2bac0c6800d08de00e4262890f01a21c349ac81b9145a0bfc81b82f7222a2a4a01cc3d315d648d427780390d761ac431f890f012a1c3439b88e908de13fc9ab943900820974777949102c523ae8338ec691d300e4277873715d648d420380d10e1a149c0e88acf20dd1cde57586bb121e101c04a80d10e1a488401a8071028e149c02883c5039a4b9439b8f9089df101c277803507f201c403b800300a20952277caeb00721ac4487870d09de11bc27f803909de23a457584070082378412c8ec691d32bac4749289001e0632474c70d15d61ac4237890f09fd13be57586b1121e1c34883862704b900e657580950e1a00e41e886c30d0e1a2c50b9235066b09dc45640398e1a00e41e886c2807300e4575890f080e025406886e30d161a2481b828b18a222b44888073220e1d4423788ef11d223ac479833509dd244612a825307f2000a01ccaeb012a1c3401c86c30a0a175420789070a2a18c409a80411be100e6487840701a240dc2bd8911007600d401c825d20ce1d8a488c90f080e40dc2bd8911140e2842488c18d15d5112e22589111a2a110c0504acf80823edc62842ab959e0aac6b780a096073abc5294af7843e1d5257ac25d15db334c12a4aeb87a223fa56dcadb15cb0284571c2cb00092b6e1668d2095b31af4068942695af08d42cf48ff8e1a1af406888ff0d892b4ea5582f495a3038441e4acf85563d7c05084431ad92afe47d91ac9577025409a4ab585c24f8a488c44b088a117472a490f81a217742b286c50e1a1af447fc68b012a0d3a42fc90f122223fc3d2885e825704ac05044ef89de387a2ccc63f0d890d8e1b1859883af0d8c0eb411986c60462133c36304cd0d9e1b1836694570d8c515480386c6200a40bc363102d0c0e1b1830291970d8c4654ab386c652fa35fc3630d7d23ee1b188fa89ff0d8c27f46a986c61aa248ac363122917461b185d08f3b0d8c3ce463386c618ca24ec36309392ac61b18ada80bf0d8c02f4aab86c65332466c36311992a561b1942a8d9f0d8c367432386c60c8a523c363195d283e1b18c7687130d8c1c4464386c6190a4ffc363152927ce1b1920c91730d8c45c49ef86c652e24bac36312e9275e1b193e093630d8c758498d86c6400a3d7c3630f5d25be1b18f2a92af0d8ca2a495586c642fa3adc3630eb525161b1944691430d8c9e9474186c61d0244ac363289516fe1b185be90bb0d8c4d8485186c6425a22fc36308bd20ae1b191348ebf0d8c3af482386c6358240ec363141d16de1b185b68b770d8c2dd480786c64faa3f8c36316ed)))) (q (q (ReplayFast.packedGroup 6 0x28241f282bb98a24ffa052c2e705761b140d481a30c1a06d4037805b1412428c041846107c222e4129825d0af60294067842b11f60ef41fb815307550296037805b01060aec36290a308c206d482c80a518a208d41a5803b1f290f861f081470dc90f86215809911f50d2e55093f48577020c02d806f05ce0d2c88e83e10d72068c0d486b30a36095412e87470dfa14140198fe10d3a177421582ba8a370f84052875888c306a40d18ab3155222e21f0c083036a41640528c5100b63e0a1a5c2e70106016c03781b522920d2c8de91bb20f631947c683f71fca01f412e42e7836a029405ac0950815023e30a94448107020c0da80950bf217bc205408380de02d4041808f016a176c04140b580b601bc8ba821b214643cc1a58b928107016c03781b5012a020c1a582e7016a179c2059077230e1e7c2af9352816b102c83b941b20fa0f848c3917107b2087c2de87d1016a3e821f0d12704b90b9e041834b00de06d404a86b90d662e4c10e85dd0baa1aa4a0d840a810701bc36280830a7e087c847828f1f322c72041c6c500b601bc0da809526e20f5420581b7230e08745a2405b8a3611841f082e700b601bc82c8a090106074497c828e810706c497c80828a370f8482c82ff036a0294628834b0662016c04a93b10c8e3f3c17282e30a36128c3df847b23c2548228dc0a500b601bc0da8095099211f42059165098e0e4489383a1276511861f0834b00b61ae435984610dd223349d883e1014a0d2c03781b520b2535c97c8c5088c302941f086b3036a416435c95090fe2016c1738ae7066202541e8840b0bba1e041f6911708c24ec44e284a723c22962230d0ff0eae11f21f2d44520190f86173805b036d0b9e0da9059014a464c173834b07ca3f3c1f083d52146029402d81b5012a0f4c23e840b1f9e112c0ef80d507de0faca4284a7099247843e443e580b64ec41f080a5036a416404a916b18a10f8617380a500b601bc0da9059103a0bfc17181cb27610b9e1ea86c4847b3f8417f40a58bb601bc047d4450e16118202dc05b011e1b140d181a90696183403781b520b2025417f823d07b241f417380a5029d0b9e504824d288a0a2c6288265a1da04e20a7c14f0dfa095a11ec095011e416417f805b26d63f4c8f086c50696282403781b504ca029411e426594120934a22855f0bce1ea4311875518a2540a11ec2ff201a095c6428c5105c2540a02dc0951466023c82c82ff0d8a068c0d4834b214618340da83d9014a08f4006801300b61bf41328a9728be034c5579528847b06d404786c50c1a02941ec905905fe068c0d4806f012a04440a7cc85134a07a404894048223056c9ef40a59566468a04cc04f2345023e037814f049a092c08880a50262023c82c8f8b05fe3214a6a82e70442193c86781a70131053e08890f318ca029409885db07a206d4047806f20b202541478c5105fe053c12b807d0f523014a608b37219e225c3449180829f3f949cc814b22d2530409c41118bb606d4047806f20b206a40d181e90222053c17f4111a34604443ac825682230b9c17f40a58bb60f440da808f00de416404a84c90b1a0bfc0e58138811f0f440da90590bb6464c2ee85db036a416404a83d51f1a0cc435c929f13d2034c1f890cf156243b44b78a5880fb176c2bc937080df19ec82c806f036a0f8403781110a360d2c04786b90a5608f40c58e111b82385c649807d004e176c052873b0f7620bc70393b70076044c4a2862321861fa41f2451b847a3e34088423d80de14ac0da9059035a0f847c141118a5606d42eb81a700e6044428d823d220d146e29585d70342069c0f4807300de06d482c82fb0a360b8c31945d78cf6175a319ca0b2351175e82c81b50bae18cc03986399416302a319d067210a21822ebc06f0a5606d482c85b50c661a2c8dc834b02263e0c83380410cb6175c581463380de14ac0da90590316134c039807b002e441c9559239086e0f849758c9311c2381a047c08f09a501be33d806e83cb1a2c4a2406f8d8a14ac30681b50d32062c1a5806f0cb6385c70a8c93004e155c24c8dc120fa382c31c8fba80df41640da852b0c1a0d2c8518a09128a1af403781a3035202540c58a09214601cc88381e503be0bcc519863310c20f6483b80cd2a6918ce03984c31f2a18cc38d41e580e6441c0888fb7255621843758e171c221164703406f835241f40f291ad0222004c037910725560f6233dd0590609191e9d882e127fd14ae29581b520b21caa295d059060a4ffa28dc1b520b20f862ed9066836b02cc0da4213a69a39044cc41b5836a0cc4109820120b202541f090a922da032406380c50362433c1e89235243600ec851858d102e22bc953831118ce1c8449d43e181e601cc035806d04260f440da820120b202541cc939f0c9e146c9b584af027a428c50492ab07fa14ac125918b07c114ae039806b037a14442c2849f0c8e47846f282eb0502540a1f0c2810a5506d610081b48427080410981b59f1a06d41cc90a884270f841a5840920b2025410983d920fa1f32109c0410662102404f90f121da084c5c443e1a0b202541f090a9019603247c6867b0b8643b43e5467b866210241ec83af0d2643b433d4693924e263c4ad897103ee1e8487a467ba05625421f0c3e1040201cc03593af034603cc04a905903d204f4295c3310242) (q (ReplayFast.packedGroup 6 0x19ac51e864d069616dc99a41819e4209ac75e414f8a4a083201ec6bb045e053c00885c50036003c14883d900b618c480c86991f9600f40398235030201047e4813b08ca3bbc68e80db19fd060635d822f029e0a4402d8fcb007a00441ef817f0d6e0d2c4f7866b05da19a428884c70aba10142cb417f8c620b0491f915f0d7606040bf822e83030604237864d086e18c41608011247e0d2418a830720321adc35d86b1029e0b0400a915f0fda0bfc186903129ba094c5184181a5e618c416080110d76053e148822f0c620f640a785390c9a06041608a03002e3ebc1e14181829e1934148822f07b218c480c818122020fe41f389c5097d06060a7864d0aba14e4148822f07b212a431890190d6e0cc40c0831506920adc15f89ef06961d6c17782ed027627641e1809103d220fc292930504b230bc62892a6857f08bc14883d9029e193415f81818c620b0c6918180857f053c326863120322d4415b8b470816430c2928a4705d20dfa0a7c6310d621adc117829107b20afc1f890190caa11942de813b029e42b46f08fc90816005c0488fe501a214941ef8a4704b223aa0a7c631045e0a441ec86b10d6e0afc1f8805b06960b940a782eb081603441a742eb85862c4c2028fea829f08bc14883d90d6e0afc358834b0cd219ac1728631203219541f885bd069227242cb840b0a4a0c44288814f11d90afe148822f07b218c480c86b70d620cc491f82c114060c541a480171f920d2c27f82bf07760fe446f42bf87b2005c7e484a9078614f45bf84bd27950a4631882eb058600440c6863105d60afc148834b0d6e1ac446683e505da0ef2148c3b3052110c67708ee519761df476643e58766159435b86b10c4d0ece31882eb0aca1adc35890ad06960afc33482ed215a2334161861b0b3a051c12942eb86920cc401c82ba852318c42b287810072102a117c05b0a364b5418a822f07661adc1fd863105824ae41a49019245e0a44865840505d611821d9c6b70d6218c432681c309ce0eca148c22f0a360c547fb86b700b60fec31892d505824ae41a49019066248bc8468311080a14ac25a92a6845f016c28d92d525720d2418a850d1efa0f942eb855d052241dc87c8c51138a084c1178995062223ba117c05b0a364b5418a829120ee175c2ae85370c620b0495c82e105d608bc12e9029107e17ca148c5d70aba0f9402d851b25aa14347be863105820d2418a809b0d6e1ac419885e705c20bb414891732a1210c42408073220e47ac42f8213218a0f5a218c4310426190442f45e78aba4b547be863105820d2418a809b0d6e0cc418885e706960a2c4f7866b18a20954218821310bd179e2ae92d50dd22d1ca4b82890062077c56945d78a1a46d21f2c3e50a1b0f4c407850c8ba33c8460745bd8d6e1ac428282ed0b6e241a286c64d0c62016c28d92d505824ae418a83c90d9625641a587810a1a102a295c25505c61182286c6310c9a1e0490382c120321adc358863f0c4e445444e8a3d0f66149436982eb134a0b8c617850c8a3718c402d92d505851256282822e88c308343694181802e0f0c29c818087e31e041dd8eae84df12a47b1423d899221620dac00f1549016e82c805b047a0c1413781b507e2419c59d834d8aba0d321f8d059047a0c1403981b50c710f962b2939684df08f402d83f107ca09ba1f8c23d0cf50f9635786b50ba22632173c40f04a908f611e83d505cd08f60da805b05ce1aec0db8f8d07e20f9482c823c8857095412e805129b908f63158561047a195411a84370bb611d4567940c87e3016c17386bb07ca452435786b520b2025417b804107e2192c9d1858d0992045a1f8c05b05ce1abc35a82f70d3a1aec0db83e5229218947c7856120b2150c570857f04aa47dc17f43e580b60b9c35d81b70ac21abc35a81b50b6a0f943188f93171a10bc2ba857f0bee435c48f43e585ce16d402d86bb0d5e1ad48dc94d504ea0f9417b920724710f962da85610dd218ac57b8b8c87c338041658d1c8757482c17f434b8d6e1ac417b42e785ce02340da9059012a1b9c1a58951138e1eac3fe888912d10d2e04a90ec85cf416404681b523250236046900d11460cc482c8095057743b49e541179cae252470e40b59a3a116c730408d811a06d404a80b50c26102a05ac05b011a15749ce408d80b602d42fa85f1120e023408b923905762abc91a8b00822f023405a81170577016c31787810bf206ac8dc872d0aca10ac88b8b0083574b7c7e74117836a416408b82bb1f1609740d58fe525110aee05a8117011a17c42fc825703563d2c0db41ab80b618c40da9149028e0b0a08bc05b011a06d405a85f50be2241c2fc9059012a062c8dc872d0356010408b82ba83572bd408bc04105cd023605a83ab0a76045c816808d035a0d2a046d02d0356069402d85f50be2241c2fc905907e220746c1811d10464bec0a98151011a0bfc45c41178bf237648a482c3022e40b41f8881c8697016c2fa85f1120e010482c809506950eae02d85f50be2241c82c80950f0240b40d683aa877b144442c43ab8c6218bc020834ba8660b9e17f84c91fa6478452042bba81e1baa05ac05b036a0aec32681c301690aee82c809511c640b2052c39b1139020e017802b1a1d01bea5a84952a1d016e03785db014a016c0da808320b20aea037c0a50106016c03781b520b2) (ReplayFast.packedGroup 6 0x241c0bcc5a302f100f69de803d11450dfe80293731c6909a601091d88183258c26d896c800303041c28181046a17f413486190c260f4c1e2800106fe2f4c5368c4c86ff164c11a85fd07ca4f042fe8f5b06fe39121f2d3c119b639147a380e1008a4aa2134c0c1249a185413482d71afd09a6060861516a211bc7b940c184d20b5c2ca859307ca0f4c30a82690c7e51141f983f1249a16542c983c50a66108468a8d1d0182344a210c5930b2a14cc30a863f288a49340708c7b18ea0304639426996a20f1423783f307e249342ca86150b2608d42fe86190c260f4c1348a552782337a1f9c3d307e50dbe1b7933687e70fcc92681810c2a10845f582d718d110862fe818107e6108411a8a7f0efa0f146294107820e1ccc92b4421a49a08d45e08bd707ff153c9b9881b0eda4cda1f8c3f107e711bc5a843f187e610242c9859507e210141e28533111e13a444843f38c2a1024a22889287e316542c983e588c60e5400886190c261d6c42e8683148a123c26c43bf8886111405043bd9a3a0ece16b8e6884d317f40708e69058a168c1df93b0849f00cc8d18ab3026506062048147049e094451c8235080a132421b8181006217349fc826883031014264843704a228e411a940d04a2101430c8181049e010420483bd242a051c26387c322fe0eca1dec6151472186412780410b2a164c1de43bf899e150a1dec4050812131c1b0828b230e16fc1ec43b394a62b6a1bfc6bf0b46011a1acc40511690d3620292e883c7078c56d43238c2611cc104431f857e493425481210b2a4dd41088615046a102418f8fd510d207d48f289310436088414087ff022304441ec431f857e16549ba803709520484108840910d20e8c0fa91e50992131449883ff0442054c7f883dd15422dcc2f9430d87464b547be42bf857e16549ba824f081221a41758fec85df2f446258c5d0efa3162175c40521d90afe15f82eb081245da175c0171d660afe2ca93750b260afc0d381a10dfa02b486782ea857f06840d3803708120afc1778b0902a62252177d4a70b36499215fc1a703421bf459b82bf0bde143a175d21b049e185411a85fd00c645c41729179132e30fc79b80470b4a0f2479142e5a2f2265c61f8f3719f62c1c78e42bf806e2cdc11987d129860062134c361281906060c08269114628aa0c0c40508120604052c0311fca4c3c3f980a4830309a430a8593046a2d442398465086e2e3c20992210812503475d804107b218641fd86bf06b2168c1df8ff706c2485485e869918e20602134c4130699082630c88a0830f155489140f5823e18c48a680f50aba0bfc182822f05c61fb407980fb2096214207ac11f229a18c40c381cd039e074410480f50d1640dc31282c30022005c3ae87ed045e4e343db41d7823e1b0a07ac0f503ad08be7c594aa81eb061c0e681cf0fda1d7407a8209023e4534204863105fe3e2c18286551476095c83d8217147a478426392a10c1d075e0c381cd039e1fb43ae8209023e453402d84090c62046c19682e505c222b431282c3060a095c10b856316ba1a3a07ac187039e073408f86310d6a1abc04f811b065a0b9417091ab0c4a3f3c46689752a3e2b84104914d05de03d4a554187823e102431882bf030e1ad4357809f045e255c0eb82e505ee09a4196862505d50bbe26388bd0c1d0bae3ae829180821d8a134c09f03b2214413483d522d9061e318811f0522507c42882e30d1607a418f818704d32d7c0394187823e40b402d829108be507c17181e922da3acc3188851030e2e5c134811f229a1024191870d060a195412b8217147a131c403429183b209a408f86310522046c840863105863f3c31282e105ca047c8a683050caa032c06381df03b2101c3f6847904ae421c5ae429184d218c415f811f229a41ec17f829101620f62174c6cf283d0afe51d80c9172d0a4617186371e761b3a134c11f00b6453401c842084b3401ca01422f8f02032c19141e78e1a1b0a0bfc2e505da094a08fc03d0c62047c91f834902fe079c32a82ff04c5079e318811f0582005491f8349062a00f435b86bb0d621934a34829108121d3417f83bd061a53720bfc11f0c6200f435d817f0caa51a414881db880e43b20bfc64d0c3d047e01e817f06960b94176811f0aba0ef208fc17f06960bb4172803d0d76047c0ed8290823f05fc1a582ed05ca00f408f81db88121d341de411f82fe0d2c01e86310caa10dc172811f03b608d44b293ee83b700f40bf834b05ca079a0bfc6bb02fe0a44117811f007a18c480c81db0c9a427c09d82590586005c5804259862a0104183909f00c6395c2e08fee83b71aec0bf8291045e047c01e86310caa10dc0209071060e0c540d5c9651fdd05fe08f803d0d6e101c8f084090e9a18c4358817f0356076c1a4830504d1076e8f082c3002a4cc424a8bf711d906ae2038631019241d490381db040e0d24428417f8c6240640bf81ab05c61fb20d5c11f007a101c8f0826882ff10243a6825d08121d347a4411f8cd60d2c01e8b371fa63f3c318811f02fe10cc36583f30b0a4c9c4628f6e82ff00f47e98631023e4b9c35b86b1166e15f4335834b118a1aec0d589db20321934903878122aa2c4c5358304807b00f40bf863120320964185875c84b318c412c82b78aca11bc32a42598d760f6435b803d080e05fc31893250992))) (q (ReplayFast.packedGroup 6 0x4e0c18984c7159a0a54020828715960d749c28bf9124e13ac492435d89924e0c1808073008215ec2c282e10d7e53045b04313808201a42bd82e10d7e317a143c815060201cc0c5804106aa436c143806920a60b84a8c4287902a4e0c180818b098e2b3417b8697180e452c5e58b410af20a1a12fc32b0e26010430d929f0b8d0606195807303161c6c3c991070b0a131c1aa832b00e61c6c02085db0e6a4eb43a88609270606020b2c18b02ca0caa0f6c0cb10ea019c19581ed131e4c5c3808125201107b60c58165a0b603441aa40cb8812032c203898e819710244a687010976032c04d81ed0a421fe43fb874920722ab2065c40904be24a419584bb0e0207b44a6816b06ba01cc103818b01fa02e4065875312e614840b289850fea1f3c8858397166e2a4c2cf8125121a080212fc40900e62534195804114a23fa487880c9142e097c18986a71326059454d864082cb23dc0b2893c86571cac2048e82850b0a147fb4201848a2a2a0bad2db02e907863e1822311a5074e8f0927c83870954952825c815f08048a380af036e04c4a6f414f8002176c806912b0385024e0008a37182d003e007805b0ce646ea007c00f013e46f4049814f272221840bbc05b0e49053e2da82710126003c04f83490d7621849ff4093a376024c007809f1545024e30a855b0b6a4a3c83d809f03c21c34514400fa376027c00785b5029e024c138834914ea1aec00b805b026605da0a7c0930d72053c04f85b5237609c43458013000218441c483e48127053c04f85b52376005c04982710d16004c19583ad092e074c00083e4875b053c04f91bb002e14ec2ad8a9d07c9074e04f91bb002e16d4138868b01260cac3ef907b251e003c009807103a60bdc0a7849716160f920e9c70f0e1a08bc94f855b0d45053e8dd85b5002e09c400981d3060a27dc56f814e83a70c1401f85b52376003c00b809300b604cc138868b20f627dc1a4870f0fbe0e0458181cf0c220f44020926b094a250482487b303a5053e04f85b504e21a2c0a783050d76158435a830120b63abc1d68781253d053e8dd80930b6a4a3c138814f27560c120a7c09f00b6252c17d814f0d9d0f9686b91ba87c7044c59e43cd8ab201fc54343858002095a1bfc7a90c450dbe1fe8784869b02cc3214323904e256c3b88926863f124426042ef800228da164c05529f90afe000825c8413229c68784511c59075e5f4920f17c1063e1a582fc830349d413a4109a5460bfa05bd1e11bce30ac8b4408f809a0fda046c001081214b2000c2eb000218542028027011a4f5a013d1992795000600082f9069900060008027057e1024129921522fd01167f280992346013405b4027808a10dc0008235011e009c17593ee804f164c0c080410c320004022808f086e101430a823502120f2487680268213023c000804504a2060421b84050c2a17f411a90ed031d023e17585950b2610240c080410c320004022808f08f616bc2a185a30c2a0f1451c83d30bfa08d4177928b0212339a047c40521da186451c83d30b26060402086bf1ef22c842c9818100821afc2d180010c2a17f411a8699268e075c27740458302101402085950b26000430a8235008a082404740ed9e423cda022c6190b1a17f431682c901da011482683e30b5e150c2d18ba70b92206c3b68fdf0e963342022c5fd05920fec02240ed8bfa0b241fd831f008b28e41e283951ef20bbc00683a90646339c6bc8f571e9a038402280ec864704242d28f590fb23d4a18fc619004d0b269cb81611e423cdc6ab8f3307fe3ce20c0c2eb030108b6202858c8303000468b86151cb617f411a802b030217f430a80011cb608d42c98595045a0b2464f82c50b46150c3188a408593396c2a98d170bfa0f341b78e42845b000468b86151cb638b42ac80010bfa08d499b8f210ed210dc6c99005161a194a0c7cf211e463cdc95a8c3e804f17f47908cd11e6e3ccc01382c50fb2168c35f8f38830339743ec8e5682f3047c3f3404b836e063a01ec279050100261168f20800308d44cb804b0c2a00040048179007a21020bcc0010c2a012c0048d5d05ae3d0a004c6150002012c0c08c45004238cc20282350992131c423843708ce12048268f431e5e083c31087650ed61f5c39c922708320b4c74480091dfe27341848cd4809700040c08615046a17f41bf840502f24134164831f0992131c21b846709020c8c79e8c471b66124c010810900863ca429785a700961f046f143238bfa0b4c1918c411dfa3cb46d781090c422dac2d3876b1bbe1f7491384151d0a132c4e689ec86471f640108a832946273461942c9859218540008179209a060411a85fd07924dbc40d876d07c90b2630a817906fe101402080010b2a164c1ec861909921f8c2a18b9f0b6d05e61bf80410302164c11a81790c320c8c35f8f7904120e14590417986fe0b240bc8a2b008218542c9870b268e111c35f42c9800206042ca8593046a17f445192510ca611cc2a983e50ed240142e585c90b46150c31883f107e63a141648efc87e71a9480e43f188821a946ac43e5841e4cdc0108be082f3022c1bf80410302164c11a84090bfa28341f286990e16016c35f872f02f10f961bf80411642164c30c86be86ff00040c08c0f0042154c7178593046a17f4084820f0c32184c2d187690d7e0dfa1c2c5fd0d32) (q (ReplayFast.packedGroup 6 0x8dc1ca846327064184202873c846f10141c984c88453139c0b3420b98a21d8a0fcd3650b3d07b6034876282e301cc0b89221194e4ee409182d718d505c664c8c9f03da0f4465283c502e107b61258c7f192207b463582d7194e48645c58437017e32720f6d235277105c65328ca3193215bc64d8ca103da31ac91a8ca726d605c464e41ed993e326464d8ca105a20b5c64a8ca7171618c43319019193a137c2a441e387a207b489383d100e601ec06c82350ff6078a0f6c07b03c601cc11a8a6515120f1464d8ca103da31ac99b87650ed23ed4802938f1f76133434f8c9d1716329a0f6d23900e62cfc653824b18fe2994651857108d632740b883c51935078e89380d900e608d45328ca514e62bc20eeca4710a1071643c81dd0415070617b83190c6906ce1df8f6508ba35c20cecd3d05ae3bca0ccc2d105a602820c6c75f0d6a14545a441818ab609720a8ca0113a904b60ec942c820f128c24f8151210d028e05d80eb211244da012c55309e5007e0c0801f078a486421b83d317160f44004802b0146154c0398235266e1d943b48fb5200a009465e8cb7192632e4964934107b6000c65f402580120f440c0801f17160f4c90c8437078a00ac0518553004a01cc11a93370ed240143b587390eca3ed40838ecf107a036489341078aa61df41da90111c220f6c30080031dd1028e6608ed31dba3bac082812c804b060400f8b8b07a6486421b83c5006a06340048553004a32f465b8c93197232ec65a84cd0906105c3b28813266e4d0411a92bb197d00960c0801f17160f4c1e285530012009470681c51d9613cc11a92bb176500960c0801f07a6486421b83c500120b4416580250aa604140cc819d020e39bc75481b3014648ec06c8dd5028e17120d9c7390ed62ce20cece111d9e13cc11a824525763ba20ccc0090596159413b819102f239ca0c0c63f02cb007c0a1c2d700110506012812d8322041a00fc01f18620f4477980091dda154c70b812d046a091495d8ef0803f002400f8eed02823bc41e9855f198606441e28ed524ae1cec40d83d11de6154c3be9011046a0dc46d141419dda00242a68247025b0f1476a83d30dda330a004cd0b025a34ec12294f71a1604b469d8245001231b469c83d11a7a1df40a1412d825a34f41e8814102ca2f72096c14117ba342c0048c6d053204b40a1c3c51a6905060de8077001231b469c81431a7a154c11a8bbd0efa1dac69a87b9078a3e7c699400987aa0f4c69c8d3d1a1634cc01780091a760504122902114f10026699802f079234d42d2812d17ba1e5c67b82371e42002413584370d3218b20a0c601028105ae3e38af282cf165c000859c82cb04b4685414380e608d41e894f6828324fc1e48d34825b28146994111a74e000487340e5840606ca045c135014101a647680690116044415188730b1e1bfc195804103f212ec0a0886301ca21dc02d870f115a0494394886f0cd60bdc565868b10e227ec43240e58116044403482a301ca21ca045c11100d20cac0459027025a05ac195808b204e23e408888f500e6441c254820706f60cc449c9129115a0d34477412d80e6022c88384a90656081c1bd8331204e044403485fd1fd2167c04d864111ea23e4988864502ce2d6c256408b80e60cac103811100d217f4020812d229a050c87880c914a23fa41808fff01161b3c258809b04521d8445681650b1e0d6c8688d2a82cb23d49d0819882870cac09681110302059447a814309760cac8a688f900e624e445680b316990606034832b040e04b41c086d70492453408885fd0422060447a814311f212ec66788e705c20d6c4f389390ca6434423288ad1d3a2c9c5cd418180d20cac096914d022205ae14b8927125603962c780e4825b01a42fe832b008204b480d41678fee202481c87f910621d2444d8abd115a016c47c416580d217f439b412d94a243c4064894706010446476806905464c02065cf9b115901a6476806912d60cac02080cb0f260c0409685c702224eb2096c66113ed0446065804106561c4c89881cd0a621e4c1808ffd080a3e6c03990bd21b639ec1708bf881970cac3898f9b00e601041a480cb06021c6c32093790c121e540ea81e281970cac1a4871300e60104065861b0ace47aa065c405065601cc3898041019640d488381cf1d46499c17b40cb86561c4c02083490f2a3e6c20489ef0b8e01cc50590ed16c2317c40781d5249a0442034c0cb115a25ac202832b00824854180805b0ace4eb42c4840900d221dc43980e58c8a12b2034c32b00824854180805b0ace4eb4515858900e60a5403380e5098e478403482e118bd0396195913306621c4c90a830100e6080c02d8041159a054c17b867d157e039438084bb095a402498891cb0c8a0b3c3fa81c11fa2253a072d21500b601044c889270dee3ffc1428fb702ce0b84066897b219e2d82065c0cb030203944a68165131e026c0c5804111ca1f448bb9029033a264c32d816b25aa18d419c812d12fa122432681ed024a08020f6c6a7142e0a7a072c40521da282c12f90ed01360fec0f68971017a03920f6c0e5038e472a072c0e50e7e1d2494b418183da0fec06581ed02ca0bac0c0825f90ca21cc380832b0e26010449c8125067221dc5f384eb10e2176c80f8689165e4eb20c0c16500ce0604195816505d61c4c039830104be) (ReplayFast.packedGroup 6 0x65c8f88280885f3c840ca8455001110362da850104e10f7661f843d188d092617b91af04923fda1accf2119ad04c6098806906b200048c9806906b20004098836118850de6126805f02220bfc42780f523ed0d66019813107e601a2172c361050104c603480330262097412980010af64dc41ac8069006604c4129821b04ba000417293a905b10b961ac8131070600ec01b82e5098e132423394c107b20f9c1ee42e5806601a4098825d070643b42068379046a00ec01b800d085e313c8b6850b210e0b92217c13106b200cc034825d04a6000410d82d8881b01041ac8069006604c4129821b04ba00041c1903525b6073c20682f70cd62684065440d8dc23a8c4a282f286b300cc098806904a608441c1953c826301a401982f902620d641c2413180d210bc1e0905b05f2289c25480d1081a25b4098935e881b103409a442f90d60b62213ced11bb621fc14e9045122d10966ba82d71ed510865d38ac51aba115c7a143bb87760fda20cd18d27951056a918356830b04744ff818503d10f961f2840a87ff468c12b420ba3c2032e26381948017218c005867f01962192045ceef011505ce17c9214804f1024034886912da0ffc0fa841512a2009c10587110b8605cc25490dc804f10548768026882b0ffc034921505f244cc206c3472a6d0ffe456896d10b610144b443f3990a0a021a1c96d12d20d0c4a843e98faa01a21e0c0690faa0d848c9426184c2218a1b0c069008229441089025080e54f2154c7030dfe2572152c84f0221098649782a51279082e000899e83e7468c57f41eda752065e203820b03da0184039823505f209844b4938b01b2016c8a68349115a07cc4988197128509864b486051261082e20487a911e6436c3a6914c83db101c87681ed124223b20f6c409046a2fbc633806916da0c04170889f1ad20b3442388d6835f1414336416d8f52436a057c6471b2d0266130809908ea0f4c0db80ff07d2000c1e881ed0ec608d4456804b142a154c99b87690ece401438f86010aa63ee4920409982da02bc022816d015e449c130846b08e20fa400183d100e6026411a84a112ca3c3c7888f131c3a331c786860114fd02be130816d08d611c41f4803500e601ac05781af0b02073c0ef838c835f06bc130816d08e20fa4204800307a2101c8f08f0f1e22286c70e41af84c205b4039806b015e00d410380f3071905b60b680f70ec600d40b6826107a20fa400183c101ee01cc03580fb035e036407f86c508f6101c1e283ff0c1e42f420e91e082db05b41e9876282db0d8482d83d104c21b141e080ff07e60fa40018035080a11ec1e283d3081a06dc0f6804b046a092c4568c51082a082c13c854d0c02109401582a9132605b44c5436187820fcc1f4800307a2098401a840b08f60f4c14881ed0c1e4eb4125876306c247849c38fc687830fcc1f4800307a200d442283c11646051c893804f0416102c90291648417416c20283d30522462c10543c1880e09841f9807300d602bc1e886c508c600d407b83c527120f0220bcaed00ed0fce13083f308e2007a1ffcf171e2a33241ff8f0487e709841f9847507d2000c5ab43f3806a0fcc029841700e10fce1f4800307e6105c46d43f3832a09840db83d115fe159423483f31966231a20bcaff0aca098423483d1080e105c1f991e107a6183a1f9c49f07e61e7220bc3e913810ffe2a3860113c50fa61f48035078a0ff4047807087d309841ff83e907f20ff41e983ed0dd20a44238846b273a127c20b91e11e1d105e1308471246a0f4420b91e100ee3c446638b171e05105e78c866f1e19105678d8ccb1e0e1df478a43ff872209821f9d14116410f061e0876287e300d48938fe51385098613080ff07a606dc7774261826a01cc4bb803504c1023e029808e87cb1fa453043bf884a3e9a1dac631023e195a195c55f06550eb612e8001072f15749b343718aca28b21aec48b186d0ce6088833b00721322195c57902cd08c621b932321360bc208bc11707f20f441e386bb00b61ad42ee8381039a073c0e89101227201043c081bf0c9618bc2c684c7026a08c208bc3c70d8e0fe435d85dd0baa3144007832b0c9618bc83584c9162a1e7408b432b878e1b1c62883d10bba17543c0840f085e232c17f832a822f13248f0811686570c4432a8319886e5032189c57f0bf50bbe28a840e85d704d47778008859f13242c681948547016c8cc4263859a38020cace0f054630b413182cf07a20f5417583c71d724fbc65d8ecd1dc237fc2ac84f308b60652167ce0f054630b413182cf05d708d43bc8a5d05de30da167c2eb27cd065622c819500123b9c2138eaa85470b3c77182a30c2a01840fcc1f926e10a8e1678ee300c20c4c151823505d50c4e7078061151d0b3e2c48061214e0b3c1898ee4859f170c167858900c2429c9f34313a7ce429c2e182eb87a60f1421842a38b3e0a8c1e98cba854718547728c2d078a0a8c76642cf87a23b92151c2991c1d004614b857b050e00549bc82350022002479082d71d7d004614b8010853f549c76d94f8802310dc008923319dd0a5e2bd8110852b15ec143c55f02cd0a1654888c1054a235213bc05b0ca506a60d181a903d1097e29e853902cd09264f986950c6908de92683d3000201a43b1855f0c26186411486e1046e2c94124801703824ec2124c55f0002))))) (q (q (q (ReplayFast.packedGroup 6 0xf611b804900e60a346798f750fa61d947d282450496065c6df82bf1ea200f45d642bf8092065c039824b01e601ac5d2828080930a346798f750fa61d947da80490a5e15c42b78dbf1ea220a42c28f5d07b62092024cf75046e0a3467987d30ed61ee43b287bd1ee21bbc6df80491ea24e64893842114de3d0a024c04909660e7a146c073046a0f4c137c9971e8508c62a992f4834f06a40ea41a18aee284a0a5c6970fc90466088884f0aee15d41a540ef848a4c0a056c507115a24e42f4408785ba389a040c1a70342021c07781190496093404080ad134a086c2f983f9109502b60a582fe8103052c08c81a703421bf40778037015a433c31e9223051a09bc8b5805b059208cc04083eb0a6e14fc19d88d9272e08c4419426f834e068408c86fd035a02b401b90cf1542016c054826f057d0a360d381a1023202b40a58087049a092c07782ff190a0fec425414b815a02a408c81ad034e0e0436c8a2700b6068437e8037219e488c4bc915d0295046607781a1034e00dc58c81188297194c8f08e78823302a408c814b144e43b20a5c119010e0e1412b8323006e0bfc13780ad01de021c05481a1034e00dc04d87af02960c8459b81e913f2226414680b905d90c8e1e9805b006e0f2405481a70a4e0bfc36c86d71b7a440c05687af28be2cdc9de87a9112d09be911826e8233021c054838504ae0f4c09c804101de021c05481ad0342069c01b8321144e149c040947704be1b5c8c5915b02310c861e0808101930be42134087835a06849018087015a06840d3803707f603243d784850b0a0c043f58dbc8193021c05680370152072419081a7034201cc0d6832322ba0322191c121219e0c0437e8b371bce2fdc48494671209021e05681a7034202a401b8323066e0c04205814b010e07a219bc0a9064606b401b915d00e60322191ca2706090c860d6893306090bb63838aea857f194c73c40c98b1a282c61182c7186902a606480a9098903be0d681a1240502a605480c981660e8a054c847035a06840d3803722ba0afc2418b6f015203bc0f4805f01921c149e48362857f00dc8ae805b108e06b40d082bf243a132482d918d076222da15fc1ad057e416c26442bf806e4574a5242ab8a8a0f72130c2bf220d08de8f1819483e3246449583371235061e00c821d231505fe0ee82c0823734a420882aa814f01f4053810f11e61d649a2859f0b1212a408d805b02fe016c198840b230e1f5442a897f18a20c8c2f294e282ff148c56c411b80fa029c0878759268a167c12f811b0abe49341e98dab02fe0ddc17c822927c64e2c572417fa97a0d4420a82ff15ce27bc923411b823601f4053810f0b3e05de11a8129a71651d208dc11b00fa029c2cf810f11e6464c087938b046a0ddc17c8f21086e022c7cd9536823701f40538759021e23cc9a2859f0826046c094880f2716335c43441298daa04a417c8ff505d904a695b9476823738d47178bfd1c65043e3a6816c814f01f400080a70e8228aa053c00100d208dc2048413014e282c60740a7882617f430a800100d200bc20480a71416307a053c069014e061c3da900526e6282c60e40a780d2282c60c407d882601f400080a700fa000403484090826211c5058c0d05a22f62053c0690c521024505407da68a01f402080a71db22d3c479849f0782043c145407da68a04a4479817f110a3b6403e91870516043c205407d82fe3b6402d859f110a01f412f855b07aa04a41e882350f5205dc3398805237651fc24e811b06fe4f7c291843c82ff04a435081f112d904a63d48b4f03e2436a053c1f10f52436c02081290b3e097c2098589095223cc24f83c10a4a148c82d81190552128415683212a1205fc053826089430104094825f11e6127c1e0852502324d1414781d91f82416c88941f183e21b1224fc4b518a107c60f881290f524d1412f855d093e12d41388c5101ea139224fc041078244ec3aa41f182521ea49a2825f0d8a1574423876316f6285c8c38a3b2276102a094d345096204a424f84f5051504a609484b1268a167c2098041051612d4968805f01ea101c9dd84c6825312c402d88ad268a167c20985890952128425182a912ba51dc0f8805f01ea18fc8598677221a04a2258d3450b3e104c2588041051612d4a5e94770f2a017a25ac19705b112c62cf84b1297a26246f087948963416c3ea449f895216242518599093d128e02d88ad0b3e162425484a112ba07c42cc88388943416c17c8ed0893f016c45686770dfe19e441b883514be1ff440594950c16179448d80d1124d12761698f8685df1ad4177443b88762322241c1cf09050ce6237833884d300bc1344497806a293a24ad42108fd0c5e29f83168927152c7fc448989ba137a241c1df093911862ee8ab085370a6ca32445586c222aa228c24320790b0e039804522fe016c8d1805104aa000476c404588a200cc03986ef108e468c0098015009e014c026804516862a5c0ea84371566115416185d30bb21176a8f84c685870b0c22bc3c105b10b0e02d8e99046a102c8c391bb28fe44e436d86e32192470c161918d1f0d115602d840520b616848c98e99058646348bd445188e2504a176c65108fa258a0e0ca5305da0702223c197204d11162cf8197088701dc0348ec68883065c96d443d8d163abc398443386a2016c1a744318496) (q (ReplayFast.packedGroup 6 0x11f4a95412786b64b9482584328237027c7f180f50ebe1aec1948103032e002c19985d50d6a15841fe88c30b860bfc7578293254617841334103813e0bb402d83c701ae3f8c02f40d7816601ac036839901e625dca5884af16d102a60cb82fe8017101c176800b049e170c05480950d7603441ea83f901ae192c20782ff0526040c0ea83fe82070c3c28c885681af02a401c80d10e1a002c3af8561157606e4a8486550c5e084c4b140a99fc6002e1e882ed001602a417c810b01ae4b5c0958135047654da06bc00b12c502a617f800b0206054c08d80d7024e02a48c988b6824f035c1fc811b0206054c176800b0b861c3404a85dd28c242ec3608135044647dc16a85030ca2272a06bc3f9020619ac00585c30662035c38680950d66542421140d785da1d641fc811b0206054c335800b26960d441ab82050c3a1e3c09381b528de4a1c8d1814501ad049e1ab820506a20f3c21f86cb121e4b5c2818ae281532c6c8c682050b4218740548b1c8237040c00583f91fa61dfc7e7947b1389040e00585c3098a040c19883f9078e272c0b0811b24de04d2081c00b00c6131473c8063098a35ec09a8205012a020483f400b85da0f54093800b025e029c081905b025201148c98762825308d46428c51025104be0818a27232605dc176412782063a62005c3f9001612f423f8a27024e040c1ab4127840a02540d182ff2696121459b400b878e002c01f8a27112e1b2c4a0817d069d002e1e383f907aa0bb4053810326960e94005847d029614d417c8127028e12545968c5a824f517421b9443046a1c8c9c583588017040c29184a907aa10dc17682350092049c1ab82f9025225b49c583590015049e1e3812709120124081934b0a4a029c29182ed025e068c14682f9068e19b412b869d0dfa08cc34b8154851b0cc41fc85c30a25052e1ab82050295040e085833b051a040c7f284d3062a01248c993b0851b17542ee803902160cec3ac86b3012a1c3417682ff069e3f8475783f9078e1b2c146821b06250a36359925b012a0c5c12b8495051a468a19dc4370216025487d8c650072177475686850d1616c4176823515ee0b54628943682170cec2ee80d10bb61c3c0cb810b0702131c0e8840b28c231941d091388677177406885db07a2065c17682f90692042c26384c9081611843c0841f08fa466c7ec4337848e346a176c2ed0b3e0b2422142fd92261fbc05042ed880a0bf4164844305da01a430b86110bb60cdc180878b17524f7c323433785fa0c8e18888ec8643014c54a42fd8c2a167a176c0ad06090b56199868b16350b260cb8069080e0afe8768bf0856b313c253428d802a075424a426786da54920c0c5292611052e93b81b0815b289c08585db0ba6176438983d107aa18443c580ad04063e6c0138181128a098423b85af2a06478498f814a84c31634a36418190a606c42c68a57143d02b608585db0302289c130806921da0be405642618216176c0c081970e2618443c583c707a2176430a85fd144e220c045885308ee45fc2d793c30ad2098485e86cb083a0d5419e81d284c338bc72f930b0925042e1e88a270302065c085840b04c2063608b83ed031909860c08197144e042c02d80c908161c3c2ea85dd04c243cc632838128c22b2c0e7853f0cce478444b813505a909860cb805b0192252c205870f06ea1d64359844505f209848c3895504ae45fc8be42618a0a03742a193b12a0604d497b91e0819301a41e080c88217042c51383d104c20f547f1847f0b1a3a6410181b1036e406450f410b944e06041e8803f0816042c83b90ed04ce04e2130cfe30302065c51383d1007e102c085907704c2099e064806884c3098423f808a84c30a340cb917f27163c2a0c0c2610bba17542ed94352722409c38786b304ce14740c08255028e3f9402480510a0a00649ff8543006a01043f1816112c5098615a851d269614dc1e383d1158607340c084090f2648545138d7704c10ad628e83c714260ad47f186dd27850ad615a8a27030200fc87682bf0d9629140e6817d06aa0dea15fc25500a201c48d1803508fe054421242b5807e0604813806d00d610249a585df0b66289c0f683310b861a34158c96912da1aac4b342618092214c17e858d056210920c0c18104c21c4c192408ba5ae022a130c37d04c21d64508428d8c2a3b62137c6d706f9082645382091c5d093e0008b4e848b47c48c3828b0512102c36d937c84771c547cd40938262457203ec40500fa00040348409141643b404941b38d6208a20c2caa71e11023e70e84fd1c3101260a3824e807b449c8b2402b8056012424b804907a608c402483c5009200f47b98cf3005601cc7ae808f234611c40798184811f08d404741859eba012401a8f73030a3d942668cf3005609140398235271206cc0c584f2836713c405081b3032223420c2c03d00560124122803513ea118c29d823b0309091607d8b22847733cc7b9802b00e608d407991a3011f1bb40504049949a09ba015c02b08263bca015c02b009202840288dbf1eea08c411d93370ed61ee41e98f4311ba2eea015ca4d1de601240508cf3011e3d0c7b981910056104c7ba8e690fa61dac39c83c524ae3d72047c04901423dcc22d8f20809300f400a8a4d132e4aac7a1403d9cd200f40248003878a157c001939d011e125a024c26f056a) (ReplayFast.packedGroup 6 0x43c07686ef0ca610dc427807300d608d4203836f21da04646b18233147a032a08cc4090f9a5032076c1110ca610dc590884f01ae043c039806b00da08d407b80f301f606f420480d90a22065c17f8119051225ac20383fd07b21c5c8769155259a16ec51e87ed1006131c09e847901da460c0908603216a2e2208cc1110ca6035c087807300d601b407b80fb02324e7c92990ce823306f42888197022203cc07d86f116360d5c17482e52969035e0888561078e01cc04f810f00d601b407b80f301f6194c4278b21236618bc20383fd01ae0ea43788853098e514ca8f41118232044437780f5088e0bfc4fe811b0d6e1ac419089fd02360cc422380f301f6016c37881bd0812101c9928de70cea25fa08dc0f301f6016c37880f712ca101c263860e8223044421b8073088e03cc07d805b0de208d400f800908aa503208cc1110c9601cc0de800705cd0446223805b080e16349eb410fa96615945c59221021e2c843ce410f8aca01cc03680f700d603ec91a81bd273e2e2c1e293892442101c1e884090fce478433a84d11ef5042e003825c820b02047594103a7fe27349db40cf826a0bf2042c17927221f9a03ecd8b286d011606783f9010a004c03e859f0aba059c9ba8579109e033c082918726b210dc02283fd02050416333866313fa073c82b82fe8207478411a849f115a074c72b81931e42345c91a8e2c819f033c209808500fa167c20580d3832e0de417f830b189d033e042855d02ce213c9ac9375000e004c3868a272276149c17f81cf23ee00e48384085821e1574000830506ee06cc15240458aba059c02d884e802715740428523045201140098001153e1ea412f811121b61a2c57b4059853e0022022c045019e0164009800118a1011604280d307f20112069c0850026000404a816c808b033c02c84a90c7e16240228855107226ca022c0cf0026000402c84a90c7e162442a80d3008a040c41040d3907226f2067c08500260004068816c808b178c02240858b1212a402c80130002085c08884c9019e034c08289e5139e224414e808513350416434863f03fa0414338865f0cba26b451e89dc820b18fc6468148820720c433b40d38026000402c80d2819f004c0008059019e034e1ed840a819f132423980cf013604643b140cf819e2d8c0098001042e01642ae8a9f04be102c1fb81df08b9033e08880130002085c2648473086e15ec19c824f0792329464b940718fe32641ce838e802715742cf90af002501d65f082cb184101660538409037a0e5a02ac1250011011637f860a803b04140a04013800201cc05393048017034ca3780cf219d001e00580450bb2016417686170c2201540038f9b00260e24a798d9a8027001c009800b00aa0fec30886170bb2174c1768001003a27bc33289fd074e161a003c013001601541e3804500b6174c1e883fb0c22102430b84050bb20164176800108660be4056878b098e132446f87e500ea435c867800680eb161411991e920c9004e1ea800b00aa0f1c022805b0812004c20285d905da44cc0db91a329b60e142c6841902f6533c11183268027002c02285d90ba6016420482ed000246ec13880130c2e18447cd90d70712366ca7990d680b3002c30b85d90ba617bc022805b08120bb40008075190a0bfc02c824b0cca092203ac00b008a101403a805b07aa174c17682f92266080c1a380ad063606c413a84a9024223ec4b6813d13561bec85a407587aa002c02284050bde0bb47fb8fb7043604b4264810280b3051c64240558016011402d802700160bb403a8385044a4f0c30b86110b5e088400a8a530dba0f44009821d2376016402a804500b608d49d882f1034e44cc1db943680eb002c176824b00a600042e985d9080a042c08188df00ea132497784c68217002c176824b0ba6011420285d907a2014c027805b000208d417c8665262623f403a863b0572162c219918d098e516c23b92d6820702b417f4085843e461a022c00b0bb60112003c2ed0016184400080ad0992131c003943108f90116176804505f2007600e92e880ff0d0c4564045801600740138180803b1014005400f8d96440c1a7400b8206002c176840b07a2046c007824b230e007417c80ad05b213240229442803b0bb4007800b0206102c125918718a2094408d83d1046a00742638045090236e417f84c908fa0b6c057925d0ee62dc200ec2ed001e002c081840b0496461c1ed83c707a20f54628823521da38b464f8e43079a395a007c00b02060f1c1e8840b05da08d4007824d0ab6029c8c380ad18a21a8c2ff81a103be12948f09178801f002c00787d505d9003e08191930802040c005800f0b86466400e84a9007e1c5c1d5882a803b5494a71829b0bca26ec44081fd04cd003e00581030816046c1ed83c707a20f5408581270d8e3144007801d1946325c5e381290f622d9a00ec07f1ba2399c7238c1b1c62021400e85550f8901fe09487b102562d9c7148dc51c4e01fc2d6816a8257307c60c882f181d04a63de8fb502522bcc1978c12825338dc0428dc6824f0bb412b800b0206102c08d810b0802040c005840b07da45c423085dd0236115c02d8a3f02162b242068329115a0cfc8bd411b820606347f1410385da046c02f809f01e603ec03683c707a20f54081819700160e34093845f0cb22da40c18fcf0666))) (q (ReplayFast.packedGroup 6 0x185c30893050a2a1c248d940fb9f064ffc9db8113038103d607a807307f6001c2c2930481f306dc19a40f78002042a07acba9000e185412a40f19c12384c56a8e0681df009c9ff40d9800e009c9db40d39cd6031616880088167011438d406b8aae08c2013c01900d6009c03440ab880a01ae8c9806b00d1009e0358281000217bc8a98026813f00049a4842a80d701ac0008041145e001c3c9809f1362009a04fc06b000228bc003838325d101ae04f806b015625a482d8349068e24c4456896d0cfe066c4b2861f216e259a055c09f128602ac456886903d624c2055c05b2a6d027e035880d05f20e0c04f406b80d6145c205406b85b2461c1fc806a813f376c4f2407f93d603fa02fc00703f1006e171941e8033006c02f80190606027c055851f00361eb41fe807f00be101c07a81088037147c055809f003600643d684a9220e08d47ea40ab80be254204fc05f05c901fe02f82e500be466402f840700fe017c2038019069a16349e6405f83da027c0cb80190156096c96d86d9040e017c627916d0a16006c203858522d202cc0ca8b1107ad02ce203819725b61b6400c805f189e081c8b6850b013e02ac12d858522d208448138331016654f4158914b032902ce0cb9027080e102487b938b095a25a2055c0ab11d9017e0f6809f00be101c20483c90166065c22090270dae4ce44b590bd01dd02c617c8f908157027c0cb8640813f10242cf84070032034c06c842d0032034c06c825301ee157429d853727524b6c36d8207013e03c407c80b1015604740c38b3320322b6a04fc01901a6036412983fd0b0a0d3407b855d0a724b6c36c8235040e017c00d8407189e45b407e83d922d21dd406283c305e6301c23f809f15f103de00c80d301b2157412992db0db2006c20383fd0b0a11dc23e84c701f20ad206cc0190812065c192405f800e006402f855b020d017e003801904ba001c03480d900be10dc00d940c81b3001c32040c78c963a6204fc13122f1017e0038407059d006e1e9840700360f441e2809f00bd02a612f832b2a3d017e00d83d307fa101c00c840900be065c0ba90271fd2313c36c933d22ca4ffc19587e100d1017e00d84a9080e017c0348bf080bf017c0b2801b080e4e9202fc01b080e00649d2805e8037031c00d804511e5006e00d80a9018d006e08c80f70ca60464088801b01ee031c07d83d3078a0ff4203801901b21a6407a877f238a47842a9810f1f76206440d87390eda2c145e88a8d19c90466063801900be0b22088c0f7018e065c00c911b0605043e7aa8f450e4e312a07bc0c7032e0c14063801900be48d41e9810f015203dc7e98197080e183c19882ae821f031c07b8197080e22f207bc197003211a418140c787a60ff420380190812065407b820702ea03f436c91e10b1a03140638903175503de0ca84070b1a043c0888407081227941fe89cf0bc607dc1c8801901ee0c94484411189760652087c195080e43ba083c40926cd03ee1e88019081203ec11a859f01d903ee47680fb032e006420483ad021e157c9b340fb87a20ff4203801911da03ec2af82870aee044402f819d249a4e6c0ca810723c1044602283ac81f723b42038019021e0eb407d858d08d222f2087c3d3078a0f44203801900be08dc04f819c81f7101c9d2923507a60f4400c8d7919ce3da462e8f6d0322091c20393a507a201147b683d319ce0364a0840f785424392079c349060903be7748e110c023baa076c0ef23dd035e00a814d0b01032e0318194813f22c4264406d868e0c9a023c52f008d01ae108806905b2086ca9e401983b601cc03583fd080e006403680f701f6018404f8361050224744b48961204e0dec220896d23aa4c4419886d90dae24c43fa87990f9e44dc1d780cb29b24e044a182ad0fda05a48fc40cb803201cc07b80f301f6412c1b28b68813f101c4b483fd00d6006404f8d63080e032c0de80732816131c48e89612622055c3fa8931207e2cc43e1409f880e2fc2035c407032e2fc400c843100e5006607683610032111c140401981da10244b58361080e006406b80fb00e603cc08e865911f6043c1e2809f00d601b407b81bd0232065c1bd90ed063a0d4c5df8111217a11ac9cf4111a8020e5206bc11b01ae101c876819481af01cc03683fd080e03cc07d80d70222065c95e82fe8237065c08cc2e501d9044600c809f078a03dc97988b1003d03b600c83fd080e032c039806d01e603ec08880ed01ae04641ca853b097e18f484a93b0823303dc00c80fb01e601cc03683fd01da035c065809f078a101c1c888b107961d8c1af83150852131a076c019078a01cc08880ed032e101c04f823501ee22f4474411181ee01cc11a809f00320f14076840701f603cc08e865911f6043c47481e3032e05ba076c019078a101c04f80cb00e608d407b80f301f603b408e865911f6043c474858d08d64ffa087c463063d03b600c809f019603dc076810f12c624dc225410f878a22c49ff40ed837a14441b78019078a101c04f80cb00e601ac036823501ee23a48f0858d056629f48f08de70f3a14f41368232803301cc035806d01ee03cc07d801881af2c3c379401987fa027c00c40cb80e601ac03680f701e603ec088810f01ae032c1fe801987b2006404b848709ae1a4200cc3fd07b2025c2438019023a15ca065c1bd0222) (q (ReplayFast.packedGroup 6 0x49e00c83a2823b0064591411b8032144a086c0191345042600c81ca82070064a8441018032051a07ec01925a901e600c807881f7006495c40f98032240207bc01922fd03ae00c8a0a81cf006499740e38032203a063c0192051030e00c9176817b006420540a380320832038c01900e101de00c886c80b300644494053803221a2018c01910e100a658d82d50d85008e0818f82803f004ca0b40098032290a000c019006201c40278077003e092c0048a27000200a42b2803911f900060138019006201c40268053009e01dc00f824b0012289c25582ff166e000402d90dd040a23f436c853b1229000604d801900ee08d403083d322f2082400086c91e62039c0114031803e00c401a8028803f002400c8077046a065400f80271c22381c226940c803f48d400f40298012289c00c8077046a051c7f280290066468c912939914fa0134086813705fe072421b81cb12ca521a014c01900ee09440038009144e00a450780a30186149c36c805928de0d5c3b1804b163643dc0874059803201dc12582350c7e0a3c05e8653031e0bfc21b853b03ba402c4fe8ae710aa0162061c007003201dc1288029141e092c51381d1040a0a3c1ab80bc80b30164a4386c928f251cc0c888c6817b127c3b140a3800e006403b80090052289c7f2870d0a4e07340e880a3265603aa051c01900ee092c147805b000e047c08d83d88053289c37486db0522149c86e81cf05fe402c08f835680134884063802907b200240518029108e0a4407b80191fca3f248ff8b2d06a9028e01480c724420f6429180c700261454014800901ee488400c8fe500ee028c88480bd04960a2c3488218817b006459591a30a46186c11a85110706379410f80c3097a19b417b80bd0d2a0d4407c40c3a65e5032051c3f9075e00640308027123a258443481f5014500a62928fdb07360064018802902fa2d2a014c0190a4a3f6c1cd804d00a2013c01880090a4610141fc80290c3a2d2a02cc01900c221f42d5887a8053006400988db108e026c0a38fe5031206940808381093e0aa41ef801900c252d44a981f10186038a004c01900b62ae4004801900ee092c07b80c72442051c7f2802907b2131429180d100b2485c05e4059a3fe0f7c961402981a2193400c8077029e192c21b8009108e092c07b80c7244208d417f80290ec6047c3cd4029a8ee0f6410c909d027624d499540098a46004c910801900ee08d47f285110706236c0048437097a192c014940d07f2010435681af05ed00a600c802900ee08d46f28c512819002600c801300ee070c1c1802900b603dc910823500120164142940c81d7450407540f78032051c2328afb018e148c009807701ee09545c086890d86047c06892c281ef00640a3846515f6004c37792a511b62cb417540c78026001c28880f501ee031c20791b281ef00641618013000e236c07a8007143a1aec07c40eb87b202f62db83f9078502ee00c9126817300648d1408f811e50da05bc02f0d3e11640854001800225aa04fc027181900f6202803c811b009c605403d92d20004013801910d243b4505870123960564804402389662232000c02306d603d4013803d01ee03ec3888181007a03dc4b680f5007a03ec38886d70dea008c2048027011a07ec1b987a70f22000405c81c7017a3f1c99d821105be0fec4d34001804603d401e80fb0dea0dac01381fb06e61eac3a1800101d60184642408d91221a64322906901fa4464139888c807b1014011803d06620dac15d4083932e386201ec023010600f404d8023081221a448e87031a4d020e1b5811d233100f6011836b01060a8c011840910d207ec0138a230f4640fc48e80bb000208d42fe810f0a9a00f45de87670e3e1644869856b04fd020e000802306d6146408782350bfa153401e80830e962bbc2fe82c4810703d40138e22807b009c64a4023880a042401189bb007a479c01380830ca612dc2648e5c810726ec204888103fa479c40089b7137e020c8cc874e810742dc4dc403d8212008c8f389bf0812220400080f5135e46343408405137613540fe89b52692142440088bf136e2ca44dc904f2241008e2028129086e04ac000871301ea4eb42f585ed240a4d2420182350bfa009c0978127013e00f4125858529ba229405b81d5027a020c04684c7216e42f4011413d878a0f4c8b288e8807b04ac204800101ea481411a8027070a051c086813d078a0f4c1f88b2311d2013c01e413d800203d49d68385283208d42fe94b7010604f44c08ad51b1d04f69fb8f9127f5049e0008126825f0004097812785f2049a097c8bb025705cc9744129804e132432982608213000407a802700b64d24902900d0bd61014084822d026a3bbc48841278052097208ec05b0a31046e83d92e48233001c3624111878e08aa087c0271c41042e12c838e81c721a40718950821303d415e408d9c7238b456a8e588053102403b802917520232014c40900ee000446d8417000208d42fe80270051027e07a80fb013d041e2b2817881fb2244449888b068207fc6ee40fb8002432a07bc0f500022882078c8ed00e6001c8f540299926381c01480f081eb03dc03983d5081203dc30a800704aa01441e880f52346009c11a85fd280e03c207bc0f701f5008e72f8e2f1832008c71d8ad51c5d03ee00380690c2e184498280fb000e) (ReplayFast.packedGroup 6 0x1074233888702af4784a814111a7624ffc0b98007110e0ee40954025822200940ab8a4d13bd055e991947e8223009471a92990291009601293ff000e0444055c03d0006173c1e983c5294202ac6534025a7fe001c01680a107a6329c731819102ae277c012415787a6329c7318191000e00b45268025804a0f147254149807a167a095c03d017904a66878cff0aa20e1c8038a3481d7211c0758a4d126e048c71a82d300923862091cf21086e04a2075c00700e602040ac40bf893a45ec05bc2c7000901ce01680730c7e0b4c05f8bc72772324c64a8123192e328422c80b71e42322411c83e318fd02fe03982cd005a154c05f80eb0246227c512818b09e603b61e28df681d702fc03982cd098603ac11a83110ada227a075c073005a1d2c3b4900505a618fc4cb93691c3251ac37c877d1b8a2d5471440bf814e023405f823501d502fe9268fd480e700b40398847017e3c2c01e8ad728ea02fe92689df078a02ae725877d1cc501ce24d802d0aa62f1c65380131dae083c3b587b9258a411c64b402d80e600b405a84731cd202ac60e82d30092388a05ac0b51cd200b44238072816b02ac60e802d0066457413140739cb602ac60e80731c66000c73280ed1cb601cc05f8e3280e702d473480ab183a00b40399225046a08fc72940b58156307470a84130cde3992055c0b51cca04ac72d80ab01db19bc73440ab817e02d403080ed015504ae05a806101da02ac09583c51c9104ae05a802d00c203b4055847102563294539836909e504ae05a806101da0f4c05540bfa46a00b205ace15007a02d47198ab70f761db4022904d1cd23f7c5b5823504c60d746ca40b5807a16244b5802d249a396c2af860710421e449cd8e53243610dc2cf8295065608d46ca8e3f017e337473e402d9c2a00b405a8e64805b00b42c49307022e02aa08dd2930481045e68e82d705a20f8473481071c45044670a80b59a3a01141d9402d9c2a0f843778d9500e600b472d8235016a02ec71f83bd02022e2c7c88e5305b639f205ac073046a02d2016c02d08263852016c073046a347401687bb0eda05aa016cd1d005a48841d940b59c663c8405a8e32805b38cc68e802d1fae39a40098e6524d20e2a048c0810ce6030a02bc09100ad043608680271c0d0436046810980060592059c0b310864b7422994a08207002c362401f808a007a07cc5fd055103d60408f7c81e303d49a540d9836e1502065c59f0219031657e929c81730424034405d807e0fe40054051800e3e0201fc00b019600fc1988050807f00fc07a800700ba43ac005905f02aa3e0a02ec00b007e001c386805d00bf2bfc63281e50d81017604a870d000e417c07a85610ebe017c0dc810300b9017e1ea8019000e11cc19a405d803202541ea8fcb0ec500fe01f80d880a303d42e1811a807f006400585230a4a03d400385c30026014406290350c82000401f4051803211cc028805b1f95014607a8a1c807f097407c4019803203d4003805f0b3e000c11a80271fa9006600c8007004e502a00cc05100b600640ea80b9007d006600c80510d76001c06940518032001c8d9862f07a20f1c013869a8033017407882c10a7e3e4407a800700160e0c509801904aa3a0ca05401980ba03c4160853f000e3e445098a11000e002c02880b900324ffa078c0f5000e03c408084b881e3001c08091068197001c1c1405d8016001c06587830baa3f8402e81cf119e0bd2065c00b21d60172056c47714f611ea02ec00707a20f1c1fc82830a6a11dc065403f800e441c1278a108017017407a8ed9007e03d402e934b00160fbc491403f8016017407a80f1022202b438b800704aa03d40af803f29c205d2088c05d07a2002c00380f104aa490c0bd815724e203d47f1400b80ba03d474c934b000e045c05e83d529120524088800b025605b436d803f202612a403991eb23b64a9a005c00703b2074400589d700e608f2088c0f5017a001c12a81111bce065407a80bd000e0954088814927be131c2648a3d27fd052607a80bd29120f5408b800700d201046218255025602b408893df28dd045e45680f512d601742e1896d004e014c4b480bd03fa13dca448bfb0bca2472088d48900ba03d49a5811080bb05dc07a800700ba1d643d48a13034217fc442824f0af604ac0ef82f529d1017601380f5017a0174a44800702ee09542ea85dd022e1acc35c8505029204ac75781d903a2143a0a4c00702ee095402e80f5017a52242ee800702922f541054149837e082a08bc0f5017a0174a44800702ee095408b85d50bba016c6d893910256076494790810666381202ec5d50bba001c0bb825522e2213408b80f5017a0fb43f8805d029205ee003825d02ed045e2ee80f5000e1aec20782ef0c6202f42fc8117263a2dda0bbc0f50b3e03c2088c007250a04420bac00704aa4994003825503c245c20b9cdcd077d05be098878682db150c3c083ba82d729cc99b4169976252120b3c99727f502ae4cb8e328033006405541658032105a064c0190191058600c845680af006402b4049803201220acc0190619055e00c82c282ab00648c941538032376a0a7c019084d052600c81f2828f00641f2414180320fc209ec01912bd04ee00c81c4826f0064a3b41178032045a097c0191419029600c80a48257006489c41298032292a06fc01901bd)))) (q (q (ReplayFast.packedGroup 6 0x4c2098a37046a3e5201cc281005900c60cc807e8047018c01c80e300720d1c1a4803f00a2016401c803115b60d1c1a483d301fa026c1e4827d08fa4d8431d8435091e3fd424892b100460444456896d033e054a02cc3d308fd014601c80310692194c21b8347046a0e0c1e9827d217a3aea018c039068e0d2411a80e3115a00fc21b803107a604943644031868e00c41f440398072014404080e480a341e401cc0510072030c03c808904de0cb201cc05115fe01441be86d70071014607e82f91d66416c02f86491f2201ba01cd05b01fa00e402f82f91f223acc03740398072278406383ac807300e41bd81cd065a2c845bd403980b6018c1a4894b0e1e03f44fb80b106f900c613e802901f622b4092803f086e3f6c0188383144e05641e980a70072075c5ec40318062066c02c403f8ca6022a01cc18b007204d40148653024a243a01cc18b0072191437b8a27097a12a40f78067024a405c366803f05f226a201fc03f144e12f408c86ff03de00a44b692f10b52241201fc0290ca6033a01cc96d0053014401c803f0e1a025436286c3205a450489d8fc526b21a141b3856500ca416c01483f90f3e258c7db81d1019a149c3568159004e47ea032c0390e1a1b0c89d92bf0d8a1a148a0803f26b20d9c2b28063046a025434c905b022200a49698dc31c3202d401780da80c701a406440398072018c01f8065008211842624065807201941e886bb012a2012032c03f12c5018e00c80398072034404a809d007e04d4031802700c9018e04e803f0e1a03441fc830505fe018c29284c52586047c35e8a090d1613b452b842901960404503814480c7027406882ff07f21c3404a80630efe047ca914063812a00fc55d802700c63bbc68b409d807e02541754065860a08d417f82e102cd00fe0138111012a22b434c80d107f203e401f8127066225840298951259e4a6c113806501d21e94153813f013a1c7201fc12107f200fc01680d1007202544568001086e1c3434c810b023e4b940e687831f960494094410b805a00a47028e191b86021ca26810a824f0fe401f803903ce44ec343879e82430fe401f88fe8037077c00d400f80b6021c0078134823711bc2648039267900f601e8244823300f44854115807a43da088c03d12d5040e01e814e81ef00f40a340f3807a04ea073c03d026d037e01e9366819700f406f40c9807a032a05cc03d017102f601e80e6814700f454f4087810e028c07e8104810f028c09a8475017a2744541808709f601140038f3f08da10dc4238027005a032411a8582819351e4a398f21041e1d943eb8e2b1bea1df49138e290902274a05ec04508ea10dc05180f71506009c056c0071e7e0c4410787651f4a3c8412b94b7181e046c6c64087814603dc022800708ea3cfc21b81210c7e2a0c013802d010e0e3c3dd876d015a30445468e3c815b211c23a8139008a001c79f846d086e048431f80bd05ba52dc0568e50817b211c23a813908da10dc0228c150ba202b621d831109f6227a043ce31010e303a051c27708ea211c051805f04c9028e13b846d08ea211c51382ff1fa600f45138081014602e40968c428147259409c4097815a028c04b8c93017605c2051c5650242028a056c565024211bc051c763076a0b2c6484097a46a41bc1e883d3246a1d8c04b83c5014602b411a80afa1da23a2056c03d088902a601e82570889028e1e983d1078a11a418288bd046a23a204bd23507a6289c01c814a804b0b5c012405782ca0f44016940b07a6170c03993fe80ab0154456834500ae19244568345026a003c4b64057807a015c02f905b027a0b54a974057a9d604c49fe4055807a016c02a86a100d2010402b90791f0a4ff4621918d022604c4038c9e1030d015e02a86a100b6017c82d85a12319015602d896c801f016c007870d01a2548c028c3f9007d003e04b805700aa0e4c00590a300a2003c02f8025276204ac03880a308f641247e789870cc60cac12b80f2814700f41c883930016282423184c7014605346a381468147131c00590a322ca02a41d0822f0e1e2a12038c14100e202eca56804f22c9025e01e805700aa0e449ff806902120c9202bc0550722016c2388057007a147407b832480af00f402a847108d60e4c00590a31412016c02b85b90e1e251433980c92172055a02bc03d00aa11c4235805b02aa02b445e950280ab016c02a847d08ee049c07b800b004e01ca02ac05100aa0454817805680ab016c04b805527fd025e01e800f012e41240b093b0812f11fc240848d00be11fc05394430c8e02bc5b882db06221dca02bc00b07b2003c02d8057012e412402a93b6812f119c02d80a302de025a051c03d07ce02f204bc663276d015e04b800f00a2119c0058a0907b2015c02f89652a05025e233800707b204ac1f38b3725d1015e08a805b20923f3c4ed89870c76198c1a4828b07ce028c02b817e80a30144362405f807a0582028c00700160144386805e801f1a2400790fb0205003e02d8119001e001c00c846700aa0442007c03d0232107480f870f02aa0444007809702bd0156456816f00a9057e219830708ce10dc07181aa82331a248ff84e1086607343879035000e407a04bd36b08e247fc00c815f0865003e00781191f05003e344809709c6003c18d815f8e1e407a04bc11116aa025c9db8691000e) (q (ReplayFast.packedGroup 6 0xc200bc00103321924121809e802723b4005c00f0022001c0068279002a08d4126800b012201540048113009229dc21b8ae9030a16345ba89c48017413400082690332113c107809f01fe1d943b582d71f4a1ee46d48b53008608546bd82db0016004a00ac00f0002005406282d313bd00564768011000e00340078001046a051412b8ff5043a0054004919b0122278402a8aa10262023a008c00f000200cc00b9107001e00cc006800104a6086c00e8f9300223e4200ecaff1f0644bc0898131008201c200ac00b005500360078001003a007c0138015001a00dc0228649001202cc4764037803e00740078015001a0c8a00ac01f004e00740078015008a207c018c00100620b4c71a94a11e4100c6000807c802b007c00e800f002a044c0438e9f006e00c200ac01f004e0074007800104d219240568add002a20b201bc00117fe23b2018c00117e623b200fc01d000e003c0008235003e10dc0068257008a00c4089809301ea015404140318002095c0228437001600dc324400d886e261c1708b7d236a00c4089915d001a05a201bc2f901e5007e11a801d000e003c00f8113010e00dc126803900933c840038087209a000404f94371b4a1dbc0828cc48073041402a4037803a007c0438009046a003c0008257130e009ca40808e803f08d400e800f003e01140154013802600ae790844e803f00041348235003a001c00782571e7e2b2410787671e421c7c00f82d11a1e075c6a88d5d1d2e356a00fc001013e043ca1b8eff1d2e3bd200ec00f003e0074007800100b641e412e8281277a3e0a00ec00f003a007e013804b1f050076007800104ba007400f8aff1f0604c4a75401f8aba021200ec00f0002097400b8235003a0a0418c8134803b10bc00e40178952004c00f400f802e003c8cd8315007200ac01b4039802e003c8cd83151fea3e4c0048019006e062c0d6806d08ee34a405e86ea806f005c0078ff51f26002423b8134805701b417f400f801e00ac17088ed02920c42015c00f002e002428e400f802e000411a800f00b600ac406821b04a6021c17181a9256e41cc07380c08057005c00781ad00b6062c11a8009003200ac04382f900720a0495b88831e4251fc3228dc50932325a015c017001e06b40d1805b00020024089802b07060d1c3128fcf14b6469c23b8d2923c2054467180768057005c0d6805b0316002400c8037256e0a0444186ea801f005c01582f9001e0d5a015c017026a10dc00b823515f204c4a064017805601240228017009e05e200dc2e10645005e0158049008a005c318800104ae261c41682e115820c540bc8b7d20ee08bc06b801a80970004025401d80020072024c00100560124025c8ed0e362cd48f54049805600de08f86310002436c12e40178056004c01b8179002e0124025804f89160c8a025c6310002095c0288ac080370dd400d8377023e213c31890190002095c17c8ab524262aaa00bc02b006e0124009801702f2000424580a8802f01241ba801b0c6240640f48377023e2c8400991850002095c17c882d1556280c00b80d5256501260098001045d00de01580130067000412e93b4803b0074046402b8056000401393f72a1a00944cb8037066d00ae01593ff000200ca015c997005500de11a8001004e0094a868451006b122c9ba403384860232015c1431d7d00768288eb88003012458f80010056021c5268123006d00060158033003a034c037800100bd00ae019801d1f0202fc003841300aa043c08a802b059a39fa019c027006a0124019915d08ea10dc0438a4d2819012600e804901320b441e8800307a61d8c025811501b101260138719003a343c1688e18806b00d40048019003a012404c8b1f00a9012601a803322ba2c7c21b80350012006400e8a4d00c201547908eff1c3204540868413021d00d600e80270c9100a6a628e66803b012402c83d300b200a4083802707a22934016801d18d634643be841a803b00d488d843717160b2c04b8df91bfa0074076402980b20f44001802915324ec408a952c809b0b5c571402980b20f4c02c804f00520194080811d009a019c29d863b08f642c2014c3d1149a00b40128c6b078a00a43be8d18809f009c027406782fe0b041ba80b8809f019402c811d009a013c05d8101004a0f2c29d817f058214949e740658212016202ec02727f5016602c8049004e29340b340598092040452688ed00b23e4402e86ef05f202942e2811f01ce052c15f405d949a016408f80610ca610dc790810c80b301245268027293d00de030810c8053344c16b8e4a8047008c760401fa01e002457f400b86b63fd40184003804e00dc003800b022e017401482950006007c02c80ab022e25b434f8da680bb00dc0038059078a0f4c0a4823500be02ba02cc0a7002603bc005c295249a000c0058091282d002e195855f2736493491a828704be1e74005802901e2009c016896514ce25b2005c2870aee052411a855f01460cac01d924d001604ac876918701ee005c08983c528be040c47440378abe000c06f402f80d6083a004c027005e03ac004802f01d647ac01b92c51fa900de01780eb00ae47ac7ca402f80ba016401b802f00e500de00980eb26c500be9268013005a019401b83c901d63e8c7038e0b005e0bc48f940658026016c03281ad131101960398059a49a) (ReplayFast.packedGroup 5 0x41340008a83041e1dac39c800b132e0064070830909f229c42bc815b07ce0fd40d3807b16c900660058ca8802f265c00ac00b1d0e0b347a04011801e001400580010022005400282350016265ca574015808a1b545028b608023002c9d880451ad1003e0028003001e021c0088009002a289c02f4015800a000c0078087002200041f94011801600a2007c3d3000e00140018015001635a40078010802b002c408400f8006003c0058299078a23c2008c00b195900160028011010e08d4013801e80230044002c017046a005400c83d3144e4dac043805f0016000424d9503000a368453c91e1059a1d942408e550fae007200cc01500320f4c00b8a2706e2000411a8f7914f21d943eb805f0016000452091e10902008c00d8c0880470b2c68a8d19003b10e49134017800208d40058017003a021ca99808700162a343b587b916ce009c9b4401f8016265c9b4401d802e00460038235002200041348a790ece1c7c3b587b900162d9c9fd88410c0221245dc401787a6005c166801d010e1624003823500020fcc0058001005a4ee41e2805328461df46314017802e00740438027000b002c00285892a0a37ea00ec3d3000216246428017000e0a0400f800b00020074604401f8596000400b801906e218fc2c48257004e1624003800128fa058a00ec23500023de453c87670e3e1dac39c800b003600740ae89f115a23a5200ec00b1a5a18040238bb8803737ec0ae8d088033002c0268a1f0cde028200bc235002a0004004826914f21dac3dc80170023265c00840178a9a411c004800b00b900560048007046a0f4c08d80011ef229e43b4900500160134a9693b10142180432285ca8027002c4cb8e6c8023002c0008074801f002c00081ba801b002c16980b680170034005800300024ed400b800d8022002c001800104ba003400980110016000c000825d1dbe003c82d805f0c9200ec089919b004604ca007c0110016000c000825d000e3b7c12b823506ee0dd455a892d0a0a0374183831506920d1c01f8a7b1ef200bc3b28fb3001e017c0208a27097a2dfa008c0110016000c00c80150095006600580030032009c02b40198022005e005800300360c0200ac01b05f5004e1e9800a8023002c00180010da1003e016802519fe48dc635400d8c620adc00c856505f21f9c3c4923e801700040078011000e002c31f8087008a003411a8311018a410c168820102c50036476800f001a0044003800b008a00040a28ff5010e004c02f905b045d004e79f800104d2083c3b587b900260b4468d8bd916ce343a009c449286d002e008800f002a002c0098069006a005c00480010166))) (q (ReplayFast.packedGroup 2 0x3c0088087209a08d4010820f0ed61ee482380170022021c0078005046a0054126800b00124da4010812f1a6e0f243ed803d04d6247434f8db304f6378a00cc9970016367200bc011046a003c0048087003e04c40058001002e528c790843724460aaa00bc00f046a001c0088087003e0f6400280170262) (q (ReplayFast.packedGroup 1 0x1c0048003008a39da004c00b1a56043c043800c800f001c11a800f0022002404380170036005400c401b80160004a518f21086e22cc1554015800e) (ReplayFast.packedGroup 0 0xc60004002825d0006094c11a82970025001611a800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37303 : (runProg 6 (evenMask 217) (s37303,get4 s37303 0) p37303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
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
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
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
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h26 h36 h76 h82 h86 h88 h90 h100 h102 h104 h110 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4273 u22 22) u36 36) u86 86) u100 100)
  have u81 := (R (R (R (R Z4274 u22 22) u36 36) u86 86) u100 100)
  have u33 := (R (R (R (R Z4275 u22 22) u36 36) u86 86) u100 100)
  have u97 := (R (R (R (R Z4276 u22 22) u36 36) u86 86) u100 100)
  have u12 := (R (R (R (R (R Z4942 u22 22) u36 36) u76 76) u86 86) u100 100)
  have u60 := (R (R (R (R (R Z5380 u22 22) u36 36) u86 86) u100 100) u124 124)
  have u28 := (R u60 (R u26 (R u12 Z1410 12) 26) 60)
  have good : Claims4 f s37303 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),Z5867,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2065 104),(R Z6779 u88 88),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2872,(R Z7499 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4849 u36 36) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1167,Z6140,Z1167,Z1167⟩,⟨Z2189,(R Z6920 u28 28),Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z7587,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z5269 u36 36) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z6418,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R Z2373 u38 38),Z7071,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 (R u60 Z3270 60) 63),Z7696,(R u63 (R u60 Z3270 60) 63),(R u63 (R u60 Z3270 60) 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5403 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1656 u88 88),Z6608,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2634 113),(R Z7169 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3828,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z951,(R Z5982 u28 28),Z951,Z951⟩,⟨Z2113,Z6808,Z2113,Z2113⟩,⟨(R u49 Z2920 49),(R Z7519 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5063 u36 36) u100 100),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1200,Z6252,Z1200,Z1200⟩,⟨Z2237,(R (R Z6955 u88 88) u110 110),Z2237,Z2237⟩,⟨Z3195,(R Z7629 u110 110),Z3195,Z3195⟩⟩,⟨⟨Z459,(R (R Z5320 u22 22) u86 86),Z459,Z459⟩,⟨Z1491,(R Z6454 u28 28),Z1491,Z1491⟩,⟨(R Z2479 u40 40),(R Z7095 u28 28),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3321,Z7740,Z3321,Z3321⟩⟩,⟨⟨Z702,Z5495,Z702,Z702⟩,⟨Z1808,(R Z6676 u110 110),Z1808,Z1808⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z7340 u28 28),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z980,Z6044,Z980,Z980⟩,⟨Z2141,(R Z6844 u110 110),Z2141,Z2141⟩,⟨(R u60 (R u26 Z2969 26) 60),(R Z7538 u88 88),(R u60 (R u26 Z2969 26) 60),(R u60 (R u26 Z2969 26) 60)⟩⟩,⟨⟨(R u15 Z318 15),Z5141,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6312,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6980 u28 28),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R Z3226 u110 110),(R Z7652 u28 28),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5352 u22 22) u86 86),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u26 Z1513 26),Z6494,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2534 113),Z7118,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,Z7767,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z731 15),Z5733,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1906 102),Z6713,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2750,(R (R Z7399 u28 28) u88 88),Z2750,Z2750⟩,Z3647⟩⟩,⟨⟨⟨Z141,(R (R Z4784 u22 22) u86 86),Z141,Z141⟩,⟨(R (R Z1044 u17 17) u22 22),Z6090,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2159,(R Z6878 u110 110),Z2159,Z2159⟩,⟨(R u63 Z3037 63),(R (R Z7562 u88 88) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z365,Z5189,Z365,Z365⟩,⟨Z1369,(R Z6368 u88 88),Z1369,Z1369⟩,⟨(R Z2344 u110 110),Z7026,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3253 127),(R (R Z7678 u28 28) u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R u12 Z588 12) u28 28),(R (R (R (R Z5374 u22 22) u36 36) u86 86) u100 100),(R (R u12 Z588 12) u28 28),(R (R u12 Z588 12) u28 28)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6554 u110 110),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),(R Z7141 u110 110),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3465,Z7836,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5779 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1998 u40 40),Z6738,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2806,Z7451,Z2806,Z2806⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3771,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z793 79),Z5910,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6793 u88 88),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z2883 u40 40),(R (R Z7503 u28 28) u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u65 Z225 65),Z4858,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1176 u88 88),Z6152,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2212,(R Z6932 u88 88),Z2212,Z2212⟩,⟨(R u127 Z3153 127),Z7595,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z5273 u36 36) u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1452,Z6430,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7082 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),Z7718,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z669,(R (R Z5408 u22 22) u86 86),Z669,Z669⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z6618,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨Z2647,(R (R Z7308 u28 28) u88 88),Z2647,Z2647⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3832,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,Z5996,Z961,Z961⟩,⟨Z2125,Z6817,Z2125,Z2125⟩,⟨Z2935,(R Z7523 u88 88),Z2935,Z2935⟩⟩,⟨⟨Z275,(R (R Z5076 u22 22) u86 86),Z275,Z275⟩,⟨(R Z1204 u22 22),Z6272,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2242,Z6961,Z2242,Z2242⟩,⟨Z3200,(R Z7635 u28 28),Z3200,Z3200⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),(R (R Z5324 u22 22) u86 86),(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨Z1495,(R Z6464 u28 28),Z1495,Z1495⟩,⟨(R u49 Z2509 49),Z7102,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,Z7747,Z3327,Z3327⟩⟩,⟨⟨Z709,(R (R Z5611 u36 36) u100 100),Z709,Z709⟩,⟨(R (R Z1814 u97 97) u100 100),Z6686,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u49 Z2717 49),Z7352,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z989,Z6052,Z989,Z989⟩,⟨Z2145,Z6854,Z2145,Z2145⟩,⟨(R u26 Z2984 26),(R Z7544 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5152 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1294 26),Z6332,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z6988 u110 110),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3233 63),(R Z7659 u28 28),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5358 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1530,Z6512,Z1530,Z1530⟩,⟨(R u49 Z2543 49),(R Z7124 u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3434,Z7773,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z736 15),Z5751,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6718,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7403 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3665⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R (R Z4789 u22 22) u36 36) u86 86) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1063,Z6100,Z1063,Z1063⟩,⟨Z2170,Z6883,Z2170,Z2170⟩,⟨(R u127 Z3062 127),(R Z7566 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z5196 u22 22) u86 86),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1376,(R Z6382 u88 88),Z1376,Z1376⟩,⟨Z2351,(R Z7031 u110 110),Z2351,Z2351⟩,⟨(R u127 Z3257 127),(R (R Z7682 u28 28) u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,(R (R (R (R Z5378 u22 22) u36 36) u86 86) u100 100),Z618,Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6562,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,Z7149,Z2594,Z2594⟩,⟨Z3491,(R Z7844 u110 110),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5787 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2006 104),Z6745,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2834 127),(R Z7464 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,Z5942,Z917,Z917⟩,⟨Z2096,(R Z6797 u88 88),Z2096,Z2096⟩,⟨(R u104 Z2888 104),(R (R (R Z7508 u28 28) u88 88) u110 110),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4864 u36 36) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1181,Z6164,Z1181,Z1181⟩,⟨Z2219,(R Z6946 u88 88),Z2219,Z2219⟩,⟨(R u127 Z3164 127),Z7611,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z437 65),Z5295,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,Z6438,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7086 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),Z7725,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z689,(R (R Z5414 u22 22) u86 86),Z689,Z689⟩,⟨(R u102 Z1755 102),Z6628,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2670 u36 36),(R Z7315 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u81 81),Z6018,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z2133 u97 97),(R Z6828 u28 28),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2947 113),(R Z7528 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z5081 u22 22) u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1241 26),Z6288,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u12 Z2249 12),Z6970,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3210,(R Z7642 u28 28),Z3210,Z3210⟩⟩,⟨⟨Z503,(R (R (R (R Z5342 u22 22) u36 36) u86 86) u100 100),Z503,Z503⟩,⟨Z1500,(R Z6476 u28 28),Z1500,Z1500⟩,⟨(R u49 Z2515 49),(R Z7107 u28 28),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3357,Z7758,Z3357,Z3357⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z5668 u36 36) u100 100),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6694 u110 110),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u113 Z2731 113),Z7360,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1016,Z6062,Z1016,Z1016⟩,⟨Z2149,Z6861,Z2149,Z2149⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7554 u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z343 79),Z5173,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 (R u18 Z1305 18) 26),Z6348,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2302,Z6996,Z2302,Z2302⟩,⟨(R u63 Z3239 63),(R Z7664 u28 28),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6524,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2547 49),Z7128,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,Z7796,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5768 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6726,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2781,(R Z7408 u88 88),Z2781,Z2781⟩,Z3684⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4794 u22 22) u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z6116 u88 88),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2177,Z6891,Z2177,Z2177⟩,⟨(R u60 Z3092 60),(R Z7573 u28 28),(R u60 Z3092 60),(R u60 Z3092 60)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z5202 u22 22) u86 86),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1389,(R Z6390 u88 88),Z1389,Z1389⟩,⟨Z2358,Z7035,Z2358,Z2358⟩,⟨(R u127 Z3262 127),(R Z7686 u28 28),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5393 u22 22) u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1630,Z6570,Z1630,Z1630⟩,⟨(R u49 Z2598 49),Z7161,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,Z7848,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z761 15),Z5844,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2013 104),(R Z6767 u28 28),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2846 127),(R (R Z7489 u28 28) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3816,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z941 u17 17),Z5970,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z2107 u33 33),(R (R Z6802 u88 88) u110 110),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u104 Z2902 104),(R Z7512 u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z244,Z4890,Z244,Z244⟩,⟨Z1190,(R Z6240 u88 88),Z1190,Z1190⟩,⟨Z2229,(R Z6950 u88 88),Z2229,Z2229⟩,⟨Z3177,Z7625,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5315 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1480,Z6446,Z1480,Z1480⟩,⟨(R Z2475 u40 40),(R (R Z7091 u88 88) u110 110),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3317,(R Z7729 u110 110),Z3317,Z3317⟩⟩,⟨⟨Z693,Z5463,Z693,Z693⟩,⟨Z1783,Z6664,Z1783,Z1783⟩,⟨(R Z2695 u124 124),Z7331,(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u18 Z973 18),Z6026,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2137,Z6836,Z2137,Z2137⟩,⟨(R u113 Z2956 113),(R Z7534 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,(R (R Z5087 u22 22) u86 86),Z300,Z300⟩,⟨Z1274,Z6300,Z1274,Z1274⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z6976 u28 28),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3218,(R Z7647 u28 28),Z3218,Z3218⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5347 u22 22) u86 86),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1506 26),(R Z6487 u28 28),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2526 113),(R (R Z7114 u28 28) u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3378,Z7762,Z3378,Z3378⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z5712 u36 36) u100 100),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u102 Z1899 102),Z6702,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2739 113),Z7389,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4761,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1020 u82 82),Z6080,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2153,(R Z6874 u110 110),Z2153,Z2153⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z7558 u88 88),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨Z353,Z5183,Z353,Z353⟩,⟨(R (R u26 Z1311 26) u28 28),(R Z6360 u88 88),(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨Z2340,Z7006,Z2340,Z2340⟩,⟨(R u127 Z3249 127),(R (R Z7674 u28 28) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5368 u22 22) u86 86),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1553,Z6538,Z1553,Z1553⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7133 u110 110),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3460,Z7811,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5774 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6734 u88 88),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u102 Z2791 102),(R Z7431 u28 28),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3701⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4806,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1129,Z6128,Z1129,Z1129⟩,⟨(R Z2184 u110 110),Z6898,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u60 (R Z3096 u28 28) 60),Z7583,(R u60 (R Z3096 u28 28) 60),(R u60 (R Z3096 u28 28) 60)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z5207 u22 22) u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1425,(R Z6402 u28 28),Z1425,Z1425⟩,⟨Z2367,Z7057,Z2367,Z2367⟩,⟨(R u63 Z3266 63),Z7691,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5398 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1648,(R Z6588 u110 110),Z1648,Z1648⟩,⟨(R u113 Z2623 113),Z7165,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3521⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5857,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z6775 u110 110),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2852 127),(R Z7495 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),Z5870,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2066 104),Z6787,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2874,(R Z7500 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z212 1),Z4852,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1168,Z6146,Z1168,Z1168⟩,⟨Z2191,Z6926,Z2191,Z2191⟩,⟨(R u63 Z3140 63),Z7588,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5270 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1445 u76 76) u124 124),Z6420,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R Z2374 u38 38),Z7072,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 (R u60 Z3271 60) 63),Z7707,(R u63 (R u60 Z3271 60) 63),(R u63 (R u60 Z3271 60) 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5404 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1657 u88 88),Z6610,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2635 113),Z7170,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z952,Z5986,Z952,Z952⟩,⟨Z2115,Z6813,Z2115,Z2115⟩,⟨(R u49 Z2926 49),(R Z7520 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z5066,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1201,Z6256,Z1201,Z1201⟩,⟨Z2238,(R Z6956 u88 88),Z2238,Z2238⟩,⟨Z3196,Z7630,Z3196,Z3196⟩⟩,⟨⟨(R u26 (R u12 Z462 12) 26),(R (R Z5321 u22 22) u86 86),(R u26 (R u12 Z462 12) 26),(R u26 (R u12 Z462 12) 26)⟩,⟨Z1492,(R Z6456 u28 28),Z1492,Z1492⟩,⟨(R u104 Z2497 104),Z7096,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3322,Z7743,Z3322,Z3322⟩⟩,⟨⟨Z703,Z5496,Z703,Z703⟩,⟨Z1809,Z6680,Z1809,Z1809⟩,⟨Z2700,(R Z7342 u28 28),Z2700,Z2700⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 Z982 18),(R Z6046 u88 88),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z2142,Z6845,Z2142,Z2142⟩,⟨(R u60 Z2977 60),(R Z7541 u88 88),(R u60 Z2977 60),(R u60 Z2977 60)⟩⟩,⟨⟨(R u15 Z320 15),Z5144,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6314,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6981 u28 28),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3227 u110 110),(R Z7655 u28 28),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R (R (R Z5353 u22 22) u36 36) u86 86) u100 100),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1516,Z6496,Z1516,Z1516⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7120,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3397,Z7768,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z732 15),Z5735,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1923 u97 97),Z6715,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2753,(R Z7400 u88 88),Z2753,Z2753⟩,Z3649⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z4786 u22 22) u86 86),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R (R Z1045 u17 17) u22 22),Z6092,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2164,(R Z6880 u110 110),Z2164,Z2164⟩,⟨(R u127 Z3056 127),(R (R Z7563 u88 88) u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z374,Z5191,Z374,Z374⟩,⟨Z1370,(R Z6370 u88 88),Z1370,Z1370⟩,⟨(R Z2345 u110 110),(R Z7027 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3254 127),(R Z7679 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R (R (R (R Z5375 u22 22) u36 36) u86 86) u100 100),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6556 u110 110),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2573 113),Z7143,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3467,(R Z7839 u110 110),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5782 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2001 u40 40),Z6740,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2814 63),Z7452,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3773,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z794 79),Z5915,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z6794 u28 28) u88 88),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R Z2884 u40 40),(R (R Z7504 u28 28) u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4861 u36 36) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1177 u88 88),(R Z6156 u110 110),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2214,Z6940,Z2214,Z2214⟩,⟨(R u127 Z3154 127),Z7596,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z5274 u36 36) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1456,Z6432,Z1456,Z1456⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7083 u28 28) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3292 127),Z7722,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z671,(R (R Z5409 u22 22) u86 86),Z671,Z671⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6620,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u60 Z2652 60),(R Z7309 u88 88),(R u60 Z2652 60),(R u60 Z2652 60)⟩,Z3564⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3841,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z964 u81 81),Z6008,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2128,(R Z6819 u28 28),Z2128,Z2128⟩,⟨(R u113 Z2940 113),(R Z7525 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z5077 u22 22) u86 86),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1205 u22 22),Z6276,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2243,Z6966,Z2243,Z2243⟩,⟨Z3201,(R Z7638 u28 28),Z3201,Z3201⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (R Z5326 u22 22) u86 86),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1496,(R Z6470 u28 28),Z1496,Z1496⟩,⟨(R u49 Z2510 49),Z7104,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3345,Z7754,Z3345,Z3345⟩⟩,⟨⟨Z711,(R (R Z5613 u36 36) u100 100),Z711,Z711⟩,⟨(R (R Z1815 u97 97) u100 100),Z6688,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u49 Z2718 49),Z7353,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3618⟩⟩,⟨⟨⟨Z113,Z3881,Z113,Z113⟩,⟨Z1004,(R Z6054 u28 28),Z1004,Z1004⟩,⟨Z2146,Z6858,Z2146,Z2146⟩,⟨Z2997,(R Z7545 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5153 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z6336 u110 110),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2295,Z6989,Z2295,Z2295⟩,⟨(R u63 Z3234 63),(R Z7661 u28 28),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5359 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1536,Z6514,Z1536,Z1536⟩,⟨(R u49 Z2544 49),Z7125,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3437,Z7774,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5761 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1956 102),Z6720,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7405 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3668⟩⟩,⟨⟨⟨Z173,(R (R Z4791 u22 22) u86 86),Z173,Z173⟩,⟨Z1064,Z6108,Z1064,Z1064⟩,⟨Z2171,(R Z6887 u88 88),Z2171,Z2171⟩,⟨(R u127 Z3063 127),(R Z7567 u28 28),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z5197 u22 22) u86 86),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1381,(R Z6384 u88 88),Z1381,Z1381⟩,⟨Z2352,(R Z7032 u110 110),Z2352,Z2352⟩,⟨(R u127 Z3259 127),(R (R Z7683 u28 28) u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z5379 u22 22) u36 36) u86 86) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1606,Z6564,Z1606,Z1606⟩,⟨(R u49 Z2595 49),Z7151,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3495,(R Z7845 u110 110),Z3495,Z3495⟩⟩,⟨⟨Z758,Z5818,Z758,Z758⟩,⟨(R u104 Z2007 104),Z6746,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2837 127),Z7465,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,Z5954,Z936,Z936⟩,⟨Z2102,(R Z6798 u88 88),Z2102,Z2102⟩,⟨(R u104 Z2891 104),(R (R Z7509 u28 28) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4867 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1187,Z6166,Z1187,Z1187⟩,⟨Z2223,(R (R Z6947 u28 28) u88 88),Z2223,Z2223⟩,⟨(R u127 Z3165 127),Z7622,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z440 65),Z5297,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,Z6440,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7087 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),Z7726,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z690,(R (R Z5416 u22 22) u86 86),Z690,Z690⟩,⟨(R u102 Z1756 102),Z6656,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2680,(R Z7317 u88 88),Z2680,Z2680⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z969 u81 81),Z6020,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2134 u97 97),Z6829,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u113 Z2952 113),(R Z7529 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z5083 u22 22) u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 Z1242 26),Z6292,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6971 u28 28),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3212,(R Z7643 u28 28),Z3212,Z3212⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5344 u22 22) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1501 26),(R (R Z6480 u28 28) u110 110),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2518 49),(R Z7108 u28 28),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3372,(R Z7759 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z5709 u36 36) u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6696 u110 110),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u113 Z2732 113),Z7361,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4752 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z6064,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2150,Z6862,Z2150,Z2150⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z7555 u88 88),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z344 79),Z5174,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R Z6350 u88 88),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2304,Z6998,Z2304,Z2304⟩,⟨(R u63 Z3241 63),(R Z7665 u28 28),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5365 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1549 u90 90),Z6532,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7129,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3454,(R Z7808 u110 110),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5769 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6727 u110 110),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u102 Z2782 102),Z7422,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3686⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4795 u22 22) u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6118,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2178,Z6893,Z2178,Z2178⟩,⟨(R u60 (R Z3093 u28 28) 60),(R (R Z7574 u28 28) u110 110),(R u60 (R Z3093 u28 28) 60),(R u60 (R Z3093 u28 28) 60)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z5203 u22 22) u86 86),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1390,(R Z6394 u88 88),Z1390,Z1390⟩,⟨Z2360,Z7036,Z2360,Z2360⟩,⟨(R u127 Z3263 127),(R Z7687 u28 28),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5394 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1631 u28 28),Z6572,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u49 Z2610 49),Z7162,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,(R Z7851 u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z762 15),Z5846,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2015,Z6768,Z2015,Z2015⟩,⟨(R u127 Z2847 127),(R Z7490 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3817,Z35,Z35⟩,⟨Z948,(R Z5974 u88 88),Z948,Z948⟩,⟨(R Z2108 u33 33),(R Z6803 u88 88),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R Z2907 u88 88),(R Z7516 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z247,Z4891,Z247,Z247⟩,⟨Z1191,Z6244,Z1191,Z1191⟩,⟨Z2230,(R Z6951 u88 88),Z2230,Z2230⟩,⟨Z3191,Z7626,Z3191,Z3191⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5316 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1481,Z6447,Z1481,Z1481⟩,⟨(R Z2476 u40 40),(R Z7092 u88 88),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3318,Z7730,Z3318,Z3318⟩⟩,⟨⟨Z694,(R (R Z5469 u36 36) u100 100),Z694,Z694⟩,⟨(R (R Z1786 u33 33) u36 36),Z6668,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R Z2696 u100 100),(R Z7335 u28 28),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u18 Z974 18),Z6028,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2138,Z6840,Z2138,Z2138⟩,⟨(R u113 Z2958 113),(R (R Z7535 u88 88) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z5117 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1277,(R Z6302 u28 28),Z1277,Z1277⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z6977 u28 28),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3221,(R (R Z7648 u28 28) u110 110),Z3221,Z3221⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5348 u22 22) u86 86),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1507 26),(R Z6488 u28 28),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2527 113),(R Z7115 u28 28),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3380,(R Z7764 u110 110),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5713 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1900 102),Z6704,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2743 113),Z7395,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4768 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1021 u88 88),Z6082,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2154,Z6875,Z2154,Z2154⟩,⟨Z3018,(R Z7559 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z354,Z5184,Z354,Z354⟩,⟨Z1341,(R Z6362 u88 88),Z1341,Z1341⟩,⟨Z2341,(R Z7012 u110 110),Z2341,Z2341⟩,⟨(R u127 Z3250 127),(R Z7675 u28 28),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u12 Z576 12),(R (R Z5369 u22 22) u86 86),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6540,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2568 113),Z7134,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3462,(R Z7814 u110 110),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5775 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1977,Z6735,Z1977,Z1977⟩,⟨(R u102 Z2793 102),(R Z7432 u28 28),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3703⟩⟩,⟨⟨⟨Z194,Z4807,Z194,Z194⟩,⟨Z1130,Z6130,Z1130,Z1130⟩,⟨(R Z2185 u110 110),Z6899,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u60 (R Z3097 u28 28) 60),(R Z7584 u110 110),(R u60 (R Z3097 u28 28) 60),(R u60 (R Z3097 u28 28) 60)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z5212 u36 36) u100 100),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6410,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2369 u38 38),(R Z7064 u110 110),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3267 63),Z7692,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5399 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1653 u88 88),Z6592,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2624 113),Z7166,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3524⟩,⟨⟨(R u15 Z766 15),Z5859,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6776,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2855,(R Z7496 u88 88),Z2855,Z2855⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z788 79),Z5890,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6790,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R Z2880 u40 40),(R (R Z7501 u28 28) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z4853,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1171,Z6148,Z1171,Z1171⟩,⟨Z2203,Z6929,Z2203,Z2203⟩,⟨(R u127 Z3151 127),(R Z7593 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5271 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z6426,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2401,(R Z7078 u110 110),Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R Z7708 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5405 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1712,Z6612,Z1712,Z1712⟩,⟨(R u113 Z2636 113),Z7171,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z953,Z5990,Z953,Z953⟩,⟨Z2116,(R Z6814 u110 110),Z2116,Z2116⟩,⟨(R u49 Z2929 49),(R Z7521 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5073 u22 22) u86 86),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1202,Z6260,Z1202,Z1202⟩,⟨Z2240,(R Z6957 u88 88),Z2240,Z2240⟩,⟨Z3197,Z7631,Z3197,Z3197⟩⟩,⟨⟨(R u26 (R u12 Z471 12) 26),(R (R Z5322 u22 22) u86 86),(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨Z1493,(R Z6458 u28 28),Z1493,Z1493⟩,⟨(R u104 Z2498 104),Z7097,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3324,(R Z7744 u110 110),Z3324,Z3324⟩⟩,⟨⟨Z705,Z5507,Z705,Z705⟩,⟨(R (R Z1812 u97 97) u100 100),Z6682,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u49 Z2706 49),Z7343,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 Z983 18),(R Z6048 u88 88),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z2143,Z6846,Z2143,Z2143⟩,⟨(R u60 (R u26 Z2978 26) 60),(R (R Z7542 u88 88) u110 110),(R u60 (R u26 Z2978 26) 60),(R u60 (R u26 Z2978 26) 60)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5149 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1287 u81 81),Z6316,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6982,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R Z3228 u110 110),(R (R Z7656 u28 28) u110 110),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5355 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1519 26),Z6500,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2541,Z7122,Z2541,Z2541⟩,⟨Z3432,Z7771,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z734 15),Z5740,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6716,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2774 u38 38),(R Z7401 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3661⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4787 u22 22) u86 86),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R (R Z1046 u17 17) u22 22),Z6094,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2165,Z6881,Z2165,Z2165⟩,⟨(R u127 Z3057 127),(R Z7564 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z5193 u22 22) u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1371,(R Z6372 u88 88),Z1371,Z1371⟩,⟨Z2347,Z7028,Z2347,Z2347⟩,⟨(R u127 Z3255 127),(R Z7680 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R u12 Z590 12) u28 28),(R (R (R (R Z5376 u22 22) u36 36) u86 86) u100 100),(R (R u12 Z590 12) u28 28),(R (R u12 Z590 12) u28 28)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6558,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),Z7144,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3488,Z7842,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5783 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2002 u40 40),Z6742,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2815 63),Z7458,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z810 u76 76),Z5918,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2083,(R Z6795 u88 88),Z2083,Z2083⟩,⟨(R Z2885 u40 40),(R (R Z7506 u28 28) u88 88),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4862 u36 36) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1179 u88 88),Z6160,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2217,Z6943,Z2217,Z2217⟩,⟨(R u127 Z3162 127),Z7604,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5276 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1468,(R Z6434 u110 110),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7084 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7723 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z686,(R (R Z5411 u22 22) u86 86),Z686,Z686⟩,⟨(R (R Z1736 u33 33) u36 36),Z6622,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u60 Z2658 60),(R Z7310 u88 88),(R u60 Z2658 60),(R u60 Z2658 60)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z965 u81 81),Z6012,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z2130 u97 97),(R Z6824 u28 28),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2943 113),(R Z7526 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 Z282 102),(R (R (R (R Z5078 u22 22) u36 36) u86 86) u100 100),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1235,(R Z6280 u110 110),Z1235,Z1235⟩,⟨(R u60 Z2245 60),Z6968,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3203,(R (R Z7639 u28 28) u110 110),Z3203,Z3203⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z5340 u22 22) u86 86),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1497,(R Z6472 u28 28),Z1497,Z1497⟩,⟨(R u49 Z2511 49),Z7105,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,(R Z7755 u110 110),Z3351,Z3351⟩⟩,⟨⟨Z714,(R (R Z5614 u36 36) u100 100),Z714,Z714⟩,⟨(R Z1817 u97 97),(R Z6690 u110 110),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2719 49),Z7354,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,(R Z6056 u28 28),Z1005,Z1005⟩,⟨Z2147,(R Z6859 u110 110),Z2147,Z2147⟩,⟨Z3008,(R Z7552 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5154 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 (R u18 Z1297 18) 26),Z6338,(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2300,Z6990,Z2300,Z2300⟩,⟨(R u63 Z3235 63),(R Z7662 u28 28),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5360 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1542,Z6516,Z1542,Z1542⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7126,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3445,Z7789,Z3445,Z3445⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5762 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1957 102),Z6721,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7406 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3670⟩⟩,⟨⟨⟨Z179,(R (R Z4792 u22 22) u86 86),Z179,Z179⟩,⟨Z1065,Z6112,Z1065,Z1065⟩,⟨Z2172,(R Z6889 u28 28),Z2172,Z2172⟩,⟨(R Z3068 u124 124),(R Z7568 u28 28),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R Z379 u40 40),(R (R (R (R Z5198 u22 22) u36 36) u86 86) u100 100),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1382,(R (R Z6386 u88 88) u110 110),Z1382,Z1382⟩,⟨Z2354,(R Z7033 u110 110),Z2354,Z2354⟩,⟨(R u127 Z3260 127),(R (R Z7684 u28 28) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R (R Z5381 u22 22) u36 36) u86 86) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1628 u28 28),Z6566,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u49 Z2596 49),Z7158,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3496,Z7846,Z3496,Z3496⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5838,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u104 Z2009 104),Z6747,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2840 127),Z7467,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u17 17),Z5958,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R Z2104 u33 33),(R Z6800 u88 88),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u104 Z2897 104),(R (R Z7510 u28 28) u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z238 65),Z4884,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1188,Z6168,Z1188,Z1188⟩,⟨Z2224,(R Z6948 u88 88),Z2224,Z2224⟩,⟨(R u127 Z3166 127),(R Z7623 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z441 65),Z5307,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1478,Z6442,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7089 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3300 127),(R Z7727 u110 110),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z691,Z5457,Z691,Z691⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z6658 u110 110),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2686,(R Z7318 u88 88),Z2686,Z2686⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z970,Z6022,Z970,Z970⟩,⟨(R Z2135 u97 97),Z6834,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u113 Z2953 113),(R Z7530 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z5084 u22 22) u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1248,(R Z6294 u88 88),Z1248,Z1248⟩,⟨(R u60 Z2254 60),(R Z6973 u28 28),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3214,(R Z7644 u28 28),Z3214,Z3214⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5345 u22 22) u86 86),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1503,(R Z6482 u28 28),Z1503,Z1503⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7110 u28 28),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨Z3375,Z7760,Z3375,Z3375⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z5710 u36 36) u100 100),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6698 u110 110),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u113 Z2733 113),(R Z7373 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4757,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z6068,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2151,Z6869,Z2151,Z2151⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z7556 u88 88),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z346 79),Z5175,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1307 26),(R Z6352 u88 88),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2318,Z6999,Z2318,Z2318⟩,⟨(R u63 Z3247 63),(R Z7666 u28 28),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5366 u22 22) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6534,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2549 49),Z7131,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z7809,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5770 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6729,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u102 Z2787 102),(R Z7426 u28 28),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3688⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4796 u22 22) u86 86),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1074 u81 81) u86 86),Z6120,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2182,Z6895,Z2182,Z2182⟩,⟨(R u60 (R Z3094 u28 28) 60),(R Z7577 u28 28),(R u60 (R Z3094 u28 28) 60),(R u60 (R Z3094 u28 28) 60)⟩⟩,⟨⟨Z390,(R (R Z5204 u22 22) u86 86),Z390,Z390⟩,⟨Z1392,(R Z6398 u88 88),Z1392,Z1392⟩,⟨Z2361,(R Z7054 u88 88),Z2361,Z2361⟩,⟨Z3264,Z7688,Z3264,Z3264⟩⟩,⟨⟨Z643,(R (R Z5396 u22 22) u86 86),Z643,Z643⟩,⟨Z1644,Z6580,Z1644,Z1644⟩,⟨(R u113 Z2621 113),(R Z7163 u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,Z7852,Z3517,Z3517⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5849,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2016,Z6769,Z2016,Z2016⟩,⟨(R u127 Z2849 127),(R Z7491 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z949,Z5978,Z949,Z949⟩,⟨Z2110,(R Z6804 u88 88),Z2110,Z2110⟩,⟨Z2912,(R Z7517 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z249,Z4902,Z249,Z249⟩,⟨Z1192,(R Z6246 u28 28),Z1192,Z1192⟩,⟨Z2231,(R Z6953 u88 88),Z2231,Z2231⟩,⟨Z3192,(R Z7627 u110 110),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z5317 u22 22) u36 36) u86 86) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,Z6448,Z1482,Z1482⟩,⟨Z2477,(R Z7093 u88 88),Z2477,Z2477⟩,⟨Z3319,Z7736,Z3319,Z3319⟩⟩,⟨⟨Z695,(R (R Z5472 u36 36) u100 100),Z695,Z695⟩,⟨(R (R Z1788 u33 33) u36 36),Z6670,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z7338 u28 28),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3593⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3868,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z976,Z6032,Z976,Z976⟩,⟨Z2139,Z6842,Z2139,Z2139⟩,⟨Z2961,(R Z7536 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5128 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6308,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2269,(R (R Z6978 u28 28) u110 110),Z2269,Z2269⟩,⟨(R Z3224 u110 110),(R Z7650 u28 28),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z512,(R (R Z5349 u22 22) u86 86),Z512,Z512⟩,⟨Z1510,(R Z6490 u28 28),Z1510,Z1510⟩,⟨(R u113 Z2530 113),(R Z7116 u28 28),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,(R Z7765 u110 110),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5714 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1901 102),Z6708,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2744 113),Z7396,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4774 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z6084,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2155,Z6876,Z2155,Z2155⟩,⟨(R u63 (R u60 Z3024 60) 63),(R Z7560 u88 88),(R u63 (R u60 Z3024 60) 63),(R u63 (R u60 Z3024 60) 63)⟩⟩,⟨⟨Z356,Z5186,Z356,Z356⟩,⟨(R Z1364 u28 28),(R Z6364 u88 88),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2342 u110 110),Z7013,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3251 127),(R Z7676 u28 28),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z5370 u22 22) u86 86),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6548,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),Z7135,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3463,Z7817,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5776 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1989,(R Z6736 u28 28),Z1989,Z1989⟩,⟨(R u102 Z2796 102),Z7445,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4812,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1136,Z6132,Z1136,Z1136⟩,⟨(R Z2187 u110 110),Z6900,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3124,Z7585,Z3124,Z3124⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z5258 u36 36) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1442 u90 90) u124 124),Z6412,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R Z2370 u38 38),Z7067,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3268 63),(R Z7693 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5400 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1654 u88 88),Z6596,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2632 113),(R Z7167 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3525⟩,⟨⟨(R u15 Z767 15),Z5863,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6777,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2859,(R (R Z7497 u88 88) u110 110),Z2859,Z2859⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z792 79),Z5902,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6791,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R Z2882 u40 40),(R (R Z7502 u28 28) u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u65 Z221 65),Z4855,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1174,Z6150,Z1174,Z1174⟩,⟨Z2204,Z6931,Z2204,Z2204⟩,⟨(R u127 Z3152 127),Z7594,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z5272 u36 36) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1447,Z6428,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7081,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),Z7709,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5407 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R Z6616 u110 110),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨Z2645,Z7172,Z2645,Z2645⟩,Z3550⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3831,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z960,Z5992,Z960,Z960⟩,⟨Z2121,Z6815,Z2121,Z2121⟩,⟨(R u49 Z2932 49),(R Z7522 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5075 u22 22) u86 86),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1203 u22 22),Z6264,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2241,(R Z6958 u88 88),Z2241,Z2241⟩,⟨Z3199,Z7632,Z3199,Z3199⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5323 u22 22) u86 86),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1494,(R Z6460 u28 28),Z1494,Z1494⟩,⟨(R Z2503 u110 110),Z7098,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3326,Z7746,Z3326,Z3326⟩⟩,⟨⟨Z708,(R (R Z5609 u36 36) u100 100),Z708,Z708⟩,⟨(R (R Z1813 u97 97) u100 100),Z6684,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u49 Z2707 49),Z7350,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3879,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u18 Z986 18),Z6050,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2144,Z6847,Z2144,Z2144⟩,⟨(R u60 (R u26 Z2981 26) 60),(R Z7543 u88 88),(R u60 (R u26 Z2981 26) 60),(R u60 (R u26 Z2981 26) 60)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5151 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z6330,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6987,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R Z3229 u110 110),(R Z7658 u28 28),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z5356 u22 22) u86 86),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1529,Z6504,Z1529,Z1529⟩,⟨(R u49 Z2542 49),Z7123,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3433,(R Z7772 u110 110),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z735 15),Z5747,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6717 u88 88),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2775 u22 22),(R Z7402 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3663⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4788 u22 22) u86 86),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1048 u17 17) u22 22),Z6096,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2166,Z6882,Z2166,Z2166⟩,⟨(R u127 Z3061 127),(R Z7565 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z5195 u22 22) u86 86),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1375,(R Z6380 u88 88),Z1375,Z1375⟩,⟨Z2349,Z7029,Z2349,Z2349⟩,⟨(R u127 Z3256 127),(R Z7681 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R u12 Z591 12) u28 28),(R (R (R (R Z5377 u22 22) u36 36) u86 86) u100 100),(R (R u12 Z591 12) u28 28),(R (R u12 Z591 12) u28 28)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6560,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2593 u82 82),Z7146,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3489,(R Z7843 u110 110),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5785 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2004 104),(R Z6744 u110 110),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2826 63),Z7459,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z5934,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z2084,(R Z6796 u88 88),Z2084,Z2084⟩,⟨Z2886,(R (R Z7507 u28 28) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4863 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),Z6162,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2218,Z6945,Z2218,Z2218⟩,⟨(R u127 Z3163 127),Z7609,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z434 65),Z5285,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1469,(R Z6436 u110 110),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7085 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3294 127),Z7724,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z688,(R (R Z5412 u22 22) u86 86),Z688,Z688⟩,⟨(R (R Z1737 u33 33) u38 38),Z6624,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u60 Z2665 60),(R Z7311 u88 88),(R u60 Z2665 60),(R u60 Z2665 60)⟩,Z3574⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3858,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z966 u81 81),(R Z6016 u110 110),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z2131 u97 97),(R Z6826 u28 28),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u113 Z2946 113),(R (R Z7527 u88 88) u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z284,(R (R Z5080 u22 22) u86 86),Z284,Z284⟩,⟨(R u26 Z1236 26),Z6284,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u60 Z2248 60),Z6969,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3208,(R Z7640 u28 28),Z3208,Z3208⟩⟩,⟨⟨Z492,(R (R Z5341 u22 22) u86 86),Z492,Z492⟩,⟨Z1499,(R Z6474 u28 28),Z1499,Z1499⟩,⟨(R u49 Z2514 49),Z7106,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,Z7757,Z3352,Z3352⟩⟩,⟨⟨Z718,(R (R Z5653 u36 36) u100 100),Z718,Z718⟩,⟨Z1871,(R Z6692 u110 110),Z1871,Z1871⟩,⟨(R u113 Z2727 113),(R Z7358 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1006,Z6060,Z1006,Z1006⟩,⟨Z2148,Z6860,Z2148,Z2148⟩,⟨(R Z3012 u124 124),(R (R Z7553 u88 88) u110 110),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5156 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1298 26),Z6340,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2301,Z6992,Z2301,Z2301⟩,⟨(R u63 Z3237 63),(R (R Z7663 u28 28) u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5362 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6520 u110 110),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2546 49),Z7127,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,Z7794,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5764 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1960 102),Z6725,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7407 u88 88) u110 110),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3680⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4793 u22 22) u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z6114 u88 88),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2176,Z6890,Z2176,Z2176⟩,⟨(R u60 Z3085 60),(R Z7570 u28 28),(R u60 Z3085 60),(R u60 Z3085 60)⟩⟩,⟨⟨Z380,(R (R Z5201 u22 22) u86 86),Z380,Z380⟩,⟨Z1383,(R (R Z6388 u88 88) u110 110),Z1383,Z1383⟩,⟨Z2355,Z7034,Z2355,Z2355⟩,⟨(R u127 Z3261 127),(R Z7685 u28 28),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5390 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1629 u28 28),Z6568,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2597 49),(R Z7159 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,Z7847,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z760 15),Z5843,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2010 104),(R Z6765 u88 88),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2841 127),Z7478,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3814,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u17 17),Z5968,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z2105 u33 33),(R Z6801 u88 88),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u104 Z2899 104),(R (R Z7511 u28 28) u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z239 65),Z4886,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1189,Z6236,Z1189,Z1189⟩,⟨Z2225,(R Z6949 u88 88),Z2225,Z2225⟩,⟨Z3175,Z7624,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5314 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1479,Z6444,Z1479,Z1479⟩,⟨Z2454,(R Z7090 u88 88),Z2454,Z2454⟩,⟨(R Z3316 u124 124),(R Z7728 u110 110),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z692,Z5458,Z692,Z692⟩,⟨Z1765,(R Z6660 u110 110),Z1765,Z1765⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z7319 u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z971 18),Z6024,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z2136,(R Z6835 u110 110),Z2136,Z2136⟩,⟨(R u113 Z2955 113),(R Z7531 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z5085 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1273,(R Z6296 u88 88),Z1273,Z1273⟩,⟨(R u12 Z2255 12),(R Z6974 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3216,(R Z7646 u28 28),Z3216,Z3216⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5346 u22 22) u86 86),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1504,(R Z6484 u28 28),Z1504,Z1504⟩,⟨(R u113 Z2525 113),(R Z7113 u28 28),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3376,Z7761,Z3376,Z3376⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z5711 u36 36) u100 100),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6700 u110 110),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u113 Z2738 113),Z7387,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4758 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z6072,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2152,Z6873,Z2152,Z2152⟩,⟨(R Z3016 u90 90),(R (R Z7557 u88 88) u110 110),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z349,Z5177,Z349,Z349⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R Z6354 u28 28) u88 88),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2338,Z7000,Z2338,Z2338⟩,⟨(R u127 Z3248 127),(R Z7673 u28 28),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5367 u22 22) u86 86),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6536,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7132,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3458,Z7810,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5771 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1969 102),Z6730,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2790,(R Z7429 u28 28),Z2790,Z2790⟩,Z3697⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4798 u22 22) u86 86),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1075 u81 81),(R Z6122 u28 28),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2183 u110 110),Z6896,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u60 (R Z3095 u28 28) 60),Z7578,(R u60 (R Z3095 u28 28) 60),(R u60 (R Z3095 u28 28) 60)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z5205 u22 22) u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1393,(R Z6400 u88 88),Z1393,Z1393⟩,⟨Z2364,(R Z7056 u28 28),Z2364,Z2364⟩,⟨(R u63 (R u60 Z3265 60) 63),Z7689,(R u63 (R u60 Z3265 60) 63),(R u63 (R u60 Z3265 60) 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5397 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1645,Z6584,Z1645,Z1645⟩,⟨(R u113 Z2622 113),Z7164,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3519⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5853,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z2029,Z6774,Z2029,Z2029⟩,⟨(R u127 Z2850 127),(R Z7493 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3826,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z950,Z5980,Z950,Z950⟩,⟨Z2112,(R Z6805 u88 88),Z2112,Z2112⟩,⟨(R u49 Z2917 49),(R (R Z7518 u88 88) u110 110),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z5057 u22 22) u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1199,(R Z6248 u28 28),Z1199,Z1199⟩,⟨Z2236,(R Z6954 u88 88),Z2236,Z2236⟩,⟨Z3194,(R Z7628 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5319 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,(R Z6450 u28 28),Z1490,Z1490⟩,⟨(R Z2478 u40 40),(R Z7094 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3320,Z7739,Z3320,Z3320⟩⟩,⟨⟨Z697,Z5491,Z697,Z697⟩,⟨(R (R Z1789 u33 33) u36 36),Z6672,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z7339 u28 28) u110 110),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3596⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z977,Z6040,Z977,Z977⟩,⟨Z2140,Z6843,Z2140,Z2140⟩,⟨Z2965,(R Z7537 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z5138 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6310,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6979 u28 28),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3225,(R Z7651 u28 28),Z3225,Z3225⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z5351 u22 22) u86 86),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u26 Z1512 26),(R Z6492 u28 28),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2531 113),(R Z7117 u28 28),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3394,Z7766,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z5716 u36 36) u100 100),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u102 Z1905 102),Z6712,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2745 113),Z7397,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3644⟩⟩,⟨⟨⟨Z139,Z4777,Z139,Z139⟩,⟨Z1023,(R Z6088 u110 110),Z1023,Z1023⟩,⟨Z2156,Z6877,Z2156,Z2156⟩,⟨(R u63 (R u60 Z3025 60) 63),(R (R Z7561 u88 88) u110 110),(R u63 (R u60 Z3025 60) 63),(R u63 (R u60 Z3025 60) 63)⟩⟩,⟨⟨Z359,Z5187,Z359,Z359⟩,⟨(R Z1366 u28 28),(R Z6366 u88 88),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2343 u110 110),Z7015,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3252 127),(R Z7677 u28 28),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R u12 Z586 12) u28 28),(R (R Z5372 u22 22) u86 86),(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6552,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),Z7136,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3464,(R Z7833 u110 110),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5778 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1990,Z6737,Z1990,Z1990⟩,⟨(R Z2801 u86 86),(R Z7449 u110 110),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4828 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1154,Z6136,Z1154,Z1154⟩,⟨(R Z2188 u110 110),(R Z6918 u88 88),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u63 Z3127 63),Z7586,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z406,Z5261,Z406,Z406⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z6416,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R Z2372 u38 38),(R Z7068 u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 (R u60 Z3269 60) 63),Z7695,(R u63 (R u60 Z3269 60) 63),(R u63 (R u60 Z3269 60) 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5402 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1655,Z6600,Z1655,Z1655⟩,⟨(R u113 Z2633 113),(R Z7168 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3536⟩,⟨⟨(R u15 Z768 15),Z5865,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2064 104),Z6778,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2860,(R Z7498 u88 88),Z2860,Z2860⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37303 ok37303)
