import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s24247 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 2214830097) (lf 8855392002071987912728) (lf 2214830097) (lf 2214830097)) (node (lf 13289160840) (lf 105015709433912) (lf 13289160840) (lf 13289160840)) (node (lf 62129722466349) (lf 107764085456946) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10268778631) (lf 878307490654584856) (lf 10268778631) (lf 10268778631)) (node (lf 128104447402121) (lf 864783492532666408) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438002440724053245970) (lf 882780298319200264) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023667) (lf 909824989048946738) (lf 2023667) (lf 2023667))) (node (node (lf 79724123619464) (lf 927843788759089210) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416491669) (lf 9298023804341949300790) (lf 12416491669) (lf 12416491669)) (node (lf 9224371956382669815962) (lf 882782500563746828) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958111) (lf 1062977063193772136) (lf 1958111) (lf 1958111))) (node (node (lf 88520954912905) (lf 8855301925681393827856) (lf 88520954912905) (lf 88520954912905)) (node (lf 33539064438813) (lf 1004413777510744084) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564549) (lf 108862657576996) (lf 7852564549) (lf 7852564549)) (lf 3424553))) (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 819740897712635932) (lf 319523) (lf 319523)) (node (lf 1053962173196812426) (lf 1062972121699680338) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 13288128572) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 107212853313564) (lf 11476770955) (lf 11476770955)) (node (lf 90068884532266470469812234) (lf 9298113868637915480104) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135158341) (lf 8707854069482969071624) (lf 64327135158341) (lf 64327135158341)) (node (lf 17181769912) (lf 990893079265935416) (lf 17181769912) (lf 17181769912))) (node (node (lf 12013756563) (lf 1135014321366990912) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 8855365002464456196160) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766869) (lf 6567806583544469602324) (lf 139103053766869) (lf 139103053766869)) (lf 3162371)) (node (node (lf 14698127515) (lf 7600761203478323494936) (lf 14698127515) (lf 14698127515)) (node (lf 1581121) (lf 1004396186532397094) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 7305793448880598712356) (lf 16577798375) (lf 16577798375)) (lf 3309881))) (node (node (node (lf 4630814725) (lf 3342709) (lf 4630814725) (lf 4630814725)) (node (lf 15369314469) (lf 864776895462899740) (lf 15369314469) (lf 15369314469)) (node (lf 51132727140365) (lf 6272559592575707807752) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129722695761) (lf 120959567364166) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86321394720907) (lf 107215269134380) (lf 86321394720907) (lf 86321394720907)) (node (lf 59927477723173) (lf 1135009369000722476) (lf 59927477723173) (lf 59927477723173)) (node (lf 121510330671253) (lf 747674507984289804) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727732084797) (lf 120952453726268) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 86321931657349) (lf 981902379597906006) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416639145) (lf 8855392031758801862734) (lf 12416639145) (lf 12416639145)) (node (lf 876645) (lf 127553281785876) (lf 876645) (lf 876645)) (lf 3244301)) (node (node (lf 85837127663781805736280076) (lf 83567984345112) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 1564732) (lf 1614019) (lf 1614019)) (node (lf 16175145191) (lf 97867675353126) (lf 16175145191) (lf 16175145191)) (lf 3195205))) (node (node (node (lf 10134560903) (lf 783715955024183312) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 864783491727196200) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998050958) (lf 765686711228645384) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 129757136912476) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 927837191689322542) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664227982) (lf 1080980466318344236) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553853078) (lf 828739301277106188) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056879) (lf 8707809066472044118084) (lf 1056879) (lf 1056879))) (node (node (lf 12282175639) (lf 756683905188560912) (lf 12282175639) (lf 12282175639)) (node (lf 12416524441) (lf 12818939916) (lf 12416524441) (lf 12416524441)) (node (lf 1892515) (lf 882786898610257940) (lf 1892515) (lf 1892515)) (lf 3375389)) (node (node (lf 1319067) (lf 7084387477402337886232) (lf 1319067) (lf 1319067)) (node (lf 12027736550504854511682) (lf 15571083368) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 11408998442) (lf 7181262891) (lf 7181262891)) (lf 3457359)))) (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 4362346521) (lf 9298239960631389061144) (lf 4362346521) (lf 4362346521)) (node (lf 15570862216) (lf 945863679390810175) (lf 15570862216) (lf 15570862216)) (node (lf 110016382146554406048989228) (lf 127555295051826) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10268844169) (lf 954870333587488792) (lf 10268844169) (lf 10268844169)) (node (lf 128105521160329) (lf 9298023796645367906344) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410819158163) (lf 7453367386077380771848) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880279) (lf 97864320155698) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 1080966176089964602) (lf 1204243) (lf 1204243)) (node (lf 101167016476820) (lf 8855301948771138011194) (lf 101167016476820) (lf 101167016476820)) (node (lf 8389369947) (lf 909804095912099852) (lf 8389369947) (lf 8389369947)) (lf 8658067569)) (node (node (lf 720660063086346376) (lf 1080943082922934288) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723839311917) (lf 122605479559188) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638241477) (lf 120957285662756) (lf 15638241477) (lf 15638241477)) (lf 3375405))) (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 954848888547016732) (lf 1368227) (lf 1368227)) (node (lf 59928820162635) (lf 129757338304620) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194347) (lf 14764703804) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624369291) (lf 1134996726765027356) (lf 13624369291) (lf 13624369291)) (node (lf 837765199679471754) (lf 8855419032465845207080) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7852499029) (lf 6272559594774731063308) (lf 7852499029) (lf 7852499029)) (node (lf 8255135803) (lf 891820483057057852) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 117660831105100) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 9298239982621621616704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553297944788) (lf 7748398204264028389396) (lf 138553297944788) (lf 138553297944788)) (lf 3293443)) (node (node (lf 14698111115) (lf 756688303235072024) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 1004413778718703654) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 882795694703280164) (lf 16577781959) (lf 16577781959)) (lf 3522875))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 30239321546759) (lf 954848888547278876) (lf 30239321546759) (lf 30239321546759)) (node (lf 59928551661581) (lf 7231790284410349322248) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161132323242064) (lf 120959835799626) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 79174300680324) (lf 116561319460908) (lf 79174300680324) (lf 79174300680324)) (node (lf 1433647) (lf 963875879145439276) (lf 1433647) (lf 1433647)) (node (lf 117112082825364) (lf 7748398199865981878284) (lf 117112082825364) (lf 117112082825364)) (node (lf 68727329235005) (lf 1062977062656868412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14295441557) (lf 1080983768276009050) (lf 14295441557) (lf 14295441557)) (node (lf 106115288719513) (lf 8855401042256591503444) (lf 106115288719513) (lf 106115288719513)) (node (lf 942187) (lf 7453286327881157722132) (lf 942187) (lf 942187)) (lf 3375377)) (node (node (lf 121506840682637) (lf 1080947480969183256) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 13289119814) (lf 1613893) (lf 1613893)) (node (lf 1908965) (lf 111061815083046) (lf 1908965) (lf 1908965)) (lf 3342661))) (node (node (node (lf 13355835527) (lf 878307490117713936) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999399) (lf 963862685005742120) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843434573) (lf 9127460872) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846315731) (lf 15838642284) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 1135002774548742190) (lf 13892968591) (lf 13892968591)) (node (lf 63225878470707) (lf 1080983764853276716) (lf 63225878470707) (lf 63225878470707)) (node (lf 189121772027928) (lf 8707691942095406694412) (lf 189121772027928) (lf 189121772027928)) (node (lf 2105595) (lf 8707908145663846449220) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 7895963147455695224848) (lf 12282159239) (lf 12282159239)) (node (lf 67623924949035) (lf 122604942393356) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990851) (lf 8117513229723985657876) (lf 1990851) (lf 1990851)) (lf 3359007)) (node (node (lf 1826977) (lf 7822284261949826400280) (lf 1826977) (lf 1826977)) (node (lf 14430101703) (lf 122607492366386) (lf 14430101703) (lf 14430101703)) (node (lf 15906726059) (lf 120957688315946) (lf 15906726059) (lf 15906726059)) (lf 3162451)))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 1106053) (lf 1106053)) (node (lf 532513) (lf 756690504405811228) (lf 532513) (lf 532513)) (node (lf 99740291179273090748661770) (lf 1004418178912763974) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104396091627) (lf 107764488110136) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1138699) (lf 1080953530968047640) (lf 1138699) (lf 1138699)) (node (lf 1044936279962468488) (lf 981877083783921704) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929206032956583854226) (lf 882780301540491272) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577650871) (lf 990889782341763122) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 927848738507571264) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 9298113878533520130106) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820749) (lf 1062926485121794060) (lf 6241820749) (lf 6241820749)) (lf 8657969217)) (node (node (lf 828750302635262088) (lf 9298086833846011674640) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 532543) (lf 1004400584444756004) (lf 532543) (lf 532543)) (node (lf 15369543845) (lf 7453286336677250744356) (lf 15369543845) (lf 15369543845)) (lf 3162419))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 24741763391493) (lf 1134992876326191132) (lf 24741763391493) (lf 24741763391493)) (node (lf 42336231399437) (lf 6789032397843495747592) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 108864805060676) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944059559947) (lf 954870334661230632) (lf 15944059559947) (lf 15944059559947)) (node (lf 8633913991695749628042) (lf 837769590141796396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7852433429) (lf 666609716033650700) (lf 7852433429) (lf 7852433429)) (node (lf 16980598971) (lf 107759924707388) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981044251920580612) (lf 963883583041880142) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953558569) (lf 981901273039798348) (lf 35737953558569) (lf 35737953558569)) (node (lf 138553297895580) (lf 101165002326036) (lf 138553297895580) (lf 138553297895580)) (lf 3482023)) (node (node (lf 33537051025421) (lf 7895963151853741735960) (lf 33537051025421) (lf 33537051025421)) (node (lf 1153027620231119008) (lf 860288695306485802) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908841) (lf 7748542328248197529636) (lf 1908841) (lf 1908841)) (lf 3375425))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 100617059360903) (lf 1134992876326453276) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523139655) (lf 666607519426314248) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731837160) (lf 14764703824) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171471) (lf 131952334995500) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594852366) (lf 116553870311468) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7986667603) (lf 111060070252556) (lf 7986667603) (lf 7986667603)) (node (lf 139105067180253) (lf 891820486144081988) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14295408773) (lf 684626313297985552) (lf 14295408773) (lf 14295408773)) (node (lf 12953526441) (lf 860280996443275272) (lf 12953526441) (lf 12953526441)) (node (lf 1892581) (lf 882786895388966932) (lf 1892581) (lf 1892581)) (lf 3391763)) (node (node (lf 990879889489084564) (lf 7084333434206809341976) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953940565910645915652) (lf 655423) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908905) (lf 127554489745446) (lf 1908905) (lf 1908905)) (lf 3342663))) (node (node (node (lf 1122313) (lf 1080953530431176720) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 783718699239850024) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843434513) (lf 801715504489578504) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101522781798484) (lf 945853783786094642) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10035389073414974177288) (lf 927841589735833654) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12282388627) (lf 1080959575597350958) (lf 12282388627) (lf 12282388627)) (node (lf 12765561280206010400794) (lf 909804095509331980) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2105535) (lf 990902974870585418) (lf 2105535) (lf 2105535))) (node (node (lf 1253401) (lf 79169937834000) (lf 1253401) (lf 1253401)) (node (lf 855786745484361882) (lf 1004392886789505044) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876069) (lf 747687702123823140) (lf 1876069) (lf 1876069)) (lf 3178789)) (node (node (lf 1826971) (lf 927825091357147160) (lf 1826971) (lf 1826971)) (node (lf 14430036103) (lf 122607492530226) (lf 14430036103) (lf 14430036103)) (node (lf 16846250155) (lf 828755793951522858) (lf 16846250155) (lf 16846250155)) (lf 3178841)))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 1597573) (lf 1597573)) (node (lf 10805780625) (lf 8043537106642709839900) (lf 10805780625) (lf 10805780625)) (node (lf 129207314768011) (lf 122609103437898) (lf 129207314768011) (lf 129207314768011)) (node (lf 131957302051044) (lf 127555697705016) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5033271307) (lf 837759151358033948) (lf 5033271307) (lf 5033271307)) (node (lf 25841543503883) (lf 8855364989270316662824) (lf 25841543503883) (lf 25841543503883)) (node (lf 5704933445) (lf 1062924286098538504) (lf 5704933445) (lf 5704933445)) (node (lf 140753999036600) (lf 8117450199120411656248) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 12013707411) (lf 981891934036115520) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 954868679756578880) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241755165) (lf 1062926485658894348) (lf 6241755165) (lf 6241755165)) (lf 17249050817)) (node (node (lf 6107389979) (lf 702645107706527768) (lf 6107389979) (lf 6107389979)) (node (lf 1581247) (lf 122606553006116) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 7231952429390097743908) (lf 7047274567) (lf 7047274567)) (lf 3359031))) (node (node (node (lf 2483134469) (lf 3195253) (lf 2483134469) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 7084387479601361141788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132727140421) (lf 630578719991365640) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040714415) (lf 127556503011396) (lf 16040714415) (lf 16040714415))) (node (node (lf 42334217805837) (lf 95668450738220) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538124898317) (lf 864793387331960876) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135043605) (lf 738667308729532428) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250171) (lf 108859436351548) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268876947) (lf 963886881576763476) (lf 10268876947) (lf 10268876947)) (node (lf 1405158271937331224) (lf 1135024762163740748) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 761937) (lf 111060607123476) (lf 761937) (lf 761937)) (lf 3260681)) (node (node (lf 51131384569877) (lf 783709901133545496) (lf 51131384569877) (lf 51131384569877)) (node (lf 565315) (lf 1004418177033715754) (lf 565315) (lf 565315)) (node (lf 1621353597059760168) (lf 1044925281288912932) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3506497))) (node (node (node (lf 2617319431) (lf 878285499884830736) (lf 2617319431) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 9298239962830412316700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920481182758551566) (lf 93467615510536) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 140753663541480) (lf 127557442535506) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731956875) (lf 837765199141748782) (lf 9731956875) (lf 9731956875)) (node (lf 131403384938639) (lf 954876376337989676) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211661586583) (lf 129751768203276) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754468946140) (lf 8707773037675025088580) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 5838675991) (lf 702640709660016656) (lf 5838675991) (lf 5838675991)) (node (lf 1515689) (lf 1004410478170505224) (lf 1515689) (lf 1515689)) (node (lf 1876131) (lf 7748515297854340235284) (lf 1876131) (lf 1876131)) (lf 3277077)) (node (node (lf 270351) (lf 819738700165857304) (lf 270351) (lf 270351)) (node (lf 15369543813) (lf 14966997074) (lf 15369543813) (lf 15369543813)) (node (lf 7315742795) (lf 882796790993616934) (lf 7315742795) (lf 7315742795)) (lf 3375437))) (node (node (node (lf 9740061028098481635332) (lf 783715955561054232) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 92919941079177) (lf 9297978760649094119464) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965201) (lf 8707664918298619166728) (lf 7583965201) (lf 7583965201)) (node (lf 13724936101522781798484) (lf 882803388868755506) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 79724190736521) (lf 1135007172595253302) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 9298113871936450363438) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 882782498147827724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056383) (lf 8707854105766852788298) (lf 2056383) (lf 2056383))) (node (node (lf 3825410057) (lf 783705505100316688) (lf 3825410057) (lf 3825410057)) (node (lf 9224227823600260169882) (lf 860285395295158292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 97867541135396) (lf 7047258149) (lf 7047258149)) (lf 3309861)) (node (node (lf 1564815) (lf 1080947480969445400) (lf 1564815) (lf 1564815)) (node (lf 13356277897) (lf 105015708975160) (lf 13356277897) (lf 13356277897)) (node (lf 68727060930667) (lf 7453367404769078444074) (lf 68727060930667) (lf 68727060930667)) (lf 3391835))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 155653) (lf 155653)) (node (lf 4362346525) (lf 9298113859841822457880) (lf 4362346525) (lf 4362346525)) (node (lf 127556637982856) (lf 122607895478328) (lf 127556637982856) (lf 127556637982856)) (node (lf 68726792233005) (lf 11946033202) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11342520455) (lf 89620398833688) (lf 11342520455) (lf 11342520455)) (node (lf 101716168319113) (lf 7822284270745919422504) (lf 101716168319113) (lf 101716168319113)) (node (lf 102158438020455122562727954) (lf 945830694041911304) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023655) (lf 945853783786258482) (lf 2023655) (lf 2023655))) (node (node (lf 87970662170764) (lf 954870335869190202) (lf 87970662170764) (lf 87970662170764)) (node (lf 101167016476820) (lf 954863182198439990) (lf 101167016476820) (lf 101167016476820)) (node (lf 1810525) (lf 7453376395475658784780) (lf 1810525) (lf 1810525)) (lf 1958079)) (node (node (lf 101715094446217) (lf 927820693310636048) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570860077) (lf 122605479264276) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564517) (lf 111061680865316) (lf 7852564517) (lf 7852564517)) (lf 3162411))) (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 864776894657429532) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 115456506216511) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 13556596796) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 927831143905607708) (lf 13624254603) (lf 13624254603)) (node (lf 102816082649227) (lf 8043744278822639026216) (lf 102816082649227) (lf 102816082649227)) (node (lf 46734814781461) (lf 8707908112678497615880) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 1062950674377605176) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 113262784528460) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 7896161332227578953792) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733455517) (lf 7231889370199221420052) (lf 121510733455517) (lf 121510733455517)) (lf 3187075)) (node (node (lf 12550627475) (lf 7822122132363240767512) (lf 12550627475) (lf 12550627475)) (node (lf 35738222010401) (lf 12819152934) (lf 35738222010401) (lf 35738222010401)) (node (lf 15638257863) (lf 7748515306650433257508) (lf 15638257863) (lf 15638257863)) (lf 3326265))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 1026913085091496068) (lf 8855301932278463594524) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928820162573) (lf 81372987424776) (lf 59928820162573) (lf 59928820162573)) (node (lf 70926084186193) (lf 127556637229126) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 86321394720901) (lf 10939367468) (lf 86321394720901) (lf 86321394720901)) (node (lf 59926403915789) (lf 105558217064492) (lf 59926403915789) (lf 59926403915789)) (node (lf 120960574963908) (lf 93467883945996) (lf 120960574963908) (lf 120960574963908)) (node (lf 70926889558109) (lf 129749620490300) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10537345173) (lf 1080981569252753494) (lf 10537345173) (lf 10537345173)) (node (lf 12416639129) (lf 9298113889528636407886) (lf 12416639129) (lf 12416639129)) (node (lf 942181) (lf 129752305074196) (lf 942181) (lf 942181)) (lf 3260685)) (node (node (lf 86322065875085) (lf 927825091356885016) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 1826876) (lf 1630403) (lf 1630403)) (node (lf 1908967) (lf 101166210285606) (lf 1908967) (lf 1908967)) (lf 3227973))) (node (node (node (lf 11208302727) (lf 878301992559493136) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 92364077367336) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998018190) (lf 101164197019656) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7718199347) (lf 14764900444) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 954870335063883822) (lf 13892706443) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 1135023662652096556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 712789) (lf 7231952416195958210572) (lf 712789) (lf 712789)) (node (lf 1007727) (lf 945863681672626244) (lf 1007727) (lf 1007727))) (node (node (lf 14429659287) (lf 756683907336044560) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 14966423564) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 8117477200926966628372) (lf 1990891) (lf 1990891)) (lf 3391773)) (node (node (lf 1319063) (lf 837753098675372056) (lf 1319063) (lf 1319063)) (node (lf 12027664488512300269574) (lf 15839256684) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040960235) (lf 107763548586026) (lf 16040960235) (lf 16040960235)) (lf 3490127)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 270361) (lf 756690502258327580) (lf 270361) (lf 270361)) (node (lf 1663051) (lf 1004418178778546244) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630434348) (lf 129754318340146) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 11342585993) (lf 963859940656201752) (lf 11342585993) (lf 11342585993)) (node (lf 828755251310133384) (lf 927833887450169384) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8929206034056162730178) (lf 7748515291257270468616) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880247) (lf 8707809056576439468082) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 105564055633984) (lf 3422724115) (lf 3422724115)) (node (lf 11946721428) (lf 9298023806540972556346) (lf 11946721428) (lf 11946721428)) (node (lf 6241869853) (lf 7748542315054057996300) (lf 6241869853) (lf 6241869853)) (lf 1056893)) (node (node (lf 828750302635278484) (lf 1134986279256686608) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723839311901) (lf 1004393987374891044) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241445) (lf 127554355527716) (lf 15638241445) (lf 15638241445)) (lf 3391789))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 963856087935975452) (lf 1400995) (lf 1400995)) (node (lf 44535388921869) (lf 5460866824533992112136) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194343) (lf 15570108476) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624500363) (lf 92369915838504) (lf 13624500363) (lf 13624500363)) (node (lf 1053944579064422562) (lf 9298140890235679752232) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6241820693) (lf 81373255860236) (lf 6241820693) (lf 6241820693)) (node (lf 16980599027) (lf 107757508788284) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182728842672787832836) (lf 131954482479180) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 954876376337989708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510666338460) (lf 8117333085738890510356) (lf 121510666338460) (lf 121510666338460)) (lf 3318163)) (node (node (lf 14698373275) (lf 7084306412609045069848) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 1004418176765280294) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 7453376408669798318116) (lf 16577781927) (lf 16577781927)) (lf 3178813))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (node (lf 56628540153895) (lf 963856087936237596) (lf 56628540153895) (lf 56628540153895)) (node (lf 59929625468941) (lf 7748299118475156291592) (lf 59929625468941) (lf 59929625468941)) (node (lf 13577380161132323209296) (lf 127556905664586) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 85771571798154) (lf 117658683621420) (lf 85771571798154) (lf 85771571798154)) (node (lf 25841409253391) (lf 1080969471201902636) (lf 25841409253391) (lf 25841409253391)) (node (lf 120960574849172) (lf 101164465455116) (lf 120960574849172) (lf 120960574849172)) (node (lf 68726792364093) (lf 7453376426261984362564) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537312389) (lf 1135026963804553306) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 9298122900026426048596) (lf 12953526455) (lf 12953526455)) (node (lf 876579) (lf 801722102901522452) (lf 876579) (lf 876579)) (lf 3457297)) (node (node (lf 121506572181645) (lf 1134990677302935576) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940565911115702338) (lf 14966898758) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1974505) (lf 11140726822) (lf 1974505) (lf 1974505)) (lf 3162439))) (node (node (node (lf 11208417415) (lf 927831143100301328) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241161) (lf 981877083783659560) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523155985) (lf 127552476479496) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315699) (lf 828760191998033970) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600842263877932630150) (lf 864791194952532022) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11289920813158002606098) (lf 1135039055815114796) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1794139) (lf 828739305035202572) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 1044942873474957380) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 8855193839290336739344) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 1004418175020449804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990819) (lf 8707809040083765051412) (lf 1990819) (lf 1990819)) (lf 3408159)) (node (node (lf 1269911) (lf 7896071238244798824472) (lf 1269911) (lf 1269911)) (node (lf 15503843527) (lf 1004410480989077554) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 127554758180906) (lf 16040943819) (lf 16040943819)) (lf 3195219)))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 10805813401) (lf 7600815248872875294748) (lf 10805813401) (lf 10805813401)) (node (lf 99740291233316286277107722) (lf 122608835002438) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104396091621) (lf 108863999754296) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1006739467) (lf 1080971123154092056) (lf 1006739467) (lf 1006739467)) (node (lf 1044936279962452104) (lf 1080956277062467624) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8929206034056095482002) (lf 8707754990291166740488) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577798329) (lf 8707908135768241799218) (lf 16577798329) (lf 16577798329))) (node (node (lf 82814444134824463330082835) (lf 954870336271843392) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 30239992635415) (lf 8855419042361449857082) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369941) (lf 76973599227916) (lf 8389369941) (lf 8389369941)) (lf 1056833)) (node (node (lf 1269787) (lf 8855391997673941401616) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 1004410480049553444) (lf 516155) (lf 516155)) (node (lf 1062977070777794724) (lf 801730898994544676) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3227955))) (node (node (node (lf 2483101701) (lf 3506545) (lf 2483101701) (lf 2483101701)) (node (lf 55528357437477) (lf 783712102170083356) (lf 55528357437477) (lf 55528357437477)) (node (lf 59929625469003) (lf 630578718649188360) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943791) (lf 111063828348996) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957921293) (lf 963877533915988008) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538124898341) (lf 864791188308672556) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672045637) (lf 6272631652368769122316) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315739) (lf 909835981346619452) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981046450943836164) (lf 981897979403911246) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953558553) (lf 1080980466318344268) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827035) (lf 9932603412) (lf 1827035) (lf 1827035)) (lf 3383707)) (node (node (lf 33537319477261) (lf 8043537104443686584344) (lf 33537319477261) (lf 33537319477261)) (node (lf 140750441922720) (lf 909832139498405930) (lf 140750441922720) (lf 140750441922720)) (node (lf 62129454243881) (lf 1062939679261327396) (lf 62129454243881) (lf 62129454243881)) (lf 3408193))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 8855364982673246896156) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556295) (lf 90169080578056) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153054011731837160) (lf 15570108496) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3154255887) (lf 138549404860460) (lf 3154255887) (lf 3154255887)) (node (lf 11142328850567594819598) (lf 117653516156972) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5839151127) (lf 9395896332) (lf 5839151127) (lf 5839151127)) (node (lf 141304224653533) (lf 909834882237677636) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7822122132367603810436) (lf 7600743184681767469072) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526425) (lf 12818907144) (lf 12953526425) (lf 12953526425)) (node (lf 1925349) (lf 81371645575188) (lf 1925349) (lf 1925349)) (lf 3178773)) (node (node (lf 990879889489084556) (lf 783709903146827800) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926681115943859833552900) (lf 1564752) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925227) (lf 129753513033766) (lf 1925227) (lf 1925227)) (lf 3162443))) (node (node (node (lf 22541666230281) (lf 878287699444989976) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999369) (lf 7822203205952626606120) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583965261) (lf 7231925392399170682888) (lf 7583965261) (lf 7583965261)) (node (lf 1675407238955417700) (lf 990889780730888242) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10035389081661512728588) (lf 954870335600754742) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16308953267) (lf 7822347324439237607470) (lf 16308953267) (lf 16308953267)) (node (lf 12765696388745191374874) (lf 945832893065166860) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056439) (lf 1044946171204337738) (lf 2056439) (lf 2056439))) (node (node (lf 31337759285257) (lf 927820693310373904) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078634) (lf 860280997248581652) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315726437) (lf 93469494558756) (lf 7315726437) (lf 7315726437)) (lf 3195173)) (node (node (lf 1237135) (lf 954846689524023320) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 1004418177570586674) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 7231952432688632627242) (lf 15772246187) (lf 15772246187)) (lf 3211609)))) (node (node (node (node (lf 1138823) (lf 3260777) (lf 1138823) (lf 1138823)) (node (lf 12953329817) (lf 8855193845887406506012) (lf 12953329817) (lf 12953329817)) (node (lf 1053962173398212802) (lf 122609640030288) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554573168874) (lf 129754720993336) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5033517067) (lf 864780749122306076) (lf 5033517067) (lf 5033517067)) (node (lf 32438613270539) (lf 9298086847040151207976) (lf 32438613270539) (lf 32438613270539)) (node (lf 7852433491) (lf 74774575972360) (lf 7852433491) (lf 7852433491)) (node (lf 17181884600) (lf 8707746009480191049784) (lf 17181884600) (lf 17181884600))) (node (node (lf 14161191059) (lf 1080969474624847936) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 1080969471202000960) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369885) (lf 90169885884436) (lf 8389369885) (lf 8389369885)) (lf 2105585)) (node (node (lf 10537361555) (lf 6862891440528599253016) (lf 10537361555) (lf 10537361555)) (node (lf 1564859) (lf 1004418176631062564) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 828752496758816804) (lf 7047274535) (lf 7047274535)) (lf 3424567))) (node (node (node (lf 4630618117) (lf 3228021) (lf 4630618117) (lf 4630618117)) (node (lf 10773348921001831055364) (lf 837755297698627612) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928820162629) (lf 8117197971152999383048) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855513644349823500462) (lf 129755526299716) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81000834017446539126980612) (lf 100066497314860) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59927477723179) (lf 102259682132012) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510330785989) (lf 7305649320498383061004) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846119099) (lf 945866977925742652) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312403) (lf 981901280086278228) (lf 10537312403) (lf 10537312403)) (node (lf 1405154423445192728) (lf 1135026961187029068) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1056861) (lf 9932767252) (lf 1056861) (lf 1056861)) (lf 3293449)) (node (node (lf 51131384569869) (lf 819738698689380376) (lf 51131384569869) (lf 51131384569869)) (node (lf 581699) (lf 12819251250) (lf 581699) (lf 581699)) (node (lf 1621357445551800360) (lf 1062939679798427684) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3522881))) (node (node (node (lf 4764803079) (lf 756694357259911184) (lf 4764803079) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 783718697226567720) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12322920481182758518798) (lf 7231889363602151653384) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 140753663525096) (lf 129756465823826) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9731956871) (lf 864786796906020910) (lf 9731956871) (lf 9731956871)) (node (lf 855780147877691534) (lf 1080977167783411756) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1108007568553951430) (lf 9396191244) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105000063196) (lf 1062957271447371844) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 5838921751) (lf 6862891436130552741904) (lf 5838921751) (lf 5838921751)) (node (lf 1515673) (lf 122604674252808) (lf 1515673) (lf 1515673)) (node (lf 1925351) (lf 8117450179329202356244) (lf 1925351) (lf 1925351)) (lf 3293461)) (node (node (lf 221199) (lf 7822239225953552613400) (lf 221199) (lf 221199)) (node (lf 1026937276495052932) (lf 14765514844) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742763) (lf 891803990382575654) (lf 7315742763) (lf 7315742763)) (lf 3457357))) (node (node (node (lf 9740061028098951421958) (lf 878297595049787416) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 128104447402149) (lf 837761894768394280) (lf 128104447402149) (lf 128104447402149)) (node (lf 12396716465226540220432) (lf 801715508247674888) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1675407238955302996) (lf 8707746006181656166450) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 88520417976457) (lf 864793393975787578) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416606373) (lf 837769591349788726) (lf 12416606373) (lf 12416606373)) (node (lf 8191345281055680184474) (lf 7748515293456293724172) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023663) (lf 129750157590608) (lf 2023663) (lf 2023663))) (node (node (lf 84626873552489231146975240) (lf 819734302119346192) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35738222026797) (lf 1004400583371014164) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852630117) (lf 101166076067876) (lf 7852630117) (lf 7852630117)) (lf 3326245)) (node (node (lf 1826959) (lf 1134990677303197720) (lf 1826959) (lf 1826959)) (node (lf 15637995657) (lf 882810542673657912) (lf 15637995657) (lf 15637995657)) (node (lf 62129722712141) (lf 8707854088174666743850) (lf 62129722712141) (lf 62129722712141)) (lf 3490139))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 286725) (lf 286725)) (node (lf 270365) (lf 8855401009271242670104) (lf 270365) (lf 270365)) (node (lf 127556637982856) (lf 108856349286460) (lf 127556637982856) (lf 127556637982856)) (node (lf 110016824881924623630630988) (lf 115460666966066) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9731907717) (lf 107212584878104) (lf 9731907717) (lf 9731907717)) (node (lf 128105521160357) (lf 7896071247040891846696) (lf 128105521160357) (lf 128105521160357)) (node (lf 120410953392339) (lf 990866690986704904) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023639) (lf 990889780731052082) (lf 2023639) (lf 2023639))) (node (node (lf 87970662170760) (lf 963877535123947578) (lf 87970662170760) (lf 87970662170760)) (node (lf 12349489316) (lf 1080963973643862070) (lf 12349489316) (lf 12349489316)) (node (lf 6241869909) (lf 7748524300655548481548) (lf 6241869909) (lf 6241869909)) (lf 9445859000902036996286)) (node (node (lf 101715631349897) (lf 954842291477512208) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723570860061) (lf 1004418175557320724) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 11006509092) (lf 6778560549) (lf 6778560549)) (lf 3244331))) (node (node (node (lf 1335435) (lf 3260781) (lf 1335435) (lf 1335435)) (node (lf 417827) (lf 85767007600668) (lf 417827) (lf 417827)) (node (lf 44535388921925) (lf 115461539659858) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584210991) (lf 655420) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 954870333855924252) (lf 11476787339) (lf 11476787339)) (node (lf 129205167055019) (lf 8855401018067335692328) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158293) (lf 1044909888126124040) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 8117513249515194957880) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 116559171977292) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 8855392024062220468288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766813) (lf 7453250299084138692628) (lf 139103053766813) (lf 139103053766813)) (lf 3219847)) (node (node (lf 14698111123) (lf 8855139800492854706200) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705601592) (lf 14966636582) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257831) (lf 8560172045895129923620) (lf 15638257831) (lf 15638257831)) (lf 3359035))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 9298023790048298139676) (lf 1368103) (lf 1368103)) (node (lf 59929625468997) (lf 6567707497755597504520) (lf 59929625468997) (lf 59929625468997)) (node (lf 13577380161132323242088) (lf 129755660517446) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 702640716170477700) (lf 113260637044780) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 59927477723149) (lf 927847081589604396) (lf 59927477723149) (lf 59927477723149)) (node (lf 990909030104334484) (lf 765688906493804556) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329366109) (lf 115456506216508) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 117108525703317) (lf 1080981571400237142) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515703) (lf 8855401038958056620110) (lf 1515703) (lf 1515703)) (node (lf 876647) (lf 9933062164) (lf 876647) (lf 876647)) (lf 3293453)) (node (node (lf 121506572230797) (lf 954846689523761176) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663171) (lf 13154902084) (lf 1663171) (lf 1663171)) (node (lf 15638257833) (lf 11140562982) (lf 15638257833) (lf 15638257833)) (lf 3260741))) (node (node (node (lf 13355786375) (lf 837759150552727568) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 927833887449907240) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092016033906830) (lf 9127297032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 129757942218856) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 963877534318641198) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 1080981565829988396) (lf 1466419) (lf 1466419)) (node (lf 712729) (lf 828739302619283468) (lf 712729) (lf 712729)) (node (lf 974959) (lf 8707854102468317904964) (lf 974959) (lf 974959))) (node (node (lf 12282159251) (lf 7600815242275805528080) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 1004400582834143244) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 8560199058696801173524) (lf 1925315) (lf 1925315)) (lf 3490077)) (node (node (lf 1319055) (lf 9297996766251510611992) (lf 1319055) (lf 1319055)) (node (lf 12027736546106338197510) (lf 1564788) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846266603) (lf 11409162282) (lf 16846266603) (lf 16846266603)) (lf 3539279)))) (node (node (node (node (lf 286739) (lf 3539297) (lf 286739) (lf 286739)) (node (lf 4362346513) (lf 6420223628153316507676) (lf 4362346513) (lf 4362346513)) (node (lf 50033081294923) (lf 107764958265412) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824868412175078228012) (lf 11946328114) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11342651529) (lf 963877532842246168) (lf 11342651529) (lf 11342651529)) (node (lf 1044936279962468516) (lf 954855485617045544) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8043744303020015894674) (lf 8117450172732132589576) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781975) (lf 8560280139982768406578) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 107215269232704) (lf 5570207763) (lf 5570207763)) (node (lf 12349374612) (lf 954865381221695546) (lf 12349374612) (lf 12349374612)) (node (lf 51133398229021) (lf 8117477196528920117260) (lf 51133398229021) (lf 51133398229021)) (lf 8658067521)) (node (node (lf 828746454143238280) (lf 7822347307946563190800) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570745373) (lf 1004396186398179364) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906676933) (lf 129753378816036) (lf 15906676933) (lf 15906676933)) (lf 3457325))) (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 981870486713892892) (lf 1466531) (lf 1466531)) (node (lf 51132458688581) (lf 76974940848136) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194319) (lf 15838576700) (lf 16175194319) (lf 16175194319))) (node (node (lf 7453250302387237781643) (lf 783718705078321192) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053937981793255562) (lf 9298239969427482083368) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7852433477) (lf 6567707499954620760076) (lf 7852433477) (lf 7852433477)) (node (lf 16980599019) (lf 945863679390810172) (lf 16980599019) (lf 16980599019))) (node (node (lf 83418980732527781374738436) (lf 138549404860492) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 1080977167783411788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135028616763703452) (lf 8560054943508725055508) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3326211)) (node (node (lf 1286173) (lf 756688305382555672) (lf 1286173) (lf 1286173)) (node (lf 106115624272032) (lf 12819185706) (lf 106115624272032) (lf 106115624272032)) (node (lf 15503777959) (lf 7748524313849688014884) (lf 15503777959) (lf 15503777959)) (lf 3277117))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 981870486714155036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939109294114947084) (lf 8117233999950018412552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577380161132188991568) (lf 129755928952906) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 85771370446980) (lf 117660831105068) (lf 85771370446980) (lf 85771370446980)) (node (lf 61026049810471) (lf 1135012667535654956) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 9395732492) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658288700) (lf 7748524331441874059332) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 117108525670533) (lf 6198790635077291409424) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639145) (lf 9298239993616737894484) (lf 12416639145) (lf 12416639145)) (node (lf 942115) (lf 8560090972305744085012) (lf 942115) (lf 942115)) (lf 3490065)) (node (node (lf 720662262378037388) (lf 6715398552731947221016) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953868503918561476612) (lf 13557555274) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16175145129) (lf 115459861659686) (lf 16175145129) (lf 16175145129)) (lf 3211591))) (node (node (node (lf 13355901063) (lf 954870333050617872) (lf 13355901063) (lf 13355901063)) (node (lf 31338833158153) (lf 1080956277062205480) (lf 31338833158153) (lf 31338833158153)) (node (lf 7583965263) (lf 129751499767816) (lf 7583965263) (lf 7583965263)) (node (lf 16309182643) (lf 882803388063383602) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 878307492667850806) (lf 1187857) (lf 1187857)) (node (lf 11289920815357025861650) (lf 7822284274044454305838) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626206978123) (lf 882782497342455820) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105583) (lf 1062957271984472132) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 9297915697060171284496) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 1062972117002059788) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1597603) (lf 8707854076080038838292) (lf 1597603) (lf 1597603)) (lf 3490079)) (node (node (lf 1269903) (lf 8855301930079440338968) (lf 1269903) (lf 1269903)) (node (lf 13893165191) (lf 1004411580500721714) (lf 13893165191) (lf 13893165191)) (node (lf 16040943787) (lf 129753781469226) (lf 16040943787) (lf 16040943787)) (lf 3293523)))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1204357) (lf 1204357)) (node (lf 10805813393) (lf 7822176177757792567324) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385788735498) (lf 1004418179181199434) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063399416036) (lf 111063023042616) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1812045835) (lf 89620667007004) (lf 1812045835) (lf 1812045835)) (node (lf 1400875) (lf 1134999473396219944) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 8707773004689676255240) (lf 1744981) (lf 1744981)) (node (lf 17248886969) (lf 882806687403638840) (lf 17248886969) (lf 17248886969))) (node (node (lf 10134659219) (lf 963875884313002048) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258023) (lf 9298239979323086733370) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241820701) (lf 8707809035685718540300) (lf 6241820701) (lf 6241820701)) (lf 2105597)) (node (node (lf 3959660571) (lf 9298239956233342550032) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 1004411579561197604) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 8117369123332002562084) (lf 7449944167) (lf 7449944167)) (lf 3277107))) (node (node (node (lf 4630585349) (lf 3539313) (lf 4630585349) (lf 4630585349)) (node (lf 10773096719422698307588) (lf 7822203199355556839452) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 51132458688525) (lf 7231754255613330292744) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911055) (lf 13153992772) (lf 16040911055) (lf 16040911055))) (node (node (lf 42333143965709) (lf 1080956280485314600) (lf 42333143965709) (lf 42333143965709)) (node (lf 24741897609229) (lf 963870381587218476) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995510293) (lf 90169349013516) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315707) (lf 108857020432444) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981046451145187332) (lf 1080977171206242382) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 31339772715033) (lf 1135023662652096588) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827031) (lf 107762072190996) (lf 1827031) (lf 1827031)) (lf 3211529)) (node (node (lf 33537050976269) (lf 8855193843688383250456) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231119008) (lf 105014769614890) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1621357445551800420) (lf 945846089486581796) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3440961))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 9298113862040845713436) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 43435743043599) (lf 6789140484234552836104) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507124990184) (lf 15838576720) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5301739535) (lf 138546787147820) (lf 5301739535) (lf 5301739535)) (node (lf 96218744414351) (lf 131948912148524) (lf 96218744414351) (lf 96218744414351)) (node (lf 7986667591) (lf 120955675049996) (lf 7986667591) (lf 7986667591)) (node (lf 1153060609606910172) (lf 7748542345840383574084) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1237015) (lf 7822104113566684741648) (lf 1237015) (lf 1237015)) (node (lf 1581241) (lf 14966390792) (lf 1581241) (lf 1581241)) (node (lf 1990885) (lf 7453367392674450538516) (lf 1990885) (lf 1990885)) (lf 3195157)) (node (node (lf 990878240020267148) (lf 7822203197156533583896) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369674949) (lf 1826896) (lf 15369674949) (lf 15369674949)) (node (lf 7449976939) (lf 11141021734) (lf 7449976939) (lf 7449976939)) (lf 3195211))) (node (node (node (lf 9739988966106397196292) (lf 89620398571544) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10920940896786378440712) (lf 7822239234749645635624) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5436448785) (lf 801715505831755784) (lf 5436448785) (lf 5436448785)) (node (lf 1675407238955417684) (lf 1044932977064640562) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 10035389081661512728584) (lf 963877534855512118) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12550824083) (lf 7896161322331974303790) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388745191309338) (lf 7305793435686459179020) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056431) (lf 1062960569982255178) (lf 2056431) (lf 2056431))) (node (node (lf 1677893641) (lf 954842291477250064) (lf 1677893641) (lf 1677893641)) (node (lf 1126004372998078618) (lf 12819005460) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852597349) (lf 765702101975515172) (lf 7852597349) (lf 7852597349)) (lf 3227941)) (node (node (lf 1564823) (lf 963853888912982040) (lf 1564823) (lf 1564823)) (node (lf 8486466157489704943750) (lf 1062972119552196658) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 828755797709619242) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293529)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 12953329809) (lf 9297915703657241051164) (lf 12953329809) (lf 12953329809)) (node (lf 981897982089117834) (lf 129757338239056) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554371817700) (lf 12348981304) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9597722763) (lf 878307490923020316) (lf 9597722763) (lf 9597722763)) (node (lf 58827831877675) (lf 7896161319033439420456) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933397) (lf 8707809033486695284744) (lf 5704933397) (lf 5704933397)) (node (lf 16510681272) (lf 882806689819557944) (lf 16510681272) (lf 16510681272))) (node (node (lf 12013723795) (lf 1080971125838446656) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 1135012667535753280) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556701) (lf 91269397528596) (lf 68725718556701) (lf 68725718556701)) (lf 2105537)) (node (node (lf 10537361547) (lf 7084252369413516525592) (lf 10537361547) (lf 10537361547)) (node (lf 1564855) (lf 1062972118612672548) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 828752499174735908) (lf 6912794663) (lf 6912794663)) (lf 3178809))) (node (node (node (lf 2483200005) (lf 3277173) (lf 2483200005) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 8855274910680699322396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388872717) (lf 8707493781512778776584) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 13154287684) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017453136196747268) (lf 102265520603180) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926403964941) (lf 954865381221548076) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510330785941) (lf 7748371178268217606156) (lf 121510330785941) (lf 121510330785941)) (node (lf 2072701) (lf 1062960569982206012) (lf 2072701) (lf 2072701))) (node (node (lf 117108525670547) (lf 1080980471888609364) (lf 117108525670547) (lf 117108525670547)) (node (lf 1405158271937216536) (lf 1135039055815114828) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1585337443753263136) (lf 115458653700116) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3326217)) (node (node (lf 85837127537679366701088780) (lf 837753097467297816) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 614467) (lf 14966734898) (lf 614467) (lf 614467)) (node (lf 1621357445551783976) (lf 93469628776486) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 878294295977984016) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 819747494782402600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 8117333079141820743688) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 14093811794) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 878307492130979886) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664260774) (lf 1135020364117164076) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 999917328870719638) (lf 801717703512834060) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754468831452) (lf 107759924805700) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 10268893331) (lf 7084252365015470014480) (lf 10268893331) (lf 10268893331)) (node (lf 12953526441) (lf 1004384090159480844) (lf 12953526441) (lf 12953526441)) (node (lf 1990887) (lf 8560172037099036901396) (lf 1990887) (lf 1990887)) (lf 3326229)) (node (node (lf 188431) (lf 7896026202248525037592) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 14967079004) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 1062940778772955174) (lf 7449960523) (lf 7449960523)) (lf 3359055))) (node (node (node (lf 9740061028098951421956) (lf 819744752580083736) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 101716168335497) (lf 7822257249148155150376) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728595) (lf 828737102253850632) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 891810588123512882) (lf 2023543) (lf 2023543))) (node (node (lf 720655664502898824) (lf 878307492936286266) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12416606357) (lf 864791189114060854) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956933029675162) (lf 8117450174931155845132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023647) (lf 990907374527807570) (lf 2023647) (lf 2023647))) (node (node (lf 84122774184073) (lf 7084387473004291375120) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738222026781) (lf 860288693830090772) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 11006345252) (lf 7315693637) (lf 7315693637)) (lf 3162407)) (node (node (lf 8191210140627507527822) (lf 7822347312344609701912) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15637979273) (lf 105015709139000) (lf 15637979273) (lf 15637979273)) (node (lf 68727060930637) (lf 101167015591986) (lf 68727060930637) (lf 68727060930637)) (lf 3539291))))) (node (node (node (node (node (lf 90119) (lf 3473761) (lf 90119) (lf 90119)) (node (lf 2214797329) (lf 9298140881439586730008) (lf 2214797329) (lf 2214797329)) (node (lf 15570878600) (lf 122609640030268) (lf 15570878600) (lf 15570878600)) (node (lf 110016824881924623630630956) (lf 120958225186866) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10268778629) (lf 927848735823216664) (lf 10268778629) (lf 10268778629)) (node (lf 128104447385737) (lf 8855301938875533361192) (lf 128104447385737) (lf 128104447385737)) (node (lf 133605092925651) (lf 1062924286098374664) (lf 133605092925651) (lf 133605092925651)) (node (lf 2023607) (lf 1044932977064804402) (lf 2023607) (lf 2023607))) (node (node (lf 87970662154376) (lf 981886984287633466) (lf 87970662154376) (lf 87970662154376)) (node (lf 12349489300) (lf 864793388137316410) (lf 12349489300) (lf 12349489300)) (node (lf 6241869901) (lf 8707754992490189996044) (lf 6241869901) (lf 6241869901)) (lf 2105473)) (node (node (lf 6789122479188201341064) (lf 963849490866470928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738221912093) (lf 1062972117538930708) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906709733) (lf 115459727441956) (lf 15906709733) (lf 15906709733)) (lf 3260715))) (node (node (node (lf 1597579) (lf 3309933) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 927827290380140572) (lf 1351843) (lf 1351843)) (node (lf 51132727140427) (lf 122609640308818) (lf 51132727140427) (lf 51132727140427)) (node (lf 7449731119) (lf 14093533244) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 963877533110681628) (lf 11476885643) (lf 11476885643)) (node (lf 129204361715851) (lf 9298122875837170237480) (lf 129204361715851) (lf 129204361715851)) (node (lf 6241820741) (lf 1062924286635638792) (lf 6241820741) (lf 6241820741)) (node (lf 8389615675) (lf 945857084602859576) (lf 8389615675) (lf 8389615675))) (node (node (lf 7748434236364146507923) (lf 116561319460940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 9298113881832055013440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053717661) (lf 765693305882492948) (lf 139103053717661) (lf 139103053717661)) (lf 3285391)) (node (node (lf 12550627467) (lf 9297861658262689251352) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 1004400584578973734) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 8707745998485074772004) (lf 16040911015) (lf 16040911015)) (lf 3506491))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 30239724216359) (lf 927827290380402716) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458639373) (lf 666607515668217864) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577312605488510992464) (lf 13556645962) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 702640716170477700) (lf 116559171977260) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11068532865973856059404) (lf 954868679756480556) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 120960574963860) (lf 7305676342096147333132) (lf 120960574963860) (lf 120960574963860)) (node (lf 68727329366077) (lf 1062970465587003452) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10268876933) (lf 1135024766928781398) (lf 10268876933) (lf 10268876933)) (node (lf 106115288719529) (lf 9298239990318203011150) (lf 106115288719529) (lf 106115288719529)) (node (lf 942183) (lf 7231925398996240449556) (lf 942183) (lf 942183)) (lf 3326221)) (node (node (lf 88521223348365) (lf 963853888912719896) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728707) (lf 14966882372) (lf 1728707) (lf 1728707)) (node (lf 16175145189) (lf 107763280150566) (lf 16175145189) (lf 16175145189)) (lf 3293509))) (node (node (node (lf 11208351879) (lf 864780748316999696) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174537) (lf 954855485616783400) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436465229) (lf 107761266884616) (lf 5436465229) (lf 5436465229)) (node (lf 16577880243) (lf 15570206824) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 981880387217866798) (lf 13892706439) (lf 13892706439)) (node (lf 32439284424723) (lf 1135024762163740716) (lf 32439284424723) (lf 32439284424723)) (node (lf 696345) (lf 8117396131735627300876) (lf 696345) (lf 696345)) (node (lf 14093889000144529899582) (lf 990899677946413124) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 14429642899) (lf 7822176171160722800656) (lf 14429642899) (lf 14429642899)) (node (lf 32439015923739) (lf 1004410478438940684) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925283) (lf 8707773011286746021908) (lf 1925283) (lf 1925283)) (lf 3522845)) (node (node (lf 1564833) (lf 864774696439644184) (lf 1564833) (lf 1564833)) (node (lf 12027736550504384708614) (lf 1826932) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726091) (lf 115460130095146) (lf 15906726091) (lf 15906726091)) (lf 3211601)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 270353) (lf 7084306414808068325404) (lf 270353) (lf 270353)) (node (lf 99739700883462732043010058) (lf 122608700784708) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016824881924623227781164) (lf 12348522552) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 6198790635083801870468) (lf 981891931351760920) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044928033423917192) (lf 963862685006004264) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8929188018558074372242) (lf 8707745983091911983112) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781943) (lf 8707854092572713254962) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570256915) (lf 927847087293972544) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 1135009369000869946) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 8707773006888699510796) (lf 68725718605853) (lf 68725718605853)) (lf 1056881)) (node (node (lf 828750302635278472) (lf 8855364976076177129488) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11658900734477227884572) (lf 12819136548) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15906676901) (lf 11006804004) (lf 15906676901) (lf 15906676901)) (lf 3359023))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 1080949679992438812) (lf 1351717) (lf 1351717)) (node (lf 59928551710789) (lf 6567671468958578475016) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194287) (lf 950332) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155085) (lf 864783498371137576) (lf 1155085) (lf 1155085)) (node (lf 1053944578863022218) (lf 954858784151683116) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5704818709) (lf 7231790286609372577804) (lf 5704818709) (lf 5704818709)) (node (lf 16980599003) (lf 1044942872669356092) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981046451145187346) (lf 954876383787122766) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1515577) (lf 963886874261880908) (lf 1515577) (lf 1515577)) (node (lf 138553297944732) (lf 97866467393556) (lf 138553297944732) (lf 138553297944732)) (lf 3350935)) (node (node (lf 15944730714125) (lf 7822176175558769311768) (lf 15944730714125) (lf 15944730714125)) (node (lf 140750441922744) (lf 1004400584847409194) (lf 140750441922744) (lf 140750441922744)) (node (lf 9076870068535266164902) (lf 891802893958037540) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 100617059377319) (lf 1080949679992700956) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 8707529810309797806088) (lf 1695823) (lf 1695823)) (node (lf 132507192107241) (lf 14093533264) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85771571798148) (lf 119857706909740) (lf 85771571798148) (lf 85771571798148)) (node (lf 11142112669538808283150) (lf 113254932774956) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5839151175) (lf 107761535320076) (lf 5839151175) (lf 5839151175)) (node (lf 114852675792889672121417788) (lf 8707755023276515573828) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14295474325) (lf 684626311150501904) (lf 14295474325) (lf 14295474325)) (node (lf 12416639129) (lf 1004384089891045384) (lf 12416639129) (lf 12416639129)) (node (lf 106994141370981130044981282) (lf 828743700665794580) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522833)) (node (node (lf 8117288054694580748428) (lf 6862972505321892069400) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953940561512599404548) (lf 14966931530) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175145129) (lf 120957419880486) (lf 16175145129) (lf 16175145129)) (lf 3260743))) (node (node (node (lf 13356032135) (lf 963877532305375248) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999397) (lf 1134999473395957800) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436465169) (lf 9127755784) (lf 5436465169) (lf 5436465169)) (node (lf 1126035163082014898) (lf 97861904072754) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 44531361882121) (lf 100066497495094) (lf 44531361882121) (lf 44531361882121)) (node (lf 12550856883) (lf 954858784151928878) (lf 12550856883) (lf 12550856883)) (node (lf 51133398212635) (lf 891789696731414540) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105567) (lf 8707773038774536716358) (lf 2105567) (lf 2105567))) (node (node (lf 7896026202252887867526) (lf 819734300642869264) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001260109979) (lf 122604942688268) (lf 138001260109979) (lf 138001260109979)) (node (lf 8929278100447367282850) (lf 91270471270436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522847)) (node (node (lf 1564827) (lf 9298023787849274884120) (lf 1564827) (lf 1564827)) (node (lf 15503909063) (lf 1004413779524010034) (lf 15503909063) (lf 15503909063)) (node (lf 16846250187) (lf 11409457194) (lf 16846250187) (lf 16846250187)) (lf 3342675)))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 12953329821) (lf 7895963154052764991516) (lf 12953329821) (lf 12953329821)) (node (lf 129206509461643) (lf 1062972121162809418) (lf 129206509461643) (lf 129206509461643)) (node (lf 1135039063399416036) (lf 12348686392) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2885787659) (lf 783715955829489692) (lf 2885787659) (lf 2885787659)) (node (lf 32438747504683) (lf 7822347321140702724136) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241820755) (lf 909801899304763400) (lf 6241820755) (lf 6241820755)) (node (lf 17181884648) (lf 7748515317645549535288) (lf 17181884648) (lf 17181884648))) (node (node (lf 10403094675) (lf 963877535526600768) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 927847081589702720) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369933) (lf 8707854071681992327180) (lf 8389369933) (lf 8389369933)) (lf 17249050865)) (node (node (lf 6107144219) (lf 6198808653873847435288) (lf 6107144219) (lf 6107144219)) (node (lf 516143) (lf 1004413778584485924) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 828752495416639524) (lf 7986815079) (lf 7986815079)) (lf 3309875))) (node (node (node (lf 1409392645) (lf 3178869) (lf 1409392645) (lf 1409392645)) (node (lf 10773348923201055662114) (lf 819740899189112860) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 59928551710733) (lf 7453115184498247565320) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911023) (lf 120959433146436) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217707533) (lf 1134999476013858856) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403964965) (lf 1080963973643681836) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045589) (lf 6789140486433576091660) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250203) (lf 945864778902454332) (lf 16846250203) (lf 16846250203))) (node (node (lf 86321931657363) (lf 1135020366734786638) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953443865) (lf 1080981565829988428) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827023) (lf 108861583835156) (lf 1827023) (lf 1827023)) (lf 3227913)) (node (node (lf 51129237020685) (lf 9297915701458217795608) (lf 51129237020685) (lf 51129237020685)) (node (lf 1597507) (lf 945860936517435434) (lf 1597507) (lf 1597507)) (node (lf 13282160193960349040680) (lf 8707854084876131860516) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3473729))) (node (node (node (lf 1105927) (lf 95668450910254) (lf 1105927) (lf 1105927)) (node (lf 8486322024707362447522) (lf 9298140883638609985564) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12322920481182758551622) (lf 91268592222216) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 140753663541484) (lf 950352) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301985295) (lf 819750800632234030) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971431) (lf 138546787221548) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839052823) (lf 127552744914956) (lf 5839052823) (lf 5839052823)) (node (lf 140754468946156) (lf 8117477227315245695044) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 3691192343) (lf 6198808649475800924176) (lf 3691192343) (lf 3691192343)) (node (lf 12416524441) (lf 1004400582565707784) (lf 12416524441) (lf 12416524441)) (node (lf 1876163) (lf 882786896194338836) (lf 1876163) (lf 1876163)) (lf 3227925)) (node (node (lf 990879889489035404) (lf 6863008534118911098904) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14295801989) (lf 14094426194) (lf 14295801989) (lf 14295801989)) (node (lf 8255283307) (lf 828753594928267302) (lf 8255283307) (lf 8255283307)) (lf 3244363))) (node (node (node (lf 9740061023700435124228) (lf 107212584615960) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101716168335525) (lf 8855256902879259574312) (lf 101716168335525) (lf 101716168335525)) (node (lf 62127843418129) (lf 7748434226463977652232) (lf 62127843418129) (lf 62127843418129)) (node (lf 1675403390463279188) (lf 1062947375842558002) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10035389081661512712200) (lf 1080963977066709046) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 16308986035) (lf 8855392014166615818286) (lf 16308986035) (lf 16308986035)) (node (lf 121510733439179) (lf 7453367388276404027404) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056415) (lf 8707809069770579001418) (lf 2056415) (lf 2056415))) (node (node (lf 3825410069) (lf 1080943082922672144) (lf 3825410069) (lf 3825410069)) (node (lf 1126004372998013082) (lf 14966489108) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047258181) (lf 8117333094534983532580) (lf 7047258181) (lf 7047258181)) (lf 3260709)) (node (node (lf 1826967) (lf 981868287690899480) (lf 1826967) (lf 1826967)) (node (lf 15637995717) (lf 122607492825138) (lf 15637995717) (lf 15637995717)) (node (lf 1941613) (lf 990885382684377130) (lf 1941613) (lf 1941613)) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 783712100156801052) (lf 303139) (lf 303139)) (node (lf 1053955576127045770) (lf 14966227024) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554573168868) (lf 13153894460) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 10403029131) (lf 89620667269148) (lf 10403029131) (lf 10403029131)) (node (lf 90068884478223274941366282) (lf 8855392010868080934952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045651) (lf 945830696323792904) (lf 64327672045651) (lf 64327672045651)) (node (lf 140753999036600) (lf 8117459206319666413624) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 14161207443) (lf 1135012670153392192) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 7822347334334842257472) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718491165) (lf 93468420816916) (lf 68725718491165) (lf 68725718491165)) (lf 17248952513)) (node (node (lf 12550643867) (lf 702645109854011416) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 122606553301028) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 990882084149493796) (lf 16040927463) (lf 16040927463)) (lf 3277113))) (node (node (node (lf 4630683653) (lf 3309941) (lf 4630683653) (lf 4630683653)) (node (lf 11342749829) (lf 9297996768450533867548) (lf 11342749829) (lf 11342749829)) (node (lf 59929625501773) (lf 630578722407284744) (lf 59929625501773) (lf 59929625501773)) (node (lf 62129856946257) (lf 13288210502) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 81000834017453136398098436) (lf 105564055535660) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 33538124849165) (lf 1080966172666970156) (lf 33538124849165) (lf 33538124849165)) (node (lf 117112149942421) (lf 91268860657676) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727732084829) (lf 115454224498748) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14295408787) (lf 1135023667417153620) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 7896161339924160348238) (lf 12953526455) (lf 12953526455)) (node (lf 843877) (lf 120956211920916) (lf 843877) (lf 843877)) (lf 3195149)) (node (node (lf 85837127663781805736280084) (lf 864774695634173976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 12819300408) (lf 680003) (lf 680003)) (node (lf 16175145191) (lf 765703200144965670) (lf 16175145191) (lf 16175145191)) (lf 3178821))) (node (node (node (lf 9597689991) (lf 89619861700624) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 837761893560320040) (lf 1384489) (lf 1384489)) (node (lf 999912930287337614) (lf 8707628889501600137224) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 127558113624156) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 95668450983982) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664260750) (lf 963886874261880876) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553951382) (lf 8707664920497642422284) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056891) (lf 8117513256112264724548) (lf 1056891) (lf 1056891))) (node (node (lf 10268893319) (lf 702640711807500304) (lf 10268893319) (lf 10268893319)) (node (lf 12953526425) (lf 1004392886252634124) (lf 12953526425) (lf 12953526425)) (node (lf 1892547) (lf 8707745989688981749780) (lf 1892547) (lf 1892547)) (lf 3424537)) (node (node (lf 10551816850932691550222) (lf 9297978751853001097240) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 47834057990151) (lf 15570821224) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255266891) (lf 101166478721066) (lf 8255266891) (lf 8255266891)) (lf 3408207))) (node (node (node (lf 9731907719) (lf 864780748853870616) (lf 9731907719) (lf 9731907719)) (node (lf 128105521160359) (lf 8855274917277769089064) (lf 128105521160359) (lf 128105521160359)) (node (lf 102157552558725185994768402) (lf 828737103596027912) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986667575) (lf 909824986633027634) (lf 7986667575) (lf 7986667575))) (node (node (lf 720655664502898824) (lf 102265520750650) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12013838485) (lf 7822284278442500816950) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956933029609626) (lf 8707745985290935238668) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023615) (lf 1062964968565866578) (lf 2023615) (lf 2023615))) (node (node (lf 101715094462601) (lf 864770298393133072) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723839311931) (lf 1004410478975811604) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 107763145932836) (lf 7315693605) (lf 7315693605)) (lf 3375401)) (node (node (lf 2214830105) (lf 8855364980474223640600) (lf 2214830105) (lf 2214830105)) (node (lf 15570878660) (lf 945860937456959544) (lf 15570878660) (lf 15570878660)) (node (lf 68727060930605) (lf 11945869362) (lf 68727060930605) (lf 68727060930605)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p24247 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40a62c683da85b31c1416c81fca04f01bc2d683f4a04b08b435886ab05f1408e07280e100550f461dc83d0a04300642ab80cea03f0e7434381610651260e2398982a03b34fc71481b519a919463148650a037126c25884ad1ab1406635785250db1123e1e3848ea02f0e7c06e8f38a02b089c0238ffd0aa2033a642c2270b4a3e84008825a989b080c1be8c47832a06fa3b3c205101a06fc3de876698671ac41b946298c5618a42b74c2b9866311c0dc81bb1855311e62681b5187530ce6238c33036e32127e3c5911f8d404e1dc803f02623f241e8448f8cda123a808c3c707821322807c5351a223ff434684e09cbb38f46a284a31cb9123e092848ea01b157c010825a86eb0e6c1ba500b808e018c047500980aa0f6a803c11b0921401600c8021011d400e7fd8ffca00301140a98fff803a023a7fec06304b5122e299853509153fee2d585a70e090bae11282ea9ff30b1465a4ff7878e046c2474ff58d620dd27b8c7171ee10ec638c83b09fe70f1c2474ff18b1e033a7f7c59900b616e403c8fed903a1cee3ff873a9fd708a42d282569fd3034c169437787360dda7f3c39b0d620dda7f2c5f301560aba170c39f05c13f8e1cc821707593f866618ccd057633627efc5770b7118de31b86330add3f7626784e8879b0ee41e64d178446025c1504cfd9fba3f7c67e842f1a2d3f7e7ee8fdf085a33fa7efc4331fbb343c686844519ed3f6e63180ef19953f66698817518c53f5e37986e90d3d3b9621a84311dc93f5601d8fd09fa7088c04d82a09fa315f41e947c78ffe1f1a7e7c1e103d6063a7e6c10d007a12947a28fcb9e7e04c23adc7ff0eb53f263e4875d8f5e1d727e3c055019d34462d68d109f8b18941cb80d305a13f0e06e81029f831c641d943a98e160e44108838907513efe31285ff0c910e9e38683a69f7b1c3c23c853c9f7708741d94fb9877210ec2be83ce9f6f15ec363860c9f6b3cb43b84fb38cc212c4085813105d63ec608387529f5f3c5c38a87049f5b0f0c29b853507e93eae34986950e093ea60ba84b10261369e04d829e8f231984258810b0cf23cdc1764107908e1e42080c10703ca04020c8c1910b0615fc77641919b4e15ec6d4418d831a078c0c84fa7824a124a7d2c7350f813e8e27184e513e53e862c580ce9eeb0e447ba4f9f806a0f3a7cec31b1a213e6e27184e514053e662c58f97809a033a7cac0a308393e4e0d0819d08393e4629a861f0056066c0fe498388f211b44c14f8f87221c3c7bb8f811f1b1ec43c7c8530f1d3e2e0ba8d1b04c634727c4c53d037a3e1e4018763909e1d8a7c2c70f0c46116c3258f2f9e5e1f7278bc6ad0d5615ba76dc21d01ba0412121cd851b96098c63440cf844e090a065c0cb0026033a12cc22904b13b4e051841e9a2308a478b4d099caa10bc7234cf99a123b6c67c8ed29a133424218842f1a21342677a84491a1136ce1318db2876b0e641da4f83832e13d267cc437085e33e27c0c625048e0b4a230c53701d211827bfc0a308413df62c385e70c313dee1088f751ef314f43dc8809901620227bbc39506623dd610883aa83bb0e54123862505a6077418c4f738096045c015434982c2086c1a4818e9ee318a438241d78b861a5a0eac1d503c2075a7b7c4b9021604ca57ec337066a2bf211dc57904753db62ce805d07cd3dae10c818e9ed308e47b3c0771ecb1dcc39ac8490e69195e31786568d430b0411e469d8d421bac34e4f63843e08ea7b0c8230ee93d7e13882389ebb00bc22180ef01753d6e39187be9ea3087c01c8f509eb3087c159823c8eb3176c15e86088e4f1f14393875902653d5e06281c3038e07f2411c84310453d5636386789ea71c9c41e86789ea30b0c11e4f4f8d2205b419447d38fa6211c3df4f4d8fa6211c3b84f4b8b0200fc25c83d29e9315a42aa83da9e8f129408681329e8b160c11e4f438d2205b426f4f4182663cfe3bb8f3d90561d6279dc62d0cad3ce631782e09e631abc27e472b8142031232dc3c50e55183e2d2827f063a01ac12d460b8c1e150430546558caa1bb432d472b8be602ac20f47258aea1cd439d87250e5620e440e86770a8e16e2002c00500063cc208bc117022a07f279bc791108e20da230c63908c13cd61cf82de9aef14dc31c84648dbb0aec6bb46db8db61ba436e4f3380da00aa798c66105d51e4e29b84608f071e4c3c14f2f90a620b23e5c8470fa51c8e39187ca9e4700140018f228fb720c43ed4f2d908e1e0a795c7cd0fa91e8e0b181fc8e5f1cbc3d14df98bb617646fc4f29902a20dc7924f278b72205e39288169e4b16e42a386709e470d9433082ec8f2b1c9c3ca47cd8e4a1f323c9c84710410b6e1cf82da8efb211c3be47858f26210c3c24f218b3616e278fc0f71e3b201c3a5c8310e95187e0b3816b0055186e30f85530c3505a60b4816500553c6e29980df01b600ac24484fd09f617bc20f415d82be057401543b387320eca78cc6af034213f278bc06f04b5212e3d2885310951cce1c883a88e631894239870f01a6083c29e8801100e1ccc39887f70e9620bc27a80f3086e192278accc3058637b2789ccb51b1a3c4615e8d729e1f078c0f581d28473087c11c4f0d9c5a19047154e099c1619047044f0b8de21bbc784c06700d607f2783c04f07b535a624c84a71ad13c1616282bb19853c0e15d82c11ae5) (q (ReplayFast.packedGroup 6 0xec05e50bb890a13f437984dea173034c3128fbea16f0e2c3868732a16b034c07950b38a361c2c29e50b1832a0db6353836ca15f17a41554f398c5e037432c8f3902091e8e29a87a2a15b1c3485450ab8e3e1962854c7330d9e429e40887b2826f050409b802a9e730a0479c50a585b60b8431982aea1471dec3e450a18f1e1d2284fc6a9081a13d284ec1690655426e0458100a133146c7c350978d7614027c3c20508f202cc7de8f87100e076c3a580f2a12b140427f84850a61424e10c80fca12311e4835508f82c20ca2833c62320cd423602580c6a117037c082508982c20caa843c06304b1421606f84630cb20fec0824fe99fd214f2841c5a504b142060d084fea0ff076c31184589ec33d843064f87840a3e1a83ec20f01aa188c32488330e9a1f8c07a845b00e20f7420050558d4e214c3128297105a1e3c3d2905505a141ee1f4845e8c9b0fa423186fb09c1191e32686e10c8d41e610190778e221cca83ac74d0f7141ce29a84851e3141c606e8f34a0df1c4c3994f879f7a3e1c0e0506d81ba40aa835c7131ef21cca834c1610315419e06a8458a0cb204c3255063a06a19ea66ace37087a3352830c0a30199417e21d8ccea0bb1eec41a505b8e421efa82cc4ad1c21415e63786c518d941560ed836ca0a714f481cc809106540ae3178f34a03718e479a4e5da0363972807c0f50e9f1d3c32550038d4a13ca7fcc1f3031d3fa6367881110053f567de8f1d01e93f461358d8a9f9b085c1da476980be01840fe47298e521da278fc4791e3e3ef2373c1df0dcd3efe07986490e9f1d3c41a4fb38c5a118a7d4c01b011d3e7e2c090389f130fa42704f8581aa03d27bdcd7f0b02363a7bbc62f05b91ea63d4880c9ee31e941b54f1b81b23c6a16cc39f05b13d5e0258f569e4b15d479247318a0e1cc216fc22905bd3dbe114900e9eb308a48014791844a1e427a2c2251f653ca61028f889dcb15d47944da7845240aa42ac0311f51214e3848fbe90a30e447bd484f88da3e12426c4371dc921262248fd48d5b1ab47b8484785823fe2421c3971fd10e9e1c883a6907b087c7e6483187723f42417c3b91f3d20ae2f08da6901700f47a247ff8b063d6211dc21f04751fee3898f768f7b00fc7b741d78d06075a20ac7150db108d610f823487570e441d542d1872e0b42150c22305410a7e111829e877b0ef420a43e187760f821f3c3bb07cd0c661ca8318849b088412642d3872e0b4a167c397059d10461de8410862f0e5418b4237843e08da11ec21f04790bb611282ec874b0e441d243cf87720f3a1e5c3b907950f4e1dc83d289030efc24043e387760f8a1f2c3bb07c911fe1df847e8ea31ef43a847bb8f7a1eea3d4c7bd0f511d3e3de874e83bf202c0ef476590161d923f1c80b0fc51ebe40587fa8e9b202c3a6400f8f5e003a3bdc7af0ef51d1e3d787468e7b1ebc39e47298ffe1ca23fac7ff0fe91d163ff87448fdb1ffc3f64813906220ba3f0c8310fc11e36418878c8227213c0894811909e21323fcc84f0ff11e2e427878a8edf214c3b7472d90a61cb23fbc8530fed1f7642987dc8f4b214c3d2479990a61e62407c82b10791eb641587ac8f3f20ac3cf47d790861f5a3a0c8430e811fce42487f28fcf21243f3476d908e1db2390c8470e411fa642387e88dcf2154373476f90a21b9a2a7c8110a9d1db6407854e8ed3204c2a741df8eda077a3a8c76f03bd1cb63b481de82271d44089400f8e5a003a394c729001d1c86390800e8d43087c2bd86a0a0a3014c26083da86d70e4c1b5436d87260db2207c3bd081d104e1de841289070efc2414d69895e35a2814c3c12051405613c9014990b09ec6424c33873630ca798c5331e61402e13c900a87630e641d84ffd84523ff2783c3c11e0d40261e090089feb0e6c7fa5007878e401a7cec5ad1f393ef61078fbca09f1c4c7ba4fd38bc23f4a7e1c21d1f853e4e1e28f929f2b0f147ca4fa78cda3e9a7bfc3c51efd3d2e1dc8f4a9ea315fc7a84ed3878a3b4a7b6c3bb1ed93d260278f489e730e7c79c4f198a4a3c6216ec39f05b90b8e1cf82e288cb14dc23242a984560aa2156c22b05590aae11582aaa09b0f1478344f98a6613e21edc3c107b5108e1e28422883b0f1420e441b878a106a22fc53708bd117629b845c88c714dc2314327873a0c9a195c39d06550cb61ce832c86f30e6c1bc437387360dca1b8c39b06e1096e114825a84af08a412b425d84520972157c22b055d124e1e38492891b0f1c246425584520952270c53509c1137e29a84de864b0e741924329873a0ca217cc22d05f10ac611582b087eb0f0c1fa441f878a107a210c3c5084112461e3849089b714d426d44dd8a6a13721d7c399075d0eb61cc83ac8a0314cc28044fd8a6613f227dc53309f513fe29984fea04f0f0c813501f869e407a806c58f1f2d122e1e3848a9fcb08ac7f2456d8ada4032825c2171f813d0e29a8f429e9f0e747a7460f8452183a824c10b05d63ec40994845820a019c12c475f908a1d7a16fc25504b6169c16f504785b6039406e808e8ed71dac0ef5045807e0f42821c13320833f241e84781908a1e02807c163201e06223cdc8450f3540fe81a8676a07b18bc329503b8432041281cc677206f0f4481ac7c7107d40ce0859012a063085c1d9502f84360eca816c75b107d40ae033902304b1) (ReplayFast.packedGroup 6 0x1ef41c2867884970884124824b0e512fee10190da97f30f4c3e4877b04792ec60888bb0976f1614020823c976b16145d9c04123092ec6331848296fb10bc2ec860c96e7002c1764b518bce1872560c1070f5527361c58ac090631114418429998022e3c14c82ff181a45ec17d8be5139a2fec5be8bff17f200fc25c9037184927365f2829905fe30348bd8bc516ea2f5c5e0810d097200fc6129181107d0a665f28bc517c630345b0917522f61bc437f900d05fe0bec14c8b73176e2ec401f84b9021a2ecc0988173139a2d425d9c10d0cbe12e43a98f3d0fd21f142418f4b09d6463c5d9842517690a665df900d07721bc437f8b7517ae00fc25c865f021a0a644e6c2870d310a665ba8ba3044207d40f3839d073e061c5a9805902e604c44e8875322e61c844dd8299139930365f285811789300660085850b0630328bfc49d22fd46d60118015019146ae00a8023018d30065e28c0116ea2d845f2804122f646ac11e8f5517ad46ae8bb8bad05662f027aac65f094a457a612c4a50cbe3d52600cbc505fa2e8c0208c0110821dec7b18261177d30068bd8c2500822e8c60082612355309625684991849300617e91b50cba300433b82fd22f630042508bfea1ab435411d51c7858608e28e2c77b046d16de03b8fed0b6d1f5e3eb8818a38716642db4f2b9e5610428d3d1a71ec546b60bc91aca38303b40634fa59f4a0f428dfc041235546f62ad861ca3230e6c1ce839f0556464415451bb8ab618528dcc63d0c3146de2a8855b0c3146d61cd839d02320be28d9c5e71da546c61ad869ea35f12e481951ad80b601e28d5d0d51ec546a604b80baa34f1de43e383ce856317cc05582b08c1310a430450bf8af209bc85f51a58bc210428d1c10b233246868168854a33315d48cc519f8af242fe85f823a8e6306643548730a33b00cc11d5195803603225d1d1951745466e7b28238a33319848be51978b5a01bc12e5195873a0e7c8ab85d11fd5464e2e58696a323156c00d825ca31f179c7bf518d8036031a3bac7710ef21dd43e587451046104405d84710c11462e0bc8078a3131624828518781321de43a280bca30b435411e518389ee3dfa8c0c75b22ff05dc098517d896219da55cc385157145ee1cd839d22f3049433682f8a2d716247834235846a45ac05d49d187360e7c1cc89e113a20a5c4df517787360e7c8b4517587360e7c8575173866645ba8b8d02d026145be098902d0ced45b61b285db1a2d45ae3a08774a2d302841545167807a04c479f8f62a2cb198c0888480a2c71bc437f869aa2c308f48afc67722bb203c3bb515b80920f6a8acc6610ced455e37886ff0d2d45561ce839f22a7018c12a51518c4a19228a7c3930d4e1dba8a6d0a30471452e115822905b9199e33586668d9f1a9c36750f58b6243d420251498bd21852862c0d72189451e03c8f651ec545167d283cc9e6707f408f8f32a28706ac35d84fca2731c5434d513781b2036c0155075a0ea0eaa1b5c1950d4e0daa899c70b0a1214f2778c507081a119c77850d7841e11bc86b50b18cfe056c18c4fc3843a0eb61ae83ac9e170e3414b90b09db7087406e8edb226e3cd276dc21d01ba3f0c89c913322860cfc1cc83b31db615b4050822b0086018c7fe8f0b0056156c0d182aea28708741d6514184da362a89fc58507a144f61aa83aca1e706541c290f3216144ae6c6826f1cc943866318e1904e235ea785c56d0dde1ba478581fd04b64384895513b82d200ac1788328a2730b8489bc6ed076544d630f84e0a267022c76d4f73814208ac7b9513181420332897ccd70586362a896c0b919b1438611582a321c20dd255ac6a51fd105660ab8159156944ae2ad82ae9df3066c0e64ed799fa213476b84491df1047e091811f03f9295e28b85190a0e295a894c48509b5449e89385170a36267a893c9fb0a32269a589c6a70d4a2c4a892c01100360332891c19f039944861cd819f03f9437e073862d21bd447e0cf8376a23b05140c4511b8e1e17fc35285090d9d446631c80e908c5445e15a8b8e8f1b35f466682b51bc11e262f482ac85a318941bd8297058e1e243c6878f0f6e0b440ec9076a22b3e34168506f842241ba889c29706f60b1c3c4878d0f1e1edc16886e10e6543ce87981c09f77080438480b51f7543363b790cca2230354100846f221f42cc78ecf1d01e53efe387820f1f7d4436072825105c1442e02180c4a213121426f50fd8c7243f2883c2db03e60cb2882c6a50d9d440e87981be8fc31f84403510182da13827f4c70b1fd143fe81182e089f70f1c1e284faa1fb03a417050fb88c23f9480d50f98ea21f9287bc15b0cfe1b9a87ac07101e943ce3b287a68e57012c39550f182c63e22877c4851e85406e074901aa1db205c3e050eb809e40a2874c769011d439e0f68104a1cb0fb422f50e39a22101a835c21120d5438608e802a9a13342471a50df87da118a0e9c21303a543763fc8802a1b71ccc0e090d98eca1ee286bc0d501e5435685183d09f7f188c06a8fbea1a739541608d849f7717f485c471f8e3e3eea868c0c31f210db60ca836c833b066c0ce802a86db0e141b64fc1843a3f02867c7f90fbd43364168648a197067c7f348298e8e20a2864c2971bc1431e20690c58c4e1162333c6670e09430e10b871f0765430631382d0a17f16e440b8772a17b))) (q (ReplayFast.packedGroup 6 0x4b561a28698a5a7078c08252d194ce139c4d452cf845608a494a52cd86aa1a6a965c48709b5059e270816709b5433e05282aca13f427c86790c6a10f004400d8215019921168438844a103149484052c985de3d3a963c16d0659499e23a92668ecf1d9c29e52c580ca117a961c2151119059e0b38490a58307ac1964f798e263de493852bf8f360c6295ec587238716342044b4989ca2d221e9c04107a501de02d80772385471608b816ea33700cc8cd481fa38a207a95dc16d06554ae60208f62a29b01048a643a784060e2c1d3514da29a42da7a6cf4d08254ade37a86ed0dad4ad605a8a62a56725ac2368964a5534aa454c52b180d6096a53bc9b5150e0ccc53b52af81460322956c9b509ce2a7a955cb330bfe2cd2590cb1b08ce2c82954c46715254a9e0378258a53f01ac94f52a5809e0332951c5ff0c022a5216cc6f50e021bb437d860f05b1263e4c784671311162e2c5859108114a8637686fb0d3d4636008918ca53f0c7412d4fed886e116207ec1f301f901de7f68076a53b1bb437d8696a53711bc56d5299833e0dd294bca6f0bfa298a562c46d15894a5606e82daa5270374948c21502094a3e05080c8a51b0ddc88f81a701994a2e02180c8a51308540e6528794da2a4c3018aaca50b00fc25c92838cc23e7a940c10705d949fe5568389150d49f6330810b05d9283e544838d141d49ee099800b017949e60859240a4ef29bc505838b14c13c6e0f68f1a9f9700e47e5477588521dd293ac5750ced488e2bd9222a1ab15dc86a4f4180723d028e6c57b239902fe01780be956b142455a512fa25e39927dfc4711f7d3eee23b8fbaa0ab0e0c82a4f59a2aa3d62939c4ad24c93c761078f1c97f316145fc51c78072471a405c03d1ec5087e10f880aa3db166c8f651e5806e47925bec57d16f918262b98608a2db0aec8b650c781ae431a84fc199213d49b610690b4a1330e3484c5091841e42427c0c3971f0142de2c2926c853f0af414f5079870e41e27afc0331ebd0dae1c2836aa167080c85b4849840a42ca415c3b91091088e111882aa4e31c4c1d25259808e49627d9c0df1f6549be38c902e9e3314cc78c526d80820f3a935c1e103da040a417c577105d49a602790609f5b12947d6526788de2a2a14fc0970bb60a7a932c58107a1498e27b8420a203429415445a18d2244022cfc59f0b421c12930c0a1013a3cd23f0c53d0fc2116a92fc1a109f94476109911c80d301a40fe514184e6450292ec21501b607f292dc34506b2095a92cc2871f41495e5d1826316a5223629b80df03f9222e445888d0add49562f980ab0a4a1082929c6310add3c7606984791e3a3ef2428c71310a1494606a84710c46116a5fcc04117f1493e05082aea49b1c5434b524b8e3a40ba924c5071f79491e31191fea48b0d6c0c5524396ba12c45b74fad807a3eb2920c66105d548fe28489faa2cb133c8b24fdfa1da3f7a4c9cb4108de264a90ad0eb242948f625784b1181d48ee13c8fc6a47305d4809448b8a6a14cc2455237979614dc29a9027174948d613c8047019d45fe086917ea46745747b15231807a04c2917c1cb0a55435602090d4a45b09f47fe522b81420ab28a3c059228d48a65c28fa716f5489e3918f6c9e3f083c78f5225829e032a2fcc5f90b69488e3628670a43329a427289a8a0131644804405d88a201723b6d2190f8114b60d686bd0a5916ce2d9876c9ebf15e47af52218af208e290fc5e9055d47ee25e91faa1f31d1c05e44efa1f21162276c4ef09da1b9a90ec6ef0dfa1a5a90dc26f0475486640b85b48e4f1c9c1e652178a6614dc7ca447f8e461fa4240847f0a8e10341f0459d8a92104a02ec05d0b3a0f927d6c65f240a3d1a245c48d091600742ae8faca42b1bdc37785330dae14a27a9cf530f8946f62a891bca4271604809521182623cf43e283cca41f16348285181a3021f22211c5330a6e02ac2f9842288a7115422986e692a703bc2288952a41b14cc29b841d0836004c2a983daa417119c23689f893ff27c423989fe8dc31b8429e52098a6a14cc7d35207826248168168678a407053c0e851158dee1bbc36c50c181ae4302853d0a70a793dd63898f7501ae189c88a47418396032a39bc7410e6d48063888623041a11c4832d065075547fe38784791f7a429e81c864aa0cb41943db46cda14e1b328cdd19b00f947f624a849916d647ee29a853302361232394c66102160f443df87c90f8a041c3ae872896cb2dac5b28fa7878e3e9a8fcc5330a6e47de2f3841aa3eb1aec0d58376a3e70e2c1c289e0a3e3160441b883f020e1f1c00283d0a1531c3435290a8851b08a4113828ca3df1c6c34f4fb1821619840988fb105d947b62bb91eb84d216e28bec57522f947a62d291ca90170b0c4054775813217643ba4f41857e3d028f3c2bf047947960da8f46a3c71abc27c51e18bd218728efc5e90c313d060da8f41047947762f3841ea3b719c48ecc5fd0b69475e156855b04b147562f98420a3a7024c0ef40bf888603bc05f51d18a52068429851cf834214028cec271233918262ec86410c11461604c85d92309473661281b5107e1d6c7a34d178bb60af468b51cb8636096a8e4c5990b71461621b84109f973f2c7a851818eba04c28b9c6f30dd61b5a86dc0230199303627b90069803010489f4bff85320c2a394c80f05da) (q (ReplayFast.packedGroup 6 0x1a149cfc3e91f1207cc231539d8b9647ba83ad07501e94e6e2e185c91e2d4e6638a86d4a72f0fa488c50858c5a1c5c10a908480fb1a14270407b80fa000403d53958b021ef4330920499ef398c2538e3c99d333a467b826f04d235ba9c9d14b0056408c03182e0a72308a4171538b9fca0b8a8ddc20d0e6512d625a8e371cc612e469f4e198aa246ea674ce1919d235ea2e3c5e50c2d17062e085c71e2d173637486f30d2d04d62e6871b0cb104be09a8003025d4de62f28faaa14f1c3c10290a6836f06dc0dd8d32a6a30dfc52c534d89722ed299ec2b51bd53eb62c18fac984b15ec61251cd806e473296dc1cb26994b2e2fb933ca5771c6496d52a78d124b2a939c03524e5471e2bf91c6a11f1a2c84742f78d6a0bda840c6af210143d634892baa16f16b4953507d8c8243d2799c3c31e6533e6238907c99ef37441308d8a99d309946e14cb79c3638446658d7b0afa32dc8518f50998b33e4662843b088610a467b4ce599d2339421d844319c5339667284491d2933a67518e9b087a33a265bc3cf216e00ec65b4447888e10e4672533789623f2a78ac0471fe132ce37a86ed0dae32cc37d864f24993c4e21c84271c653c4678993791e2a0ad466c4ed984ca374a56fc9c509ca2b7a67fd351095a12bc6a249c789c6139c4e348cb8ade21d427288ca99732b3c2368ad48f0309d43c087b499674e2c95b45eb996632e220dc5eb08352b0e561933714493316662842b087a3b62662ccff084a343a659c2c505760b046594cb99e2232e415b8cc49e230b0c788538f82fe07f29c6cd85176a38d29c5c5e326621bec92650d584ca43529c4d15d0cf54e1e0f584fca44f489c3df51a78b0a01048d35375a6ea29b281bc581007e12e481b867aa70b335c1328cbe96932d2471553838882111c71a52a9a5524dce2399372896b12d46a284b31a6912d625b84b51c794e066c28e5304ca372a5a4cd7d04ca37122d3c5a704ad28165a48a0109c628125a4c4e71691414e38790530c914dfe25d9008a0bb4174996537d89ca2a929bdcc631c3209ac6e153799e260adc78a53779cca377663682711b1936ce6ee8db319314dd62368a64a6e711b4545532ba0ee417682e932aa34b026c8d25371a64e2b2a55ecac714520df455e43b1843a0ec29b7d063079d4db62c692f2a6d72ccc2368b2a9b7316046dc4b4589ca2d129b4ca8f09ca26b29b3c26d18ad2ede5db90a3216d4d96186831b06153d9601980751eca08f29b1c5831cd14d861338d6ea6bf007412d535d8b4e09629adce690972350a9acc59b26af09948cf5355806a3e7a7bdcf7b0b06161471e4c518cbe198463b4c4ba6aa312462584a118a14d569aa84b90946327a9aacc91094a322a9a1c26326854d4e0048074a6a338f42588d34a69b012c25e931a9fa33f44635934d18a53f469a88fd11add4d4613882631ba14d3e635826f18a5436e00a90daa69b09c41328c56a697197c33c534998da314c15b8c58a68f06ac7fa4f6784e23d9a9a2c6311efe4c5a9a1c0591ecd4d0637686fb0d353d9e0198f671ec53bfe77f8eed09363b8277fc499095a3bfa99fc03f09723e7a7b0c2c31ec14c863369320846b025c15a8234a67b15f40c853399b0a0b0c6694ded9bda4ce2781c429087638ca6f6cf031bda0acc6c6463b8bda18ea99dcde1057a38b2782c2b91e0a37b299ccde11c5a0adc6be533786fa0e1c55d533587022c1a993d327145e0dec51e5333802e009406653318b0e1862997c2410c314cb638883aaa29b16148a6532b8e221922994d0390c8d19163888644a64f0e1c1be8abe834f30cc0d38ff49daf0f0c1e084048d4b0f0c1e0840089e71a940cb850f09e51ea642487a906d933f628b853c930307ac0f980ad02b9213667e8ed7109a112c2238ed892fb0c6c149495d829e07524adc95b12ba0e144be495b86fe0e2c4ad497f92fe2602992c15d031d4c8e1f485a0a6430494248531185de4c441ba4b1b88f211d458d531f8e161f824bfc47312fd4bc637d92f124a54c7606f8102a637046c0a953198dea1bb429086d8956b17f455a531781be117a7b4c0331ed103f60f180fca6032ca45218385161144d697091349643078c9804b17964211b42398b16a62b17ac20f5267813e02740fe4965a4ce25942338962a5b3027c96c53138a322a32983c15d260e00aa873c1e121cd4c460f58328a61f0f1c1e084c2a61b4b7c264530b921a119c48852ff809603340118152a53307b41bc4f0b83c64bfa425cf0b10961b3a852c1550659039600d80e521493bd6234840d1de90bde17b9298a20f08ac114822d220d4c2637686fb23254b8e04692e2a60f04e40c3508f8686423a560cac1071d4c167cb80cf008e0402981c5cf0c3a19520d3c1a705594c060f98104a5ff07cc08152fd83c20eca971c35725c54bee0f58f30a5f30fa426d52f7833e0bbc1ba52f5845208b4193510386d60e140ca9102a5e7178c30c52f187d24b2a929c63524a54bbe2e88696a5db0bdc1ba52eb945e0e2c5754d6b9ad612646af52e98032009c06652e7833e3fd2972c04b02a54b761b092dca5c705240c652e1878e0f0c26d52df845a0f1c336856ea5bb1bb437d85d10d3d0d461a883b4a5b70d441d7487590ea21dc2b752d9838a033296bc35b0d35423e179908ea5a713945724487a596121c1fd92d309bd) (ReplayFast.packedGroup 6 0x1b4c368870493db082c10889eca2a308142858766a083146c1028fe8a04f145c2888aa09f97178c2f287049e0b144c54a4b738c5e2dca758c19d042a07f408180c102d13a7634391388d3f1c5434f4b158bc617a48384a3da6023a7451e838b16293a761be93509d2f4a6c4bb4d53a1fa4c546a94e9188de2a626a9c65b05b935462578d90882f038c20b4d138e3a344a240c1e50315068e0d18d51095a354a0d1c4af09623ac2091c123034643ec2404e899d2e126c74e4d619ac212a46ad4e85855a0aa42f883748b5316a434283f49d0710f401d83ce9d0313ac5d84e7f8d8e40da73ec71b261219626cac5e91b2939e62c091ae96e71c5c32c49e984f240324aac95513d10a861b28b730541365690f82ab014a0b8220bc4170f25364e93093929b2316148df4c0d88de4e02423ce57095a38d23f7c0dd05c11fae102850b0a7911de23b91508fa30584958424d8cc209323e7d041025d1f367828fe08d23211c6c682bf19b117e634892c68a9f0fa49e0454d8b3647aa1ddc059077512069f29026801f003c22484431cf10eee133918a853f0b2414f412da2c2406c20e40b184b63fac0338f34801f02c40078443086e112c7428d4b1cfe414426091890ae215547448e87181a0034741411382261daa006c4cf0b320eec24d865f025a003400483e70f9e1c8c3e6880f102a153c2fc86708163110c2258437001e12042b98e851a9639fc73e905109820fe42aa85911d1231d46c98271238e1ddc3b9880f102e16f42fe8f2509363034741400f8886003c05884819d0e0fdc73e40b18ae6112c2218d91001e02c424a80371cfa0fe47448d9518e90efe32f8d5e81633a0c25d8e84801f364424a844327fa12ec058800f1d060434096c65f0b3215ec26784810fd61fa440b883723b5003e741800f1d0e0ff463a40b188863a22007c175021a0efc01b805b099e1fbc2a6854707ce1f443ae873d001e04b405880748fdf05d4086803700b6133c24093fb0fdd36560ba916e9b2310dc225900923b23f2c00a810900460f6c2a9919b02ea364499b8e8124c63a426c8cd9524c636428cdcfcb002a40248ec83db0b12110c6c98e831d0e05d424e919a9f974fe48ec900908864fdc6c98e8302ea04347e553fb8eba1cf409680b500e94fde9fe93f7088610dc9fd53fd8886112c74253f9a7ee110c21b844b093a4fe474293fba7ea39fa9fcc4431d054fde2aa83db0026158c8ec9009088610dc22581751b260b0c7428e7f24c63a0c41e8e88a33715cc01b82c31ebe09c43bc919b0eb61cec05a8079001204b28ecc44327ee31d4804844307fa0fe46c98e871cfa15fc2cc8e891ea21ddc3b9880f102e476433d53f789623a229fac4f709214fce12782e0a1131a1c8444783857618343c18fd2838306541c281c0817b02640dd843501794fc633382f8a76b155430a520b88e24caa8b7c65f021a45ba8f3c58323cd37f66ef8dfd06ca383a0ecc21503a103de02293b481e303c40ec80f68ea30e540ab8750956b11cc55a49ffa41627fa5fdc70d032e143c5fd53b38a0e103486ec53d21ba13d24d1c71d06aa0eba4aad3672062032c9d98955134627140598cd2a7674d9c9d98954a5db1ad497653b388ea27ca9b3c21d22794ca623c93291f7903d612380d30c4a210c85080f49dbb09841318c629a334d9c6e14d1386961a1c34f47758afe1dd2680cedd1a32340421d8d129df738f466d843d1cad3bb6486890b0055221644288830055044608893b29dbb3b7421e84491df53b7677684431db94fbe2f38420a38b47140fe4b0f8ace156430e4abb961e2b5c1bf8aba961f0e241bd8b0ea7db4b8426f81fd023644da780c57d0aee16047804db98aee36e29f5c3db07f215540b3477580720b0c3ba53e98c02180c5a653e78aca155c30a539184564e429f2cf431a214f8e2d090b721e94f863438328a7bf1bd41ba53dd811a06329edc037036a02f26b5cd6b095e127477053d98bb618320dbc1b7195606e4666477d9492146c59a424d8b360c4413485b9102a1df4083824d00120baa9ebc0511f4148ce2c1923326954f5623993aaa7a7197c24153d183c60ed2314c68509b506a63148658834b06a40d253b980864ee29e7c6850e3a1a7a8adc1ab0d760dd27c4c6851f1118d61ff915b080d0fce31a83f308c54e7e37686eb273d4f362e58658a7970fdc22f53c9892a4f1e02983da834b069401553c586b6063296bc71525ad106624292a722521374379868d03d6187c2b784190a014f0e35785008eeb1dd47a850978356425a359c6b30d6e15ba24fc583093e1b249a553c181be118a9dfc0a908411f9e2d884068fab1f9c3ea53bd897204ba9ddc06507fd401e25e9006a773028c01553b7813a028c3c953b5823600aa9d9c66305d54ec638c83aea75f176420950a78c46145423690a6a75b146c1c59090a7571c3c29e4f7984223de28eac39d0d0e1c1218cc67d0df60c6412282e0a2c302ac8ea46998d0a1a627dac017004a0322784cf0904b935b67da823c9acf1a342704d5f8b064582334cd6d1abe10b46b346658cd2199438240e181c23cd29d4c5a504b50806100838d01660702399c3890e654e9e09d814b20454e9634186810add40c638e90308c93188c2388648a0eb083483a500f841a0354388862308e2403a844c34f21114e8e3428696a743)))) (q (q (ReplayFast.packedGroup 6 0x222c442840d08ce13bc43d83930e2614f486e88010dc61f743fb8457099e13c2277c40d072e431c31380d70fbe13bc3fc84d309e11d46102819707820f1c272892908ce132409488fd072607044728355218e035c74e87e50ea223d247ec467040a065c389876711db0e1c46648dd9b3a37d415a8cea91830f141e38c4d1182241484b89409183080c0cb81be913b139444748819d9a0f0c1e38d051b5a02cc5da48698b0a4ae2426c687064d1e161b282ed0f0a3f4a3e9c4511d061f4c8c2465782921322235c93b0cae4304235893e898b052426247f1a49607023f5c39305591d262c282388e631bcc374869a8a3f1b8449141c18a3e00a4010802700321b7c0e08eec8dbf0f0c1e2931683831b7c48c81c1124221340f586570a42244c1e183c709c64c0236fd30b12220704490839311ba009c2b28507081a431c84f87df0fba23f43fc88010dbe227415690ca8dbf3e0c36f87ea8a3f070449087310cae246428f80af07261d2448e88dd10d200a4010802700323c742838eec8e63147c0578749123a21a41c988dd0a063c7228fc749123a21a41c988dd0a3e140c78e8869038224841e3873112323c643f8473190d22204275839311ba1d2448e88690a063ef4400878f1f8a0a540e08921121a14ac39890cb11f922060e089210a4e1fc648680b51139147e3a4891d038224841e083c70cae23b448c85f70a3e141426189128e9300a4010802700323bb43a487f0909b0f141e393c28e9321a4426820f072623741e283c7118202dc85a90a10e920a5c3ee88fd218e3b1a426c47908de24743f8c6e1122107060e0890d0c0623020e0c1c1123a15b61e083c308ff172c1ff444d828607320e0c63d0d7a24349f3847f11822134281851f0ada070444e821507262374312905523b223f4105819f110211340a281cc88ff1af431e93e7121a2134281839311ba18940e0889d07820f0c1e283c7039647646a18e451c9a396c1058d6b1fba133c086847f0fe1213631e81c1113a1af486089190a124f9c730456d87860f14236856c8a3f0e4c46e862510d2083c23c9052889b244c1e083c71dfd070635e844d27ce0f0c1e29245038111361e1844d0382245c7d9891c83830814385890d0a3e0e4c46e83c5078e2444985853d1002200c3ee87631022431c8628919212e23f40e0843725911136102870b121a147c0d686bd004e0f0400c83c5078e21a40638475109a14f42978803212e1d8c22688fc922f24341c988dd07860f147dd931710d11b861e183c5248915b698b891087270e4c76d8393004e15941e283c70dc2246484b856d123a0abc83646e19bf624441e2890d26161034723456d8ada155c2b291b88adb15b401383c100320f1448680cd198915b66fd83931db6244406e85570aca23042b686e11242245c31793f3121a1874810860313451b862ab856519e218641c980dd0dc215b4013856519f133c61c980dd0dc215b4013856519e233e683692f7055d33c66fd83931db6244448688c119e224722b6c3930aae159448b90170ada4c0c1c98917202e15b410a87171e71245e1c98edb118237ec48885570aca247448b890d0c3233c630083c5210233c248bc3931db624742ab85651242185c1c98edb1bf6244446085ff078a0f1c48b838311fa425c678c9191dea243248bc3931db637ec48880270aca0f141e38ebd19e20abc83886f5239e245a678cdfb07263b6c48880290042009c00c83c5078e425c94d8918934723040138565078a0f1c6f68e4d055e425c48bd2c7123123b61e083c5109a24321d7c71d075d0c7e18f825a8fb713946db89308fb3174476b47a9835a14ba1c9c9a307250eb60f083b4842f085c1d647078dd20eca370c0270aca1bd435882af1e69195e1e283c723c511ae28d851311490e4e1c9862f19f1113605a81c0872733e42e58cf91bf624443d4850310d22434235820f0cae2484385853d1002113448c80d50dc223b497083c7078a425c47e839302b61cb427181951226148c44e46e18d0e1c6c96a4657889a246429987a919f20e7c38b86af0a421c14489868509c6245a226c7a90a0621a41078dfb1222243423580d5081a195c2fb86e1262a1132370c7d90fb61f7440386e108b1195e6fd8911121a10343d4850310d2083c2358cf9078a343432b853d100e1d2c46080b71a1e4c2467846578e0e195a686c027003203223d4c869121a33e40138019019237ec488846b078a1ea448c8507081a343498ac0b711811ea61e283c7212e430427d84f911fa22740f686af2056248414a87a8a6130b1486b530189ba245a67cc90d10d237ec488891d08e20f041e2870f19f217dc68452e19b6e245a964c3850d9d4b1e0148021004e006494dc40d1dd937ee31c8dfa9d8f425c48c4dfb87860f1407484649bef060c34e4db78d0a4b826cfc16309b91b7636e8ec71bee0adc6cf46dd9bf61b746db4dfb85660b046fd52458c5a1172860c1a109f5428686b90a12181059e0b381ed034224ec1e183c508be24bc7788926a3d713948f58685127147ae27292e11271059e8f5888909f615a41e184e512721a140b34d7781d235da8f5c21302860742328c2ef27c10d2e1a583ae8b7f15442ae85bf0ca1066e0cd813b03a1476e10b81d0a0d30d3c83451d988e617f482951bf9a2243f28d7c3452591466e0b19244a317) (q (ReplayFast.packedGroup 6 0xe9c010810f08e606f40d880af0a06009c00c80c703960e4c92581c1042221449d5832f101a06343dd80711e3e21743fd8862804315b46db819700520084013801909ca224c3a886df07be221443b8db7032e11540878557004e159400c8601019a18641de8523081a22721efc7db110d0e9e2788926832f0e9c08781cb032e0704808924b037d065e0cb83a708a606fa1d3d2e9021d0e4e0e581c920d1065e1c9810f07820f1c2788939037a0d6c45983a722721a1c0cb833111e90e9e1ad80af0a0615a401483c5078e251c1d388a703960724181906905f2425c29443a787161b843528931011244444374393821e155c0de8f96832f3a2425684991d4d044e10981cd03d6062a087c197021e0f041e384c90602044a0cbcdb7032e06fe2b485570aca157c22a893909ce222a0dec08d0fb1065e1ad819702860e4c2d885cb074e138c45281bf037a249a1d3cdb707860f1449c88a7128a429c498934108b9065e1ad810f27ba4082089c69d0ba24082087c10f09c60e9c0cb85030aae15941e3856d0c2a044c1ef8527081d044e1d3810f032e155c2b2856d0c2a06f427284e3099a140c1e083c7037e1484264844d10b202d4089444d8dbe147c2778149111d103e78c840e877f0e2c3f843b78e22192a1d3c457021d0e4e1e083c31bee10120cbc3c107860f1c1c98197074e10dc1db8cfa87270f0c1e38393077a10c468a84cf1a0d0ede2678cf4874f0f041e183c5078e0eda0cbc449085e065a1c9c3c107860f1c77084cf1d9d065e1e183c5078e340c2678d0a821f36dc0cb8939021e0b942b485570aca157c273888b06b60c120cbc453114e043c28183c3078a0e4c0e083a7128e14844a0892909de1c4c498819710de037c6598464874f0b941c583c1078e13241828129065e230486c83a68727114c45383a10e3a0efc4a3870b25fa114c45383a1077e251c1c988e5021e0b9428180270aca2334156838d06e217ac4258904877f140c290894109de1fe2087cdb7021e0efc4538453127215a42ab85650abe139c44582130906474422644838a4e24e42b2855f0aae15a4273888b02860f041e38e5c88af115c27884d0877f043c1df848309a300a4010802700321394442448388ae228423fc1452021115e271892688ab138c27288888827138c49f43bf89c6104c0de84e508aa0efc49f4455821e114c1ef40f580e603d2229c14f2021104e1e2810f07be4204293850309c6103e1e083c312761394444924b08fe07043898211127a4f542398801100e1f743fb874b1026103c209892f20fe115a209c1c1042224f49ea880710261d2c38983c1078637ec36f88e310da1894069847720fa47fa207c40d125e37ec36f88e310da11dc21b926c87bf138c27288a509e221ca1dfc889249607041c488c8877b0f0c1e283c71dee133c77741bd8c4e134c21886568363022435241978a4225040cb8503016a11d40d88f28821f36dc1e3810f037a06fc31384d30cae10c44938499095a3b120dfc1ad078a0f1c27191eb1112492c0e0837d037e240a0dec1ad0a0615a42ab85650abe0f141e3893909ce222c92581c1037a0df448281bfa12e14aa0dec5650abe155c2b484e71116492c0e0871307820f0c3708931037a06fc4a0819722a211b41ff85cb128906fe10283c5078e425c48281950ece119c49441bd87820f1c24e84af1d59043e6db8503078a0f1c0de810f1282081484b8521120a251c88181b182524042087c1bd092a043c2698113804e15941e083c70226133c65e8cfb176a0e1c1598393055a3322089c0270aca0f041e18cf519762ed415983870fd6331a087c49507820f0c1e283c7021e044c0d881bf076f3b542678eca83630f0c1e283c71b56133c6d841138226133c24a83c1078606c46d08ed1057e00e41df41b181320f0c01d8431079a1efc3e584130a8215247cf8daf057e2eca089c49507820f0c1e381131b5a06fc7664113813206d40d88205078e135426b81130e160e341db803b08622ed41e68db50f7e3e7c3e5859c876f02641e083c71b46302477180390d82479c6af87710a921f2c22983bc82270f041e381131b463b8c01c85832712479a089c099076e0f1c01d8431079a1efc3e287cb101e104c20785410a92152c1ef84550ce21c846118112837f0afc5da410f840a125428183c3078e189c04c8657007610c41e687bf0f8a1f2c3f4880f08264ebc20785410a9217742ef810f1d6e11447f486711d89043e10284950a06133c2688483180a043408781bf0ec21dbc75c870b0ce1195e1e083c3078e3ab42678ea8837b195c6db85030fbe06f449888ed0dc30f0c1e286e1262e21ba370d0910dc225120decdb70cae1f7c27281bd07820f1c264851f1bf6052443d41bd89ca0f041e381bd0992147c3b580df10b3052442c476b87860f1422f451f8292221a269c3c3078e33bc2678cf2837b034c1c88205032e125428183c1078e132409484d30ed61cb43b18801037a3ef405a851f1255134e1e083c3078e134c26b88808fbf07043fc84e524961f7c44347f9838224c492587df8dbe1d461e083c308020ffc2e890048caf13ac0d68db70a0613bc297462787860f141e38eb3099e3aea277c19707820f1c10287510cae13ba278c3c1078e195a22bc4f509e21b8c267845689df15a401480210aae009c2b2855f0032) (ReplayFast.packedGroup 6 0xde4116822b032630cc1a388be86f308b41158193186611ac1bc83c311f50de6116822b032630cc0128017098603141bc8cc288d708ac23583811bc1130e7e0819288d7130c1bd846a898708ac6f0446b864a226a1e1c22d0456064c6198347864e37820c9c193044e08ac5878dec83270d1c1ac819287670c9445f43a5845a37fa0c9c325032622fa1c9c22d045208ac6de83651b81064e06888ab03260c942b582270ab2159c114856111a622f41c9870d1b8a35f4123826111760e943dc87b107660824844887487270e4c45f43b381a20e5c1168229045637146f08dff048e0b3416583671176453c0ef83718cfa42920d5c3370662050c43e4193864a08b411581ab06e60dc41d986a30326067c1e1891f116e23e44a588a9066211ac26184f50a1a24b2261c7fd0f76413a235c3c3116e0ecc47c836301a2091c1168227045208ac6e28d6f1b7a37047e987871e5a1e543b8846b1ba90f0e116822b06e2067c1e1889488d73c8c3ff43c3864a0f0c1c588be8787034423583c3048e22aa235c3b311750f0e11482271ae208b41158dbf06e2067c1b986a303560d8c19288bf1156233c44a83310a1e080c5fd83c3215200e42c18d6d1a2d0ece116822904560dcc1b886f325810d1e113822d0609092e1168229068e092a1bcc8990166219200fc01f044e08a400b902f1afa3714047835184c63192192c22d044e0d5418242e9868a08b4114884c8537058c03e41e18e1e188c3a790d681a3078406892cf08d6135c23784c510e1034626181e101a208b4114822b259e452c7bb82db10b6188437686f510e207b40f2837906a22194113822b10ce084442f837b1bca361415b932a81a3034426181e1045208ac8a582db0dda079414683b3115d0a361ac85d10519034610784c303c20a6c114822b0e260ba419284e120de134c8a582db0df61884068910709a223c2270c2e908b708b4115840b9c060d946f2432586c60e8426b84c5116a0c9406a820f044e08a4115914b05b61bec31086f503da07cc88388f708160cbc199828b011a2242205c713072249c47bc87b90a061f8c22d845907ba102c27084ff1286252433f815b09d90ba60f082e9045a08a4115914b1eee0b6c37a92991211135e14d822904563ddc49a42e98e26083c14d822d05d241ac83784d3120206ac499850b0a12228c973893689a71edc40987b90fc61d343118f8524a2192c03883dd0fcd0ba614d82e9120222f4113822b09a63efc15d82c11ae9134e113822b05720afc6ba44d1872a08b4114822b0e2208347018de51b960d9c18ac36906260c5437344c5845208ac7bb44c383c208a41158f7709850cb633e832c8987078414d92cf098611ac438846f1269130e113822903c208ac12f8017048636146e5904704c20d6c70b448390fe139448a447f81aa41d2235c1e1053611e4236886a88af0844236905287270dfc45e4327864e22541be88bc864f0dec1c38898864b234448d837b12110ba6116822b06e20dcc0f686f52721009e106802685cf0dfc8dd429b81d218e49c841e183c222e4113822b053a0a6c6f6429d844e08ac3c6429b8ab2159c14d861883c322e40f088db06f60e2446c845711d10a6e0f088db045a00942b3829b112e237c5878fb5034e421446c88e1083e1c4c10884672102239c0cc86a927650a6e0d69332846311cc28c906a83c322e40f088ad0536235c1c9822d004a08a400b871d06ba3f0c4308fcd112e03140598cc119c20c4466e41e1a49621e414d88d70726078446c8857066a0d541168227045208ac6cb8e6b1be208c46eb429b867e08b4114824b864e0c9437593d08467050c1814231853a0a6c17482e7046608c4125439383c2236445c8383070223a4825889683c308b4115837103c21c1c1b941ab83560e4a22bc22d045630ca22ac04927d50eb637986eb075a0dd2229c5a505023ff2226c66123e219da216c0190de64e6c926441386ea0dc42f8922a881f0844236862306550f7e2cd857904ca16e21e3c5851b710f1623c847312e10f0e38686cd07490f061e08f131c92109471b43c19c8e39442168e34877f314463d8663193d0ef6256849b1dbd0e9e25484a7092e3b8a0dbc1b720390e4e116822b0d760de207bc01903e6038c073818f01ee062a195c71120c90a462c386148383083c23c90b8837f1c6c8c941bd8ba20a420d8cedd1a31065e343832a82cf1bcc36c410f8a5e130a014c385188d00860f08376803336dc08784e30052008400c84f11149006608784e3004200640b383bf249607041be81b10e2a065c48186b10db106c6087802109e2104a0b3c019078e0f0426181670a1606c4102810f09c6104c2b6893d156a249a0d8c10f09c6008400c83c3078e065c0de88b106b644e49378687038223cc1988ea5099e3a7a0cbc019261d059e08784e3004200641e183c5078e13c41ad893b08d613ec27c81ed1f9e1bcc37a8fd701124e7423285b110da24f4923892e821f008400c83c1078e043c2628938821f00a4453801907820f1c28a810f1dbe12b477e410f8052229c28a80190782126424d8ee68053008400c83c1078e430423f8029128224e4282810f1ad2356c24e8ede821f050c010402989c6006423f8166804f188c905402180324c3c0df4019804215b46db819709c60064278893c803336dc0cb84e30042))) (q (q (ReplayFast.packedGroup 6 0x3e7c5f34761a4122eba3a8c2c3089245323a7c27f23d11d263a48b888e97112c8c48bdc8e93300c1808b9e854b0a941bb472d806609b491947278e4e00fc01a8b4e8e4f2dfc0188b588e3f00fc90845a38b460fd238ccfa718211c26930802a8e0f00fc3e746e7807e1c9a372c4cf1ed91b865c58b9d172a2e4c5af8b9b1056133c91346c18cbe19843608b9a8dbf14d42998bef1f4e3052366c5350a662fd47d38c208d8348245c846b38d662ef235dcf4b007e46021e9c8690b0a428c1e946b797de2fc42288bec8917309c2458c128d4700f49ab467d8b0240fc1e9444b8896140c0f481f1222a480c33e444b8d46112a359cfa717b11aa60a791da8a0b2a542848a908897112c29985048d4b3e8c4fa84e7165d1a8e28191148a0b1a8c289850516751a8e59a850916611a2691f89f68cfb112c29986638cc629442848a4c8cc7142c28d8b3a8caf084499546378ac6155430c444b889618dc5e7444ba3f2112a0fbc1f703d214dc0948175031227fa328c58d0c3118de2138bd48c6300448ca444b8a6614dc7ca844b16da110460e444b887e112c5b446278a2e21421d6c50727a90cfe8f9899b06fe2672194c33f075a4c4419486e927a1187e009801b014e023c0c2938e8bf3010c87445eb908a421c12c45df82924f122eec6610af61b1c2ed8679106e3cb408382a08b830a147e345bf82e645ba2ded1f505f116ee059910e88ef1c242fe84768b3b1a1434d42018ec608022b7c15d031115b64e38ade80d301b4034456b8b92170c09645698a2e4f522b2c0ab0be60ab22afc6230c024caa2aec0e70055155e21684148a970e1c8354541890a442429092fa8a7f11e41078fd48a3f068428f45299da6154c8268f950d6e028c027926901923e4c28fc52303b212fc92f40018002002409844bd897a3fda287c51723b114362de853f0b7513ee2f3814f12ba0c34026932f1fe1006600c8eb089f300642df44f5803243fa278c019277113be00c86b28833006420c41a5803206920d4c019035113b600c939289c30064868419d8032067226bc0192735134e00c93a489a300649d344c580324272261c0190b81121e00c9324890700644c0446b80324bc222dc019260d106e00c9252882f006489b440d803244ea09bc019026d0f0e00c8f72877b006431b43b78032369a1d9c0191f5d0e9600c8f90872f006478b4169803205a20aec01902b90e4e00c8f1a86f3006430f402b803200aa096c0190add038632d812d08360382056d26b01590dc600c80851b26040a1b4cdeb04ca36f21b3c03d069719846af43478e363cea196c3b91d0600ec82d43278b961a148f741df8aaa077a173c70d05cd0c9625483bc862f18941db43158afa1f4a181c0410e910ba61a2865085a71c741a542cfa4ae2e3a166c03923cd0a76106932c851b18c420b423580320b24068902284671a2424341df8aba4c320d5c0390469064e9a293c082ab06c46b78d7b04ce314a012c4af0f9d005e068822b0356077c864801902aa06ac00b81930ad615642b38561004a4214461885f1f6a11d486188bf20d6140c288850703aa231c4679073028a232a012c193002e159c012841f210206ac46188c5119e10347114155859a23440d58155117e41bc3dc8809042215642b3861911864f5428388cf002e064c29286da82ab130c00b8193209606ac1d2823303be03441cb822d045208ac42f88d1117e034c312820d0e2241dc6f08dc50f620d9c1b4872d062a1dbc0aa832d117508ce0ef81ab01a208ac86441df845a08ac0c98c3303be22f40d58fb50539077e116822b032630cc0ef823301a208b411581931866077c48484c311f6189447f81ab04224cac30088bc83bf08b41158193186623fc0d58017004a159c842871f083e0ba447d9081120e141c83541ab802e08b41158193186606ac14682cf03be0dec119908505d1077e16981ab002e064c14681df12164214233890e85d3240423388fe85a7130c0d542cf9186005c0c9828d035611cc23388d1210a2312166c2270ab2159c11586191bd90a36116822b032630cc113845b1bca361415988bc8497037c3c94233921211cc47f41df923611cc48541ab83be06ac119837b051a22aa119c1ab064a0a3445741ab864a077c06881ab04660b344754233846608b411485f9068606ac192848284670c940d5823303be08b41158dfc8467005c1168227065e092c119887e84970cbc1168229066a213447541ab845a08a4125832f109a0cbc00b822d044e06ac181424b83be092c068904f0f6a1ec43cd878f059e0b4c22d81de85a7092c23a82e911dd0b3e0698247059e210c1b286e5062d0b36123839284970c940ef886706f6217a0efc22d0456064c6198865044e22f447f8fb5016e070666182b31969065638781c0818b1a14926401fa0de3e341694017868e08b41158193186603441148017117a22540ca820503be0e946e28369059a0b2c19388bb018a22fc38c8fc10496007c455432781a20b2c1668397048e0c54455871306f1077e116822b032630cc19383b2818b03441cb822d04521c4c83787b90f62077c1b8876e802f0d1c116822b032630cc06882971132089c012801707860e1c15982b911f63f040628cb487874ccc14e4379a57622fa1a3c193004a005c1bc83471f82217c06288950456330c05a88c2868f) (ReplayFast.packedGroup 6 0xe0058003017507a62ba87490ced06be52b86628223112c5ee81e903ee0f245ea81af022202bc01d921d07f607fc10f85f705022dc45ca91fb062a07ec7dc8b970dc21efc211822f1e5a0a7c5c6428183d2496490e421f83fe1bbc37e8281043e2e74180869a843f07fc29b81e9035e044490e83fb03ee2f5421e803b0a6647dc10f81fb172a1d2c5cb83cd099e026422887bf0e461f2c1f085450821087e0f4921d050201141438ff083ff07dc5ea8111087a07fc5fc82bf178507fe0fb83c90f2904460d781f7022207fc8fe8b5c83ff12540d7844b17ba14cc9178b7683f706bc0fb84990e9504465b1811117c2087c0fb82a507c648da088c11103d20fec5e54111843e07dc020913f0f7e041c391844b17ba485c14091fb03f6305408886e5175104462258bdd23f6485c60a81e900861c04114806308a608bc187811117de046438441fb843e07dc020913f0f7e1f2c391844b17ba0a040e581e900862f54212845100ba46940fd9131174107ee5ea81f7084a087c020913f0f7e1f2c391845103fe041c14081e90e0207ec1178f3503d2114c18780630452010c050802b021204641758bbc850306bc5bb421f83ee087c2bb857d0b022f840f48b9f050e4034614421fa43a07a41fd9217008606bc5ea81f70e02087c229822f061e0a043b88b95172e2dc43a583cb08a21efc08387cb022246945c88b8d02320284276428183d20a047cc421f83d20fec15e821f0ece2e5215ec7671715087e90b81e924b22f540fb8771172e0f2c7ad805c835f06bc5f341ff8a92151c10f41af97aa07dc37b81af084a1dd415e86de835f06bc0fb8581007e12e41e887bf03fe0af45de41ff8f961c8c29b81e9243a0fec5ea85350a6608b41728fa70d9a30448fb85870dbe0c4c02e863f175617a422985a505e604b20d7c1f70b0200fc25c83d10f7e1f2c0f4921d07f614d429981af0dee07fc15e8313242e2d92189cbd50a6a14cc36f91a50d6e114438c42bda50a07da0ffc1af03ee160401f84b907a21f1440787c90eba1efc083844b057a198473c810b0f7a0bb433c81ff21e50af637b81f70b0200fc25c83d10f8a203c3df87cb0e4607a490e83fb17aa18fc21186df0bb20c4c33c85470d66114410fc411000e0f920d7c1f70b0200fc25c83d10f921dec10f82bd091a06bc19683138dee0c4a196c1f70b0200fc25c83d10f8a203c90e81e90cf2496436043138d8e1f3a0d7c22103ee160401f84b907a21f1440787c90eba1efc083852d17aa198473c810b24821ef418982ed0cf207fc1ca8249035e0db419691d30f4d1bde0fb865f267d123615e81f70b0200fc25c83d10f8a203c3e4875d0f7e041c0f4921d07f62f5424686b3062a1bdc229830f24f21b7c211863f8ec22ee215ec1f70b0200fc25c83d10f86208c3e48747243a16c45ea844b012e1d6415e863f23fe02ea3bac1f717aa10f421d91f9242e2db23b8cbd503ee109421d85330a6e2e748fb8b968a5b14b45f34767a4b207a2296c1e9243a496429646f79752108c5d0452d83ee14b4360933e8d6707dc2c087c5101e1f243ae848d182248249428bec8a5b07dc43487790f8e161401f8bd51f723a0c8d3852d16da109490b8c168a5b14dc29991f703ee2f546c891a70972109460c449d850e4032246c1f7097200fc09483c908962f74299847d1e8e4d2c264852c891700ec7cf43e387ba0f241ff42a5a1aa07da117c0630502420a0fbcbc703d21bbc37e83fd0d2d07a65aa81e90ecd07c60ba8e7883d308bc37b86ef03e21bf41a2835903d20f8c34b85430cba1b04330865f0b8607dc24581750ed612345f98bab045a472c92d856b003a0a9417c448d8a6a14cc904849326be2e9a245c5350a6648a20fbc44b17ba47ec17e8bf283d308bc2258bdd0dde1bf40f481f716ee1a5c5cf85c920a21aca0fbd21d0b9607dc60f41e9845e2e7c24a844b17ba07a43ca920d242a483c60f8c1916de1dd461441e9892a0d6c2258bdd16ee05d424e923d242a490c2258bdd242a48340fd81e90a6e122c60c8c1f01fe254a1f1c22f08962f7437785350dfa14cc34b81bf0fa60f8c24a849b0962483490a874b0ee22d745c28b83170212343ba801520522e1a3b8c44b0ee22f723a5c44b17ba2e6c8fd8b7087c70fdc2e1822f07c62e643a581f716e10f8e1ac834508962f7438081fb0a6a14cc01985830cee20dc42087230ef63d8c1318bcb17aa2e9402d925b04b63cd400e8423179e11441f184cf17b212ec24647d3845e1e549aa86b317251f3e603920917d11ace01986b28f2b112c5ee923d0f2a303c5c4849923f6309a3cad23d08962f74256849b16fe47ec6054771a3f6483c60d8c21182a1dd45b547638066467a359c5350a662f9c3b186610cbe1aca3b5c03304c6451a3b3c6ef0dfa1a6a117c6fd045e1bbc34d47499e4e20e2393c661062249e479b9274845f08bc142921c8dcf4bb4096422f845e487219fc10b0dcd08be37b81f105f60dd42d88301065e08bc0f4835b06aa3f1c7cc81cd178633fc39387670a861dac1e887c5101e0cfc5fb874916b6042c91c433f8a86198433d8b7b16ae05d419f476b981e19845f547678e4e1bf429b87670ed62dfc5b38175036a26744d081bf081e26923b5c44b1f3e2fdc3a48b6f021606d40ba899d0dce10f4428476796b23e7c5ad4763978e)) (q (ReplayFast.packedGroup 6 0x48609081fc920f2e8c1338b52918f231c4d7490593ce0cc44ec4261974609845c7490397c611245b04901866e0cc44ed48ff9c2e384421e8cca91fb111c74c48cb919627ba43ac875136d23ee10589e6909b213461b842f1879213622484311929144628b851116851c6e14d816307f6063a179c2f3109913e638d84f891cf239c4df4103873a040c00c888a8dbf1f4410c806b0dbe09621a8cd7d06a2371247cd36118a523de035825891eb346c1328d1c91e70304061802a91e305ac27048ef87fa132a3dec5cb0f7923b619b8331137523ae1be89cc8d9b0d6c36648e982864f1236bc6b10dad239e4e5837f13792396515838b15cd1c6609d814b005514ce0f587190a660c2a196c6850659238e53089a906662972175cba305d523864e084e715a1237e4e084e515a5236e2e58e7c91b3067429948d78a0e146450c48d386f60e1c51d48b994e229ec14b88b886df0dbc09082f891a30ffc2d48696919f06949df48cd8616448c17c477d87821df46e78e511bd2392471b84251c81232e54483351601232668e8dc7267e3752463ca83066629d2462caa709ca26da3f3c11702a50cb619687e69187230c50885111429230e28a9312843f087c870487380361e22096d2a7025a1a344394447888e3a8421e8ce6918337cc67182b51b3122fe9c28cb4917b361471a8d3b1aa21f566c28dcb04c2385a2f0cccf1afe0ad46f145bf822e047c2644451885211422dbc26b0b6d11ee01885be88a3114423d87d523491096212805d8bc2026c2288f2b00b922be63682c118c9062e0ae802b022e062a455c8ab115e28e41c18a4480b7016c02c8dda9177005c01548b995022a2c7ba8a70916f383c6bd82c11c3522ce5b08be305862e3a458cddf1c360aec70747cd8f9a4cec7f042b7975a2f8c15b8b8e915f0dec1c48a3e915b2aec5838383163922ae1c3838d07022c2a36bc7170dad22a65d682bb17c51e366be8dc51c5634cc351c59b0d450ace5d682b3171d07063c681c1057e0ae46b948a7a2ea2292348c6911afa33341618e2c83531c5c30981a8914b2eb488b8b6088b71bbc21e842519a10d5e2b98e3a847f089c1ab823f08b5228e4288b18914315fc9b1489d82ee05e4621448183e6120244dc1f30c1e0b8235dc4b90d75062659081888d7326ac2728a848d6b1ae435a856a82d3169403581689133105c81d48978b0216149658dba891b1694246468b8de61a2a449c4d30d2d185e29b861689c30304270468b8bea1a2a448c5211e61137e02180a309e20de408f84de8ca71c5c329488f8f1217a4867859e911713b4066486180362182444c3c30809221e0358254910346440f28880910b0d041494881a19e156c246487f80ce096a43ecfc7081121ee0618168804b00fc012469f8d0e0d1434f48798e2a108a43bcd1107fd21d61998a7883f707ec4aa84e5164521ce1f785ae83f7139c0fd487188da2632437c2a7025921b6026928e8d331c5434c44cf899e047c7f9486b895e12c42558ee68d171a3c345812c90d3260c23a898e90cf154c92748659b2a0b72431c5e902592186011816e85af0b24068839f0bd20b5c421485fa45621762a98f9690b7005c1cb880c90b3079c0fc810490af290c1c08b088d5748140994077806a15dc03b461d8c3a1aac09646e786ee1ae4373484b8142104c15440a981524772261c0170e2e130c36b431f8b560c7a421c7df0c2d0c8e1228ba307c20c8c29b812c901b1c5436b480b809a44c2373c01704821b9a0b4c25b033a05a40fe47fd809e18bc93087fc8fff07240e281fc8ffb032494980cc8ff31ce479e812e8fe3283c1c3838914391fae30c8b730c391f9e0b781fc8f47084c3d147df89a60a7a3eec04f01911f6e1478a928fb306140bf84ec8b6f01642cd85b68fa7010c94747cf884a469a3dec71b254219623d3c4ed01911e560ce81fc8f07046401547818d8a1b2c717477580be4b123b8c3970da91da6276802a8ecf4ce472a47619b0a334c15f8e248eb332cc14f474b83ce07e40814749806e1d6c3a2927a8e3304740b747098b06202a382c5d91e991c066698d85056a379237ec5db0f051bde0a48306826f1e041d540c7809605f40c084ed026e031c0e1832c8ddf333c71a842b1c65148e6848f031c9a109471d43938a460e4a372d1f526411b8609c814704691b7e10c80dd03f91b360a493c5061a496434e432985de0ca209bc01709da012c09b80c68d83058c0c5406b80d6019c0fe46b784e23642359c5751e4109362ba824c8d5b1614819466789723642332c5812089198e25c87bd1f92499231fc71b2799029e05381fc8bdf0d6434e441d9b1e399c1388c6e846f107c20e85ef09f904462bf823680d30444034461f822243a22fcc1110bf1167e088861e8a6f04447e545358222462a00cc111003114ce08891c48a5b04449f644fb82224fc2276c11124cd133e0888664891b0444784444b82224de2211c11123a90f96088925c87c704442cf43e18222199a1e1c1111e650ece088912086db04441e1411f8222047a196c1110ed10c560888f568627044435642eb82223fea15ec1111eb10a960888faa853f04441d941178222045a140c1110e0907f608881fc843f45049a741ff8a4e1b6c84090190e2e13ea0fdc4e313d507de0fb84e709ca2a720fbc9af09c626c2005c4d30d35) (ReplayFast.packedGroup 6 0xb2249c8db005a01942188f7d0c36124c47f80ab0b51002e38a800a8927186c21888ff23ba4fbc7be84930f1216a60e0869f02ad124e3f590fb05de4d1a1b3cd53114902168ad916080cb00b43b1802d089201941b388db0c3632cc38a82fd00fe1d2c935844b1fea0ffc042924d10ca42bc2d483e90382271c016875f110248621b3c06511b600b430d8cb30e2a18dc1a2874b0862112c34b80850d0a1fbc2b281c1092615b2032c02d08923c5448e890f068a00b446d8449086247749f787eb06ce0114047806500be118c30d86ed263240648004367886211241a286370c36159435e85bd19fe0d9c77d875f206e24623f5d1bf223114d665985348ec73c54224475f976a32d421e8d84836f33fc26581b703aa28a219ac8751195055e19a88e2805b00b40ab861587fa1a72023c75f0c2900b60168157268100b60168157075d00b6016925902ae1a72016c02d02ae32dc45c804711b61a741fd93c113fe2c5c19b92a88ebf07ec0fb83370662138c4ee4749a232196a023c02d008e1d2445c433591da2acc19a89be8e9300b446d8691118d011e02392592776023a3a3c49520110dd67328d431b1a1a8c6e94157805a005c0ab83f900923f1c34888df067f1a1403e91351e16243a0abc02d11b6055c1fd92590d2222e44638f0b00fa237a0abc355068a0cbc01688db00e2055c023830105f6033c2b883ff06d224dc1aa802d11b601940478cff24d60cfc94485cd101a0dd445593710e9238240bdc83f22b1055e348874711721fac3208ab714da2b2c4e489ed0ff6055c3da875f02f6139c09483ff127a34443b148c99db23632463c3c515a922e63b3893e90ef114c43b48a5a2c2456c15847498f8e0f2c6678d35036a1d2219fccdb1a8a383419f8e3c8fd736345db8e3a8eeb11e44b74747a25e249a30ac8c712022bfc19a89548bc3387469884b91c21171e53e8a8306fe2a82269c98508f22cca15ac2b519ed116e82c8e1c86d3387c7178d33250a37fa15ed24d0c290ad625684a91c6d01765d68bc900ba2f320d5cdcf1cbe09946c4402d805a06ac2c383fb07fa3c5400b892f0d7a1c5489c934109ae3dec21182bd09a6179c2f4892b121a25242f08041095a4dba0d5c8db005a161c8ef802d07fa3c540d58b8f178a22945db41ab91b6112c0164085868a018c18f82bd1ffa49342a885c6805b1a7449787150d3e0da4016807f19661fbc042822b0bd2159412588930b1a2342042c92f0d3e0da40168cb30fde021403f8f0b24d603b41aa832f1e2a06ac7f383f900fa4f0415a88b924310ad62c683cf0ace179c15a891f121a02b41ed82fd0af24e141328109092a1e347a08d1c879f1c5400b8892856b16342f3891f121a0f6c9c28265092a00e46ea8dc11b7a0ad41a5402d925e1a7c1b487150d7a3c5446d8017005a17a48ba888f21fa0f3c2c68892879f0f3c4a08761127d0f3e7bd938111022d241e78cb51b1e3a0c81b87c51a36203c17e88c90ce500b600b892f0d3e0da438a8f15005a1d1c2c680491126023c2f3877508b51d1e01683fe86d31c548aa8063063e3ff48a985370aa21faa0d5c943128a0da46678d7f1bc624a40d54369878e0da465a8d7300763a0c3e48747038246a2440c9291c710f3e49d8bb6805b01941fc808f128a00b402281c1126222041e38369079e32d46b98d1b0f92025c0da90f8926f24dc712494791b6251a4a4cd8f1bde336c71e82b5176d251e9d8861a928b335c6c5933d124d250e380893e92834acc7488479256524f649e8ccf006e34d249ecbb7127924fe6c28bb71c6924f601d8cb492770afc9c24939952611e44b1493799a634ec0da892c926b11bc5964933949e11b452349319afa2edc70f492f91b6186a496ce351c06395c3318d3a925724345db8e311c66371c71a805d1bc524a66e382651afd249e71c8bb71b15248e70b8e111b86384c6ef84251c290b7e8aa806322a6037416f444b88964cc248fce431ba2247c72949218ac64ed248fcdeb00ba392a48ec0151ffd23263308d788edb477c0e0433f836a0cfa3b1c76d0ec622066e38d7f0d4634d23b6c5470b3623223b1c5770eda0f42249c4c9061604942de849286cf17841b3436986d22eda252c2710ec511ee252847a8abf11a42af41e188da078207bc1e501ed0b5616a88808cc700fc33144f5a29613d248dc4b92729077e2b181de920f241c5df426184c22efa335c47120cd0dbe335836e892313dc25d85530842008c2aa849085d7091417545e3894a45ba006c5750019115e31184568897178c225440da5ea103248ccd1b1a3e0ad4655445b88b624621b4c5e106d2469a48cca6312e23034567445b8e02116c4b28369a70a0ad41b44905839207142fc46ef815e0c3418281c703860a642fc445b9b0235bc4828d828863116c3778e470862334a129cf4f04a64b7a487c0131f5123964728ac890df243c847886e922f346c6a182c3195524560219195011d244e595846f130921ae4358d6092231324183917923ea3e9a487c343081924366c08d831ade3614482c05d1ae5167e052859e8dc31b8424043679c7a38046bf83671a69140657e890489ff140427f84bb0a6102b60158417015911262248cd920be334a224c90d1c6a112472a490d888610f471d490b8976123a262d2f5098923f622388fd0882338a484d1630fbd))))) (q (q (q (ReplayFast.packedGroup 6 0x106454c84bb01fa3e547788aa88837180423986471d462ff441a861b25e60dd43dd83b10d0a413c35c43b395264da454686850c520dcc89c912909764dcc2828ea086df25ac4a689630c0211cc2728ea317fa25a430d92f30d0a0dd21b4c5b10802106c1b88369136a180423986471d4620d430d87bb0762413c4d54369880217242728369154a1a141f4913925524a1c1b7436989ce1804239836918fe36440ba83b286e32a4c9b4868506e244e40ce441b92d625344b184e50c020dc44b443c38ebe385a1d9cd9b1a9e0e9602880ce86e74d049e043718d0a0fa489c937306df186c75143699d2a3a6c9548f7d25e6092a196c509226614fc40081db0fee400a190d37508f24f044b042f38836092a16ccd11256201f215fcf431a22136c26e85ab25610ade2ff864684674f8c12a90b704ae05ac6b341eb81ba433a0ced2a3250d059647e84471d29054e62a8c7d057e30c2096c41b08b9048e81286d8823f28f423c895a822f246423684791321043e3428cb30e2a10b4140410390a22b1a07dcae115b2103c563408f8b0e170c421407f92a213944c340659f362d2a030c1bb036a356a016d16108c10066032802d07f60ff47cc811700c2005c00c406183f21c0c0fa8ba3178a45dc231807d0ada2f4c5e48bad056e10948d98bcc803300b407d806100fe00b40878065022e170c2e48f9907f60ff4021801921b6222c06692ff09e207ac050808f19fe040c26b8cb30eb221e419641038a621df2047c04308a6040c117401980c201fc016810f00ca3e64021819d09c2006429981fc80c300b40878043121e023c885861f00c2018c1d9910100ca0fec0168043011e018403e890f221624144718f9907fa172c08b85c906161bbc0b286930d2a0d1430b836f0db1045e01680fb092a01940168f9907fa02bc08f8017022d047e5e28299171e01045f292831775045e01688d101f201fc08b80651f32172c1fd83fd008616fc01584f111e6028422f85c30b92047c2b5812311761a1c1a287590e624d0430d85f482471a1489487590c3614bc29181af0db9047e11988bb068a0bca08bc06507fa00b4021822922aa018c117810f011e16fc0158371013e0b649a040fb81f62452087c1ed01f217e2081c0dd02060c74190830480cb00b446880fb227a1a7408783f9005a234407c80fb00fe010c0328345002e455c08b88f302a612fc314836880cb043c7e3806517462dd45ef86a3171d01961a283f911a200b407c80fb00fe236c0918043253a173408f888b24d2033499988bb03d602843428065249a17d427f845507aa04b208fc0171f8e2472087c69d074a047c00b8345005a234407d8043021e0da68ab88ba821f173407c80fb00fe010c342924d0d2e1bc408b84df0056054c04f84ed212a23fc087411f874a234401680f901f601fc091804307860bec1b4900d044e0ffc94e85cd19fe1fbc406885f06e622ac4738abd09ca455c26488e5023e13643b443c3805a02bc5ff8345074a234407d8043078622ee066886111150f0e07d88db00861a1467f80af17fe033444580650142028c47f8523099237b456843a591a200b407c80fb00fe236c02180c1123e1a7411388bb035a0bec1e1892d11da0e9435284731409247e016804311a201fc060891f117704ec45d491f805a234407d80f900fe02bc5ff8017123b247447943c3a2ae053c26583ff0992071400b83c291db2f145ba8be50cc62eea3c6ce251cae380c6f285dd1ca90b7e15e876282cb37b42b641238d3a00b40218063011e048c1ff8fc701f203ec8aa822911da454c16f878d01422474015412381f203ec03191550086344485b8123063a05949508370824742dc11484ed03fa048c015491d823a0c2a345c6fb0d1524664ca846f168d1e3607c80fb073e0db43c646dd9ca21b7465c490d807e410a090c46715b5047608e812091ff13641ff4857a64e215c9b848ed84520c7408148e38086070c0e3861e91a32454016487589ca2bd2432d2630ac64fd23c6c2df25291e26310905c8ec7260c49a89888ebf11d4239896a8e9738d46c28e57269a34ea215c2651ba90d2e1a58dc086eb005c14f433f92a211e44fc40ad873a1a1c29b4065a49a186a016c0651f8e01941fc833f1e1601f401680ad0e960ff41ba80ab1e22486434e834505be4e0445f8443119239921bac06507f20cfc785807d015a1d2c024837507b6154c2159119083d0dd619f807f00ca0fe4785807d005a02b43a5804907fa1a741a2929d2782196c20f8f1105be159c90c802b270204fc1ba8443117d1d2e056831f00591d263a48564867f236c0328049005a0fe41fe80ad011e018c02f8017067e3f1c18f929d08c6196c15e8f1127024862215c55307aa0ab4788856c863f10ac3a5831f19b11d2e221842919a110ae6698e47086e395218fc42b1c9902b60328fc701590af64ff8473063d02b603283fd0d3a019401683f907fa163431a804911b61d2c03f82bd1e1601f493583550b1a186c8ef86191fce159c2f380ad027e4a240e0878d24324dc42399380863f119c5a242bd868a454c18f8b1505791d2e03288db00920fe41fe858d253a023c02f846300c6005c19f91df038248649c0869f878a3a5a2d4ccd31c8e10d47284493a6b638ea032c5a900ca251c2d48f15092516f619b833113bd124e24985a98892) (q (ReplayFast.packedGroup 6 0x172c11593d7003e055c0ae85650be643f431c85a512121a440aa415d8042063400f85cb02a202c4070815727ae4f2c662893902b9055e32d815682bb1d9c6c2914d1c69055e4a093d70ece0c7c53141178b9600840c693d702a602c400f8fcf02c60a6c3d18f6b0e56045a0aaca6114da258450593ad14dd045e1fb811682a7079c0fa818e82a308ac058818d21263dac02580a102b9047e3af8938822f1934224894111710386115804b014245dc0ae8314816307947fc401f81c2241c0a985a50b96172400f80b10d0e4d041ba861a816316947f5934105ae02c200fc15100423f3c48381530b4a1b7c2e5815700de1f4403e85c9031e084c8c681e5048a08a40c693d702aa094480f86870d224d0414f84630466045c0a482e9023e123c00f8e2f0936389a00fcae1158e2abc4ba8abd01a6189400f415582a200847e7890702a6169436f85cb0fa2063c1098157231a015c0c693d702e23fac0aa87eb04663a5c56287750662386c6bd8c631c3a3f6c2bd8f6482ab054c0108fcf120e169436f81570fa2063c109918d02aa06320abc02102a616943e8818f03ca06349d490830b924d0434385a504523cd40a3886e82ab4f5c3484153804206349eb815482a30384010821b031e057c1a4818d27ae4ea40aa40fb8c7235dc074938a8043008434e40e190fa087a010c0e10042172c07d8fc727ae054490c856d120e06c430d8e9d122103ee2e585c301c2008407d8f7d07ee054c0aa823307664d0446f845d0579054e90c81518d0a054207dc0e1080203ec688868702a344e430d40fb880200840aa921907d20b8a070c0e1004203ec7cc8fc70892237a07dc0e127ae3e647e385c90b9616c401080fb190a4c8c9a09305036e140c0a8889d06e103ee07081530d0a3f1c2e585b1004210041f4836f0d361c7422d80fa82a703849eb8fc70b92172c2d8802109964d041b7850302a3008498293a11fb20dc2070c0e1004215b490c815502a24d042e185cb08020f5c46f81530d0e055c080831f0e9208cc16f901b08c6039c84142339b0a31a41368e1682af055c88692610819055e84185eb0c61054e0588749063e3fac9d48153252644920a8c5c300de0fd485b8d11203643ec34382a302a103862e185cb00421a1489c80e100fa168431483b303c6055489e8a6d14de4b445308157090a4d0453583210a122142070c6850b92170c2e5802107ee0fc41f482e304660b6415f82530c660384153844911c10a9e930840d00960c32070c233057e17242e182d904a618cc1f483f10d0a43bc39880e10bea0a9c0a8c40d02a20c32171c02102aa26a49ba84e706de0b8a1b8c9c91386491c4a7436f8d0a43d434d871d02ad0b8e6cd8bb51d2906c69a0822b0bd2023a05cc0b9016e255a0ccc63901d20b8a0b4c89d1fb102c62d280b082a734449d4840100361f72010c7bd004104661c4837b13c90086010887d06de00861b88f9902a606640d883711f320c1418681190096005c0108199120e16941db8ded014200ac89281c3038e05a21b8c02102a606643488fc71f424f5c009889d08360ebc1b883070f9a0ed41778501198a354c2b243b5876a1f3220dc7cd1f8e0dc4642868705a61cc498883b59fca33144fd88ad13f217fc716437380121c7a0d8c1b111f1011e6368c53058630b2010c19900423e6448387312682005c1868305011e012c08c85630bd2186c946887905f1008620d8587002e054c0cc89070b861cc49a088430bd20dcc7d093d7002a0c1c01080470c3500060008074808f4d04398837510f21a14488804686e7005c0cc890706e500862f4871d076a02b401084fa884b00d403a441b8332241c7e38587002e170c1b9d341108617a40e0415382a60dcc43e830c86e7054c1868f991f8e0dcc6988ccb1c1e38442f08e1d036a160438343c3a16e101a1d9c5a105b1054e34e93d702a622da1b8c80d0de644e20a9c61b002e161c89c871500161bcc34086850d0e1b6418285e90bce12f4907811905f2425c0a9837086e73f641b980511f421a721b9c19906e6087a1d8c11d05f10dce45b8fd90c36161c0cc890722724d0437986810d061a1c00b8415060a1f7c90781190bd20be40a991f506e3447c295436f843e06621b4c67b0a8619d20a9d1390d0a3a7448891390d023a7435e8731092a04fc0a88fa1060a0be494688c111ba054c2c0906324e50ade2e185c910b507fe3248f2f24a1066634e836903fe4ab44da84e50e624d048b18aa50d0a44e41408aad0e3a29dc543927f235e43bc7a783a914fe2c4c55482e50f6206647b841ff8b620adc35e91390d0a07dc9b4860108e6191c419883510121eec1b8837306de0ec435c821120f20eb40ff437388e6191c41988092652492428c81ff936607fc4cb437188e6082c27293ab075a14641b842b78c364a8c2d8836906e603b41d989ad136e11cc15b8c99106a01ec3dd873907521e7c19e43b382f231b21b9d2a306e632641b78179265226b428b89b686e711cc49c436986d21a721b8c1f7154623140ff8a1686df25ac4a689630c02082c272864712d220cc3428809227215a44b6436986d203b41b789ad12724da41b884e718fe18a42008a8d02ea12fc6a7436f81da0f0a1b4c5c30b9216c41b483f706de0dcc4da841b13590dce27284e70766106c95688b5154a0f5c1b9862900fa) (ReplayFast.packedGroup 6 0x13944cc92dd1416492c5118f8f14420d3c9a043ad85a6082c1d684e514550eb651488db145e289438786210df6143c518924d0a8216c4516864b20720eb218cc4db00150b4e3388a2482b3006400540e992b2145c3858671041e14f4403881308ee287c2fe88050f36192451380e90c8e16c438e924b075e0b4c9d18999065e28840ac83190d2d19c623988db145d19ae044909b0c7700640804633811200640824629842223ea312c8370ce518169cf93a108d617d62e493a28be3022c84545eb851214ba11cc27d0a5d048e01c823881d7048c185405f80be03aa2f0c0cb029e0676875805c811f06740474397a41e16341cb42ad8be20ab2179c0c50ad905be30c85e705e501b6036816e8bbb4fa495545bf89760f6a26cd2eb1595076646d81d90a4e186a202c4d9080916f636487811cd116ee73086c71cc516be55c8acc843315ec2b98e668313119c5a040898112005c0808189009604e444c4189843206222d5c57f1ec2471a2d1c5c30c760a921e2c84d0789145628a85131461064644b819080df08a4037802a872f005c1cb841486af3c041ab8eeb0af63ba2212c035228a10922d0c425006a3e922b0d12b1c351576216880c8a9316047a945438aea19c2298c8a11b1a15cc6c542538c3646dc1294121997211cc09044d79c7636446c644319caa38946f282bb0f19106e222842f1ac50f166478c89086e30d20d3c1a703810ee606581c90f4d0ace2e8840885230acc5e042218aee0f2a0c1c3e9025902b687d82d880bb0d6402e409b871242b202ec41b0b96026c00c8183002e0fec30d84d71e2a161c1e28f7d25e6477c218805d0549026e20d85cb002e1a4c34a809b09ae02b418085871efa4bcc1528bc5179a2f4c16787cf171d02b620d86930d2a026c2e586bd0a62112a04dc5cb0b0e0a4449086172292179c056839b17462f1411083b917ca2d4c5d68bcd095a160402c9273006a026c3df87c50e42203c08482f90a6745645dd441b86b6106a298cbc517ca40dc5ba42dda05621fc16e452f830600621e2c185015e2ffc1e2452b94c6296c52f8a65213e29aa223c011003a111a02ecba300ba2f4a280c35909b513fe423938c89f7394c6c2826f1c2d081e375820689f3145c28c8a1c89e305d463244e188ce11d44c644df8e76002403c44dd8af2207c2dc44db8ba21a72264c2690d65121e15d85dc81cf039c87243b78d1a0eda241c70d0e6511be45388b285ab07b416a43418ac213e20c7c341031d08b6116878288cb085443d445ba2ea223a191c22d06450e561ca90f6889b160422641a98352195222ac99308f221c2223c3ed069110e67128cd30376394209ec14d027a00aa0a9c1531585069e2f481a7215d106e00c840888173be44664199a36a032c86582f8805b00b40cc43bd877a231a1f8cb1b12fd0f160bf80870f4d0ef61e2847512ed08d611a83bd1e690fbe2058e2487cf141c50343d7810200aa1e3d02d06d10ede1f784da876b3eb472741278046049c2448420853f34446bb829e85bf118485b82de8767395c3648e50874f34ec72b8c691b0a372c2c181750ed50dc669d8d851ca61a8c6e5436f85b22f4a190c1750641094612883c71b5215d46d2436786b206c21a6c47308ea26521a4c0e308c5057e24a815e866b038c278845e8117022c192c08900310c863fc807885b708d416d414b8296236218ac4cd07cd0b8e23082d882bf0c2c0af8e5c85bf117c22e80e726b90b66434876285af0b5c66a8e5085af4e0c667843919a50af612e834d04b10a9e6c28e5304e231a2151c2351e690a7e85b82550b4e019c23240e381c6157214bd15d06d1096e23180e327dd047608e84fa840f1bb42d741678dd6059a07ac20701e9094e1cb86d884a30f1c2c185791dd5087e1d3821e8457188c5a1421f864a3b9c24c8efc83a7153c52341b781de3aaa0d8c35b0031063e1a1801882bf1b948bc415d8a9218120abcf051519055632f81e882a7234c99a8a4082a3083c2dd40a782161aea052c0a5014d05162ba847a82832be414b8b10817302e450880b312c504667178e2d0d8a38a208bcc691b0a394c35b8e3481c302ac1b340bd959e11bc4b840b1823227bc1c189e0811f4a5c5364027919616f419a40218b120f6a005c00b0d39007e0b185a11ace096a005c0210b9602f400581530162005c9a087930bce023a005c0bd0b9600840c680b1003e03849259093002e002c01382130282063c7be8482804f005c00589410bee4f5c2d8870114da25845328a61022e282c99481bb004d002e2c385e900164522070c021016240ec05e8021031a054c0588fcf0196084c3d18145031e43ac0af85a3080102f62e58021031a4f5c2d880b1003e3f3c070924b017a406c0a890931e2229b44b08a6114b611e41078625062e47fc41988350a061d343dd926d20ee06ec0e98a0a817b008492580e10b9606349eb85b10162007c0a890931e222504536896114ca298408b870f041e188c06a9201201e491c017864b109e20cc41a87e30f7619ac83b91ad0e6e02f20a8c021016240ec01080e1031a4f5c0a980b1003e3f3c06587a3028a37b40ab411794da25840f08a6481c300840c680b1003e08ac08b815101c2055410981450282121c05585c907b6331454784e31519055e53484e314cd05562e48021031a02c40a880e12496))) (q (q (ReplayFast.packedGroup 6 0xbec042801d1a5d02162f98085249d0d862148a92863b18fc064431585060062137c3011a6500361808d3306b20c046a282c519563e647cb800d1a81065e64082bb18b505fe6278c79194e198c647415d863a221a015c345032d007e2e88360803b121c68f400d801a34d42b884ad003a163c6a1801f107e1f1c1e5843b1a75007e00e858f1a86003469a84ad092100760068d35095a346c60087c1102e0f7c68e801f0d6e310a006c5510b22346c006827104de09946218d31084a3472006c58d1a8634ec32085b10caa00342f78a92801b0f646a2858d1a86003469d85590aa610fc3208443085234fc2868cab1a7220548c180a31efe1fa469e802b09d6126c08493d2801b0f546a2858d1a86154c00d800d1a6e0fb469d841f085234e2006c01d00ae15542b88599001a472469e88151fe61c8c18a401f82ba346c02083c919fe30043e4877b243634c413e801e82bb16c40ae82fb0d3905761e48d2f19fe11341879014803f0f2400c85b10112346c0208c010f921dec90d8d3100ba350c6a0801902e235142bd806302fe34d41fc8d371a76166400f86410b6a207440d88190fea203c4118fdd02ba34f469f84bb091e4564697417f9a3630043e4877b02fe3d44655417f9802006402087c90ef6486c698818502fe02245ba80430f4d12461b486c71a65004e24884bb07b6004c00a88648243236c09044df807a1c248b384df0ef1148e29184291ca5171e0858661240d16f62938525264116ee08586610f09043608691a11849148e2918ef28b5b126c9a545238852392a22dc4a308b50ec61d8884483c308240f044f5a51e128e46d84a288cb0f24291422984521192196c47906590cd60218334896715d4339436186c21a72157c2ab055e226c05240b98172031495a8960831311cc0c4446788e6119c52944a3811617a499891c323bd104e03e86a4880b16345a843cf811218ea1b6d0fd0b5a446216dd0eb04a6186a127c27302f23fba120c2a5001508d60778f68828318442e58613079d04665ba84a317ad039606581c305fe0394209884b0602072c25986db029e40247f182b502322c445938ae306f60502072c1f90602070c0e3814309ea090409d814f05fe005c02584d103fa039416d836d005609ec13c824f054608d443086fb0dea19bc804840489eb17e400544b386021a7418081cb0b96186c0b3913885b704ec0e381c303f2012c26880e506da0b6a08cc1190b7a16ea0a0cde11c3e38bc71484b3028112062a8824104b102c605888e681cb01ac07293df09e90f9e344851707cd11560e586da86df39dc3628e72818f07e4063426184be0b3c297826083f307e4044836f028607e6240845503f2079c319445589021be41cd86f1073a0e6400c8be506de072c5ed8bc10db212a43648027177e0c04167814f0b8d0dbe22a8703211a4edc1b744818de21bfc97744558e061bc49e643b181ba18ca184c35b03bf1a744748481042641a4282808908a60ff41fd835b2682458c231925919fe22f4184845503be0ec2240c35b090114d629184d28a0f013c95745058a0a050c474835b24b20c32282c21302860d6c7eb911f031a448c04487d2817b02f423a846712e50c8e2838504860b013418642eb86b20a4a129c25d02ce493438a858711b60974998856704a5097632b868104ba09145d186930a69097634086d10da6195c17585270116002c46d93310b0e4bcc045827b02022c54892825d06460c120b7c8db02dd1a0634e86570da2022c1ac929d10f2438a33dc1750bc5195e045865706b206f232bc8db0116145432b88590895195e32b808b080d195e33d865709b519ee28a865799660d64290808b11b6195c1fb84c1020240348c78fd104964aa41d346578cae022c46d844b0811195e04588588297052c3f346518bce194230ec62308da195a12dc25b23ed17962f2861c8ccb12e433246758b124f1a338c26f1aa119a60da80c4895712ac0dc812e8ca7160c019826d1ec5057632085730d8a10fc0ae9222884b063c916437386e61092095c03101de02fc3a1873f1e7a1cd49a9812a89ef13dc8b0402582ea0092324c2851f31187e0e487ff02fe187a31fc7d9121d14f679f812e8a2b02240ac4477a2da0d943c387ad071d116604c8b7d105242f2219d2b70ca5106e334841b1ab610cc6aa44359a9210bc6a343af802e23c478741238072461c09140e98526002a062c0c501d10b4e12290fc818b0314366899881d328a416980c5133202244ac820f09c628ac342829b02c63e241ee8a2701aa03a45188515263e188c517835b273903a6062899901a71a1496b40c58a02034c51780c514621c2c1058a0b01d2288c0f087b9101215a451240e981a628bc0628a3126ce03a451240d381a618fa1d6c171003103160628a0b01a622542728a2b0e2a10b43428423050228841cf8ba3048e287a062c4e51456174406243ab8cc2042c35541e1866e0eaa0dfc4db02b1034e37d80d3037e28ba069c63d01a503ce82e87b90e9a1f8c7f680f281a70ebc517808912b2034c513847103c1034e37d90f101a507861d689990112256406a8a2f0e1e188423b853d0b62192c0f088330fc6116421a8a248a7b1bb437d91b088ef0eb44cc808912b218848ff85b12539034e515862d0c72034c4ac8089075f26641d6c4e70759034e5178a1f01a6) (ReplayFast.packedGroup 6 0x15ec363801d014e02fc61a81b5058a06c423b84b718b6323427b83c501c2322205fc6c70af640249bf84950db630ac0ea81b114a230ec21f8c38814f000c0d280550cc21b1c00e80ab00c2029c0d681b9101602fc804937f092a121c62e401d807e12e400e40bf9016316c0cb85bb07da3222053c1a50d8e02ac02a80610006198c1ec8bc5014e02fc62d819706ca049a05fc04d00c2089c32483cb014221b4405855325b207240f58888814f1b1c2bd805500c2000c64684b7014d02ae02a8003060202ac05f859120121254263810d034a15ec0d883cb00c230b20d8c037036a0eaa0d2c06118dd043605580bf2012125403082fb077e000c02a810b0d7a1b1c6528c9f021a0bb43cb875b0fda2ec427587a9201212542c8800300aa042c0308133006e0f2c61f410d8d8e402424a859100060154085806106ca0e141c18c61079630fc01b81330ea61d5c3f48823176213ac8b08c9b0c12325a05fc06105f60efc00180550216017c1808357189602fc3638c91007e0f4448687bf070a4a0205fc0610602312c17d83bf0006015408580bf1922327c01f83d1121a1efc3e181070fd2208c1768bb106ca0e042758c6116fa458464b40bf80c20c0462582fb077e015400184870cf21e4441f83630f8e19946458c5b239a30d443383ca8157018417d83bf00060c0414285c1189602fc36380aa817f000c02a810b00c232442be890d036a192461f40ab8af619e441f87c70cca322c8e68f991869015602a85c101550006018875b0e760002055c0ab05f63802055c2fb1bfe0bec70680031cfe017c17d80550156170473d40ab85f638342c0800300c2017c17d8c7900aa0a140128f990155015617d8055017e3a3429c8e86817f0bec02a8e0705f63834001805f00c2015408681a50d8e06c405f8c74834b1b6c7068e751cde0dbc0d28e728363017c36d81a58c8210fc32a8b3c821b39dc63c8e8f017f1b2425b817506d240b4255405585f63834030805f0006069405f8e7b1d2631e402a85910b7e15d4018867b1d1502fe17d8e0d0af606940308003021a39b473a8c7100aa16442df80310cf602fa086c2fb1c1a000c03081a5021a31cc02a85910b7e31dc8e683cb185d043617d8e0d00060184086840900aa0bec2c885bf1c0906961e48061081104ae25881750062171a093cac124f9038616285d901323edc41493da819b0b1466d40bf9ce2468c64140ab9cee06d466f40a792360eac0188c66812b18bc1a182dc8127336c6378e571cd206d40ba812a812328044fe840f12a902167178dff014e387a037c39b02a62f02030c2830361017e02f83591f8d017e1ac858f260a017200ec54924c9003e0da8bc080070d64001900d1f8e0d641e7805c801b12b4245400380060c046a140038602351413786c7038a000c00684ad0af619e481a882a801b0c0400e8caa8007000c180801d195e351413782fb195a02140488ca88007017c1808d4504de003417d8003031e003c0308d5d08a601bc07080cc80df110c6ab4061860217dc1378d450d8e0074001800f00c20bec6a381c500be12cc41b8f2d0fd245b469185f30156498c8b08d591cba3a02007c3fd038a017c1808d4504de1b1c006857b05f6402424a86791076208c0378093012a121c00793d8812b349c3208d2c8127181c30585db0886349a001c301000631241808d4504de0bec622808518820246037805e80070c0411180031a6901860ea86db10d601842658a5480070c046a2826f010a017c00184431a4e01be2f9806e80070c046a2800d04de02142c88055038a017c363857b044e402424a8679106e20fc41d81070e8a208c306860b0ba617542eb806f1a4e03bc7ae80bf0c82190c0018091012602540d981bb1a5a49042108d2b07ee0e5420c8521167101be804805505f60c0411380ab0cb6458445280e106da18e42239119034a09dc037929f024d088e00e8301001a0bec0078d4b01de04044b841c58602351417d86611a5d03366a3841b1a4502163a3848680bf0c046a2805f003a09bc363800d1a72021421b8429196102162ec86610af6107c306405f86020bec697401d87b2192400e804d0602351413786c7001a15ec17d805f0a4610d41128661010a02841e580cd11b60d642a981ad249e0d8c973838f14de235457587ab0bf616ca042c6610d8e15ec0428d231bf20a843124085885e34e202fc085003a01341808d4504de1b1c006857b05f610ec1ef842527b2106c410882716f2351c79687cb0f8e20bc62282831a92088c8d28325088a0b24227910b00be071430f4445864a18fa212cd211a4a1094691443b809a0bec1e592d915ae154c7fa924e884b1984363857b16fa107e412880f0ce5106e363857b0bb64f6441082a19e5a041c15043df9a9a359469683650df90a8633082a0810b0074180826f001a02141ecc59107970d647cb40858bee1b6c6a286c708362b5a00ec3011a8a09bc2fb82fb003a402404283cb07be1b6c25a83d887bf0f7c1ac885d23050fb6026906087bf0bec04283cb003a40241808d4504de00341ef8e5d090d0f7e8048d451a46349c694843b09422b421ecc6c7090e2cd469584451a450f2e18082fb003a00346a2826f0d8e021469090091a8e35142bd8d4b08764f6441387c7095a40246a38d4b087635142bd83ca803b125413783011a8a)) (q (ReplayFast.packedGroup 6 0x89c20b8089060e04ec09f92fe812701bc030804d01ba036c0018227082e025c0498481019e09ec07c80d9045a049405382bb043231646f78de708f6347a053cc6d1cca39a472d81451a85024e0498e1a812f07b442582f105a9024e15d8dde80df018402680f90006162c0de80ce80c337b4030806f01f2236c06e80df01b20ab404980010b46002a049c359051501be06e81ed1bda036474282a905de0b52030cded03d6156c06e856501b603e406c81e503da01bc0308d851b1a360c6c5864108523a1404983b112fa0b52049c0f911b61f6a030c08501f2018445740858afe15e473240619bda07ac2ad80f903ca021404b806100b2024c6e9406180c2021204bc0f901da029c04b93431b95029e01980ed0c8216dc06c80dd01b601bc2b288db012e0a3c1b08dc8812f07ac2ad81e501270ec444282d4810b39941608e2a80df097c8eb8fd080c303b47b340238b06137a007c08b020900060078bbf00062f945c7802316ea160c258806117be000438487771eaa203c5eb917b0a65000600083fd059d01865c7802316ea160c01e8ba304ca08ec3bb8f55101e2f5c8cc917b1775008e5c7826103f211bc0118bdf16c200e49ac8ba2804707e45b0800117462f942c183fd16a62f4c02c8234801f0cbc8b1400197462f140078001177e008c14c8b61177607e45ba809317c9008e5f28023178a00ec0008bbf001e15dc5d1824d09922eec40e917b05fe1f1c08c83d080472f1401d80af001e2e8c0008bbf04d22e3c23792210ee6205c8f64001978a003c5d18001171e008c020826504762d843bc87c7010a2f4a011c0af00c1003e5e0800f174609141cd8703004636545ef80ab05322e8c0fa839b03ce0e745d68b61177607e41b28bff16ea000c92c8bbf030e2d4c188817313ad008e1cd839f004602bc0fc916905322ffc4548ba307360e740018bad016a2eea011c00f12062f12007c06f178a2e8c1cd81e703de0e741cf8bc1175a0ac45e690af22ee0aac1548be316c2174c2b180230afa0b1417c8bbb012e0c445df800f058a0e6c1cc830104c22e3c09185ab07162ae204bc2c507360e741cc8ab115660df41bf845880df029c037809717be2f045ba8003177e07d40f3925916a6061c0b989d1074602fc4e08ba305962f041cd82b92226278a05fc39b073e26e41bd89ce812f01bc14a81e703de2ffc14880be80df0a545e2839903f203341308291171e2d8418180970ef21d1485e81ad00dd033617f81f917460e6c1ce8bc116c22eec00182b9016b0d945df83111561029e14a85f7016a07e43e680a705fe2f045f2841b1775029e05a81f904c22f140538b8e816b17dc14a81e703de02d45ff8ded017f02bc007c1cd018a003c5ba40b580062dd45e08bbf016a2eec8bd829917ae47345f240b597822e8c1cd839d06ca0c4457d40ab978a10f45e940a78ea22d82049c4b90e4d02162bb8e8280c307e45ff405f80620c8202bc17324250156071845e803b33640778e54800700742e0805f0002018471d40018002015c0018055014e00c425c85810e5101860018055014e015c2bd80010d8e04aa02dc8db011226d200ec003014e015c02a91a30002015c02d86c700aa1984001801d00c238e203ac4b912190186001805500ae016c2bd9009092a029c01880010d8e049a02dc0570006029c02a91a300be399202bc05700b638f4001800100c2017c1ec80cd0125016e02f8e6880af000c05380550216017c18083c900ae4d6c0ba90130e3e0d5c3248d0080af15f4053800300aa042c0ba84af20250006717800300aa029c02d800103e21984018810b060201d40bd8eaf050a068c824813302ea1d5439a81b700ad01d60018055014e00040f8810d00b6021405a80010006015405381f10062042c142817500ea2152042c00100060bec055808480af0c3c02b40759e8a1d54187873500af01ec03a824900ae4ea46ec40018006029c02a805f000202fc8d18ec8817f402424a8003014e0154085857b01c22152000c05b0006029c02a805f050a04c42bd83f720121254018810b02ea215400085c70ea603bc36287e91d6a02fc76041319d8605d4077800080b7017c02d8e2c8157029c0ba800280b705fc05581ad0006029c02a805b01da05d473c85c1019633b202dc003014e05d400180550216029c0bf82850af600c418080010346038409840018062042c80483f7092a04c400087550f2e1cd493c8075061e015c9d4805a82ff38ac0bdc0a700aa468c001412782ea171a086d1a31d5d02ae03080ab0af6102402a8003014e00c40859009092a04cc070c75b02f502ae2e080aa817f4dfc8b28ebe81570a140558f9919d902ae2bd8003004a029e02a806100be000c0538ca7190e198405580bf18be0d9493e8797020e1fb43e388370cca323c804937f092a32748b2917d19260fdc65140bf80be01840538c8700060bec180810d02fe40240708495017e328a086c1ad036a202c61e40e18156015402f8061014e329c3308c87000616449bf83cb193a30f48f2902d22f902fe055805f00c2029c643800300aa042c17d83010c9230f401b81b5026605fc3a9937f07ee1fa464e9165192502ae02f8061014e321c653800305f60c0436d8ca103721b240bf8591079630f40ea8a5108823262053c06118ca0154030805f00060c0405581a50cc2) (ReplayFast.packedGroup 6 0xd1404e81a503a1027604e81cb0e32059c03384c4805701d40f9804b009a4d940154075868a01d4025830480eb005c03a834502b2058405340c18bc2115203ac631001f19ac03a81e70db6003c03a81e700c204ec07c8c6903b2432c06e819b0a0614942938f07201216246c28e5305d609c4295407583b2432c00780db03da030c09d819b002e105c71a81090182030c0d680751a76072c09e822d02360fbc11b83c1043e2c3203ace570b0201d20ecc00f01ba030c00b841722d20bd4973400f842a003a0cdc2150be104ee10a85f1042a19ac06188db0116048408290e700c2005c20b813b033607648148077012e16f472e416b8236012c044931b002e070c0e388f3082e05ac08640c78112031a0fac57707a107c604580e483df16049328f9f0f82151c79341e784a643aa0e6c3270d49071612f808900320cbc00541bd84be08cc8068e548373000c2c9418986aa4ec20bfc47d09e503ce38a842d022503462e880c880cb16c401b402d8a0206e40e2802d14e6019455080d1070e0dec50a8a7d0d6206f486540d1811226bc10488db153e2a342af8a97272e07da032c089135e082446d8a9f0712120c2ff87b90c3a202454b856901a100b604481b9038a06240458065070e08c401680d113aa2c847c4887481a302249cb86a4805b06e40c48065038a0e1c1188089005a05fc3dc880901a2212459a40d1870e08c446d936a80cb00b40dc81c5031203cc0e680d100c9073657c8af3071217fc30e40f3805a062404581c50372037c0799291146903ce032939708e603ca0bfc71103c20ea450140f381121a92032c17f01120844079939700ca0e2483585170d4903ce0e68389045603ca0e6d06b0c3a1444595417f91b60732079c8db01120e245018337039a4172068c8db08e64daa016c0d1005a02240c484730d490346068810e805b06e40688501038a0624108808b005a03cc0bf402d838a062401680f38c0203ca016c1b90a020624044821103de4cb43db8813005a417432381e70c4216c41e7824b011649a4204402d811206e40688501038a0624108808b042a00b4079860102fe07bc84581e683df0cbc74e890083cf084482e8623167e13944fe417f8e2a1a14216800b02260cbc3c440f38e2a03440dc85010116236c1d0808913e60cdc45185030d4a002c342842d03cd00b610a871501a214040c4808b11b60404060847315de4dac0f780dd0c72446422383eb01e605fc78c802c83df236c577939726d507ae0308104839b1804955418991b606e40448a01066e022c28080d103122144502850300161a140e68b4d085a1c540f3c6d5035649320e6c8db0c4e2cca0c4c8db0112281446d8af7272e062459941c5837214045578a6711b62b843888089138a07843dc880904120cdc0e681c515c5073604488db039a2b8456c840f0b620bca0e6c089272e15b20e2c56915a106f6251880c837303449b38aed011207ec9cb810f03722c7a0ddc5ff20a506e646d8b250c462c9c04489550416143c58c415d92be291c2388a4e800300040ae41b780020aba0d9c0012585052e000814a814b000405241b180020eba0d5c0010895069600083b88347000447b411d800204720cbc0010c2d043e000810e831700041ba4187800212320bfc001045101ae000806a82f700042fc413f800214da099c0010a5904c600084ec82570004446412980020f92093c00107c5049600083e082470004189411980020a92089c0010501043600081fc81e7000426740bfa21212149c340698002070c38c81c700d1018e1728129012d007e80f82f12112007c079822f24b2018c0b0834f002e1b841869341028e060405f82a281e70d3c34e40cf9156033a00fc01f069e002a071c20d0c460354079829c81b3050c08940cf818a23ac2d740cd9b160b0473240c98002090205fc001014a062a053c00104261e52021c685221100de053825f016a010c01b801901124e040e088db0779010e00080a70086097c00c8089016a0c746744037800202d405380370086097c00c8ce90112167c0644037816a097c0538019017e03642588171117e00dc6c58b49015706d429e82cc806f02fc05a88bf006e097c053801901b212c40b885750156033446480cf01c635e48ac810b22e1033e05a8ce9014e063c45f80bf04be00640c2852f0cda2d24348840b0cd102ae00080d90aea02fc05a88bf006e097c053801902e233a42f184b10112167c9c0810d1692033c0da812f0eaa3cf43f9877709d20b3429c84cd0156361a086d21f06c63ec46bc82651b81038e13282c30695036605a8d8f0856399a067c0b5117e02fc5a481b504be029c00c8ce90a5e05c4440825119fe1c1a066c0bf016a22fc01b825f014e00640b88531019a033c7338e59225e20f2067c2651baa178c6e640cd9b1e178c6c340bf814e097c05a8ce90a5e23d46a040b580061a72055c90b0355029e7e880ab014e09cc1338dd081573f4462b8c6b04d2029e001937a812f0c2c00183068127022c1fc805c80ef06249b5406f9ca6166471f406180c201bc0538227009a105c06d80f901be037406c80ed012e024c7168e2518ca37847868077232e388420184510a52388a053c27b1f3101de7158f0d0006383c139804d044e1204178840d1e9e1a2c34783f50a52388403b8e1e8127024c030804d0006)))) (q (q (ReplayFast.packedGroup 6 0x395c91986bd125d05762c1915f0ca5056e2d28397125d056672b8d851caa15fc08d8e4f0d8a056441f85ac82b3046c7278d851caa1b141fe8c690e5a385c3f683f71c7e459417e8e02823736140ad8e51023639540ac8e171cae12a43628369107e21043e3877b0ca631a40ae83fd1c690576020883082b3046c0ad8d851cae057c2f58c690066394472a84a902b238d208dc15d023624bc007815f00ba0224045810104a64b920aec15d02bf12fc33a415d82b639446c28e35094e05746c8825f0466006400f887682bb36143ea8d9082b7056c0ae815f1cae361400b920f1c6a010442385871b223e7c27f87410faa197438085a510c5057e907805c82bb022404592db0201056e8c48d851c6a01044238e551cae056660087c90ef61a8471241579b0a38d42248767176d054e2ca8597219904fe00c813f0506372c70b824d02930bfc70141459c6a07bc72b41419fbe07d209fc08b201504f605680c88277153487681f4824f1a7436986d1024e161c00b85d12682242421185e90bce0c640308ffd07f6248a094c27b01b104960b190ba824712c425586c9078d0476328936d08b9041621f84271c9903e669d8e171ca631a472b81451c9d03d61918a910a2e2aaa06dc479167902c68138156813f003c30d40978fe249da030c3fd0015013e2c48f07013e013a02ac00309b5013e03083fd254a028424a88db009e01542e8800b03560bf46f681210861015602a806107fa4a94050912511b6013c04b800b035602c41a293a88163022446d83a7024227fc06d92a8812f0d64186406180aa013c46d800f0c360ff410a810500c2048459090e702524a4c0a78017012e23cc1788187074e027e00184db1f8d015602783fd00aa45ac0a4818d00060ff40c680cb223a183c04f83a680ab162478380b100aa0ff4065814f012e18c40058fc70e9e0e9a058c04f013f172c16c4055a2d6489402a85c507fa03d4001886d0fba032c04f800f1fc61b9c0b480b11c4903d6186827f074d01562e782d9009f03d400b83f7009e141c8da805481eb0fdc2c493172782413437a81930a3e49a2079d24b003103ae32881410809036e7c59348801b198400640d584be172c1a0903d04ae00da05fc25f249600641aa800a813b227c46d8a4f0e1e036c091899f041613942738a4b149203ac508809d017e20cc41a88090f764eac0f0811d148102fe06a88db01b6048c4cf84e51496139c52480f3113e0274342832f149e1c3c32585b1249a02fc42880f51481035606a8123133e139452588db149e188431181d281eb1c749d140f38d0a17241ea924d0c3606e204ec605013903ae1ac80da81ab036c07588db149e257c23c8123133e1394525868509ce292410580db065e1c3c44f807301e6291c07c86231f0a0354520874d0a7e1c7441985f50c9602fc2d8924c81e7048c4cf807311b6293c23c84e514961a142738a490416227c99192f9146e11f424280f5149a28cc196863901e62942091c35b01b5047638e85f50d0a140c05f924d03ae06ac3b8410988d64e8205fc503035e02fc24283b709dd036e0df80db2496290206dc8db149e036c525810925c6138c524410991b6293c508924b1482036c525811d024628dc33f83310ff61ed43d8879b0f1e42c40ee81088247236c527924b1482036c525808912be058417481532122138c2818a490d3a177c0a488ee823b236c527924b1482036c5258a110112291c091811d146d048e46d8a4f148e188c4af8479041e056c33f83310ff60cac07c87b504d64afa08ec1610d0e236c52786231482036c52583910112257c38792d705d2294451d82e70d4e1ee43d887e30ede1354928410985a628ca081c32f0d3903e64af8a4f0e22291c0ae847e81d70d64508409b8bfe026a06ec21b06be1c6c9e740db82c602244af829b07ba036c7c48a4681b711e4106871101aa188c92881ff109e1f843f285b10f760a748dd832f0d961a6452840d9a4b2002a061c57504e2137a060c03d0e12467c3bb8547101e45f205ece5304e631a2056c6ed0df604fc99840a78bda044a04ec467126501d68a68d8c802b346c6a182c11a65003e00784db06b2003e007801501b20564007c075001e00ae2e581aa801f00ac0a1807505fa053c0018015013a003c38b8b730cb2069c3168120813b1d84179400f800600ac03a800f002a0bf497383bd015a069a03ac02b0286053c00180150d220adc179402b805601d4261843280eb00ac00a80030c22172c38b809703aa16f400780170d7a06b432c81a916e618b417b82ab014e070405e402b812e00540ea85bd0006003c35e81ad005606ac05382d9023e0ef401b81c10636495414f402b812e00540ea85bd0006003c35e81ad0d220ef40534015801e00ac03a8015009e012c0268097061a409402e880c80eb00ac0078075013a025c06085270392030c0ce8717001e4adc8b986d70866049409181b70331030e04e80970182149c03a8003065e00ac007904b0186140c04b928f1bda06641de8f4902be040a060c09d012e01d4001802b001e1b6c06080c389ea18dc0cc40c18e2e46d407540a79b0a34ec1da8e56813b01d400780c080eb01d40a1815880eb00ac0078097061a403436d92b710da072486580750e2a047203ac30d201a1b6c00781f3034900ae007801700ea07b40f281f30056) (q (ReplayFast.packedGroup 6 0x236c4fc89d320aa278c0cf81b301f2027408089c100de27ec46d89f913a641544f1819f135a071410e85ff0c363a8c000808b000636ca080c21d01d503e610e806f13f6236c4fc89c101d603b61c682050a3617fc0dd86e3208103ae46d85f113fd038603789fb11b627e4063c5ff1381030e0f58100815701bc4fd80a58712270203cc6850a8101be007806f1f82279c037808b013a236c44189c1070e02942fb863700f24af40b7406f91b60cfc05589e3001e027435888830aba1054037805d0a0627042a593b113cd02ae00780ab110602f608786a481570274441842d014a27041c084151382236c4fc850304ba3e1c4a840a59106157204cc06f00b901fe8da833480c31a742e8806080f725ec23c8b0480af096402b406f800a01bc076807b11b6005c2c6861b236e4bcc8ef8651001e179408c809d01960b641de844f088e406c05982bd19a2330c66b8cbf19b600dc8d287d70d6501ee3de80170b1a46dc2f2869d07fa174409e407993f227c430e89e680df01bc46d80050ca2017c4b182d905be04741fb803680df236c02f858d0c32159c32891df25e618dc00282d9088e060c08e901b051a1e4c1fb83f903ca1a748db82bd051e08fc03f405f8b1a186c045810104a63c1a02cc5770275015e01b896480a31384489401b824e186a008d0b70b4e118a006c655001900263168008801b0b640024009a1be49141a484050bce096c46784891121001672b80051a7612c40068d850b06014471a805700b2017c6348117048605d4012874b1cf2404c0d68e0300121d3c2d08011003647043b0405f80b2097c00c808902e2015c0288e35001a36142c180051a7612c438381ad019601740ab405980a238d40028d3b001a199c6c24057800a00341864051800a0034186805118d2015c7124051801a001402883fd04fa0dc2028c00d1b0a160c0028d3b007a01447018e2500ae31a41fe818f003205c40c283710bc6048c7b78e4f1216394202bc0051a7600346c284b102ea00bc729804f0156334a028c00d1b0a160c0028d3b0962042c07080051a7600346c284b110aa48c41d68c68805f05d425880c2801b00340288e34801b38940028d3b005e00346e580031c2e05dc0918e51000600149bf812901f101460028d3b005e31a401880031c2e05dc258858124e61c1c81b80570f92002439e80791c4a1b1c0da81bd19a500be0068dcb000a34ec0018e1702ee12c413c802f1c6a21dc2c087070cca40dc18787c90e5e38941c58338805f003491d8dca801b001469d80031c2e05dc2588245001a31a4017803f1c6a0ff472980370b3638940918e5126fe0554727402f801a31a4122802f24b200da017c0051a76000c70b81771c4a048c728800d18d212c4017812f22fe06d47278cd326fe38d40a28e53093a39fc72a402f800a34ec0068c690eaa3cf440b87c50cca1acc71a83fd1ca500360028d3b0006385c0bb84b100b2099c712800d0f4220fc19e83690716017a006c0051a7600c40018e1702ee1cec03c4005801a31a40528e5300de00bc2c883011c2e02f40bc8e57000a395402882ff1c4a380c3638661096620fc39d807b01da039404c40a580de00bc2c8830100a2013c04cc3db1cae001472a8e250d8e01bc17f800d18d2385c0bc802f09821b6c4ae86f70872269a017c0051caa395c2bd800d18d201bc71a884724e61f144079159029100360068e531cae001472a857300de014411382ff1c4a380c36386610ce620dc41f88391e5a1f1c40b802f03e2334c8b68de50132006409c818102fa02941eb409984be47240ae402f9cae0034729800500de38d44238221027e031c224400d80de022c1fe8e5701ca0bfc71a8cd3001a380a002c06f1cae00bc1808e1727ae097c13d82871b9631a40bc82ff1c060c4419d879d0f42041c39d8005077500be72b806f1c4a163c2fb8e530aea0bfc0018e031c2e19841268dcb0222334c1d2923504be31a42048179005e093c90780eb1ca20ecc72385a90952150c772809903d21c9441c87cb0a8a01ec40b84110a1a14ec0ff411181ca27a446d82db081101be0ad8111241e39442fb804502b2046c6c28e530af22f4472b815f21d612fc72781530cbe46740f48c6907f201ba0afc15b0222395c9078e510bee01140ac811b1b0a394c2bc8bd102a636146698039008a056411d8e5282a71ddc3b9880f102e3c9428685b90d861afc0a9415d87f238fa088c0451cae39540ac811b1b0a389486986c7052e04420adc11b1c6a36140228d9102b3097c153852f09f5046e423811b1ca212a472b411b82b2393c022811b09f612546c2920f00264f242aa9007097a13ac0ad81cb02d6032a0adce471caa334c18f91c701321c120acc49b1cad046e08d836718d1046e0228e531b0a395c2548e51241e39542528e250a8e056436384b2808b046c72780450932125c0ad8e34808b046c7278d85008a385c72b865f0b06057433b8c69107e0ff43e38c011c69056e8c48e50808b38946c280451ca2395c2c1811b1c9e197c2f58c690cee05666c28583006620fc42087c70ef649cc11e8e35241e434a022cd8502b238d4281811b1c9e395c32f815b1c2e057433e8c6905ae0f04022808b255d056e2f5811b02b2395c71a8e4f1b0a31a493987c5101e127c71241598236393c6c2815907fa31a4019815b0486) (ReplayFast.packedGroup 6 0x31b2027c7eb0023095403380108037001404582d907f6013c00d805b07fa1122027c01700ba4cc200dc01b01160b641fd80170032020c03f401b809e0cbc00d404f811602041fd82d9002e013c02f808b05b20fec02d801707fa1724224805d0c31006e04582d907f6016c1fe83670102005c027801b00bf46ac19a401b99ca006c0b2405b8116001402d808d023e017c03d8063066203cc1f84063800a022c02d808d023e017c03d82d907f644640318247002e01c42d882750efe1e64858836700d6367c0b180f70c9901ae59b8479130d018e578847912f1017e002808b00b60b641fd9119045e422202dc5d10031009e02d80272559016e02d8a1b0426050c0138a9f09c6466c552405b80b62a9401384e3153d016e02d80d31559016e0b1805b12d63e244a0806314d9013e0a181de804f013c556870b00b625ac10780291526047c0478027016e026c031880314361e2c408805f058e44143678295155247d453f40638a36029202fd03124fd013e027805b0a4e047c02f8715002e492c4da842d00c64df202fca1b0a06017c543405b80b64d9c543405b8a2a016c552832f0112005c549802710a24ab430292a880b7139402d405f8a9629b202ec5530ac6179c096404580ba010e021808b11b6017c2044043925e32cc2c3808b0b860344379818a8053010c4e4802925a5010e0148ae50d9a138c570402980861a1401492d71391010e01489c915d6010c281851b0a2614240628ae101c62ba2021c043005227240b1808901ba3e2456584d90d3e41aa021c0291392010c197806b06a62b2a021c029008a2722014c6850052010c2e8807901e6010c2e880290d0a01e4036800a80f305c403c85d114da170c2e4801715960cdc035850300fa022c0058ad50356145c3b88aea80fb29b40b8897700e600640078aeb032e415a03cc5d10dd21bb400c80c8808701f40024029818a01e4575809d159600a455b83330a3601aa014c07915d6031404e8acb21661ee43d7816d0052010c051402980f22bac062809d159642cc3d887a50f721d9457091af0051028e7a1817f15d10276342871d259901e6062807903122b2a03cc71509ce2b8403c859d15d20cbc285806a80db0d7405f8a6c80c71a14406924d015a044a014c0c515d614745658203157e00a4031836a80d701ac57284e5139202241de885080d70e84342809d15c2139c4e4808921e21a7c7bc806b00d9027600b885100fa1724084812080fb0ef4045840707d20482035c50509b21ac4035406d8742215c55f800f06fe2baa035c35b101a1c5409386d880d3177457185fd15a1013e00b8556804f013c00790270a2e01a4027850301ea0684354802711b62ab2013c63d004e037c4db402792da05c454488c5090a43bc342802725f2036454d406981ea02c4027850303420854901404f89f2140c28c88d711861abc027939911b6265c03486af09ca285c242854109fa478c37d854f015101a650d85f7132e255c05c8fbf032a284c506806909ca285a034c485057e0fa48a180fa809f1464044895708ea0012022c14304261b02006c14f11b6005c0e581c3038e012c00680030d2601a4055807d06f2028c0278045056a003c30d853480d300340e381c302860d6406b8069022a0d14027806d080101a61ac81c70262070c0a180d7002e03f2006c8db0096050c00b81cb0386071c2e6841501c215442ad8893001a01ac0988069038e070c00b809d040d01ae0f98115068a052c036806b040d003634181cb0386071c02580ab00fa07cc1f98e19001901f600b81c700f903861ac88db002e072c0e181c7009603fc34280ab01c201f607c807c81c34a7c01b80e08157005c055813281ff071c0e1814306b203fc0d1803703ed03fe94e81c703860d6400b84d1021a4a7c17040fd80d203b207cc13100d103b6200804f080d03ae29c8004810f021c9e240e383420492070c11f0009037e0a1830881b311a407140ab83c602aa06bc32502f5031e00180d8815b193c05640af8e220782055c1f3036102960a8884903b60804401409d80d61c6204dc70b19f901be06f808b07d241ec326840124d203f2000c8db13f201bc4fd800113ce18a4052809d224e4eb485989510f6e204c04589c10c3614042ff809b135a1b8c32285b108123f1c6ee40a580de27ec00089e7014a031c05582950002279c03789fb11b627e4837909120d61ecc4a889ff0f16085406f80d7015e27042ff82c6818f01bc4fd88db13f2031c00089e700de27ec052806f13f6144c4f9850301c202bc4ae40e18002279c83787b30f1602ac14a82c7138102ae03789fb110602ac075821501c2140c1f38513034227cc0e7814d0726035a070c0eb042a0384055800113ce236c4fc8457263a27c2075c00113ce01bc4fd88db13f2254407580a5212103ae055806f13f6144c4f9850312b9035e04580fe8157236c4fc806f13f6031c000862913ce236c4fc80d713e227fc31180ab2655035e05780010c52279c03789fb11b627e480d89d313820e24168848313c61ecc408911b23ea27da000c9c100de27ec46d89f90002254484c90310139000603789fb11b627e44e0821d000203ac07682170139000676d8101135a01bc4fd88db13f227044e9885320aa20b44f1878f000227c406b8f8106522762000c0f9013a04044e0806f13f6))) (q (q (ReplayFast.packedGroup 6 0x31a00cc009125e1a42007c00f00320012009c0130c02000200cc8db004d004e46d8a08801b13c46994007800e31b40098e3b001a0fe4722400d800a003429c8e60801b001c63680131c760ff47328599001a363400c801b1c3642fc01c806519b1006e0038c6d002638ec1fe8e650b3200346c680190a5e01b412f869109b9004e734800d1b1a01040038c6d003212b40098dd30036386c29785eb04be39942cd81408037236c0098dd3095a00346c68041000e006c6364013895a236c0068d8d0032001c636823900e63642006c019000e31b40338cd9008638ec01d8e6900261604006401b80b20152009c00718da010c0108e3a801b49943e2880f0045001e00380470036040a003c00d19b2004c00d8d8d010a01c49bb8e65003a3d7c3bc8745000e001200ec691001b004c00d807126ee006400e806b001a03a200ec01900da0182009c01b0032004c036869c802733640098e6108820012009c04d003601c49bb80191cd2006c260831f003a004c72d849b0bde00a200dc01b009a00642c49051000a3984220810500d2336200dc01b1c76006400f8495004a019c6c6802f0056386a017c01900da0092006c00d0096019c8988dec804b006c71d8035003e12541e687c90ef633640128e1b0006363473482cd1c59009600d8e3b003e12540128d8d005709b41e94025803638ec01a801f092a0f343e2880f1cd200642c08023a2b20bfc705401f803638ec00f8021895a39a200dc0190b1241440758e608033006c0018d8d0042124c7348e3b003231b46a1934d009a008c66c802b0cca1f243ae934d06e602cc9de40238036008c73280031b1a00646368d43004238ec734866704c6374c0c88175004a39e40d68e0b224a1d3a011cd43004238ec0118d8d003231b425786b68047000c00d40218036000c7348d8d003231b46a18021005e3992010cd43003231b40ba88db004239846a1801b1cd222842d8832f003231b4018876b1ba612c413f80490bc6396c00984bb05be0242010c8db1a86006c73488a1003231b425b80230ed6001412f8dd300b60d14027401b803206346a18c6d1c3605cc030804d000100666a1801b00320084732803707f239142cc803f1c3600f40218d8c807f006c6a180190042097c18a8044806f350c00d8e3b095e00fa010c289050e0ff470d8d8d00de38ea00dc8db0036350c0108e3b095e00dc05a84d6806f023401081711a8601d4028803700ee000c6c640779c7612bc3568e0b1f3a0ffa03ac8db00361a72039c01b0ac101be46d867100a900f601e90be80ab006c732403f9a8600fc00c825f00aa386c6a88d8d04f20a1c6e980591cc9015600c825f07920c5426b405191b6006a026ce3b009a363402a8d4300e60144037912c80e736349a68e6880df01440d6803280ab39a471d804d1b1a49cc3e4877b0ca6386c0368448809b38ec2248465009a0152036c00d0065018e46d8062801301b434e924d001245ca02fc147010d009e02f802680db002c15b402d805a00ca013c0db004d002e005800909b5002e46d800900da006c005406d80121a72035c0751c750046008928a80d30044283406780220392032c0110e81018e00883bc80bf00441a6405d80221caa02dc01105b1015e008886c80ab0044957405380224a3a00bc0170add00ce00880ca805300444b3402793160046008821500650046029835900a6002400b855d26ce19ac0138055019e014c1a28003001200140458057006e4ddc20e8d1100221b1c014864108da033456e40578116439c976801700a61a5434986b50ad6029c1bb405580a60d14001808b06a23444076403380a60024002808b0065009e00288db004e11cc46d800501124aa4037936880a7145404585d10526015428a40339642439c061812b0241001e01980ef000e08d2028c585004900861ad80210c2a0632010c0530d3a0ff42ef802080234464008404986b61a741fe91890319011e0018e1a808b36347348e650182350a014c8db005229641c38b2880870ff405a402b922e05d40234007800e02ea004c8db000a011402180030ca2002416c91b7023a039c23083f701260af41474009800a00ac004402d801e24ba004c8db013e010c02280cb005a1634001801700b6015c02880930092116c31a80090382048202bc62d0c56048402b887303810146021804500061634065805b00a242ac32c80370e2e02e404b8ccc80b71db41de4051878600b602d8051008a2dcc3fe840508c201142c6812123c200b202dc05116e60064022858d237a478404a40518086011432882e2805b000c0e0401f805a0014269802d000a01443168135003d00b600f808b06b20184159401f951a00b402d80892496261458c820d00ce1c4c122801f026e16c402e401f8662007c581405b800200640168a8d00be2c6419b80631632413c3dc874d18c6000c629805b130a02640328c6d01e20b0c568405b91b6010c02d8b3280cb0264269834700a1018e49280bc80bf2a349b3871d00c6172c0e68d1301320352016ca8d00be00040398985005a4d9c58c402d951a017c0008073130a236c599802d00e202bc3db881300d2019418b807716423e243524069951a017c0008073130a00b41648071216e2c84209405f80e2017a033c089006e172c031c4d30009017e1ad831880bb0d6c34e405b80d2) (ReplayFast.packedGroup 2 0x5d40094017800e002c00482c1001a004a005c00300161a44019801d0006002c3488ded0142007c109805f002d007e001800b1bda1a440508010803b000c0a1801b003a00b40e0401d8286017400c401b80061a4402e8dec8007006400d80030016015c458401b865e006c34e4019803202d400c801b8ba2)) (q (ReplayFast.packedGroup 1 0xc00c8ded00a6012c00a800b000e003c3018001001a05d41608c52801f000c00c8ded01420044009800f0035004e003800b0012000c00a801718a6) (ReplayFast.packedGroup 0 0xa018c004892f0032000c6f680a10022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24247 : (runProg 6 (evenMask 217) (s24247,get4 s24247 0) p24247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h48 h86 h88 h90 h94 h100 h102 h104 h108 h112 h122 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s24247 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),Z5039,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z6490 u122 122),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2769,(R (R Z7491 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u100 Z176 100),Z4080,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1006,(R Z5259 u102 102),Z1006,Z1006⟩,⟨Z2107,(R Z6829 u94 94),Z2107,Z2107⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7611 u122 122),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4482,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1328 90),Z5607,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2347,(R Z7000 u122 122),Z2347,Z2347⟩,⟨(R u127 Z3260 127),(R Z7852 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z602,Z4856,Z602,Z602⟩,⟨Z1508,Z6140,Z1508,Z1508⟩,⟨(R u49 Z2549 49),(R (R Z7206 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5075 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1922 u102 102),Z6668,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2806,(R (R (R Z7513 u24 24) u88 88) u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z226 65),(R Z4156 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1048,Z5297,Z1048,Z1048⟩,⟨Z2144,Z6879,Z2144,Z2144⟩,⟨(R u124 (R (R Z3123 u108 108) u122 122) 124),(R Z7669 u104 104),(R u124 (R (R Z3123 u108 108) u122 122) 124),(R u124 (R (R Z3123 u108 108) u122 122) 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4552,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,Z5729,Z1381,Z1381⟩,⟨Z2380,Z7069,Z2380,Z2380⟩,Z3317⟩,⟨⟨(R u79 Z648 79),Z4913,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1606,Z6236,Z1606,Z1606⟩,⟨(R u113 Z2622 113),Z7248,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3849,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z905 90),(R Z5139 u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1939,Z6733,Z1939,Z1939⟩,⟨Z2871,(R (R Z7535 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z275,(R Z4272 u86 86),Z275,Z275⟩,⟨Z1094,(R Z5362 u86 86),Z1094,Z1094⟩,⟨Z2180,(R Z6921 u94 94),Z2180,Z2180⟩,⟨Z3184,(R (R Z7714 u94 94) u104 104),Z3184,Z3184⟩⟩,⟨⟨Z496,Z4676,Z496,Z496⟩,⟨(R u90 Z1422 90),Z5820,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2510 49),(R (R Z7092 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3375⟩,⟨⟨Z695,(R (R Z4943 u86 86) u102 102),Z695,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2679 100),(R (R Z7307 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3990,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z972,(R Z5197 u86 86),Z972,Z972⟩,⟨(R Z2027 u104 104),(R Z6792 u122 122),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),(R (R Z7562 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4338,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),(R Z5400 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2240 u108 108),(R Z6971 u94 94),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3234 63),Z7757,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4768 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u124 Z1440 124),(R (R Z6046 u24 24) u88 88),(R u124 Z1440 124),(R u124 Z1440 124)⟩,⟨(R u113 Z2533 113),(R Z7136 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3451⟩,⟨⟨(R u79 Z742 79),Z4991,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1786 u36 36),(R (R Z6392 u24 24) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z764 15),Z5055,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z6545,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨Z2776,(R (R Z7498 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u100 Z185 100),Z4096,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1016,Z5267,Z1016,Z1016⟩,⟨Z2116,Z6840,Z2116,Z2116⟩,⟨(R u127 Z3056 127),(R (R Z7617 u104 104) u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z406,Z4502,Z406,Z406⟩,⟨(R (R u90 Z1338 90) u122 122),Z5660,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u48 Z2351 48),(R Z7009 u104 104),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z613 u108 108),(R Z4873 u102 102),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1515,(R Z6168 u122 122),Z1515,Z1515⟩,⟨(R u113 Z2570 113),(R (R Z7211 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5081 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1927,(R Z6712 u122 122),Z1927,Z1927⟩,⟨(R u127 Z2834 127),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4186,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1070 u86 86),Z5304,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 Z2148 44),Z6886,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3140 63),(R Z7688 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,(R Z4600 u102 102),Z459,Z459⟩,⟨Z1390,Z5751,Z1390,Z1390⟩,⟨(R (R Z2395 u102 102) u112 112),Z7076,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3325⟩,⟨⟨(R u79 Z659 79),(R Z4921 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),Z6264,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),(R Z7256 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z925,(R Z5158 u102 102),Z925,Z925⟩,⟨Z1943,Z6738,Z1943,Z1943⟩,⟨(R Z2883 u24 24),(R (R Z7542 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4288 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1129,(R Z5367 u86 86),Z1129,Z1129⟩,⟨(R (R Z2186 u108 108) u122 122),Z6940,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3196,(R Z7730 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u90 Z501 90),Z4698,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1426,Z5840,Z1426,Z1426⟩,⟨(R u49 Z2518 49),Z7099,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3392⟩,⟨⟨Z712,(R Z4949 u86 86),Z712,Z712⟩,⟨Z1712,(R (R Z6366 u24 24) u88 88),Z1712,Z1712⟩,⟨(R u124 (R u100 Z2687 100) 124),(R (R Z7312 u24 24) u88 88),(R u124 (R u100 Z2687 100) 124),(R u124 (R u100 Z2687 100) 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4008,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z979,(R Z5202 u86 86),Z979,Z979⟩,⟨Z2033,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2033,Z2033⟩,⟨(R u113 Z2955 113),(R (R (R Z7566 u24 24) u88 88) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4366,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1248,(R Z5409 u86 86),Z1248,Z1248⟩,⟨(R (R u44 (R Z2266 u36 36) 44) u60 60),Z6980,(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R u44 (R Z2266 u36 36) 44) u60 60)⟩,⟨(R u127 Z3248 127),Z7766,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4778,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1465,(R Z6076 u104 104),Z1465,Z1465⟩,⟨(R u113 Z2537 113),Z7159,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3460⟩,⟨⟨(R u79 Z746 79),Z5005,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1796 100),(R Z6408 u94 94),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2733 113),(R (R Z7407 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z5064 u102 102),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1894,Z6580,Z1894,Z1894⟩,⟨Z2781,(R (R Z7502 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨Z194,Z4110,Z194,Z194⟩,⟨(R Z1021 u88 88),(R Z5280 u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2134,(R Z6847 u122 122),Z2134,Z2134⟩,⟨(R u127 Z3063 127),(R Z7629 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4524,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,Z5692,Z1343,Z1343⟩,⟨(R u48 Z2359 48),(R Z7020 u104 104),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z617 u108 108),Z4882,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6184,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2577 113),Z7219,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z876,(R Z5087 u86 86),Z876,Z876⟩,⟨Z1931,Z6719,Z1931,Z1931⟩,⟨(R u127 Z2846 127),(R (R Z7522 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z249,Z4228,Z249,Z249⟩,⟨Z1075,(R Z5340 u86 86),Z1075,Z1075⟩,⟨(R u44 Z2152 44),(R Z6894 u104 104),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3154 127),(R (R Z7696 u94 94) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4628,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1399,(R Z5797 u102 102),Z1399,Z1399⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z7083 u24 24) u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3335⟩,⟨⟨Z679,Z4931,Z679,Z679⟩,⟨(R Z1655 u94 94),Z6302,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2647,Z7266,Z2647,Z2647⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z960,(R Z5164 u102 102),Z960,Z960⟩,⟨Z1978,(R Z6747 u122 122),Z1978,Z1978⟩,⟨(R Z2906 u104 104),(R (R (R Z7548 u24 24) u88 88) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z300,(R Z4302 u86 86),Z300,Z300⟩,⟨(R Z1153 u24 24),(R (R Z5383 u86 86) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2192 44),(R (R Z6951 u24 24) u88 88),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3211,(R Z7740 u122 122),Z3211,Z3211⟩⟩,⟨⟨(R u90 Z505 90),(R Z4742 u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1431 90),Z5970,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2525 113),(R Z7118 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3403⟩,⟨⟨(R Z720 u94 94),Z4955,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1736 u36 36),(R (R (R Z6373 u24 24) u88 88) u104 104),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u124 (R u100 Z2693 100) 124),(R (R Z7317 u24 24) u88 88),(R u124 (R u100 Z2693 100) 124),(R u124 (R u100 Z2693 100) 124)⟩,Z3651⟩⟩,⟨⟨⟨Z141,Z4038,Z141,Z141⟩,⟨Z986,(R Z5213 u102 102),Z986,Z986⟩,⟨Z2040,(R Z6807 u94 94),Z2040,Z2040⟩,⟨(R Z2986 u60 60),(R Z7582 u94 94),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R Z376 u24 24),Z4438,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u90 Z1264 90),(R Z5478 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2317 u47 47),(R Z6984 u94 94),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3252 127),(R Z7799 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z565,(R (R Z4790 u86 86) u102 102),Z565,Z565⟩,⟨(R Z1494 u94 94),Z6104,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2541,(R Z7177 u94 94),Z2541,Z2541⟩,Z3488⟩,⟨⟨(R u79 Z750 79),(R Z5021 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1800 100),(R Z6424 u104 104),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2744 113),(R Z7423 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z789 79),Z5068,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1917,(R Z6628 u122 122),Z1917,Z1917⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z7509 u24 24) u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z201 1),Z4142,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1026,Z5289,Z1026,Z1026⟩,⟨(R u44 Z2138 44),(R Z6867 u104 104),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 (R Z3119 u122 122) 124),Z7648,(R u124 (R Z3119 u122 122) 124),(R u124 (R Z3119 u122 122) 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4536,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,(R Z5718 u102 102),Z1366,Z1366⟩,⟨(R u48 Z2363 48),(R Z7036 u122 122),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z634 15),(R Z4905 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6208 u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),Z7228,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3843,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z887,Z5127,Z887,Z887⟩,⟨Z1935,(R Z6724 u104 104),Z1935,Z1935⟩,⟨(R u127 Z2852 127),(R (R Z7528 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z267,(R Z4254 u86 86),Z267,Z267⟩,⟨Z1084,(R Z5352 u86 86),Z1084,Z1084⟩,⟨Z2156,(R Z6906 u94 94),Z2156,Z2156⟩,⟨(R u127 Z3165 127),(R (R Z7704 u94 94) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4652,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1417 u26 26) u60 60),(R Z5806 u102 102),(R (R Z1417 u26 26) u60 60),(R (R Z1417 u26 26) u60 60)⟩,⟨(R u48 (R u44 Z2465 44) 48),(R (R Z7087 u24 24) u88 88),(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,Z3355⟩,⟨⟨Z690,(R Z4937 u86 86),Z690,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6328,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2671 u36 36) u60 60),(R Z7291 u122 122),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3976,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z966,Z5191,Z966,Z966⟩,⟨(R Z2001 u47 47),(R (R Z6779 u24 24) u88 88),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7554 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z328 79),Z4322,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1174,(R Z5390 u86 86),Z1174,Z1174⟩,⟨Z2230,(R (R Z6957 u24 24) u88 88),Z2230,Z2230⟩,⟨(R (R Z3226 u94 94) u122 122),Z7746,(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4752 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u124 (R u90 Z1435 90) 124),Z5992,(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨(R u113 Z2529 113),Z7131,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3417⟩,⟨⟨(R u15 Z728 15),(R Z4982 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1754 100),(R (R Z6380 u24 24) u88 88),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2706 49),(R Z7343 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3671⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4062,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z999,Z5246,Z999,Z999⟩,⟨(R u48 Z2050 48),Z6816,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2990 u26 26),(R Z7590 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z380,Z4466,Z380,Z380⟩,⟨Z1287,Z5493,Z1287,Z1287⟩,⟨Z2342,(R Z6994 u104 104),Z2342,Z2342⟩,⟨(R u127 Z3256 127),Z7813,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4804 u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1499,Z6118,Z1499,Z1499⟩,⟨(R u49 Z2545 49),(R (R Z7202 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3495⟩,⟨⟨(R u79 Z754 79),(R Z5026 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1848 100),(R Z6450 u94 94),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2755,Z7445,Z2755,Z2755⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z761 15),Z5041,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6492 u122 122),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2773,(R (R (R Z7494 u24 24) u88 88) u104 104),Z2773,Z2773⟩⟩,⟨⟨(R u100 Z177 100),(R Z4086 u102 102),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1010,Z5261,Z1010,Z1010⟩,⟨Z2108,(R Z6833 u94 94),Z2108,Z2108⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7612 u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4488,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R u90 Z1335 90) u94 94),(R Z5618 u102 102),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2348,Z7001,Z2348,Z2348⟩,(R u127 Z3261 127)⟩,⟨⟨Z605,(R Z4868 u102 102),Z605,Z605⟩,⟨Z1509,(R Z6144 u104 104),Z1509,Z1509⟩,⟨(R u49 Z2550 49),(R (R Z7207 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5077 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,(R Z6669 u122 122),Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4158,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1063,Z5298,Z1063,Z1063⟩,⟨Z2145,Z6881,Z2145,Z2145⟩,⟨Z3124,(R Z7671 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),(R Z4592 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,Z5732,Z1382,Z1382⟩,⟨Z2381,Z7072,Z2381,Z2381⟩,Z3318⟩,⟨⟨(R u79 Z656 79),Z4914,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1618,(R (R Z6238 u24 24) u88 88),Z1618,Z1618⟩,⟨(R u113 Z2623 113),Z7251,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z913 u86 86),Z5145,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1940,(R (R Z6734 u24 24) u88 88),Z1940,Z1940⟩,⟨Z2873,(R (R Z7536 u24 24) u88 88),Z2873,Z2873⟩⟩,⟨⟨Z284,(R (R Z4278 u86 86) u102 102),Z284,Z284⟩,⟨Z1095,(R (R Z5364 u86 86) u102 102),Z1095,Z1095⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z6932 u24 24) u88 88),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3189,(R (R Z7716 u94 94) u104 104),Z3189,Z3189⟩⟩,⟨⟨(R u90 Z497 90),Z4682,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1423 90),Z5822,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2511 49),(R (R Z7093 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3376⟩,⟨⟨Z702,(R Z4944 u86 86),Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 (R u100 Z2681 100) 124),(R (R Z7308 u24 24) u88 88),(R u124 (R u100 Z2681 100) 124),(R u124 (R u100 Z2681 100) 124)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4000,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z973,(R (R Z5199 u86 86) u102 102),Z973,Z973⟩,⟨(R Z2028 u104 104),(R (R Z6794 u24 24) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2932 49),(R (R (R Z7563 u24 24) u88 88) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4344,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1181,(R Z5402 u86 86),Z1181,Z1181⟩,⟨(R u48 (R u44 Z2243 44) 48),Z6972,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨(R u63 Z3238 63),(R Z7758 u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4775 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1447,(R (R Z6048 u24 24) u88 88),Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z7148,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3452⟩,⟨⟨(R u79 Z743 79),(R Z4993 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1787 u36 36),(R (R Z6394 u24 24) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2727 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z5057 u86 86),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1871,Z6548,Z1871,Z1871⟩,⟨Z2777,(R (R Z7499 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u100 Z186 100),Z4098,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1017 u88 88),(R Z5277 u102 102),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2130,Z6842,Z2130,Z2130⟩,⟨(R u127 Z3057 127),Z7621,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4518 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5662,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u48 Z2352 48),Z7010,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R Z614 u108 108),(R Z4875 u102 102),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1516,Z6172,Z1516,Z1516⟩,⟨(R u113 Z2571 113),(R (R Z7212 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5082 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1928,Z6713,Z1928,Z1928⟩,⟨(R u127 Z2837 127),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4190 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1071 u86 86),Z5306,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 Z2149 44),(R (R Z6887 u24 24) u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3151 127),(R (R Z7690 u94 94) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4612 u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1392,(R Z5789 u102 102),Z1392,Z1392⟩,⟨(R (R Z2396 u102 102) u112 112),Z7078,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3326⟩,⟨⟨(R u79 Z660 79),Z4926,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),Z6272,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2635 113),Z7257,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,(R Z5159 u102 102),Z926,Z926⟩,⟨Z1944,Z6742,Z1944,Z1944⟩,⟨(R Z2884 u24 24),(R (R Z7543 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4290 u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1141,(R Z5370 u86 86),Z1141,Z1141⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z6947 u24 24) u88 88),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3197,Z7733,Z3197,Z3197⟩⟩,⟨⟨(R u90 Z502 90),Z4706,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u124 Z1427 124),Z5842,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u49 Z2520 49),(R Z7100 u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3395⟩,⟨⟨Z715,(R Z4951 u86 86),Z715,Z715⟩,⟨(R Z1733 u36 36),(R (R Z6368 u24 24) u88 88),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u124 (R u100 Z2690 100) 124),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u124 (R u100 Z2690 100) 124),(R u124 (R u100 Z2690 100) 124)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z980,(R Z5203 u86 86),Z980,Z980⟩,⟨Z2034,(R (R Z6803 u24 24) u88 88),Z2034,Z2034⟩,⟨(R u113 Z2956 113),(R Z7567 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z349,Z4426,Z349,Z349⟩,⟨(R Z1259 u26 26),(R Z5416 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2295,(R Z6981 u122 122),Z2295,Z2295⟩,⟨(R u127 Z3249 127),(R Z7767 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4781,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1470,Z6080,Z1470,Z1470⟩,⟨(R u113 Z2538 113),Z7161,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3462⟩,⟨⟨(R u79 Z747 79),Z5006,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1797 100),Z6412,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2738 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z785 79),Z5065,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1896,(R Z6600 u122 122),Z1896,Z1896⟩,⟨Z2790,(R (R Z7503 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z195 1),Z4112,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1022 u88 88),(R Z5282 u102 102),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2135,Z6854,Z2135,Z2135⟩,⟨(R u124 Z3106 124),Z7630,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z429,Z4528,Z429,Z429⟩,⟨Z1355,Z5699,Z1355,Z1355⟩,⟨(R u48 Z2360 48),(R (R Z7021 u104 104) u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z618,Z4886,Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6196,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2593 u122 122),(R Z7220 u104 104),(R Z2593 u122 122),(R Z2593 u122 122)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z877,(R Z5093 u102 102),Z877,Z877⟩,⟨Z1932,(R Z6720 u94 94),Z1932,Z1932⟩,⟨(R u127 Z2847 127),(R (R Z7523 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z261,Z4232,Z261,Z261⟩,⟨Z1081,(R Z5341 u86 86),Z1081,Z1081⟩,⟨Z2153,Z6902,Z2153,Z2153⟩,⟨(R u127 Z3162 127),(R Z7697 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4630,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1400,(R Z5799 u102 102),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3341⟩,⟨⟨Z685,Z4932,Z685,Z685⟩,⟨(R (R Z1656 u88 88) u94 94),Z6318,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2654,(R Z7276 u104 104),Z2654,Z2654⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,Z5169,Z961,Z961⟩,⟨Z1989,(R (R Z6750 u24 24) u88 88),Z1989,Z1989⟩,⟨(R Z2907 u88 88),(R (R (R Z7549 u24 24) u88 88) u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4310 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1154 u24 24),(R (R Z5384 u86 86) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2193 44),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3217,(R Z7741 u104 104),Z3217,Z3217⟩⟩,⟨⟨Z507,Z4743,Z507,Z507⟩,⟨(R u90 Z1432 90),(R (R Z5974 u24 24) u88 88),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2526 113),(R (R Z7127 u94 94) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3412⟩,⟨⟨(R Z721 u94 94),(R Z4957 u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1737,(R (R (R Z6374 u24 24) u88 88) u104 104),Z1737,Z1737⟩,⟨Z2700,(R (R Z7318 u24 24) u88 88),Z2700,Z2700⟩,Z3661⟩⟩,⟨⟨⟨Z158,Z4052,Z158,Z158⟩,⟨Z990,Z5215,Z990,Z990⟩,⟨(R u48 Z2044 48),Z6808,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2987 u26 26) u60 60),(R Z7584 u94 94),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R Z377 u24 24),Z4444,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 Z1265 90),Z5481,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2318 u47 47),(R Z6986 u94 94),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3253 127),(R Z7800 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z579,(R Z4791 u86 86),Z579,Z579⟩,⟨(R Z1495 u94 94),Z6110,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2542 49),(R (R Z7188 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3489⟩,⟨⟨(R u79 Z751 79),(R Z5022 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,Z6428,Z1808,Z1808⟩,⟨(R u113 Z2745 113),Z7424,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3797,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z790 79),Z5070,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1918 u102 102),(R Z6632 u104 104),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7510 u24 24) u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z213 1),Z4146,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1031,Z5291,Z1031,Z1031⟩,⟨(R u44 Z2139 44),(R (R Z6868 u104 104) u122 122),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 (R (R Z3120 u108 108) u122 122) 124),Z7650,(R u124 (R (R Z3120 u108 108) u122 122) 124),(R u124 (R (R Z3120 u108 108) u122 122) 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4542,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R Z5722 u102 102),Z1369,Z1369⟩,⟨(R u48 Z2364 48),(R (R Z7039 u24 24) u88 88),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R u79 Z645 79),Z4909,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6212,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),(R Z7231 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3845,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z888 u26 26),(R Z5129 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1936,Z6727,Z1936,Z1936⟩,⟨Z2855,(R (R Z7529 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z270,(R Z4262 u86 86),Z270,Z270⟩,⟨Z1085,(R (R Z5354 u86 86) u102 102),Z1085,Z1085⟩,⟨Z2167,Z6908,Z2167,Z2167⟩,⟨(R u127 Z3166 127),(R Z7706 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4656,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1418 u26 26) u60 60),(R Z5810 u102 102),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R u48 (R u44 Z2466 44) 48),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u48 (R u44 Z2466 44) 48),(R u48 (R u44 Z2466 44) 48)⟩,Z3357⟩,⟨⟨Z691,(R Z4939 u86 86),Z691,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6350 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2672 u36 36) u60 60),(R Z7292 u122 122),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3982,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z967,(R Z5193 u86 86),Z967,Z967⟩,⟨(R Z2002 u47 47),Z6783,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7555 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z331 79),Z4326,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),(R Z5394 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2236 u108 108),(R (R (R Z6958 u24 24) u88 88) u122 122),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z7752 u104 104),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z531 15),Z4756,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u124 (R u90 Z1436 90) 124),(R Z6028 u122 122),(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,⟨(R u113 Z2530 113),Z7133,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3418⟩,⟨⟨(R u15 Z732 15),Z4984,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1763 u102 102),(R (R Z6386 u24 24) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2707 49),(R Z7344 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3675⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4064,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1000,(R Z5249 u102 102),Z1000,Z1000⟩,⟨(R Z2053 u36 36),(R Z6817 u122 122),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2991 u26 26) u60 60),Z7595,(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨Z390,Z4470,Z390,Z390⟩,⟨(R u90 Z1316 90),(R Z5589 u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2343,Z6995,Z2343,Z2343⟩,⟨(R u127 Z3257 127),(R (R Z7832 u104 104) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z586,(R Z4829 u102 102),Z586,Z586⟩,⟨Z1502,Z6120,Z1502,Z1502⟩,⟨(R u49 Z2546 49),(R (R Z7203 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3496⟩,⟨⟨(R u79 Z755 79),(R Z5028 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1854 100),Z6454,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2756,Z7484,Z2756,Z2756⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z5044,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z6497 u94 94),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2774,(R (R Z7495 u24 24) u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u100 Z180 100),(R Z4088 u102 102),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1011,Z5262,Z1011,Z1011⟩,⟨Z2110,(R Z6835 u94 94),Z2110,Z2110⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7614 u104 104),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4492,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5622 u102 102),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u48 Z2349 48),Z7003,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u127 Z3263 127)⟩,⟨⟨Z608,(R Z4869 u102 102),Z608,Z608⟩,⟨Z1510,Z6148,Z1510,Z1510⟩,⟨(R u49 Z2551 49),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3814,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5079 u86 86) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1925,(R Z6670 u122 122),Z1925,Z1925⟩,⟨(R u63 Z2815 63),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4164,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1064,Z5300,Z1064,Z1064⟩,⟨Z2146,(R Z6882 u122 122),Z2146,Z2146⟩,⟨(R u63 Z3127 63),Z7674,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4594 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,Z5735,Z1388,Z1388⟩,⟨Z2384,Z7074,Z2384,Z2384⟩,Z3320⟩,⟨⟨(R u79 Z657 79),Z4918,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1628 u24 24),(R (R Z6240 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2624 113),Z7254,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,Z5147,Z917,Z917⟩,⟨Z1941,Z6735,Z1941,Z1941⟩,⟨(R Z2881 u24 24),(R (R Z7537 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4282 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1096,(R Z5365 u86 86),Z1096,Z1096⟩,⟨(R Z2184 u108 108),(R Z6935 u94 94),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3194,(R (R Z7722 u94 94) u122 122),Z3194,Z3194⟩⟩,⟨⟨Z498,Z4684,Z498,Z498⟩,⟨(R u124 (R u90 Z1424 90) 124),Z5825,(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨(R u49 Z2514 49),(R (R (R Z7094 u24 24) u88 88) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3378⟩,⟨⟨Z706,(R Z4945 u86 86),Z706,Z706⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6362 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2683 100),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4002,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z974,(R Z5200 u86 86),Z974,Z974⟩,⟨Z2029,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2029,Z2029⟩,⟨(R u113 Z2952 113),(R (R Z7564 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4348,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1235,(R Z5405 u86 86),Z1235,Z1235⟩,⟨(R u48 (R u44 Z2249 44) 48),(R Z6975 u104 104),(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨(R u63 Z3241 63),Z7764,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4776,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1452,Z6052,Z1452,Z1452⟩,⟨(R u113 Z2535 113),Z7149,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3456⟩,⟨⟨(R u79 Z744 79),Z5001,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1788 u36 36),(R (R (R Z6398 u24 24) u88 88) u122 122),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2731 113),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3764,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u15 Z766 15),Z5058,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1873,(R Z6566 u122 122),Z1873,Z1873⟩,⟨Z2778,(R (R (R Z7500 u24 24) u88 88) u122 122),Z2778,Z2778⟩⟩,⟨⟨(R u100 Z187 100),Z4100,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1018 u88 88),(R Z5278 u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2131,Z6844,Z2131,Z2131⟩,⟨(R u127 Z3061 127),Z7627,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4520 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5673 u102 102),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2357,Z7012,Z2357,Z2357⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z615 u108 108),Z4876,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1520,Z6176,Z1520,Z1520⟩,⟨(R u113 Z2573 113),(R (R Z7213 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3531⟩⟩,⟨⟨⟨Z35,Z3826,Z35,Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5083 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1929,(R (R Z6717 u24 24) u88 88),Z1929,Z1929⟩,⟨(R u127 Z2840 127),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z244,Z4194,Z244,Z244⟩,⟨(R Z1072 u86 86),Z5311,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 Z2150 44),Z6888,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3152 127),(R Z7691 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z481,(R Z4618 u102 102),Z481,Z481⟩,⟨Z1393,(R Z5793 u102 102),Z1393,Z1393⟩,⟨(R Z2397 u112 112),Z7079,(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3327⟩,⟨⟨Z671,(R Z4928 u102 102),Z671,Z671⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z6294 u24 24) u88 88),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2636 113),Z7259,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z941,(R Z5160 u102 102),Z941,Z941⟩,⟨Z1948,Z6744,Z1948,Z1948⟩,⟨(R Z2885 u24 24),(R (R Z7544 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4292 u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1142,(R Z5372 u86 86),Z1142,Z1142⟩,⟨Z2189,(R (R (R Z6948 u24 24) u88 88) u94 94),Z2189,Z2189⟩,⟨Z3200,Z7735,Z3200,Z3200⟩⟩,⟨⟨Z503,Z4734,Z503,Z503⟩,⟨(R u124 Z1429 124),Z5851,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u49 Z2522 49),Z7104,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3397⟩,⟨⟨(R Z718 u94 94),Z4953,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1734 u36 36),(R (R Z6370 u24 24) u88 88),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u124 Z2691 124),(R (R Z7314 u24 24) u88 88),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4024,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z984,(R Z5205 u86 86),Z984,Z984⟩,⟨(R u48 Z2038 48),(R (R Z6804 u24 24) u88 88),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2958 113),(R Z7578 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,Z4428,Z353,Z353⟩,⟨(R Z1260 u26 26),Z5457,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2303,(R Z6982 u94 94),Z2303,Z2303⟩,⟨(R u127 Z3250 127),(R Z7768 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4783,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,Z6096,Z1471,Z1471⟩,⟨(R u113 Z2539 113),Z7168,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3465⟩,⟨⟨(R u79 Z748 79),Z5009,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1798 100),Z6416,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2739 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),Z5066,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1897,Z6608,Z1897,Z1897⟩,⟨(R Z2800 u102 102),(R (R Z7504 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4126 u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1023,(R Z5284 u102 102),Z1023,Z1023⟩,⟨Z2136,Z6861,Z2136,Z2136⟩,⟨(R u124 Z3115 124),(R Z7645 u104 104),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4530,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,Z5706,Z1356,Z1356⟩,⟨(R u48 Z2361 48),Z7025,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u15 Z621 15),Z4902,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6200,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),Z7223,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z885 u26 26),Z5095,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1933,Z6721,Z1933,Z1933⟩,⟨(R u127 Z2849 127),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z262,Z4242,Z262,Z262⟩,⟨Z1082,(R Z5346 u86 86),Z1082,Z1082⟩,⟨Z2154,(R (R Z6903 u24 24) u88 88),Z2154,Z2154⟩,⟨(R u127 Z3163 127),(R (R Z7698 u94 94) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4638,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1402,(R Z5801 u102 102),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7085 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3352⟩,⟨⟨Z688,Z4934,Z688,Z688⟩,⟨(R Z1657 u88 88),(R Z6322 u104 104),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2668 u36 36) u60 60),(R Z7282 u122 122),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z964,Z5177,Z964,Z964⟩,⟨Z1990,Z6752,Z1990,Z1990⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R Z7550 u24 24) u88 88) u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4311 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1167,(R (R Z5387 u86 86) u102 102),Z1167,Z1167⟩,⟨(R u44 Z2197 44),(R (R Z6955 u24 24) u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3224 u122 122),Z7742,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z512,Z4744,Z512,Z512⟩,⟨(R u124 (R u90 Z1433 90) 124),(R (R Z5976 u24 24) u88 88),(R u124 (R u90 Z1433 90) 124),(R u124 (R u90 Z1433 90) 124)⟩,⟨(R u113 Z2527 113),Z7129,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3413⟩,⟨⟨(R Z722 u94 94),Z4959,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 Z1752 100),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2701 49),(R (R (R Z7319 u24 24) u88 88) u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3663⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4058 u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z995 u24 24),Z5240,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u48 Z2045 48),(R Z6811 u104 104),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2988 u26 26) u60 60),(R Z7585 u94 94),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨(R Z378 u24 24),Z4448,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u90 Z1267 90),Z5488,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2319 u47 47),Z6992,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3254 127),(R Z7801 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4792 u86 86),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1496 u94 94),(R (R Z6114 u24 24) u88 88),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2543 49),(R Z7195 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3491⟩,⟨⟨(R u79 Z752 79),(R Z5023 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1817,Z6444,Z1817,Z1817⟩,⟨Z2750,(R Z7433 u122 122),Z2750,Z2750⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z792 79),Z5072,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1919 u102 102),(R Z6648 u104 104),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R (R Z7511 u24 24) u88 88) u122 122),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z221 65),Z4148,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1032,Z5292,Z1032,Z1032⟩,⟨(R u44 Z2140 44),Z6872,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u124 (R (R Z3121 u108 108) u122 122) 124),(R Z7651 u122 122),(R u124 (R (R Z3121 u108 108) u122 122) 124),(R u124 (R (R Z3121 u108 108) u122 122) 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4544,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,(R Z5724 u102 102),Z1375,Z1375⟩,⟨Z2367,(R (R Z7054 u24 24) u88 88),Z2367,Z2367⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R u79 Z646 79),Z4910,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6228,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),(R Z7237 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z889 u26 26),Z5135,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1937,Z6729,Z1937,Z1937⟩,⟨Z2859,(R (R (R Z7530 u24 24) u88 88) u122 122),Z2859,Z2859⟩⟩,⟨⟨Z272,(R Z4266 u86 86),Z272,Z272⟩,⟨Z1086,(R Z5356 u86 86),Z1086,Z1086⟩,⟨Z2169,Z6911,Z2169,Z2169⟩,⟨Z3177,(R Z7710 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z492,Z4664,Z492,Z492⟩,⟨(R (R Z1420 u26 26) u60 60),(R Z5815 u102 102),(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z7089 u24 24) u88 88),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3359⟩,⟨⟨Z693,(R Z4940 u86 86),Z693,Z693⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6352 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2673 u36 36) u60 60),(R (R Z7293 u24 24) u88 88),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3984,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z969,(R Z5195 u86 86),Z969,Z969⟩,⟨(R Z2024 u104 104),Z6789,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,(R (R (R Z7556 u24 24) u88 88) u122 122),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),Z4328,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),(R Z5396 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2237 u108 108),(R Z6960 u94 94),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3229 u94 94) u122 122),(R (R Z7753 u104 104) u122 122),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z539 79),Z4757,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u124 Z1438 124),Z6032,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u113 Z2531 113),Z7134,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3420⟩,⟨⟨(R u15 Z735 15),Z4985,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R (R Z6388 u24 24) u88 88),Z1765,Z1765⟩,⟨(R u49 Z2712 49),(R Z7381 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3680⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4070,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1004,Z5251,Z1004,Z1004⟩,⟨Z2083,(R Z6818 u94 94),Z2083,Z2083⟩,⟨Z3018,(R Z7598 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z400 u88 88),Z4472,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1317 90),(R Z5599 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2344,Z6997,Z2344,Z2344⟩,⟨(R u127 Z3258 127),(R Z7839 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z593,Z4838,Z593,Z593⟩,⟨Z1503,Z6122,Z1503,Z1503⟩,⟨(R u49 Z2547 49),(R (R (R Z7204 u24 24) u88 88) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3498⟩,⟨⟨(R u79 Z757 79),Z5029,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1860 100),(R Z6466 u104 104),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2767,(R (R Z7489 u24 24) u88 88),Z2767,Z2767⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z763 15),Z5050,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z6512 u94 94),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z2775,(R (R Z7497 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u100 Z182 100),Z4092,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1012,Z5265,Z1012,Z1012⟩,⟨Z2112,(R Z6837 u94 94),Z2112,Z2112⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7615 u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4494,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5654 u102 102),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u48 Z2350 48),Z7007,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3264⟩,⟨⟨Z612,(R Z4870 u102 102),Z612,Z612⟩,⟨Z1514,Z6164,Z1514,Z1514⟩,⟨(R u113 Z2568 113),(R (R Z7209 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3816,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5080 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1926,(R Z6672 u122 122),Z1926,Z1926⟩,⟨(R u63 Z2826 63),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4168,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1065,Z5302,Z1065,Z1065⟩,⟨(R u44 Z2147 44),(R Z6883 u122 122),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3128 63),(R Z7677 u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z455,(R Z4596 u102 102),Z455,Z455⟩,⟨Z1389,Z5737,Z1389,Z1389⟩,⟨Z2393,(R Z7075 u104 104),Z2393,Z2393⟩,Z3324⟩,⟨⟨(R u79 Z658 79),Z4920,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1629,Z6244,Z1629,Z1629⟩,⟨(R u113 Z2633 113),Z7255,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z922,(R Z5157 u102 102),Z922,Z922⟩,⟨Z1942,(R Z6737 u94 94),Z1942,Z1942⟩,⟨(R Z2882 u24 24),(R (R (R Z7539 u24 24) u88 88) u104 104),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4286 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1100 u24 24),(R Z5366 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6937,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3195,(R Z7728 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u90 Z499 90),Z4692,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1425,Z5836,Z1425,Z1425⟩,⟨(R u49 Z2515 49),Z7097,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3380⟩,⟨⟨Z708,(R Z4946 u86 86),Z708,Z708⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6364 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2685 100),(R (R Z7310 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z978,(R Z5201 u86 86),Z978,Z978⟩,⟨(R u48 Z2032 48),(R (R Z6796 u24 24) u88 88),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2953 113),(R (R (R Z7565 u24 24) u88 88) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4350,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1247,(R Z5407 u86 86),Z1247,Z1247⟩,⟨(R u48 (R u44 Z2255 44) 48),Z6978,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7765 u122 122),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4777,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1464,Z6064,Z1464,Z1464⟩,⟨(R u113 Z2536 113),Z7150,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3458⟩,⟨⟨(R u79 Z745 79),(R Z5003 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1789 u36 36),(R (R (R Z6400 u24 24) u88 88) u122 122),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2732 113),(R (R Z7405 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z5062,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1893,(R Z6568 u122 122),Z1893,Z1893⟩,⟨Z2779,(R (R (R Z7501 u24 24) u88 88) u94 94),Z2779,Z2779⟩⟩,⟨⟨Z188,Z4104,Z188,Z188⟩,⟨(R Z1019 u88 88),(R Z5279 u102 102),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2133,Z6846,Z2133,Z2133⟩,⟨(R u127 Z3062 127),Z7628,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4522,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1341,(R Z5679 u102 102),Z1341,Z1341⟩,⟨Z2358,Z7014,Z2358,Z2358⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R Z616 u108 108),Z4880,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1525 u26 26),(R (R Z6178 u24 24) u88 88),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2574 113),(R (R (R Z7214 u24 24) u88 88) u122 122),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,(R Z5085 u86 86),Z864,Z864⟩,⟨Z1930,Z6718,Z1930,Z1930⟩,⟨(R u127 Z2841 127),(R (R (R (R Z7521 u24 24) u88 88) u94 94) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z247,Z4210,Z247,Z247⟩,⟨(R Z1074 u86 86),(R Z5320 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 Z2151 44),Z6891,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3153 127),(R Z7694 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4624,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1394,(R Z5796 u102 102),Z1394,Z1394⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z7082 u24 24) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3328⟩,⟨⟨Z676,Z4930,Z676,Z676⟩,⟨(R (R Z1654 u88 88) u94 94),Z6300,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2645,(R Z7264 u122 122),Z2645,Z2645⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z948,(R Z5162 u102 102),Z948,Z948⟩,⟨Z1977,Z6746,Z1977,Z1977⟩,⟨Z2886,(R (R (R Z7546 u24 24) u88 88) u104 104),Z2886,Z2886⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4294 u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1150 u24 24),(R (R Z5382 u86 86) u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u44 Z2191 44),(R (R Z6949 u24 24) u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3201,Z7739,Z3201,Z3201⟩⟩,⟨⟨(R u90 Z504 90),(R Z4735 u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u124 Z1430 124),Z5960,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u49 Z2524 49),(R Z7111 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3399⟩,⟨⟨Z719,Z4954,Z719,Z719⟩,⟨(R Z1735 u36 36),(R (R Z6372 u24 24) u88 88),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u100 Z2692 100),(R (R Z7316 u24 24) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4028,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z985,(R Z5207 u86 86),Z985,Z985⟩,⟨(R u48 Z2039 48),(R (R (R Z6805 u24 24) u88 88) u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2961 u122 122),(R (R Z7581 u94 94) u104 104),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z366,(R Z4434 u102 102),Z366,Z366⟩,⟨(R u90 Z1262 90),(R Z5474 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2304,(R Z6983 u94 94),Z2304,Z2304⟩,⟨(R u127 Z3251 127),Z7774,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z562,(R Z4786 u86 86),Z562,Z562⟩,⟨Z1492,(R Z6100 u122 122),Z1492,Z1492⟩,⟨(R u113 Z2540 113),(R (R Z7174 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3467⟩,⟨⟨(R u79 Z749 79),Z5011,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1799 100),Z6420,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2743 113),(R (R (R Z7410 u24 24) u88 88) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z787 79),Z5067,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1913,Z6624,Z1913,Z1913⟩,⟨(R Z2801 u86 86),(R (R (R Z7505 u24 24) u88 88) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z200 1),Z4130,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1025,Z5285,Z1025,Z1025⟩,⟨(R u44 Z2137 44),(R Z6862 u122 122),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u124 (R (R Z3118 u108 108) u122 122) 124),Z7646,(R u124 (R (R Z3118 u108 108) u122 122) 124),(R u124 (R (R Z3118 u108 108) u122 122) 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4532,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1363,(R Z5717 u102 102),Z1363,Z1363⟩,⟨(R u48 Z2362 48),Z7032,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z622 15),Z4904,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6204,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2596 49),(R Z7227 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3842,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z886 u26 26),(R Z5118 u102 102),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1934,Z6723,Z1934,Z1934⟩,⟨(R u127 Z2850 127),(R (R Z7527 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z263,Z4250,Z263,Z263⟩,⟨Z1083,(R Z5349 u86 86),Z1083,Z1083⟩,⟨Z2155,Z6905,Z2155,Z2155⟩,⟨(R u127 Z3164 127),(R Z7699 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z486,Z4646,Z486,Z486⟩,⟨Z1411,(R Z5804 u102 102),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7086 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3353⟩,⟨⟨Z689,Z4936,Z689,Z689⟩,⟨Z1659,Z6326,Z1659,Z1659⟩,⟨(R Z2670 u36 36),Z7288,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3617⟩⟩,⟨⟨⟨Z88,Z3915,Z88,Z88⟩,⟨Z965,Z5186,Z965,Z965⟩,⟨(R Z1998 u47 47),(R (R Z6765 u24 24) u88 88),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R (R Z7551 u24 24) u88 88) u104 104) u122 122),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z320 15),Z4318,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1168,(R (R Z5389 u86 86) u102 102),Z1168,Z1168⟩,⟨(R u44 Z2198 44),(R (R Z6956 u24 24) u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3225 u94 94) u122 122),Z7744,(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z518 15),Z4751,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1434 90),Z5980,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2528 113),(R Z7130 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3415⟩,⟨⟨(R Z723 u94 94),Z4979,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1753 100),(R (R Z6378 u24 24) u88 88),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2705 49),(R Z7332 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3665⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4060 u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z998,Z5244,Z998,Z998⟩,⟨Z2046,Z6812,Z2046,Z2046⟩,⟨(R (R Z2989 u26 26) u60 60),(R Z7586 u94 94),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨(R Z379 u24 24),Z4458,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u90 Z1268 90),Z5491,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2326,Z6993,Z2326,Z2326⟩,⟨(R u127 Z3255 127),Z7806,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4796 u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1497 u94 94),(R (R Z6116 u24 24) u88 88),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2544 49),Z7198,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3493⟩,⟨⟨(R u79 Z753 79),(R Z5024 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1847 100),(R Z6448 u122 122),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2753,(R Z7440 u94 94),Z2753,Z2753⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5073 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1920 u102 102),(R (R Z6652 u104 104) u122 122),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R (R Z7512 u24 24) u88 88) u94 94),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4154 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1046,Z5295,Z1046,Z1046⟩,⟨Z2142,(R Z6873 u122 122),Z2142,Z2142⟩,⟨(R u124 (R Z3122 u108 108) 124),Z7656,(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4550,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,Z5725,Z1376,Z1376⟩,⟨Z2368,(R (R Z7068 u24 24) u88 88),Z2368,Z2368⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z647 79),(R Z4912 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6232 u122 122),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),(R Z7244 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z904 90),Z5137,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1938,(R Z6730 u122 122),Z1938,Z1938⟩,⟨Z2862,(R (R (R Z7532 u24 24) u88 88) u104 104),Z2862,Z2862⟩⟩,⟨⟨Z273,(R Z4270 u86 86),Z273,Z273⟩,⟨Z1093,(R Z5360 u86 86),Z1093,Z1093⟩,⟨Z2171,(R (R Z6918 u24 24) u88 88),Z2171,Z2171⟩,⟨Z3183,(R (R Z7712 u94 94) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u90 Z495 90),Z4672,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1421 90),Z5817,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2509 49),(R (R Z7091 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3373⟩,⟨⟨Z694,(R Z4941 u86 86),Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6354 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2678 124),(R Z7296 u94 94),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3986 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z970,(R Z5196 u86 86),Z970,Z970⟩,⟨(R Z2025 u104 104),Z6791,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z7561 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4334 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),(R Z5397 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2238 u108 108),Z6969,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3232 63),Z7755,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4759 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u124 Z1439 124),Z6036,(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨(R u113 Z2532 113),Z7135,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3434⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4990,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1783,(R (R Z6390 u24 24) u88 88),Z1783,Z1783⟩,⟨(R u49 Z2717 49),(R (R Z7399 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4078,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1005,Z5255,Z1005,Z1005⟩,⟨Z2105,(R Z6822 u104 104),Z2105,Z2105⟩,⟨(R u63 Z3037 63),(R Z7605 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4478 u102 102),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1322 90),Z5601,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2345,Z6999,Z2345,Z2345⟩,⟨(R u127 Z3259 127),(R Z7842 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z599,(R Z4850 u102 102),Z599,Z599⟩,⟨Z1504,Z6132,Z1504,Z1504⟩,⟨(R u49 Z2548 49),(R (R Z7205 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3508⟩,⟨⟨(R u15 Z759 15),Z5033,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z6470,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2768,(R (R (R Z7490 u24 24) u88 88) u94 94),Z2768,Z2768⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24247 ok24247)
