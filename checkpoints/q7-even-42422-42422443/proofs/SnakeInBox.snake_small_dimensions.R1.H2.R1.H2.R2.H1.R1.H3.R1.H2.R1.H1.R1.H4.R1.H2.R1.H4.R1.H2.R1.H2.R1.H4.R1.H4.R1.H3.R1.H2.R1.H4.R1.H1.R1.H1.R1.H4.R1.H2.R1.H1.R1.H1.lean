import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s30386 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 127558113624156) (lf 57349)) (node (lf 2214797329) (lf 878304193998700596) (lf 2214797329) (lf 2214797329)) (node (lf 57729259987013) (lf 102258474057768) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788193594314407980) (lf 1004410478975811604) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 84122371432581) (lf 3252619) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026049777679) (lf 1135020368882270286) (lf 61026049777679) (lf 61026049777679)) (node (lf 50033618214931) (lf 1008905279020367916) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986798647) (lf 945864779774967878) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 810737553325326360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 837748700360425488) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 1135006070465953844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 9002839845076273135624) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1269787) (lf 119859854393384) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 981896879154085912) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 1117005970976735310) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 7453331363877431509012) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3178833) (lf 1044926380263669798) (lf 1597575)) (node (lf 1400995) (lf 1008906383028650038) (lf 1400995) (lf 1400995)) (node (lf 129206509478091) (lf 112162266054696) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040714415) (lf 14966816828) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 16174669969) (lf 1135030264486920288) (lf 16174669969) (lf 16174669969)) (node (lf 14161584277) (lf 113254932742188) (lf 14161584277) (lf 14161584277)) (node (lf 66528306077753) (lf 666607512983797768) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516339658901) (lf 1116982327987077144) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772813337) (lf 8855364976076177129488) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832853197) (lf 9298276004821570879540) (lf 14832853197) (lf 14832853197)) (node (lf 1056863) (lf 11140382732) (lf 1056863) (lf 1056863))) (node (node (lf 1286173) (lf 107214866432044) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 85766739132444) (lf 16980091037) (lf 16980091037)) (node (lf 134155989721284) (lf 8043744299713359953998) (lf 134155989721284) (lf 134155989721284)) (node (lf 3522841) (lf 11140956198) (lf 3522841) (lf 3522841)))) (node (node (node (lf 107762072748165) (lf 3539291) (lf 882806689282687032) (lf 107762072748165)) (node (lf 1035927981061849222) (lf 1116999922454822970) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14765629642) (lf 119852807815208) (lf 14765629642) (lf 14765629642)) (node (lf 16443662547) (lf 16376389748) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956875) (lf 89619861700624) (lf 9731956875) (lf 9731956875)) (node (lf 33538930286643) (lf 79167790317584) (lf 33538930286643) (lf 33538930286643)) (node (lf 12618104422856248672278) (lf 1080981565829988396) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114409) (lf 93467615510536) (lf 16712114409) (lf 16712114409))) (node (node (lf 10268893331) (lf 107212853280796) (lf 10268893331) (lf 10268893331)) (node (lf 16711622839) (lf 83567715876888) (lf 16711622839) (lf 16711622839)) (node (lf 9298167940976811278492) (lf 1080976073238118458) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153058960071049438) (lf 801734195516096524) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 103914654638229) (lf 131954482479148) (lf 103914654638229) (lf 103914654638229)) (node (lf 680003) (lf 810733699665920028) (lf 680003) (lf 680003)) (node (lf 66527500738601) (lf 9298276025712291807322) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424553) (lf 108863597101106) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 7748524331441874059332) (lf 11208417415)) (node (lf 102816082649227) (lf 113263389466702) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510207049) (lf 1135026961187029032) (lf 6510207049) (lf 6510207049)) (node (lf 139104933028083) (lf 945857083193573432) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10805715081) (lf 963877532305375248) (lf 10805715081) (lf 10805715081)) (node (lf 134702859460787) (lf 963849490866208784) (lf 134702859460787) (lf 134702859460787)) (node (lf 2039961) (lf 112161863565358) (lf 2039961) (lf 2039961)) (node (lf 16980598971) (lf 7231871349203642138632) (lf 16980598971) (lf 16980598971))) (node (node (lf 84626873552489231146975240) (lf 95668450738216) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001394393267) (lf 810731500642664472) (lf 138001394393267) (lf 138001394393267)) (node (lf 876645) (lf 1080981565829988424) (lf 876645) (lf 876645)) (node (lf 2105569) (lf 103364025614356) (lf 2105569) (lf 2105569))) (node (node (lf 778263) (lf 927848737299611694) (lf 778263) (lf 778263)) (node (lf 47834058006599) (lf 1080976071224852508) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355549880548) (lf 990866691188293640) (lf 136355549880548) (lf 136355549880548)) (node (lf 3309875) (lf 111063291478076) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155655) (lf 3260741) (lf 134155988795496) (lf 155655)) (node (lf 10805813393) (lf 1080971125033140276) (lf 10805813393) (lf 10805813393)) (node (lf 57729259986953) (lf 117653515894824) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211023) (lf 990873288258060308) (lf 7584211023) (lf 7584211023))) (node (node (lf 83572078723204) (lf 3473785) (lf 83572078723204) (lf 83572078723204)) (node (lf 11745452199) (lf 1080981571400237142) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 100060390408236) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 108858899685446) (lf 16712130775) (lf 16712130775))) (node (node (lf 29139004497941) (lf 837759151089598488) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 981863889644355600) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 1008918478797406260) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 7305793433487435923464) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107127819) (lf 131954482479144) (lf 6107127819) (lf 6107127819)) (node (lf 33538661785629) (lf 1135019266484961304) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990819) (lf 1080981572004216918) (lf 1990819) (lf 1990819)) (node (lf 3440913) (lf 8117450179329202356244) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597587) (lf 3162451) (lf 9002839863767970807850) (lf 1597587)) (node (lf 25841275035655) (lf 1116992774085738550) (lf 25841275035655) (lf 25841275035655)) (node (lf 129207314800843) (lf 1080962874132037672) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242088) (lf 14966898758) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 24740957921293) (lf 3506559) (lf 24740957921293) (lf 24740957921293)) (node (lf 32439284441139) (lf 1135043458626453624) (lf 32439284441139) (lf 32439284441139)) (node (lf 1810581) (lf 136347495497772) (lf 1810581) (lf 1810581)) (node (lf 13872496543863466164280) (lf 846751500762972168) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12147957909) (lf 107212853018652) (lf 12147957909) (lf 12147957909)) (node (lf 66524279136281) (lf 8855446040869469945872) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733389981) (lf 1080963973643829302) (lf 121510733389981) (lf 121510733389981)) (node (lf 909407) (lf 12616957964) (lf 909407) (lf 909407))) (node (node (lf 18143888187405) (lf 13690568739) (lf 18143888187405) (lf 18143888187405)) (node (lf 516151) (lf 981870486713860124) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 8855446074954330406990) (lf 7047274535) (lf 7047274535)) (node (lf 3473693) (lf 103365502009386) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3293533) (lf 990893080339775544) (lf 4764803079)) (node (lf 57727112241161) (lf 13691805768) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302214727) (lf 138546787188776) (lf 5302214727) (lf 5302214727)) (node (lf 16309182643) (lf 1044926379995160614) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 810737552788455440) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299827) (lf 112159850037264) (lf 64325524299827) (lf 64325524299827)) (node (lf 14430036119) (lf 1135026961187029036) (lf 14430036119) (lf 14430036119)) (node (lf 141303956185273) (lf 107761266884616) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282159251) (lf 981891931620196380) (lf 12282159251) (lf 12282159251)) (node (lf 16711622809) (lf 1080947480969150488) (lf 16711622809) (lf 16711622809)) (node (lf 778327) (lf 119860458373192) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 1044936275599491084) (lf 8658034801) (lf 8658034801))) (node (node (lf 846764701413228692) (lf 138551552344108) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1728707) (lf 837755297430192156) (lf 1728707) (lf 1728707)) (node (lf 66527500509225) (lf 9298276037806919712880) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244331) (lf 134152364916786) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3178861) (lf 8560199086184591867974) (lf 1122313)) (node (lf 1053944578863022218) (lf 123158994116704) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6510206993) (lf 1117024657037197352) (lf 6510206993) (lf 6510206993)) (node (lf 139104933028069) (lf 891820484734795844) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422724115) (lf 1080953530431176720) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025301) (lf 1116971880478507024) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398278219) (lf 1080976072432812078) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 6789167505832317108232) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345598984) (lf 100066497314856) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 102816351084699) (lf 918834389742698520) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 1117012562409111624) (lf 942187) (lf 942187)) (node (lf 3227907) (lf 115458653700116) (lf 3227907) (lf 3227907))) (node (node (lf 1319055) (lf 981891932828155950) (lf 1319055) (lf 1319055)) (node (lf 98530627489893313900199942) (lf 8265069172313467502620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960523) (lf 81370235961356) (lf 7449960523) (lf 7449960523)) (node (lf 3473719) (lf 12617351228) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 6936777503711955402790) (lf 1106053)) (node (lf 1319065) (lf 100066497462326) (lf 1319065) (lf 1319065)) (node (lf 7047028745) (lf 136347495268392) (lf 7047028745) (lf 7047028745)) (node (lf 7449927727) (lf 1099000914557960212) (lf 7449927727) (lf 7449927727))) (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 16040452263) (lf 1008926176385433690) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 1008906378532012076) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 1044946171204460618) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836929063844724740) (lf 112161126023192) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135801968320663) (lf 1134986279256653840) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605853) (lf 8265069185507607035956) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975708) (lf 8117459179931387346952) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550643867) (lf 138551552344104) (lf 12550643867) (lf 12550643867)) (node (lf 12685107381) (lf 9298140881439586730008) (lf 12685107381) (lf 12685107381)) (node (lf 7852597349) (lf 1117012568046501978) (lf 7852597349) (lf 7852597349)) (node (lf 3227925) (lf 93469628776486) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409359877) (lf 3293523) (lf 9003056036550084984874) (lf 1409359877)) (node (lf 56628003266567) (lf 112162669617210) (lf 56628003266567) (lf 56628003266567)) (node (lf 8043708269824413548682) (lf 1008906378532012072) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1990771) (lf 14966997074) (lf 1990771) (lf 1990771))) (node (node (lf 9887652997285959254020) (lf 107214597963811) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 133602945179827) (lf 918817896531165200) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443482309) (lf 119860458373164) (lf 16443482309) (lf 16443482309)) (node (lf 16712130805) (lf 1044909887320064008) (lf 16712130805) (lf 16712130805))) (node (node (lf 12147925125) (lf 878297595318222876) (lf 12147925125) (lf 12147925125)) (node (lf 66524279021593) (lf 702645109585575960) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101304989) (lf 8855364996966898057270) (lf 15101304989) (lf 15101304989)) (node (lf 2105583) (lf 14764703756) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569877) (lf 113262784528428) (lf 51131384569877) (lf 51131384569877)) (node (lf 2105533) (lf 1134992876326158364) (lf 2105533) (lf 2105533)) (node (lf 15638257863) (lf 9298239990318203011150) (lf 15638257863) (lf 15638257863)) (node (lf 3408159) (lf 115460130095146) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 8117450201319434911804) (lf 4765048839)) (node (lf 10920940896786378440712) (lf 123156241842248) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 131405532717255) (lf 136353133035560) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867109) (lf 1004406082942500914) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892968591) (lf 837759150552727568) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864341) (lf 1080943082922639376) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843415) (lf 1117024657037197356) (lf 1843415) (lf 1843415)) (node (lf 8389615731) (lf 120955406614536) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429905047) (lf 1080971123422527516) (lf 14429905047) (lf 14429905047)) (node (lf 67624059232299) (lf 83567715909656) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827031) (lf 138552156323912) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 990899676335603724) (lf 17249050865) (lf 17249050865))) (node (node (lf 990895282651873428) (lf 878301994572759086) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11953940559313576148996) (lf 1008892084880998428) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751456828358694338600) (lf 1004384089891045384) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506477) (lf 111063023042616) (lf 3506477) (lf 3506477)))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 1099005860212736104) (lf 22541666230281)) (node (lf 59926403964941) (lf 138552156323875) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583899665) (lf 112161863352364) (lf 7583899665) (lf 7583899665)) (node (lf 16712114357) (lf 945863680263340100) (lf 16712114357) (lf 16712114357))) (node (node (lf 10403094675) (lf 1135014318145765392) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 6715425569931664982032) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825608357357961242) (lf 8264961099116549947444) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558125) (lf 6936804508817045258248) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12416393367) (lf 4832165923) (lf 12416393367) (lf 12416393367)) (node (lf 846779546229620890) (lf 927825091357114392) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1925349) (lf 1135030259721961544) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 134150351650836) (lf 3326211) (lf 3326211))) (node (node (lf 1826971) (lf 1080971124630487086) (lf 1826971) (lf 1826971)) (node (lf 118211393151111) (lf 9150566931048665137180) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943787) (lf 122607492284428) (lf 16040943787) (lf 16040943787)) (node (lf 3326265) (lf 115461874925636) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 9002839861568947552294) (lf 1597573)) (node (lf 319523) (lf 927848737836482614) (lf 319523) (lf 319523)) (node (lf 12175256455500754599946) (lf 1080959575597105192) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194319) (lf 11946156082) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033287691) (lf 3441021) (lf 5033287691) (lf 5033287691)) (node (lf 131403384938639) (lf 1080987066810892384) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728661) (lf 112162668757036) (lf 1728661) (lf 1728661)) (node (lf 2039929) (lf 1044950569250971730) (lf 2039929) (lf 2039929))) (node (node (lf 10268876947) (lf 963877532842246168) (lf 10268876947) (lf 10268876947)) (node (lf 1107986675685179542) (lf 1080976070419546128) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1567320846287716380) (lf 9150566944242804670516) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1139548161054572732) (lf 8560280116893024223240) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12550627467) (lf 107214463729708) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021045) (lf 85764860084252) (lf 139100906021045) (lf 139100906021045)) (node (lf 7852564549) (lf 1135030265090900064) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 107763280150566) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 846777892263657528) (lf 4630683653)) (node (lf 127005875364007) (lf 981891933633462330) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849541) (lf 1080966172666970152) (lf 121509793849541) (lf 121509793849541)) (node (lf 8255332403) (lf 15571083368) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301723147) (lf 734172510832263184) (lf 5301723147) (lf 5301723147)) (node (lf 8929043885775664726162) (lf 702640709660016656) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 138552156323884) (lf 1761367) (lf 1761367)) (node (lf 16712130745) (lf 6936642379230459625480) (lf 16712130745) (lf 16712130745))) (node (node (lf 5838675991) (lf 878301993364799516) (lf 5838675991) (lf 5838675991)) (node (lf 12416639157) (lf 9297861658262689251352) (lf 12416639157) (lf 12416639157)) (node (lf 16980353229) (lf 112162668871738) (lf 16980353229) (lf 16980353229)) (node (lf 2056415) (lf 765703198936973324) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280076) (lf 119859854393388) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1597507) (lf 981870486713892892) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 8855446081551400173658) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 134151828045866) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 8117513251714218213436) (lf 11208302727)) (node (lf 25841543503883) (lf 136352529055816) (lf 25841543503883) (lf 25841543503883)) (node (lf 999912930287337614) (lf 1008923970718318632) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250681396) (lf 122607492759602) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 18143082815497) (lf 112163273441296) (lf 18143082815497) (lf 18143082815497)) (node (lf 103916265447603) (lf 837748699420786704) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101255833) (lf 918833291707449390) (lf 15101255833) (lf 15101255833)) (node (lf 8255135803) (lf 6272640657369000624136) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759301653) (lf 2953117731) (lf 31337759301653) (lf 31337759301653)) (node (lf 94905178124558541550665754) (lf 1080947480969183256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321697) (lf 1080977167783411784) (lf 6510321697) (lf 6510321697)) (node (lf 17249018081) (lf 91269397528596) (lf 17249018081) (lf 17249018081))) (node (node (lf 778273) (lf 107214061240366) (lf 778273) (lf 778273)) (node (lf 13758931077) (lf 927853683893977116) (lf 13758931077) (lf 13758931077)) (node (lf 1117024664621465828) (lf 747672311309844488) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457327) (lf 12348915768) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 1008919579315667022) (lf 1433647) (lf 1433647)) (node (lf 1513271052682723344) (lf 837768490630152236) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 9298276040563618513076) (lf 107759388057668) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161207443) (lf 89620398571544) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 7896017190651223769104) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 981883680853655604) (lf 138003542139083) (lf 138003542139083)) (node (lf 68726792364093) (lf 7748461248061741924360) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10805780617) (lf 113262784528424) (lf 10805780617) (lf 10805780617)) (node (lf 1126002723126591642) (lf 1080947480969412632) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925351) (lf 963883583645859918) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 6789203541226405904404) (lf 3211529) (lf 3211529))) (node (node (lf 999887088542466190) (lf 1135014320159031342) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1035941177349128326) (lf 9298239962830412316700) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1126030764498567338) (lf 14966489108) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3473723) (lf 127556637229126) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 14764834908) (lf 90117)) (node (lf 6509830169) (lf 112163273736244) (lf 6509830169) (lf 6509830169)) (node (lf 40136939708425) (lf 4832198696) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788191944845590572) (lf 1004411578487455764) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 684626317392527492) (lf 3375481) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11142328850567594852390) (lf 981902379597906006) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12470512453668972421186) (lf 1080962874132037676) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986667575) (lf 1004418178912763974) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 878300893584719896) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 918836588229115920) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 927853685504589876) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 7305757404690416893960) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959660571) (lf 123156241842216) (lf 3959660571) (lf 3959660571)) (node (lf 33539064438813) (lf 1008918476918358040) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925315) (lf 1135020369486250062) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 7748479269057321205780) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3211601) (lf 6936804527508742930474) (lf 1204363)) (node (lf 1466531) (lf 1008913531129298998) (lf 1466531) (lf 1466531)) (node (lf 113813212455051) (lf 927840484519739432) (lf 113813212455051) (lf 113813212455051)) (node (lf 8855513644349823500462) (lf 13154115652) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624369291) (lf 3383707) (lf 13624369291) (lf 13624369291)) (node (lf 1974417) (lf 1117024662070427760) (lf 1974417) (lf 1974417)) (node (lf 16443400341) (lf 119852807815212) (lf 16443400341) (lf 16443400341)) (node (lf 13872528070710259515496) (lf 9126903816) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537345173) (lf 1116999920173121560) (lf 10537345173) (lf 10537345173)) (node (lf 66524279136309) (lf 9150512881256066826256) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353243) (lf 8264979114614571089974) (lf 16980353243) (lf 16980353243)) (node (lf 1007735) (lf 11408850956) (lf 1007735) (lf 1007735))) (node (node (lf 15944730714125) (lf 4832198691) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100905971869) (lf 112160655343644) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892455) (lf 8265105228598277226574) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 134151559610406) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3195229) (lf 9002893914660080746552) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1135009371618508858) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120960038027460) (lf 123151745351720) (lf 120960038027460) (lf 120960038027460)) (node (lf 16443662515) (lf 1004410480183771174) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956871) (lf 107212047745040) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579221) (lf 810727101253877776) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856248573974) (lf 1008926169741606956) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641238713) (lf 97865662087176) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10268893319) (lf 112163273539612) (lf 10268893319) (lf 10268893319)) (node (lf 136901614297241) (lf 112160386908184) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 8265105217603160948794) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 828755793682972684) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682645) (lf 136350381572140) (lf 121506840682645) (lf 121506840682645)) (node (lf 1614019) (lf 918833290499489820) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 9150666047623862812768) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457321) (lf 120958225186866) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 8560181070686570725444) (lf 13355901063)) (node (lf 837765199679471754) (lf 117661435977814) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7583948873) (lf 1080987063388209192) (lf 7583948873) (lf 7583948873)) (node (lf 16712114419) (lf 990893079467360312) (lf 16712114419) (lf 16712114419))) (node (node (lf 87970662170760) (lf 981891930814890000) (lf 87970662170760) (lf 87970662170760)) (node (lf 134702322573461) (lf 981863889644126224) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711950489) (lf 1008901980485648430) (lf 16711950489) (lf 16711950489)) (node (lf 16846315739) (lf 7305658325498614562824) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330320810210796666888) (lf 107214061027368) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103916399583387) (lf 918833290231054360) (lf 103916399583387) (lf 103916399583387)) (node (lf 942181) (lf 1135024762163740744) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 107762072190996) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614215221262) (lf 963865988708352046) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687948871) (lf 1117004868243882012) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 1044909887320743944) (lf 1925227) (lf 1925227)) (node (lf 3391797) (lf 115461338054716) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 16375513196) (lf 155659)) (node (lf 1319069) (lf 1135006073083625524) (lf 1319069) (lf 1319069)) (node (lf 7047028805) (lf 119852807585832) (lf 7047028805) (lf 7047028805)) (node (lf 7584210991) (lf 1004423673115541524) (lf 7584210991) (lf 7584210991))) (node (node (lf 83572548509830) (lf 3506553) (lf 83572548509830) (lf 83572548509830)) (node (lf 11745452175) (lf 1117010368419266646) (lf 11745452175) (lf 11745452175)) (node (lf 14430134419) (lf 112162400288812) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 122608834936902) (lf 16712130743) (lf 16712130743))) (node (node (lf 29138736029701) (lf 878304192119652376) (lf 29138736029701) (lf 29138736029701)) (node (lf 135802102669479) (lf 1008885487811231760) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 1080976072835465268) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 8560172030501967134728) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6107389979) (lf 136350381572136) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810925) (lf 8265069170114444247064) (lf 68723570810925) (lf 68723570810925)) (node (lf 8929278100447367282850) (lf 1135024767532761174) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 7748524305053594992660) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3195219) (lf 846770195682263082) (lf 7158066364012550996100)) (node (lf 56628003282983) (lf 1135007172595253302) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410416439435) (lf 1116991671687872552) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194345) (lf 13556768842) (lf 16175194345) (lf 16175194345))) (node (node (lf 24740957888517) (lf 3539327) (lf 24740957888517) (lf 24740957888517)) (node (lf 92487031301390908245950482) (lf 684626311150501904) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2007237) (lf 138546787188780) (lf 2007237) (lf 2007237)) (node (lf 13872528070710259417144) (lf 882780298318807048) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 99516339626117) (lf 89620667007004) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638497305) (lf 9150593946049359642640) (lf 31339638497305) (lf 31339638497305)) (node (lf 139103053766813) (lf 1116992771199664182) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138689183988937637950) (lf 13153894412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129505521677) (lf 13691543596) (lf 51129505521677) (lf 51129505521677)) (node (lf 516143) (lf 1008892084880736284) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 9150593980134220103758) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 107763548586026) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 9003002001051137835064) (lf 2617368583)) (node (lf 57728185999369) (lf 113262784528456) (lf 57728185999369) (lf 57728185999369)) (node (lf 7449731143) (lf 113263388508200) (lf 7449731143) (lf 7449731143)) (node (lf 2007157) (lf 1004400584847409194) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 878300893047848976) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412501) (lf 927820693310341136) (lf 64324987412501) (lf 64324987412501)) (node (lf 16577650839) (lf 1080987063388209196) (lf 16577650839) (lf 16577650839)) (node (lf 16712016057) (lf 108860778528776) (lf 16712016057) (lf 16712016057))) (node (node (lf 14429642899) (lf 1008895937198424092) (lf 14429642899) (lf 14429642899)) (node (lf 1116994424628740248) (lf 1116976278524985368) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 778319) (lf 123158993305672) (lf 778319) (lf 778319)) (node (lf 8658034785) (lf 1098979471933243404) (lf 8658034785) (lf 8658034785))) (node (node (lf 990879889489084564) (lf 810743601377476654) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613893) (lf 112160655605788) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820872) (lf 122605479125012) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309867) (lf 103366441533496) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541666164743) (lf 3244397) (lf 8560235114981610897478) (lf 22541666164743)) (node (lf 8633913991695749628042) (lf 131955086876784) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583948817) (lf 1135039055815114792) (lf 7583948817) (lf 7583948817)) (node (lf 16980582645) (lf 1004411581708681284) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570207763) (lf 1080971122617221136) (lf 5570207763) (lf 5570207763)) (node (lf 846777897163571348) (lf 1134986279256424464) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 51133398278171) (lf 8265105211006091182126) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846119099) (lf 7231889363602151653384) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345582600) (lf 107214597963816) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 138001260109995) (lf 9150404799263056248856) (lf 138001260109995) (lf 138001260109995)) (node (lf 876579) (lf 1135026961187029064) (lf 876579) (lf 876579)) (node (lf 3285391) (lf 120956211920916) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 1008901984982138926) (lf 1826977) (lf 1826977)) (node (lf 98531217785703672605851654) (lf 8855364982673246896156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255266891) (lf 122605478772748) (lf 8255266891) (lf 8255266891)) (node (lf 3506487) (lf 134153036005436) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 7231952430489609371686) (lf 1138821)) (node (lf 1319057) (lf 107214598111286) (lf 1319057) (lf 1319057)) (node (lf 1663051) (lf 138546786959400) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 14966636582) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885787659) (lf 3375485) (lf 2885787659) (lf 2885787659)) (node (lf 96218744414351) (lf 1080983770423492698) (lf 96218744414351) (lf 96218744414351)) (node (lf 1810643) (lf 1080963973643681836) (lf 1810643) (lf 1810643)) (node (lf 16577781943) (lf 122609103372362) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836931262867980292) (lf 112163273506840) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 828762948696850582) (lf 927853683088670736) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725987057693) (lf 8855364995867386429492) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975676) (lf 8560181037701221892104) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698127515) (lf 95668450738220) (lf 14698127515) (lf 14698127515)) (node (lf 12685107357) (lf 8855446045267516456984) (lf 12685107357) (lf 12685107357)) (node (lf 7047258181) (lf 1135026966556016730) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 97867675353126) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3342675) (lf 8117414167024857743410) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 112163273785402) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634004080183119200394) (lf 1080963973643681832) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679251) (lf 14764728412) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 138551552344099) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 8264825971336519286800) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443482261) (lf 123158993305644) (lf 16443482261) (lf 16443482261)) (node (lf 136905775554745) (lf 81372987424776) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6641530511650192507012) (lf 810737553593761820) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11511308765289750364200) (lf 918820096091324440) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 139103322218701) (lf 8265123229802647207990) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105567) (lf 15570108428) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569869) (lf 117658683621420) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515681) (lf 810733698323677212) (lf 1515681) (lf 1515681)) (node (lf 15638257831) (lf 8265123247394833252438) (lf 15638257831) (lf 15638257831)) (node (lf 3440927) (lf 120957688315946) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79187223900077411688054791) (lf 3490145) (lf 9002893916859104002108) (lf 79187223900077411688054791)) (node (lf 1333122668064743432) (lf 123158389325896) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 113813078204559) (lf 138552156323880) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867061) (lf 1004411580500721714) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7600842263877932630150) (lf 89619861930000) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524299797) (lf 1116971880478474256) (lf 64325524299797) (lf 64325524299797)) (node (lf 2040023) (lf 1135039055815114796) (lf 2040023) (lf 2040023)) (node (lf 8389615707) (lf 127552476479496) (lf 8389615707) (lf 8389615707))) (node (node (lf 7896026202252887867526) (lf 1116999920441557020) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 32439015923739) (lf 112160386940952) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827023) (lf 963883575726948424) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 1044942872669356044) (lf 17249050849) (lf 17249050849))) (node (node (lf 990895282853224596) (lf 837765199141748782) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 11953940559313576148996) (lf 1080949679992668188) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803303) (lf 9127321608) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359023) (lf 115461069619256) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 40133852274697) (lf 40133852274697)) (node (lf 59927477723149) (lf 138552156905596) (lf 59927477723149) (lf 59927477723149)) (node (lf 7584096273) (lf 1008901980485435436) (lf 7584096273) (lf 7584096273)) (node (lf 16980549861) (lf 1004418178778546244) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 878287699444989976) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675319574676) (lf 810727102596153360) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 104576584825608357357895706) (lf 837768491569725492) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 7231952413996934955016) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805780629) (lf 10939334696) (lf 10805780629) (lf 10805780629)) (node (lf 1126003273486450858) (lf 963853888912949272) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1990885) (lf 1117024657037197384) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 6936723450620822208532) (lf 3350935) (lf 3350935))) (node (node (lf 1237135) (lf 1116988376039227438) (lf 1237135) (lf 1237135)) (node (lf 127007486173319) (lf 8855446047466539712540) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846250187) (lf 122609640030220) (lf 16846250187) (lf 16846250187)) (node (lf 3359035) (lf 127556503011396) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 846767996659007526) (lf 1138823)) (node (lf 352291) (lf 963877534855512118) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 819754091852234792) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194287) (lf 14966734898) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033517067) (lf 3473789) (lf 5033517067) (lf 5033517067)) (node (lf 1071952929991475342) (lf 1080987068958376032) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832787653) (lf 1008908577555300396) (lf 14832787653) (lf 14832787653)) (node (lf 66528440393833) (lf 122609640243282) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 99516339626131) (lf 981891931351760920) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107986125593821334) (lf 1117004867438575632) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305051) (lf 8855446060660679245876) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609204125884) (lf 1044909887589253128) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14698111115) (lf 100066497314860) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021021) (lf 783712100156768284) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443580645) (lf 1117024662674407536) (lf 16443580645) (lf 16443580645)) (node (lf 3408153) (lf 108862791794726) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 9002857885863061717048) (lf 10000343173)) (node (lf 819750800901554310) (lf 1008908582051905594) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120960038027460) (lf 13690798120) (lf 120960038027460) (lf 120960038027460)) (node (lf 7718199347) (lf 884831) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154239495) (lf 878287698908119056) (lf 3154239495) (lf 3154239495)) (node (lf 8929061900174174208146) (lf 702640711539064848) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 65426781003847) (lf 1008919572671741996) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283625) (lf 8117233999950018412552) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3691175955) (lf 837759151358033948) (lf 3691175955) (lf 3691175955)) (node (lf 101717107974297) (lf 83565836828696) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832738461) (lf 1008908577555415098) (lf 14832738461) (lf 14832738461)) (node (lf 2023663) (lf 828753594659684364) (lf 2023663) (lf 2023663))) (node (node (lf 103914386186389) (lf 123156241842220) (lf 103914386186389) (lf 103914386186389)) (node (lf 565315) (lf 1008892084880769052) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 9150593986731289870426) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 101167015591986) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3228003) (lf 8560280145480326545468) (lf 13355786375)) (node (lf 58827026571307) (lf 138549404860488) (lf 58827026571307) (lf 58827026571307)) (node (lf 1071978770998050958) (lf 1008926169741606952) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724918087124272316468) (lf 882806688410271800) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1140957193) (lf 927820693310300176) (lf 1140957193) (lf 1140957193)) (node (lf 101716973740181) (lf 79169669398544) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711868569) (lf 8264952088618760306734) (lf 16711868569) (lf 16711868569)) (node (lf 16980599027) (lf 6567788562548890320904) (lf 16980599027) (lf 16980599027))) (node (node (lf 31337759301641) (lf 10939105320) (lf 31337759301641) (lf 31337759301641)) (node (lf 94905178124558541550600218) (lf 1116976278525018136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450695200) (lf 1117005965339246664) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105593) (lf 93468420816916) (lf 2105593) (lf 2105593))) (node (node (lf 221207) (lf 112161864310830) (lf 221207) (lf 221207)) (node (lf 15369543813) (lf 963882480913006620) (lf 15369543813) (lf 15369543813)) (node (lf 131957033582820) (lf 882780300131205128) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506479) (lf 134152767569976) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79791760605864921497911300) (lf 3178869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 25841409253391) (lf 1080977171206242382) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513271053890732048) (lf 98960878764076) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 2023543) (lf 122608700719172) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 107212584615960) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 8264952072126085890064) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733373595) (lf 1008905279020531764) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419772) (lf 8117396129536604045320) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12416458905) (lf 117658683621416) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 1116976278525247512) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 981897982155374670) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 8117369114535909539860) (lf 3293449) (lf 3293449))) (node (node (lf 2214830105) (lf 819754099167117364) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575395639430) (lf 9298275991627431346204) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930605) (lf 1004393986301149204) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506491) (lf 13288439878) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 134155183489116) (lf 155653)) (node (lf 6509830161) (lf 963877534721294388) (lf 6509830161) (lf 6509830161)) (node (lf 7047028807) (lf 13690568744) (lf 7047028807) (lf 7047028807)) (node (lf 13429788193594314358828) (lf 1004413777510744084) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 684626317392527492) (lf 3424633) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11142328850567594852366) (lf 1008923975214694486) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512451469747699730) (lf 1116991671687872556) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130803) (lf 990900776048754758) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944596496403) (lf 819744752580083736) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107957911) (lf 112159850299408) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 963882482523619380) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245757) (lf 8117414143935113560072) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107144219) (lf 123158389325864) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860077) (lf 1080976070956417048) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925283) (lf 981902380201885782) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 8117414150532183326740) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597579) (lf 3244369) (lf 7231952432688632627242) (lf 1597579)) (node (lf 1368103) (lf 1080963977066709046) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 981883680853491752) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974385) (lf 14966882372) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 3408255) (lf 13624500363) (lf 13624500363)) (node (lf 16107552912) (lf 1135039058432458864) (lf 16107552912) (lf 16107552912)) (node (lf 1810629) (lf 123151745351724) (lf 1810629) (lf 1810629)) (node (lf 113643749955258445950943288) (lf 747672307484426248) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 99516071190661) (lf 1135014318682636312) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772715033) (lf 9298086833846011674640) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832853149) (lf 112162400436278) (lf 14832853149) (lf 14832853149)) (node (lf 1007727) (lf 11945787404) (lf 1007727) (lf 1007727))) (node (node (lf 33537051025429) (lf 10939334700) (lf 33537051025429) (lf 33537051025429)) (node (lf 1135011022429913244) (lf 927827290380107804) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7449944167) (lf 8855401038958056620110) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 97867943788586) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3244381) (lf 8560181064089500958776) (lf 1006706695)) (node (lf 31338833174537) (lf 1135014320964337722) (lf 31338833174537) (lf 31338833174537)) (node (lf 14765629636) (lf 131948912115752) (lf 14765629636) (lf 14765629636)) (node (lf 16577880243) (lf 1004413778718703654) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745239183) (lf 783715955024183312) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864371) (lf 819734300642836496) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134471) (lf 1080983764853276716) (lf 14430134471) (lf 14430134471)) (node (lf 16712114361) (lf 101164197019656) (lf 16712114361) (lf 16712114361))) (node (node (lf 12282175639) (lf 927848736091652124) (lf 12282175639) (lf 12282175639)) (node (lf 12416622745) (lf 927825091356852248) (lf 12416622745) (lf 12416622745)) (node (lf 794719) (lf 113263388508232) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 882806686598234124) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719763613) (lf 136352529055788) (lf 121508719763613) (lf 121508719763613)) (node (lf 1630403) (lf 9150395794262824747036) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 9298240000213807661152) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522857) (lf 127555295051826) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13356032135) (lf 3260777) (lf 891820485607211076) (lf 13356032135)) (node (lf 1053944579064422562) (lf 119860459233370) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5302198289) (lf 1117015860944044072) (lf 5302198289) (lf 5302198289)) (node (lf 16980549875) (lf 1004418178241675324) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 1008895936393117712) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 1008885487811002384) (lf 103916265447573) (lf 103916265447573)) (node (lf 136354475983000) (lf 1080959575597318190) (lf 136354475983000) (lf 136354475983000)) (node (lf 16846315707) (lf 8560036922513145774088) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428900450345598996) (lf 98966985670696) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001394393259) (lf 9150395792063801491480) (lf 138001394393259) (lf 138001394393259)) (node (lf 876647) (lf 1008926169741606984) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 108861583835156) (lf 3187075) (lf 3187075))) (node (node (lf 1319067) (lf 963877534318641198) (lf 1319067) (lf 1319067)) (node (lf 56630687883271) (lf 1135019266753396764) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315742795) (lf 74774039224328) (lf 7315742795) (lf 7315742795)) (node (lf 3359031) (lf 120958896275516) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 6936741474914936373286) (lf 286739)) (node (lf 15100813469) (lf 1135014320561684532) (lf 15100813469) (lf 15100813469)) (node (lf 4899512329) (lf 123151745122344) (lf 4899512329) (lf 4899512329)) (node (lf 7449960527) (lf 1044916484390510612) (lf 7449960527) (lf 7449960527))) (node (node (lf 83572548509828) (lf 3539321) (lf 83572548509828) (lf 83572548509828)) (node (lf 16040452267) (lf 1135024766928781398) (lf 16040452267) (lf 16040452267)) (node (lf 16309248211) (lf 927841584031383596) (lf 16309248211) (lf 16309248211)) (node (lf 16577880279) (lf 1099000917913403462) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182728842672787832836) (lf 89620398800920) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 100617327796375) (lf 1080943082922901520) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 1117004869854494772) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224522429) (lf 7453376393276635529224) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10537361555) (lf 136352529055784) (lf 10537361555) (lf 10537361555)) (node (lf 68723570810909) (lf 8855364980474223640600) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 1008926176989413466) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 8117513229723985657876) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3227987) (lf 9002857878166480322602) (lf 1089541)) (node (lf 30239321546759) (lf 1135014320695902262) (lf 30239321546759) (lf 30239321546759)) (node (lf 129206509461643) (lf 100060390408232) (lf 129206509461643) (lf 129206509461643)) (node (lf 17248952553) (lf 14966931530) (lf 17248952553) (lf 17248952553))) (node (node (lf 9887580933094851559428) (lf 107212852977692) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 92487031319405306755432466) (lf 6641512492847125954576) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1613973) (lf 113263388508204) (lf 1613973) (lf 1613973)) (node (lf 13872528070710125199416) (lf 891787497707765768) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537312389) (lf 107212853051420) (lf 10537312389) (lf 10537312389)) (node (lf 66524279119913) (lf 9298167898639304491024) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101305037) (lf 1135007169977581622) (lf 15101305037) (lf 15101305037)) (node (lf 2105595) (lf 13288128524) (lf 2105595) (lf 2105595))) (node (node (lf 33537050976269) (lf 13690757164) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548473) (lf 1080949679992406044) (lf 1548473) (lf 1548473)) (node (lf 16040927463) (lf 9298167932724164952142) (lf 16040927463) (lf 16040927463)) (node (lf 3522845) (lf 108863060230186) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 1044936275868319800) (lf 4764852231)) (node (lf 1333122668064743462) (lf 117660831105096) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 61028197556295) (lf 123158993305640) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867123) (lf 1004418177033715754) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745222791) (lf 819744752043212816) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286613) (lf 963849490866176016) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116066455) (lf 1117015860944044076) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812360888) (lf 111059801817096) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12282159239) (lf 1008913529384468508) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 810731499300421656) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 131955086458952) (lf 1843423) (lf 1843423)) (node (lf 8657969249) (lf 990895278289027084) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117414157133615939732) (lf 878300895061114926) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1459221259681833026) (lf 927827290380369948) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 108807751488355205487820840) (lf 1826879) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375405) (lf 107764488110136) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40133852209159) (lf 3260781) (lf 8560280150977884684358) (lf 40133852209159)) (node (lf 33538124898317) (lf 131955087138928) (lf 33538124898317) (lf 33538124898317)) (node (lf 7584096329) (lf 1135043453861691432) (lf 7584096329) (lf 7584096329)) (node (lf 139104933028021) (lf 909834883244310596) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5570453523) (lf 1116999919636250640) (lf 5570453523) (lf 5570453523)) (node (lf 1098981675520925874) (lf 6641611572038928285712) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 67626206978123) (lf 819754093060210740) (lf 67626206978123) (lf 67626206978123)) (node (lf 9298289549712696230074) (lf 7305676339897124077576) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268893333) (lf 102265520603176) (lf 10268893333) (lf 10268893333)) (node (lf 138001260109979) (lf 918836588765986840) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 1080987063388209224) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 127553281785876) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 1008913530592428078) (lf 1269911) (lf 1269911)) (node (lf 98531217821732469624815622) (lf 9298086840443081441308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181262891) (lf 778252) (lf 7181262891) (lf 7181262891)) (node (lf 3522871) (lf 108864805060676) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 7305739406784581795878) (lf 1204357)) (node (lf 15100813457) (lf 112163273752630) (lf 15100813457) (lf 15100813457)) (node (lf 58829979639883) (lf 810743593928343592) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194347) (lf 11409285162) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033271307) (lf 3391869) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971431) (lf 1117012567442522202) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728709) (lf 1116992771199516716) (lf 1728709) (lf 1728709)) (node (lf 16577650871) (lf 1099000918181838922) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182836931263069331460) (lf 927848735823216664) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1107986675685277862) (lf 981896878617214992) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1567320846489067610) (lf 9150512901047276126260) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9445872513900345000124) (lf 8560199052099731406856) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550627475) (lf 107214061027372) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 9298167903037351002136) (lf 16980091067) (lf 16980091067)) (node (lf 7852630117) (lf 1080987069562355808) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 101166210285606) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 846774593728774194) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 927848738104918074) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058123378647646346) (lf 1116992771199516712) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679219) (lf 14967079004) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154255887) (lf 734170311808974864) (lf 3154255887) (lf 3154255887)) (node (lf 6863008549520194945170) (lf 8855121781696298680336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443285653) (lf 131955086458924) (lf 16443285653) (lf 16443285653)) (node (lf 16712130793) (lf 6124985639985762959368) (lf 16712130793) (lf 16712130793))) (node (node (lf 1237015) (lf 878300893853155356) (lf 1237015) (lf 1237015)) (node (lf 11511308765289750364184) (lf 8043483061248158040088) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 123709890863261) (lf 8855446061760190873654) (lf 123709890863261) (lf 123709890863261)) (node (lf 2056439) (lf 884748) (lf 2056439) (lf 2056439))) (node (node (lf 85835946946058649289785356) (lf 117660831105068) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105529) (lf 85766739165212) (lf 2105529) (lf 2105529)) (node (lf 16040911047) (lf 9150566962934502342742) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 127554758180906) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 8560181066288524214332) (lf 9597689991)) (node (lf 1400875) (lf 131952334995528) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 1008919572671741992) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528306044981) (lf 1004413779524010034) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1187857) (lf 107212047974416) (lf 1187857) (lf 1187857)) (node (lf 11363716797751741530132) (lf 810727101253910544) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1761433) (lf 1135043453861691436) (lf 1761433) (lf 1761433)) (node (lf 8389615675) (lf 9127690248) (lf 8389615675) (lf 8389615675))) (node (node (lf 1253401) (lf 1134996726765027356) (lf 1253401) (lf 1253401)) (node (lf 67623924949035) (lf 927825091356885016) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843297) (lf 981897974504865864) (lf 1843297) (lf 1843297)) (node (lf 2105597) (lf 1044943972181000204) (lf 2105597) (lf 2105597))) (node (node (lf 270359) (lf 878304193596047406) (lf 270359) (lf 270359)) (node (lf 1459221259480481796) (lf 1116978477548503068) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905372803301) (lf 9127583752) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408175) (lf 120958627840056) (lf 3408175) (lf 3408175)))) (node (node (node (lf 40134926016521) (lf 3408241) (lf 40134926016521) (lf 40134926016521)) (node (lf 1351112876580225036) (lf 963883583041880142) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1513271053890732104) (lf 1080959575597105196) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 16980549813) (lf 990899676537126980) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161191059) (lf 89620398538776) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675520925844) (lf 918833289694183440) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 121510733439179) (lf 112162266218548) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366077) (lf 7305739390291907379208) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10268876937) (lf 13086818344) (lf 10268876937) (lf 10268876937)) (node (lf 1126003273486450842) (lf 981868287690866712) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1876163) (lf 1135039055815114824) (lf 1876163) (lf 1876163)) (node (lf 3408135) (lf 6789167512429386874900) (lf 3408135) (lf 3408135))) (node (node (lf 1826967) (lf 1116999921649516590) (lf 1826967) (lf 1826967)) (node (lf 1035945575865442498) (lf 9150593952646429409308) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846250155) (lf 120952453586956) (lf 16846250155) (lf 16846250155)) (node (lf 3391803) (lf 13154222148) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 7453367402570055188518) (lf 1204359)) (node (lf 417827) (lf 981884785264377910) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 837768490630152232) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943823) (lf 14966784056) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 1433745) (lf 1117015865977405536) (lf 1433745) (lf 1433745)) (node (lf 16443482323) (lf 1080966172666970156) (lf 16443482323) (lf 16443482323)) (node (lf 66528440295481) (lf 127550597431391) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10537312403) (lf 1008913529116033048) (lf 10537312403) (lf 10537312403)) (node (lf 1515577) (lf 1135019265948090384) (lf 1515577) (lf 1515577)) (node (lf 123709890977997) (lf 9150593965840568942644) (lf 123709890977997) (lf 123709890977997)) (node (lf 1056891) (lf 9932275724) (lf 1056891) (lf 1056891))) (node (node (lf 14698373275) (lf 107214597963820) (lf 14698373275) (lf 14698373275)) (node (lf 12685058205) (lf 819740897712603164) (lf 12685058205) (lf 12685058205)) (node (lf 15638241477) (lf 1135039061183922288) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 120957419880486) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3440987) (lf 7305793459875714990136) (lf 13221568645)) (node (lf 1035927981531652258) (lf 1080966176089964602) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120960038027460) (lf 113254932742184) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577896691) (lf 1826924) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723143) (lf 89619861667856) (lf 5301723143) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 918820095554453520) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 47834326425623) (lf 1080977167783411756) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018101) (lf 8559955857719852957704) (lf 17249018101) (lf 17249018101))) (node (node (lf 5838659591) (lf 878304192388087836) (lf 5838659591) (lf 5838659591)) (node (lf 136901614297269) (lf 810731499300388888) (lf 136901614297269) (lf 136901614297269)) (node (lf 16980353181) (lf 1080966172667084858) (lf 16980353181) (lf 16980353181)) (node (lf 2023647) (lf 1044926379994693644) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230805) (lf 123158389325868) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 1080949679992438812) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 9298167939321234718810) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 103366038880306) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 1098981670956924988) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 138551552344136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998018190) (lf 1080983764853276712) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936101522781798452) (lf 1004411580903374904) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10035172900632860393480) (lf 927831143100301328) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702591025331) (lf 112159850070032) (lf 134702591025331) (lf 134702591025331)) (node (lf 2040033) (lf 9150395804158429397038) (lf 2040033) (lf 2040033)) (node (lf 16980599019) (lf 6789149491433807593480) (lf 16980599019) (lf 16980599019))) (node (node (lf 18143619751945) (lf 4496654376) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916399648939) (lf 918829991696121880) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101304993) (lf 1135020364117164104) (lf 15101304993) (lf 15101304993)) (node (lf 17248952545) (lf 97866467393556) (lf 17248952545) (lf 17248952545))) (node (node (lf 221199) (lf 112163273687086) (lf 221199) (lf 221199)) (node (lf 1026932878448541828) (lf 981896879422521372) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136355080093924) (lf 1004413776705437704) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162419) (lf 107764756545596) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79791760605869319544422404) (lf 3277173) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026049810471) (lf 1080977173353726030) (lf 61026049810471) (lf 61026049810471)) (node (lf 1513271053890682896) (lf 112162266054700) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 8121147479) (lf 1099000917779185732) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 783715955561054232) (lf 14161240211) (lf 14161240211)) (node (lf 65424633258023) (lf 8855247882485865283600) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855819) (lf 1080962874132201524) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 8560117987306438590472) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12416393353) (lf 117660831105064) (lf 12416393353) (lf 12416393353)) (node (lf 33539064504365) (lf 1134990677303164952) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892547) (lf 1008919579919646798) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 7231952420594004721684) (lf 3326217) (lf 3326217))) (node (node (lf 2214830097) (lf 878301994975412276) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 98959536521256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 1004400583371014164) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522875) (lf 134153707094086) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 15570141288) (lf 90119)) (node (lf 10805813401) (lf 981891933230809140) (lf 10805813401) (lf 10805813401)) (node (lf 4899528713) (lf 113254932512808) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 1004418175557320724) (lf 1957999) (lf 1957999))) (node (node (lf 79174032212100) (lf 3449251) (lf 79174032212100) (lf 79174032212100)) (node (lf 11142328850567594819598) (lf 1008923977362178134) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668770955282) (lf 1135006070465789996) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130791) (lf 1044943972181205062) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944596496389) (lf 878301993096364056) (lf 15944596496389) (lf 15944596496389)) (node (lf 135802102669491) (lf 927820693310603280) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 981896881033134132) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067049149) (lf 8560136001704948105224) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 3959644171) (lf 131952334995496) (lf 3959644171) (lf 3959644171)) (node (lf 68723570860061) (lf 1117004867975446552) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 1008923977966157910) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 7748515297854340235284) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335443) (lf 3260753) (lf 7305739408983605051434) (lf 1335443)) (node (lf 30239724216359) (lf 1080971125167358006) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410282221707) (lf 1008905279020367912) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584194665) (lf 13288333382) (lf 7584194665) (lf 7584194665))) (node (node (lf 909820593553129611) (lf 3441023) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1466419) (lf 1135039060579942512) (lf 1466419) (lf 1466419)) (node (lf 2007261) (lf 131948912115756) (lf 2007261) (lf 2007261)) (node (lf 13872528070710259515448) (lf 828737101985054728) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268876933) (lf 89620666974236) (lf 10268876933) (lf 10268876933)) (node (lf 66524279136297) (lf 8265123208911926280208) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766861) (lf 963870381587365942) (lf 139103053766861) (lf 139103053766861)) (node (lf 974943) (lf 12348489740) (lf 974943) (lf 974943))) (node (node (lf 33537051025421) (lf 13086818348) (lf 33537051025421) (lf 33537051025421)) (node (lf 516155) (lf 963856087935942684) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 8265123242996786741326) (lf 7047274567) (lf 7047274567)) (node (lf 3440925) (lf 101166478721066) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3277149) (lf 891813888537444408) (lf 2617319431)) (node (lf 57728185999399) (lf 13691543624) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 136347495497768) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 1004418176765280294) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892722831) (lf 878297594512916496) (lf 13892722831) (lf 13892722831)) (node (lf 33538661834773) (lf 79169669365776) (lf 33538661834773) (lf 33538661834773)) (node (lf 16577650887) (lf 1117012562409111596) (lf 16577650887) (lf 16577650887)) (node (lf 17249018089) (lf 103363220307976) (lf 17249018089) (lf 17249018089))) (node (node (lf 14429659287) (lf 963877533110681628) (lf 14429659287) (lf 14429659287)) (node (lf 16711622837) (lf 1008889885857480728) (lf 16711622837) (lf 16711622837)) (node (lf 778331) (lf 117661435084872) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 990893079265738764) (lf 8658067553) (lf 8658067553))) (node (node (lf 121508719730837) (lf 138549404860460) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663171) (lf 9297969746852769595420) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 9298276029010826690656) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162411) (lf 11946262578) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 8560280149878373056580) (lf 7305658333200028598407)) (node (lf 1053937981793255562) (lf 123158993854560) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7584096335) (lf 1135030259721961512) (lf 7584096335) (lf 7584096335)) (node (lf 16443662517) (lf 103361341546556) (lf 16443662517) (lf 16443662517))) (node (node (lf 1812111379) (lf 1008913528579162128) (lf 1812111379) (lf 1812111379)) (node (lf 134702859493557) (lf 1080943082922672144) (lf 134702859493557) (lf 134702859493557)) (node (lf 1794139) (lf 1135002771931070510) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 747672312182259720) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428896601853558792) (lf 107214463729704) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001394393243) (lf 819738699897421848) (lf 138001394393243) (lf 138001394393243)) (node (lf 942183) (lf 1080983764853276744) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 111060607123476) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 981880387217866798) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768226848834) (lf 7896134290838605381660) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742763) (lf 122604674187272) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 127555966140476) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 8560054953404329705510) (lf 77978150488493595035746308)) (node (lf 10805780625) (lf 837769597188259894) (lf 10805780625) (lf 10805780625)) (node (lf 57729259970569) (lf 131948911886376) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960495) (lf 122605479493652) (lf 7449960495) (lf 7449960495))) (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 11745419407) (lf 1008926174237950042) (lf 11745419407) (lf 11745419407)) (node (lf 14698569875) (lf 963870381587218476) (lf 14698569875) (lf 14698569875)) (node (lf 16577880247) (lf 1004418179181199434) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182836931263069331474) (lf 107212584845336) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 135801968418983) (lf 1116971880478736400) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 1135019268364009524) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664395965) (lf 7748524298456525225992) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537361547) (lf 138549404860456) (lf 10537361547) (lf 10537361547)) (node (lf 68723570745373) (lf 8265123213309972791320) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315726437) (lf 1080983771027472474) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 8560280123490093989908) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3277139) (lf 7305793452179133595690) (lf 872488965)) (node (lf 56628540153895) (lf 107214866546746) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058124478226456770) (lf 112162400288808) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 140753663541480) (lf 14093639762) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9887652990688889487364) (lf 95668450910254) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102816619602099) (lf 684626313029550096) (lf 102816619602099) (lf 102816619602099)) (node (lf 2007189) (lf 117661435084844) (lf 2007189) (lf 2007189)) (node (lf 136905775554793) (lf 990866690986311688) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12147990677) (lf 783715955829489692) (lf 12147990677) (lf 12147990677)) (node (lf 66524279119897) (lf 9150666003643397701648) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980386013) (lf 8265069186607118663734) (lf 16980386013) (lf 16980386013)) (node (lf 2105591) (lf 14093533196) (lf 2105591) (lf 2105591))) (node (node (lf 51129237020685) (lf 13691805740) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548449) (lf 1116978477548240924) (lf 1548449) (lf 1548449)) (node (lf 16577798375) (lf 9150666037728258162766) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 111062083518506) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 1098979471933669432) (lf 4764917767)) (node (lf 1333122667058085896) (lf 119859854393416) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 43435743043599) (lf 131955086458920) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528306159669) (lf 1044928579018416170) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 13892706439) (lf 878301992559493136) (lf 13892706439) (lf 13892706439)) (node (lf 64325524332597) (lf 1008885487810969616) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798001593970114710) (lf 1135030259721961516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 115457848393736) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 1080953531236483100) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487979) (lf 819738698689380376) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 136353133035592) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 891820483057057804) (lf 17249050873) (lf 17249050873))) (node (node (lf 990895282853224602) (lf 819750800632234030) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1459205866317692932) (lf 981870486714122268) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 108807456308923179341512744) (lf 122609103093823) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391789) (lf 108863999754296) (lf 3391789) (lf 3391789)))) (node (node (node (lf 22541666164741) (lf 3342701) (lf 9003056054142271029322) (lf 22541666164741)) (node (lf 59927477723179) (lf 136353133650040) (lf 59927477723179) (lf 59927477723179)) (node (lf 6510157841) (lf 95662343831596) (lf 6510157841) (lf 6510157841)) (node (lf 16712114405) (lf 1004413780731969604) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659219) (lf 1134996725959720976) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 918829991159250960) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 50033349713947) (lf 918834391621746740) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072701) (lf 8560054936911655288840) (lf 2072701) (lf 2072701))) (node (node (lf 10268893321) (lf 107214866432040) (lf 10268893321) (lf 10268893321)) (node (lf 138001260044443) (lf 112160387170328) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 1117015860944044104) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 9932996628) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 1080959579020197934) (lf 1269903) (lf 1269903)) (node (lf 127008023109831) (lf 9298122869240100470812) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 1826828) (lf 16040943819) (lf 16040943819)) (node (lf 3309881) (lf 111063828348996) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 8560118003799113007142) (lf 1335429)) (node (lf 1843361) (lf 927841589735833654) (lf 1843361) (lf 1843361)) (node (lf 12175328519692063694914) (lf 95662343831592) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194343) (lf 14966669354) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885804043) (lf 3416479) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971407) (lf 1135026965952036954) (lf 131403384971407) (lf 131403384971407)) (node (lf 2007251) (lf 102259413696556) (lf 2007251) (lf 2007251)) (node (lf 9150697582724241866934) (lf 990907373118521426) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99516071190675) (lf 963859940656201752) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107986675685277846) (lf 1008918476381487120) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1567305453124927516) (lf 8265123228703135580212) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1153060609606779068) (lf 8560235080896750436360) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698111123) (lf 98966985670700) (lf 14698111123) (lf 14698111123)) (node (lf 103916399665309) (lf 9150666008041444212760) (lf 103916399665309) (lf 103916399665309)) (node (lf 7315693637) (lf 1117015866581385312) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 103365233573926) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 8117414170323392626744) (lf 4630618117)) (node (lf 100617059360903) (lf 963877535123947578) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 102259413696552) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896979) (lf 15570108511) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301739535) (lf 878285499884830736) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273753084066) (lf 702640709391581200) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1098999269451923604) (lf 136353133035564) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 136905775456441) (lf 6789068426640514777096) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3691192343) (lf 819744752848519196) (lf 3691192343) (lf 3691192343)) (node (lf 11511308765289616048152) (lf 8264843990133075312664) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139103322218653) (lf 9298167919530025418806) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056431) (lf 16375513100) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280084) (lf 119857706909740) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 140750106329248) (lf 112160655376412) (lf 140750106329248) (lf 140750106329248)) (node (lf 16040911015) (lf 8855446079352376918102) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 11409391658) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 8117477222917199183932) (lf 10134560903)) (node (lf 32438747504683) (lf 131954482479176) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998051014) (lf 1080977167783411752) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936103172250681444) (lf 1004418177570586674) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1140973577) (lf 112161125957648) (lf 1140973577) (lf 1140973577)) (node (lf 11363716799950966136852) (lf 819734300642869264) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16711950551) (lf 810743595270570030) (lf 16711950551) (lf 16711950551)) (node (lf 8255266907) (lf 134149546344456) (lf 8255266907) (lf 8255266907))) (node (node (lf 13745439023113) (lf 1135014318951071772) (lf 13745439023113) (lf 13745439023113)) (node (lf 94902964506261946789871642) (lf 1008889885857513496) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8657838173) (lf 1008919572671742024) (lf 8657838173) (lf 8657838173)) (node (lf 17249018097) (lf 1044956066809085964) (lf 17249018097) (lf 17249018097))) (node (node (lf 270351) (lf 95668450951214) (lf 270351) (lf 270351)) (node (lf 15369609413) (lf 1134992876326420508) (lf 15369609413) (lf 15369609413)) (node (lf 1117024664621465828) (lf 14966390792) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440943) (lf 127555697705016) (lf 3440943) (lf 3440943)))) (node (node (node (lf 40134926082057) (lf 3457393) (lf 40134926082057) (lf 40134926082057)) (node (lf 1351139265865949226) (lf 1008919577168183374) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1513262256589701136) (lf 819754091852234796) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 16443547829) (lf 1044942872669577284) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013723795) (lf 107212584583192) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 7600869285471334072336) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 927840484519903284) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329235005) (lf 7453313342881852227592) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12416393365) (lf 13691543592) (lf 12416393365) (lf 12416393365)) (node (lf 1126003273486385306) (lf 1008889885857742872) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1876131) (lf 1135043453861691464) (lf 1876131) (lf 1876131)) (node (lf 3457287) (lf 6936741465019331723284) (lf 3457287) (lf 3457287))) (node (node (lf 1826959) (lf 1135002774548742190) (lf 1826959) (lf 1826959)) (node (lf 963883583311200390) (lf 9150666010240467468316) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15772246187) (lf 9932890132) (lf 15772246187) (lf 15772246187)) (node (lf 3440955) (lf 134153572876356) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335431) (lf 3293515) (lf 8560199068592405823526) (lf 1335431)) (node (lf 1368227) (lf 981891933365026870) (lf 1368227) (lf 1368227)) (node (lf 120410416455883) (lf 98960878764072) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 12617244732) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 1974447) (lf 1135030262339436640) (lf 1974447) (lf 1974447)) (node (lf 14832787605) (lf 13690798124) (lf 14832787605) (lf 14832787605)) (node (lf 70926621122665) (lf 134155384815724) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12147925139) (lf 1080971123154092056) (lf 12147925139) (lf 12147925139)) (node (lf 31339772813353) (lf 8265069165716397735952) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709890977949) (lf 9150666023434607001652) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056887) (lf 882786895388639244) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 102265520603180) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091061) (lf 837755296490520604) (lf 16980091061) (lf 16980091061)) (node (lf 16443547845) (lf 1135043459230433400) (lf 16443547845) (lf 16443547845)) (node (lf 3490073) (lf 127554489745446) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 8560172056890246201400) (lf 13221666949)) (node (lf 1035923583015338118) (lf 1116994973108994106) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758972100) (lf 117653516124200) (lf 13758972100) (lf 13758972100)) (node (lf 16846332147) (lf 16375513183) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301985295) (lf 107212047712272) (lf 5301985295) (lf 5301985295)) (node (lf 1482805) (lf 9297861653864642740240) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672326) (lf 1008923970718318636) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141303956283577) (lf 91268592222216) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5838921751) (lf 89620667236380) (lf 5838921751) (lf 5838921751)) (node (lf 12416639129) (lf 819738698689347608) (lf 12416639129) (lf 12416639129)) (node (lf 139103053652125) (lf 1135009369000837178) (lf 139103053652125) (lf 139103053652125)) (node (lf 1958111) (lf 1098969576328445964) (lf 1958111) (lf 1958111))) (node (node (lf 121508719730843) (lf 131952334995500) (lf 121508719730843) (lf 121508719730843)) (node (lf 614467) (lf 1134992876326191132) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 9298239996915272777818) (lf 1908841) (lf 1908841)) (node (lf 3375401) (lf 107764085456946) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 7453376426261984362564) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 113263389204558) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092016033906830) (lf 1117012562409111592) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250566708) (lf 1004413779926663224) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9731956873) (lf 927848735286345744) (lf 9731956873) (lf 9731956873)) (node (lf 103915996995733) (lf 927820693310373904) (lf 103915996995733) (lf 103915996995733)) (node (lf 1843353) (lf 8264961095818015064110) (lf 1843353) (lf 1843353)) (node (lf 16980599003) (lf 6936723444023752441864) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759285257) (lf 13086588968) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648923) (lf 6715425574329711493144) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564941984) (lf 1008923970718318664) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105585) (lf 101165002326036) (lf 2105585) (lf 2105585))) (node (node (lf 188431) (lf 927837191689322542) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 1008918477186793500) (lf 1630279) (lf 1630279)) (node (lf 136355549880550) (lf 945830694914506760) (lf 136355549880550) (lf 136355549880550)) (node (lf 3227955) (lf 108864268189756) (lf 3227955) (lf 3227955)))) (node (node (node (lf 84122371432583) (lf 3309941) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026049810447) (lf 1117005970372755534) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728595) (lf 927840484519739436) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 1004413780866187334) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 878297595049787416) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 9150395787665754980368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407790235) (lf 1116991671688036404) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672121417788) (lf 828737105475076104) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6789122479188201341064) (lf 119857706909736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33539064504349) (lf 927853683625541656) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892515) (lf 1080977173957705806) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 7305757411287486660628) (lf 3178765) (lf 3178765))) (node (node (lf 6509830173) (lf 837768497676632116) (lf 6509830173) (lf 6509830173)) (node (lf 4899528773) (lf 100059182366760) (lf 4899528773) (lf 4899528773)) (node (lf 13429734148749317144620) (lf 846758098034458644) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3350935) (lf 14093746258) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p30386 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1edc0f147b38f6a078a3d7c7b903c51dde3d981e28eeb1ebc0f140538eea014a3b8c77700a5003e3b8800e8edb1db400747698ed2003a3b1c763001d0d5e1d3835686b30e9c1ac435b874e0d6a278c54709e112fe2a484be8983152426044c38a92130a20cc3bf083110761df841c882f0efc20b44878782121a2adc5450ab5456611091588c0b153c30251338e6e44ca898c21f226144e61109138a23b0d1488e51718b3a3fd2874c5bd21d1439e1e390e6a1db192487650ad877642b286cc3a721b1436e2a790daa11b14ac846445f8aa6117a131c22104c5099e110826684cb088413243dd87860f72280c54f0a0110de1e3843688630f1c218442f878e10ba22cc55308b1115e2a9845688bb154c22e4241843e090211ec21f0479090e10f824284d308841344293813a0a4a15ac22305690ae611182b889230f24248423b843e08ea1fdc3c507f5133e2a884ce857b088c15e42b784460ada15dc223057509ae110826a87fb0f141fe43f9878a0fe21fac3c507e90fde1e283f688670f1c2194435878e10d28b7c619211114262a785088a0b153c28245038a9e140a283c54f0a0d420e1e390828abf15342af5153878a454a88bc221222d074e11181d28613087c184516d807644d4099516b8b3619e28b4c16522cf21443cec8870f391ec63d881e2a27b03ac89e479590961e5408851658af619e23e0c8870f8120e642a88388fcf221c3f351638a2634728b0c1910391457e32d915d87a6202c43f515b81d244f28acc28b013a099a8abd10b10fd45562dd85b30d990a663a0829903f1454e03285bd07f9033606680c900550f4e1dd83d2a2a315f4010823ea29f051418b514d8dbe14ac38a514b830606da8a4c19b018207e23d6c8010f59451e107817ea28b1b841b951438b6617728a0c6170c2a162a75dc14506253ae64288885910e2212750ceb91d7606c40d98ea09d773aec0d68eae9d733ae475481af1e0944fe3ee8802a27b0eec01c811122060f4a89dc98d124601c44765139878e17dc2c54edf83ca07b40bf4eb59dbe3ad40d68ea4a26f00640108082a26b007404151338e621c5a898c059048144be2dd85b70e810aae10e82aaa25b081c0bf512b8dc20dd286ac75121a944a63aa83b6a24f169c02485d1224b01f4433c8670ef7212c3bd5123807605d40445121863205140a68088a23f087c2d9823ca23b084488dc39f076d44660c881cea22f17dc0528268a22b1d0c32986fca227164c2e8425f8436024c12f5111960a2f2c0548c9e8ecb09c43b2477f90221dfa887cd8f1b3a14346ca510d806e0f562cb83d48ecb165c2f383bb0436024c01b87649017212c405510b90961e52884c62d0c561d02883c3310cb544161dd81af215a433c881c80d0f2f1ffc3cb51018af215ec376508b8b7a422a22dc54d018e116a87fc761042e0eda87ec7610abd43ee3aa871690eb225444b887487a30eec2cb83d0a187024c86146c98db61d3c3a046b78d6e1b243a050f98536027c06884328fbb223c3ee50f7996617ec6cc50f5841e43ce06380e2a1e33f341228f98a1df3fd42ca8ff6a1db03fc24842ff87520bfa3bcc779100943ae01983d0a1d30c0c84550e78326063c21850e588e6119c58947d391461f4a871c84f0f4b225c3d241df8cfe077a36dc6dd0db6162a870c5ef0c4508fe10f823ea117087c84550df8b361b0c2ec50dd830a13ca84fc55301a2427a86dc6e3091a1412429c85510a5077e1d482270c160a1c0ef8300a1b31b640c58358a1af1ba486ac6150e81434e2a786eb0e814346335871483a7192407f82b883a307440f281d2a17f15b485f8602a19f0b2c07481128ef322443bc50cd8dc21d02865c7510e21432636f8710a18f20d44518798a18b1bcc30150c3805e036c05750c1901e200a1e6c3bb079942fe434888f10b142f6379865ca17717942ff50b987760f5285bc5e704e217fa85ac6f50ac142ce1b181f8a163201c435c88110d51f1e37a865c8ecb097c3e3876510060f52857c69502a20c5a40bc817111e200a856c59900720f52855c0eb02251e4e0ff81e30ab61ebc451884c8d7721c43c946af8d5e1aec3a050a9827219f4853c169214b1aac851c79f10aa222a850c3a9026e19fc18086ab0fca228c44146058dbe1412046c2211d81022e04680110115180635a86c70e8103c61e380f0861316cc18480610481158630285610c0103c62fb80a5086503be07880ef03f1427e310845aa13b154c310845e8e3709bc7d947198e321cb438d509b828a0cec0bf50998aa6116a84bc289054920be4478816901f1d944074811911e1f1a3f8c81110311dce3b987f08ed71dac41748638ba21d9e3b3886290231d9c408509590362204416481f902e223c434476f8ede207a849c7490d4d4246795859d1e651eee44787ba8fbf1f7c3e4c8810f911e2e43c878aa11f052c0a7802a828705340a4802a8283050c0a0802aa11b1b7c0c98504a117019412050898a9e107c22d508781520372149c21f0526098a842c1e703da073a841c18f032610d2840c7330e620f141e3845ea0ff16443508656a0fb07a40f781cea0f741ec83e907f1fd541ee83d82cf05823f2283fc2c51f7941f67e5907b9fb60b247dd50799a9611cc582507788da118c6be43cf87760f3a83ad07320ea00bc78e50759d6641ce01880351d45) (ReplayFast.packedGroup 6 0x48166b984611b5d1e26133861d0f11480e31080d108b9461e09f9186a40311cc6b744f38db213ca895d12b165636ac2328d6ea25744ac5918461161d44ae23784691ab534660c8912a86b7060c36c850f06b6178668c81b88bbf177c2b785e0a3ff10dc22151fd8232049c01551fb8bea09a28fcc10903f606da8fbc6d30dfd47d63fa879aa3e7063408e81caa3e30aa486c51ef85520d628f6c0f3056944162ad91050df947ae3f6872aa0670ad41549032a3bf122439a8504a3630f241e38502a32706440e6518b8a7607b48b951878d060bfa8c2c4270336141a8bac01d02653aa620f8ea8a2c745d40da50c5832e07e2754c72d0e6234862838d1f83de426268ec89f037134663d587fa9a2b060c36a91b1037134363ce877699ff1ffc3fd4c2b83de141a5e2c78310192bfe3b388048a6714cc1518c2a8a672bfc6158533178a33748c28d1c99bb08348e04c2b9a3e47ac57f8c2b1a2a031c2998209178a464c68e855f0e6211748c390f303a2321602d91229857118c67f4bc59a1a14ec2994b65807643f401547898bee42623c3c5b907f514ce2998213178a1e1c68e87610abe14bc6868c850546347c69085fb071e30ac3b082130abe142c28e8d1919fe061423185c7231634523c3c5330546464c68f4533978a2bfc29987871a4114ce8c28d1d042e47ac68f875f230a34742af85331a191e1e8f58d1f03fa1e1c0f482171a3a11a43a385131a2a3434862883b109a156a3c3d1eb1a3e1d7c8c38c8501520e3c3c3855f22c63d323c3d1eb1a3e461c3af829f19ba02d4642838f015230ac1db831d03fa142c8ef8ea9112e05f43c4878716ca1e743d2816903b606e28f5c4731a3a34348c6c2170ec246328f4c5312231479e0c9851f039d479610a91778ea645da8dac26704c617dc8da46dd8dba09a28f1c5330abd478610b918c896b074438c84b50889467e106875d233d477e03a8cfea3bb083429a91c0a3b714e422242b3846e0acc01551c38306470a8ecc18d031e00aa8e1c3872385475e09b8168a3ab064c0e751d383f20c3414d51d1831a04740e6514d8e5e1cd438b486f8c061e0c43744a3a29a128c0e651cf89be022a8e6c68d0e81472e3228740a393184c14251c784164462308c3870c2147160c191c38daa0d6a8e0c75d0abd46fe12b835aa2df45bc20f80cf0196140c247802aa2bf1d4c8af5195832646528dec12d039546ee3a9853322f546e60f78604a36f07cc0bf48118dd61422340c683027e130a308c6d503060e9c289874703fe1514426884f0fe61e9443e835b06b206dc0dc86ff0dfa22ac04985e70c6a03a42ff886910221f743dc825d05561a043088858a36b067428351b38f4a1ec28d8c6ff113f1eb444f51af8cca1c42279c18b09e546860a28318a32316cc8d55187a34234748c89186a35b107c21d51ab80b208fa8bcc75d22f146a630d862ea34f16cc11f51a582fa022a8c8c2a32321468e09c8168a34334348c8875d18560dec10b855f0a1614d428e8bc51a32061467f82a315fe07f403a829f190a337405480b503721e2e3c580dca33f14c42af519d8326141a8c8c3b12321466e2de83faa33307bc0715197830a144436984f2a32b107c28341dd90e61f4c3f981dd0509464e2368cfea323347c6868cff08da11c468e8aff231f08548c6c52d0abd462e36987450dfe227444d87ff10ee13cc31484130c0e116a8c4c19d0dd6141a843d0871139457e29b915ea30f2bfc8c2c46f19fd460e3398710a303438c0dc517f8b3617728bec763100545ee10a855ea2f308548bbc52f0abd45d63d2879aa2e7081c09181caa2bf08342af41dd83ba0d6a3d4d0fd010d0a1e30982868f171e2c3d451498da613c2893c55b0dfe441643e884ea18b18648b790c5213143f602a805703f143e63b687b4a1d7078c42e50dd8c32117286ac01b010543462cc915ea19f186431750c59a32104c861c6d310a942f63a390a18a26156a843c8530ab503fe07f8649057522ae37e85950dfd1e4e2a287929153102489348a7878e43e20efc32703bd22962ca90bc9147165486248a18652428244bc1fd210d22562a7914891231b7486a488f8a9a43f21eac3bb07a9221e1dd90ea910300e4882487984e2430a42ac54721b9212e01c90ce907f1d3c868428587560a1212ec21b04b90f9e1de83e687db0ef41f6430187520c0211ac219046908ce10c8232850f0eac143441b877e106a141c3ab05050ab610e82ac900300e41e74485878212121f4c3bd07d10fae1de83ea89070f0424144f38a8e13ca3d7c8010f5d1ff640087fc8fdb20043f647c590021f123d0c8010f41078e42a81e28f5721543d547ff90aa20fa3c6c8550f191e7e42a879e801f1ffc00747838ffe1e0a3bec7ff0ef91db6425876c9093212c4244831909620c23b8c8790ee121de43c88768fb321e43ec47c390f21f0a41bc887106d21f644b88948feb225c3fa47e3912e1f8a3e7c8970f9d216645188588eeb228c3ba483b914620ea41ac8a310691fce45187f28fcb228c3f2487190e221f2423c871108d21164408844904b2204412481b9102206a3c0c8810f01208e44888228f73223c3dc4763911e1d8a414c88f10511cae455872a90bf2294395485d91521caa42dc8a70e552166450872a8adb216c2b647b990b215b23dbc85f0ad91ed642e856c83c7)) (q (ReplayFast.packedGroup 6 0x3944178095083220244238871101a1e0c3b7803b02ea20746f3c65b057e04cc0d0928f015920760ba854d0aa2206a3b7d19b1c6a003471c84e90bca153c6f3840f08863522006c4991c7239bc73e8e730b2218cc7218e7b09d20efc09e881d0ede1dac3da800d090d390e2a885530b52169c72191531cd539ee2f28e7aa393016404440f58aa2153c07a51c581e60aea8cdc4af1bf1357e274926e85c7190c07982e305752f1691e8bc507a92106351888510b520f66af84671ac11ff602885ab07d513c60aa854d0aa21392025c6350f2e16641dd82cb109603a432e865b03f6061428b82ad055614442788387026e20f442087e70ffa1ebc87b804b238945a609c82030e8e45a42ad5199866242a240dc69909c9000e2f2882d0ed6206c404841d00060f52866c0470ec5341e2a885530ed92f0e6848bc30a1e341a84ac27124c110c62a8854f0aa610c421780230b0212426f9d277101937c62598712889f153c2a9844d814a17dc21b40bd897a12ec227844d21d502e605c80bd0ec5374e2a8854f0ee12fae2a8854f0aa60fd41fb8579003610da5cac50f17012e4618d834a87830f045ca8b8f0a262e425cac50f0a222e5259bc39d025e073259ac4af03952bfe39c873307421c5a451c0bf239121a639c8733106719d438847df81d618cc87c47cb8db2484c8f840f581ea12423e4c5510a9e039407580e91be637c432484908f8f37cc6f88771879243b23b6c05b07ed1c063a387008ed31bac0ce83768c7317942b6c59724cd145e31c86d5055911fe032919a87cb2fac9078bcc87832cd49058b3686a71d44866425f95fe173a05dc1e52331014e01e803f002a004c23f83d9252a18cc0298eb301d602ec15f929b05a63b1c2528ed1035e097c15d864706a63b34219843509ce141424381e5210620b442290f3157a2f2c237851686a700f401f8eb3094a18cc01684131065097e768847f06ba489c76084351d9a13a42f68487212a04f205dc03d007e3acc01680bb221642ac0d78768817700f476a863310fe22943b44053807a00fc02980eb1d65014e94a80530af2178c319803d00223b3404a80bb105a206c946841a84630a2411f413d812a497a05dc03d090e13a43b440538bc618cc01e803f005a00441e085f706a60a9c7598ed51d8203ac2ca82710436024c3e3876d04be097405d80530f7102ee01e88690ee1014e1e088290ec6121c242813d017608c41f290d90fea014a1a9c011002a00b401f803d253217dc2f186331baa3acc6e98ed51d823b0c075859504e2086c04987df06a61db412e856d10d61dc64518769894a3b422b6c0eb0c660f0441687910ada1da424290ab027a02ec11883e503521dc23b6c5790bc60f043e587c910621db42b6848509720f9494b47df855a1f7c93d5299a5324a6e76182cb1d654a6615f85f70b0215e431983c105760ae41a68eb31daa3b0407582d10436024c93d8ec50f960c0c418876d1d7e121402884b9252f0fec7655295807a3b5a949c5b107f11ece2c082688ee31dc43d9529186ba445a419c0eb1d9a3b4404a81af09d2121c419882d0f06206c42280ad08324a3e2348516a51b111c22483f91d954a2e39b85008fc349bc41887e0a5131cec3175287890a00241f652858af60902941c2670af208fa940c09103c505ee0bd817103f149fe04a85e5083549f62d3840900920faa3e3c2d30f8e06b443f910b215549ee2f3827104bd49e63708712a4ef1e5c08852758d2a4832939c3870cb949c610c822d045e43e2937c0ed0c76121a927d24f10b9025e438886c8097086404b804b001d49b62748486a4d705d40455269901642b2933d0b9216217fa3e3c6330f8d4996350865aa4c7102c1e952618bce228a92fc4e90839219e03d88670b9d1fc63f8841aa4bb1604135524d84ca4934131525b8fce1dda92cc139191e495e8518164a4ab160433c52538bee029413552518bda106a927c54b017e078a926c5790036090a925c5a707cd4926262924780b60fea922c1ad0225490e01e83dca48318d4074924105561f843ee910b10f6441e8838110a4830c9419391578222455c32d523f8c860ada91ec093016148ee25586cca47316c41fd523790e2196a91ac059047548ce1d386d510b12c1e9198b071aae11ac5854b0788e6119c5835233961a35642348d6ca4632f04680838719e5472e32391caa45f1b5437f522d8eba45ea915c67d0d4548a6023803300fa1de63bc83cea44f06743758504a20b1d1c88252258182030c015418d831e0634911c08100fe00aa8f1c75323c548860c186d506b1487e10b888ea43b1a0c09f8300a4370e3c12b91c4a433144c0dc5217827219f426052158fce1fda909c7f510bd4846153864b05e52d562338b548bc3060c1c385e09a2b0e1c68a45e18bc247123f6c7ed10ad481624b84ce9ab7481423684671ab52fae236846117d5483e2338bd29b7f35ac2368dbea30307fc0c2850f2302156a1adc1ff06b543de19481370cfe0c02664d0f71b292efe2e2904c97732ee4664850f177d2ee62868513177131b62e18c6ca41b0544267520b8a1a2ce2904c20302d1323e33e86a681fb04dc09c8c8e81f303f407c81f8a40f06440fc4daf83220dda591cb231b5e35cc2358d5a9b5f11942388dae96472cbc5918463161d47ce03991d6a37b14ec8de91f30055) (ReplayFast.packedGroup 6 0x1d0c32986a6a4bf099c922c01300360222920c67f026e43aa909cfcd24263b1291ec32f17f90f5685883d4a44304245da52198fce487286ac01321a9484e2018fcea41f0ca41988bfea41b03cc15c520b97fe30441948b3aa3e703bc09951e78ca6413a8cdc67f0d55465602d9292a307202c0264295852a188a8a9c0f70571447610481c884bf016c1fc40b184be0f4a005c113001602c2889c0e90e55443600d8266a1db0b4492042b384460aca25ac53f096943762c892648977165425d50c5807242e284ac1ff2431423610091f29bd711bc6f5491783fe245a3bec50f0ef9418e29c918284bb09c412e49198d2a2462789c38724413c2e10691e69e1314a48ca4e9587764432447c213111d3a4e06390dc9cff1d5488e4e7d8a9e423273dc40508163fb2026c593009939ce62584691899097604985e704b939be21180cb08b139ae2cd86c12285397e2d685af0e8108c62d982309c8b16749214e118a4a3842721c67f05fd38462448e0e960f2c7c5834e0f83261412705c2d11dad381e03b8325241136a62be85750bad2ca603183f6964307b40f381ca963f2c8458f846508e236a258fcb21163e118c5944e058bde10da590c46f08da11845904e038b6a0fe2700c05f03f137f66fe8b1708ca35f26fec46f08c22c4a6fdcdfb08de11b458c4dfb962e11c46ca4deb88e635326f3c209018607e26e7cdd11bce373c2028f0a9bcf379c6e8c40d1ba1379e6e78f089bbb16a41194dd18822101c8314dcf88160ffc7894dcba3960aea6afc553018e07e248cc4972419245e287855a908b245c48c858a8a3313a46af8519105b21144164d558c3a162a5f3c0a309f610d2538c7310e6e1c4244ac20f112a29c49114b0983060dfc3a581ff0a1e156c428884d109e22143f987a50d5a436416581b694e3153c862481d841243ca40dc20b076d1df60c2877c8f4307fc0db477d83fe06e23b7c74b191d1cae31a82aa8daf15342a78d65179e144c6b546578596386a306c5510a9e143c6c245eb8aa22f6a2e8c0eb24d9159616e82b8883b119c65042e38c8619e2086c10d09563892086c5bf083a183417185eb015a10042c980d9007203ac1e9880d100a1e5c3b385d10aca043419781128c1b0b8c2f580ad0802164c2df8def001a00d407583d3101a1e5c2b2810d0656044a2b2c4a709d90b8e70e83ad05c513b66f781af1c690b8e2df8e1d095e0b8c01c80ad0802164c1e9880d0f2e17ac70984ed01d600e46f78e210aca4912301c28906ba46ac2bc82648bd7125c71844ed85ba13b22b2ce1b058e3882276c73903e2190c18182b9056e0eb400e84ec8ab3055440d44ed84760a241bb40ad8aa2154c05644eb87361c5225fc03d239112f636684e481b315442a980d8883b12bc171cdeb001b37e471e800d1c72113c70b84a91c6a0b8c2568e2485c7179c13880930b1e0eec01b841d1c821264718910d0eca200c4068807069a20a43c1886b05c602c43018e1b0a2249ba25dc6f30cad10761dd90952162443220ac6330cb50f9e254844485b7008c099423588921ff20d5c37f24e504f66838e28809b103c443400d801a12a4026413b8b52011c124823281cb164c93140d98b52169c056ce1322a638a2026c00d1c72381402684a51c02164c01b840107a6200c417844924fe383a03dc17d09c90136026800c809f10fc2a0404d9c72154c2a88e0322a637ec6838dd1094a380402684a71c2101362c88047049200bc20783d3101a1df406d807a801b38e42a881eb03e2150c2a9919b001a382c7028dcb039638441df80950b22013470080372172200c40688050f7620bc3be87830ece0394027841d0ad617a42f580d91c06454c6838dfb1ba2011c20780ad04921d8c889807d046a04ec34d86a10d3e0f9c0b240d99c22382c7008591006e42e4401882f012a07ac0f881cb009e112420c404f81ca164401b90b9101221c4401880f077e372c2a885430a9e13a42768e07079243b46fe821d0c6a036434d869f0f7217a420a885d107204f425f84c10802013c1f5413d8a9a15442a98da30a1e2f9a072c5510aa616a42d38dfb22a6380a06cc6350cae1bcc707404d809a38e205ccbd50a1e35ba026c4951c0e13a40fb81eb0a9e02e47018d071ba2038c208804c8173153c2a9840508923552006c4ad0019013606d8b08801b38d48cd8e390e721ccc24c800d0776164c01b804d01723a3c74a86332172200c06c87b90e22110c74986f314e103662a885530b52169c72291531cfd02e671c8593093238c401b813d102e42e2026c499009a3a3c2f28e9a809b38d48cd800d1c721dbc0268ddd081e02e2056c0370356036405640b983ee07ac06d843d01c62c12026d19b0ede3a546e78e35001a00dc71c85932172202443888031052203c2b585690aca0eec2a180e50dae13ac6838e7f0802013430682db090212ec25e80b9087a1cac28686570d3e21742ac81e28e5715346a543e78f421caa16dc5690aca4a1a026cd071cfe05d40348dcf0a9a150c2a983e707d612f4026843d1afa2dfc2ac8d0d02c5039601b8593217220244238871101a1e0c40188290a9e154c93784871caa002c07282db087a35ea16dc175007615342a78de70d42397c16d843d026636340d0846901591dbe8cd85e51d3e15a48cd8e35001a00dc71c85932172200c41484e9090e))) (q (q (ReplayFast.packedGroup 6 0x119c65a5299a53209cc1378f22a5334a647945077a75641dc2308d7ea75b005c00f80889c07016c70153aba0ee36529d4c5b508a2097a9d3c05926f54d869b08bcaa74b3cac0d68f62a7473c841368f90a2bb166401c915d0cbd3c6e78d8fd8a7433a840d99388a73f0854879539d835a3db29c3d3871da116de2db823c852b16dc14a4f1b9f4e09c4793441d994e10746524eef9dde091c76c4ea59d62091c7524ee7a73a3c6c1238ee6a73b092c1229020a7373f649cd8ed48eff1dfc607539b848a3e8294cc27104e63ea243ccea304e23b023bfd299180d097643c877f04b94c461cf9310a70b4e1476a5399818a038a9cbc20f01c54e5603b8168a727118c2368c54a7234c4c5bc4ead9d5a10047584b978b92171c5cb538f89a60fd29add35b1a99494604d9250a71b084c1cf9128a71709147d150f99d4609b4760405180a243e29c4cf3304923c829c3d00104923e729c2cfa10492401a9c1c04700923e6a9c0d37f1da63afc1238ec4a6ff4dfc12582451f3d4dfe7ca82491fad4df62cb8593200d4dee2db823ea6f316dc148823ea6ef18cc86853758c6619729b9cec71fce09247cb537188c63152988c73726214dbe533846d14d5312e2318c4aa6db31149b5cc3d08ce310a9b4c5c90b8e366a9b3cfb504923e42870c45121c14d061119340a6cb00e4868486f8bce09c4049886f015d407e224901ea6c7165c87753038cea4c0a9b0cbe108c62f629afc1291dbd4b7e96f84e48ff3102c202903c8fb31fe43ec88a2a6bb095c45153118e624c423d0c1850a1e1e829adc4671a890a0e12b82829eab100c7aa47e986021fa41415359883e11629abc1e703e6038a9aac5c30c51122e24584e4a5c74b8c37f52afa55e0af26adcd5b1b8636ac2318d6ea6674ccc6cd4e439c86076c1ac53538a461c429a8c19322e54d3e57b846115e54d3607f9274a69704bc0e85349825e4be2850c74321414d1e2a4867d21d54d160818164a6870cbc94b47e98fb21fa29a0d2af00554cfe6fe8b04a63b0abc98e8374964b11845924bc987022f228d7c7370e6246ba99ec1cf09520722995ca6926562982989d33d26262dda99ec46d08c62e2a843c513210d4abe39f80f7255d4cbe050932ea0db0f14836533b8b6a0ff299ccf6f05963f1a38bc713094e1c5a99bc643057141b61e3906d266b031c22c533388ce3602998c32f25e536766ce851317c14cbe2f8826aa65b16d41fa46238ade188a693c139026e349a311c5710c454cae2308a48a60319cc538506d8afa4c02833c5c31e3241b420190669ce739cc56450b38e7e4c5497490b295972b3c2308acaa653017c1fc53278be2099a992c2a9230d4c8e05081f8a64304fc98b531f854e436298ec1ed062d4c6e2908500a45b14c4916531980360fe244fc6d30a22061444f52eb8ca61d2c97553178a1e06143c952cb8a264b2c84a53158be20992989c46716e14c4633a8712934b269c4d2858aa61f16b42ed530d88de2b7a985c01f07f149b693684071ec9417e19d905ea61315ec2c08622913f06dc44f9114a60f0c5c18a814d047d4a5e3a381090a264a5a982c0fd0f254c0e29c8710a5e71d0c0ff92f2a603160c31152ff891a107c28052fd8212495a97dc191072e0abc1ba52f98a76074297bc21f04460c5297ac7370e621c4a979c38d25e54a5e0fd855b10a2213c3ce87a5252e0592979c5130ca64bae975855aa5e316b42eb4d558c3e355295ec201257914d629a917a936b14b4447471f8e3e4ad24cec3c9078a26d493a899ca0d323e447d858a938b270c4e2858a937b26ec4de858aa0bf0ac48a7471f8cfa20d444186aa8d5b170c2e48c0e8d531ab438f86a89e1b3c34834840f20bd4bbe193919aa5db064c0e54adf95be118456d52eb90a2213c442887d0d4e1c8c88a52e9813a099a973cd5108c2360a703c1371c0d4b9636981850dfa4b8e44f81b6a5c3486c0c187b18fea1ec2843d087245d4b7696e84e4a5bf125426752dd891249d295ec0732579495e92b86a6a5b70d7413247cb8a8e1f2a96cc46519594b5e011801d01a54b5615790aea5a7054418d51e3842e478a968c493088539ce2aa8e728e0307ec3a18513210e1c02967d2c71eca102493647cb87521f2a966c3410d994b2e871855aa58f3db49639008a593016c22c52c785963f12962c3ff1fe54b0e1ca839f05754b061d4868323d6487295fc2091abd4af609c92b5218f431c0b450a3826e0ca4851919aa577118c65652b582724ad295cc1ed06354ade09b8e42a56b0f84261c67d09854ace09b8164a2c707ec8b18164a5374a6c3cc52b18cfe0ca43554d0d9a1a0592952c7eb026e4a92957c0fb03f14ab6231846d1975428e8518168a0971be437a904aa5571224272448581d61212954c74b254f05a485186a6a54b1e7c0b452a382a20c62950c46d15c94a7e1548ad8a53b11c42318adea5371f94180526381f6498a94cc4671819075636585de82d70d74178416782d607540b3529783b606da94acd1315fa11a468d52938a76110a947c4e50926133a946c50b08894a1e03082409ffb0d240454fc185963d6a7b2cffd1eca0b2c7e0527b968204245d052778bf63542939c5270e214296032823e98a717ec629508d8cfe4294846526f8ca635ca936d29b1dad499e0ce81930749499603184c907f5498e1af82baa4c3) (ReplayFast.packedGroup 6 0x1b2c5c791cb1cb642bc1928d32904b13d423d841901f2002c0f780a3086a10dc21c8e77102a186422e83ef27d52056633930f08b9204e39381d903c21c84853476b8e76114426744f5892612a427a47538992114c0fc44f59c7e166471784830ed6202485690b9006e37a223ac54b0a8e151423a447b89a211ea24fc40d1bc511ee24f8e3f0016106423d852109f20f1c2a185450952135426984f509061dac4048813102a299c3468752902b38fc27a84830ed6202425480f9104a11ea409c0f9001638fc2a28815102620968568e0c9027175c978868d104d13d626984d5093e11ec27c84f508320f1c07c800b1d32209440985d725e2209e2d8851490270f1c40988258a8a131c3468e8107fe294224fc521093d11ee290847a902b4dbc528447b89a2151423d8d4a9027150c3a9c6190ebe1d0223dce3f09ea13442528e71090620ac411852309aa11ec73c468d8b5e1a342c5447b8a8a2e0c2a587530c4a11ec06a80730116376a3a9c545199114569f8928e883310642128429093f152c2a284d11af911d62688da68833152c2a3854509a2369c2108d8c882f0a2468c40f981f238fc71d84191c4503e625280f91c76189c71f854b0a8a105c25684951c123a5c3198483105620a4411887b08ea11ec021841101aa398c8d28de0882f38ec3138e3f0a96151420b8411093d105e71f85911c76189c379882d1026152c2a285151086211c424882310da21fc23d85fd01aa15a483f8ddf007a016c042849502fa398207cc8131c7e38ec20c86270b2216fc2a485451cea20b43798e71082e131473688150822376c9d480f91b16361c6c487530c5d205671f88871c75204e71f8e3b0832189c2a58545102a2094734924b102611d2412c8151c76189c71f854b0a8a12544128e36902b205471f8e3b083210147348e85105a37b240ace3f1c76106440a8405104d205671f8e3b08322054413c4a51cd1205671d8e3f0832492c40a876b092612946ea44198b22102c20c40f980b6151c2a185490a8a1314924876d0af6107c2298db3092203e426f80151d29209640788292496120c7404813904a204a40fc257197d010e16890dc801738fc2b7800b0b3a010c4138e9d080a10447448de5007a016c70a44178bca105c40f85fc9bdb12547404ddf892a377a413c4a5092a38cc4168e2e9033208c40c40439c3238fc021800a90431d5c31743e980b60222021c59d0a96151471d8ded0c4e11d44108827105e211c1f48e2b265210e402153298a961514a0f4e37904211d2713c03d2789387e22993289c33002c2ce8e369c2b491c26a80889bab120c738400b8016388a443c54b0a8a189c24fc475104e211c28a4419a842152c2a2862708e90fa62a585470831002e71f8e2700160fa46ea88051046152c2a2847701b637b21f4c58d110e3752021c5151c65002e71f8e271c7616342a585491c2a010c02d83cd100620244078829108e0fa424185151d023a1424f800a9c2b163470a8803079938564148483284a002c6fbc03b02ea020a005ce3b105e105c2c68e2b1c5e37dc85680392846203440487970f06211c28a8e3309ea37b470a8e1f035a09cc169800a9c2b42b44068797284e02a4138884b1c2a4a4470c542984f20a92a13c5471945509606a858d2847152c2a2847728434ff41e644838c66151c2a484829c4f389c711482d8a8e15243198515105a120a28ac5470a8a1452713c40d07fe389c71d4e95842a0212713cdd51d2a389a28ac6f30a293a562b79247098a38bc2a385490c66120c3b588091d2a37b220bc54b0a8e179420b524b8a9615249254419812a1062a0fcd4d1a8a352ca0ec75d219d0aae31d82aaa83711cc2358d10a67f4cfc6a584691a89506698a9417a4a64262a0ac68b0e8146661008071233116f603285bc87470e8c38c54138baa174c2c554118d121b32a07c75d0c32157c0f4845ca81b2b0c0398b3ca8172d840388af28b7b16f41fc4aad80ee01d45565409995631ec3298ca8a3f70d948fd4fbf9ec60b2c7df54078af215c42ee5405a3960ada598cba100e22cc25f6c3e117d9500e2d98240a80307ec0fe8ab0a7ff2dbc5828071187511f623e93fd904a201a31ec63f0c7a1d029fdc1fd071e02a40dc52ff8dc64bfa9fcc11d025a0332143c0bf050d4fde34386850b154fd63ad834727dd4fce33e86aa86870d0c8d053f183e61172261c13909854fbe1ce881aa7db1d3c38853eb89a617729f4cf1d05963c927e0cfc11f494f9e10480e2a7cb0fd499693e38b721d029f0ce5f0bad4f7e2e18c28a7bb10dc22053db843e0a6a9ecd11705354f5e02f83f6a7ab05140bf53d3878e0f0c21d53d18c1621629e7c5c30d554c2e2bf930aa79b048c0e653cb810e015402d845ca7930fd49e3c3fb00be42629e2c05b010d4f0e2e488a0a7830e741a2881aa77f14f438c52b78e6e1cb431746db8a7a045633a8718821f17542e986da821b043471c4005822a00140874c678b62176a5d5cc670a222eaa0a0c14111291fe63fc903f07fe411214ac5f105294a8e19492b6a0bf1a3c82f50a58d2a4a8a68cc5bd21490e6e1cd8d18817b152c05e516fa36245ba9dec5c50b924eee6b68d670a1e2f4a9dcc74b0ab542c685883cca76f091c7ce53b5802a007404453b3a5323fa29d8c5ad0b3a176a9d7cf2b04e23eaa9d5ccad1966)) (q (ReplayFast.packedGroup 6 0x209e2bc858105764c1a412c8250a660cc4610482586560cbc628481f8a62487a40ac913122200aa155c0ed0555204e39d93a706311dae2cb85930b3241c23acc57f0aee1762394c22127b51c9e34583168e4316742d885dc8cef47640e44641a75e3fd231fc6c122fd175e10d80930ec5014610c80508a9715442a981e08a132d245d68109185113d61d68fbc893f0c8c154867f0daa127c4419260893f1f943f98e4288eb144c0ff910488330d1c88d41d98cde198c2c5400b8a92151c2a58419001611d46d0400b8016076428e921e83c316c41fa41d98016134427a419b8336207a005c6410a1215242a2854b0832368c005864b0e4e07640f087211aae16f431f84c709aa134c5c58dab0bae127c03492a7063a0ca48528d2e8baf152c2a385451b4e29e453b85430b62145488485d68c83151420c854b0a92368c26a85450832152c6ab85491b46002c325872703b207843908b8b0c8236ac2558919108620b469746418a8a10642a5854909a6368a31fc4ab0015157668e86fc8a13002c2cd859f0ade10642a585451aae205412f849e8833190420c800b0a12129c75445098016106435e87590c8218fc398872d0e5e1c9c0ec81e10e4215242a28d8714ce29a4325849709aa384428484550aba10a41f786770b15190620c87610a8a151c32087290a9236cc26a8b8f0662316a394c5470a8a1d646b287590832151c2a287290eaa36f2394c7290eb210642a385450ebe36e42fd8cc28e5319043b5888910ee1d6420c87290a8e1c842a2875f26aa36e23b5c00b0c961c9c39086a68eb31d8420c4641883219042a385490a8a36cc3ac8db48c83134420c800b0a8e151435e8dba8c7f10643b0863f0832002c35e875f0956151c2a28d650a9236cc00585730af61c9c0ec81e10e42175c24f806909aa36ec3258b8f254e199c1978d168c7f002c32084190e621cb4284841f1856383c3b085490a8a361c00586630cce192c39381d903c21c842a284d50abb2f7c5c18d091b2e0cbc97e450988ae142484c44558aba117220ccc2b0016209c31f83ef08aa20942a2854708322a3c39085430e4e114431e8d651522192c0ec81e1095613542698b8f1b763634210858b0b3619dc24f8d1700d20cbc953463f8a8e15144128419104e002c325872703b2078439089191a6618fc333866309aa345c6dd8d65171e0c8c2558843254d18fe41288270832151c2a2863f08aa2a3c548800b1aaa11740f98d8d0842162c34892048c7f002c2a385450b3e166c40a8d6488ab20942a285470832002c6c684ab0875106641384550912106222ac827104a107c31f81ef08aa477c424463f883e10a4413882500161514415876b0e6e18fc53383c7001615142c5859f0b3621b46a58d950cee19bc24f8d091b2e135403485c317060cbc409476b904e150c244850503da1dac3a084c708b9209e41388250a8a15242a38db3001632fc27ac82509e933ae1a0881a997f107c24b8418904f20942a285490a8e209c6d94c2b894e002a593c33921fd2a160ce86eb06e929461a48211076d221e2d8924690db166c3174843881a101c734449f9086127c73b4849818e07cc2a1874110920f141f7800b0a8a299c28a859b0c5e37ec6a54849899e13f422b4847863a0eda421c40b0822376a416c329254d20ae30f83ef08b9205640a840b080a39a240fc19700551096212931a90231864987450983de114c284475386524232371c45708b21cec2aec1f3099d12360f785088907115c22c87371855106628085030e6e347a07cc19d1021002e41280f90a8e1514246800b1aca13542698b8f0ea636ea005c825091a03e42a585450016355c26a84d3171615746d5400b80161064412848d0a8a120c84c845703de0f1426286e30a06148453344838016106424680f91c7e151c2a187310e6e1864269848927c214047488e99094a120c73b80031d3912362a48545104a10642a58da3213e33ac2a38db301f2002c246909908ae032c06783fb0af216c46c385212312350c135881f1c9d12362a48545150a152c6d185471b662a1c39b8d55091a1404413c5211b0d2096268921f0a36151c2a4852d1b091b8e22b9099098a0fbc0f785090a2b1b8c373858a88f7186484c44198832134420c847b0a8a03e426a84d31706365c6a58515189910662a28549083211ec6c344198832487a23dc47b083e209420c85490a96151490f8da2904b1344412847b083e152c2a284d31b55209623d84d101f2151420f854b1aae13545c5855d8a2a315223dc41908f613442ae48159d0e0ffc73b455d8a8e15142ae841908f603e426a8b8f0a8a151c6dd8d650ea7316c28ac0770a291a36063845c8abb1064269847b8a8e15242a2921f1b6510662a385490a8a106423d855d0a5a36ca2aec54b0a92151428e841f1b451456198881289eb15242a28d8688f710642a385490a8a361c28d8d84883303e400585470a86151420c847b09ea209428a842f086a004c04f83dd1cee1a3422e87530aba3632346c5470a86151439887370c324f8426b8d8c8a2b10e427a80f91cee11ec005854b0a8e151428a84d11b4e36e46b28471164e031c40a451589ea10e423d8419078e134407c8e770016152c2a38545151e369c3468619104e16c42e984d50a29209e2a28547151e162c2a385430a8a316c2ee84db0d8e) (ReplayFast.packedGroup 6 0x6040f681ef099e117c38d851311e6254c4988947128a080c1d581390cfa1c0238dc3c50e6e0f1c0f7845f0e6a0f240f684cf03ca060439686cf0c9629041bd8747076e0ce497885870aea160c2be892d20d226c498246d18c961b443a385550a8a0f141e383c90a26429c479895301f246c42808203127a06040f681ef0e6a1b3c39b83a708be133c4a28947027219f43808d1512611c06309924e8da300942c18d1504ce1c6c001c3c3078e0f2452086cf0daa1b4c368850114722a544a4891b07221c04082905120ae41640018486908f145c2538103073a07423f0c1911d09145e25385171d2a04bc3f088471d2a00942c1890b0a1a34544f4839d1d0a064451c825704ce3dda6ffca8324ea287a485c39d1f091f8674a87e1108f26e42868f6a8fc33a540128583070a34541338e85032228e4286871a8a2f192c2aa82bf079212bc423837b05c20b9c48591571f1a3dec0768a410da61f8428b4a4188ea441410188f292171d1c1e283c7079246c428081ed0e6a1b3c267831708ea251c49c88f312a604e433e83290406495a423c7470aaa0f141e383c9108e3e047bf8dff1f063e1428990a711e646c42808203030207b40f787350d9e1cdc267845f128e02f44a248478c96155442391571ed5211e3a383c5078e0f2407c91b10a0207940f687350e5a133c485838711e6254c423894692171d1c520890b146e211e33e81390406211c92b52c3a58644a2a0cc8f125da2a029fec50f03fe1d1c97253f1878a0f1c233933514954fae36a86d314714f861d593db9a2a27b29e7c6090c1641fe53c907f13d94f162988944a75f04a41a282eaa7534ea429d853d14e54ea64a1853912ad4df619f8d1522a23aea9bcc3ab1a2a27329aac1f10e814d363458314902f0ffc2248e23102e49fa9a1c19106e14c5e3a39316a5971d1c965497d92fa0f844bc47d5855e0c5418987350fa94ca6305860913ba41fc5305323a0fe27d2990c7350e254c6e5169275151926c64d880bf132926364c8896712d6263497ec32325e54bc61d483ab13a14bb61e283c726694b4e1e283c71d2d455e853915712ad4a4e5538a0913822a6c551891f12a20e3c9a1521586560cbc4c651cd87860f1c29c843a9a2b0a7468a50fb87860f1c94950dd8a4a3a5268ad0fb1a2a0a7c8e6921520fe14ec86e8a60a39b0a7c90a907f128a11ac4a84d15a1f6473490a8d1520fe26c414f846b1381345614f8d14a4fb246c07c890a945f0f1c1e48a2f01f2293a68acd1524c30f0c1e3843f14d9345690a850b20fe498493e80a903fa1d142fd8d1508d628d2930c3c9078e03e49309214a4fb11ac540527981523ca2930c0a924c23cd42fd852d14e549860d0804f87860f1c02751cda1f60a7c297921520fe473292dc325144d47368e68a7908d62a6a92ac3c5079204dc09c8a23249749d45435215a42a239c29688d8a45f17ec917524983ca0eda90ad07f11be0a7c23388eaa1f743ec14f88d5004215d41e1857d00320f1404385db1b9d48162578718a3e30f0c1e28dcf14b11be69c293870df24dca8efc20b074244a28abd15715414736234847314f9462649c9275128d455e2878a96a2370d1c87f510d8e9217148cc4fc3a00a3f0c1628fd4a1f741fc1e183c70886298414f90dd88d629b2863c39f0229429e85385110a262a42853c94d0a1a252284ec3c3078e10fa846c51f1d293c5e2748f16a0ff18841e283c701a2117a838c1ed03ce07327dfc8cb00e2259a74ec3c5078e186422f4e999fca1c6e38d90029d2f186422b4e95832646c2748c0d1213905361a0868b062e0c540fa814d26f21d02744c68b062a45549834e87830607fc3a5891710a2213442788850fe61e9486c81b705860b2c6474e8584160e740e647ed840642843f692a282d705ac17a4e81840e4bb273cce791ee20b247ae4e79858e0b4c7e44e77a7fa11e273ad26706ce4402738c3191cdb16e434a92469cd30cfc75d4e6388ce30f20a0c081028139862dc8689248d396e27e84b69c9f118468d4e038c32380a721cfbf1fed38fe09b8329241138ee2b89254885b032c2164669a6fa3fd42c78ff28cc31984334858a9c6f31a41978c288193032405181f89c671a2434a834a9c5f1d5493c4e2b84ce098c2fa83749c4700dc1e94e199eda0b1c7e24e158c6a0ab2706c0371c13164c2d480b0885b10b484c4ded9e6606bc7b64de98272431c2614de58c324cea6f1c5b31bc121d643a86289bc305149434ddf9bbe378456080771555378603a80731675377e6018adb00e22d426edc69525a5375610893d494cf413c5338f4a9b7b0aa48f89215230d36e62f984f9086917de05285f704cd001688580049b6b203c93e43438d160d0a6d5c67d279d369e09b925b254536860c183870371362e30c83f108b929463ad8a509b134d348574d8584c6032ca0c4d578cd61c426a1c57b0ae61772699c5512399347e8e582bc86af060c1ab4d1d8c6603ac8ab4197832e123c2814d17851e08fa675c35f05791ebe1d481370f5d1f560f683748f9f1f3c3ea47238e460d6265fc74b264130ae12282490d552e3e37090fa9717098c1328023104d2a3e11e823b0af24432533c271205124661d68fea893f0e0424f49138eb633aa1d1c53f07452446131809d264521261be82571f51210e3a1882d844e4f0a415c61f248d)))) (q (q (q (ReplayFast.packedGroup 6 0x2146d485870aea160c2be83c70cfa21144708a89149a06940c4420d841a072a177c39723250a061d383ab1a2a1f844ea42338a92151c54140458d9e1b5436993eb25f6011452788e315262a5450f85c30ea508768468169078a0f1c742818103de43ac22c8915027229d20b4c021003202146d4816914ae11ac46a416987860f141e48169034a0f8410e823305de01cc475828111d90bbe1e183c50792248c48f82818b86419c274906a84670f141e48f1109d23c3a10ec8e308e22a4a0d2c5870aea160c1e1857d078a0f244228a8b11c22a2454180730b863c5c83341698b0e15d42c1857d078e05a41f0884515162384544818980e6170c78a416987860f141e38f0c82af055c0b488bb23ba23620b4c75d245a463c4a14157a5a6055c9e293d314c1055e232894123ba2922073c06d07860f244928aa912ae04bc29884b70c96134452e8a8d01ce2a9c8ee8a7281cf19f41e283c70e92170c351888b10724ad45408471017f4cd4478406d800601b455080e714e501b6001806d123a2a74534816911ce34544f692ed14f202fc309815682d302dc0ab93cf15364b4c53c861327b5055e3a181fb24aa4f841e283c70792055c5488521236214040c081ed0e6a1b3c2679347150d055e3a181fb24aa4f841e283c90a8e1b4c0c281e324822174511867d249502de05b80b520fd039e29693d280db13441e183c700da14b4221406d805200840128583003229bc40a8a63135e1d0c0fd8549027219f41c78d1504ce27741d593b3072228cc36a818324361c043fa8a6110be4b4c9948a6c808b0f1c1e4927c800701b40ab80450a261d1c0ff855b109a1fcc00183c70792039c68a816913ba299407c8a33243626ba0b4c5130e8e07fc2ad884d0fe605a454a89e90312040c0d28a39243626e20d2c5130e8e07fc2ad8851110a1f9c3ce81a5143e43dc71f92b1049226020d2c39103490626289874703fe156c428879d078a0f240c4816522d204dc6ff4189866226020c3c387229505a6289874703fe156c42787a507860f141e383c901f2148425b91b10a02040c0c081e503da1cd439681b7099e0dec1c38a37076e0c748b440e7834215541e183c909ce039c081804f096d039e289874703fe156c42787a50b0e15d42c1857d0f420e3c4e287470a2606140ff855b109e1e9468a87a1071e1b4c07381ff0ab6215c2a28995075602d43c987af02722672073c0e711860a8c4e040e78e8e156c4298545132a0eac3058e9510b901b601080190052009484e8814808b000c0148021004a0f0c00c83c9008a23cc09784b70a762052022c00307860f240228953025e12dc29d8a6e808b080c0ab8747000615542a283c3078a0f1c1e480450f321e7441a88510ab6142c25b812f1216429c07c91b10a02120c49e81ed0e6a251491984cf0896130c4a3404582ae000c1e283c9008a49d42aa84e4808b0114198832912d50116101874707860f2403684b70a16156c4288885008a38fc073893880db040c0978165026e24e2022c2030e8e151415f83b907860f243f3804500da05a409b867f25464ac487b81650d4e08740748591049216a40238103006242ac25b878f0a161eec3ee87b90ab63774119884d0c1e48ca0b4c3c3079224e409784b701cf14ec50a406d8c6e193435340458fce080c15f83c3078a0f240228165026e24e40978f871f16100c509404584061d1c2a283b907860f240818031096e142c2ad884d10ae011407381130f1e1f740c381690316062411988b10ec601b450942338cfe4a8c70a86a6830f0ee41e383c901f2149449e88ad1272061c86690f6808b20ec2858031078e0f248a4816901f2149449e890b127248cc35592a30f5e43dc14085a501d2011412482330226442c3de416987860f141e48a1f2562293c204840f20c1055e0ab816927510696157833905dd05a61e383c902d206140c18a9701f229120b4c92504062aa43a581570a16156c426892502b2080c2a281691a2a27e20b4c3ab0eea02d405f941882b30f141e48139026e4c6a001c003094e055e9e98a728007345428b8847094e1b442aa83c707921c6c280915707920f1c28086d10e8e192c2a2800306f6055c397875f02b2248c48d88f311fe247c3698917070e0eac305884d10b219f433f88df120d05663af837b07920f1c28087470a8a161c2ba85830afa080c2ad884d02d20e1c0d289c50406156c42888850ebe1cbc0ac876f0d521a9c33f88df144e170c50948df878a0f2493a8339263a28da0acc72f063a0ca40ac88df13aa4c744e848df8e5e0eac3c980b3017e420451a931d143105a64a989311292254448583ab0da64f420abc6d1125a1b44325800311f60dec3a38387034a26c489b815702d222fc4b180b507561e4a0b4d13702ae080c2ad88510f3a237c4fa88c7066201c40b449b1804a160c10983b704ce268416e837291bf0eac101855b10a22214325913702ae1e4c05980b5017e23b446f83310d523a742e288ea82af040c0ab8ea08e37155438d91b122ae23ec32586cf14820dec39b872d0b0e15d42c1857d125a06944e287470c96080c2ad8851110a3a5435389b106620eac4b14e958cfa19fc4ce49b18406156c4288885078a0f1c353831d02b20edc3c981e908be26c2485c3c5079219f433f91888e371cdc36787350e8e15141e283c70792) (ReplayFast.packedGroup 6 0x13c7dc8fb11f5e0eb47d4837d05a629147ad80f909522a5c2748fb2809f283468a89f9003224940148257148a042c0998393009d042e1e483c71a2a27e412b8a4501f22a5c1e29275151a15248a88159078612dc08581570212255c0b4c393041645820abc3ab078e0f247b38f591ed213bc13d8d0c8217080c0fd8aa10a62255a007c0250b063454133804513f215d40018a0d155202fc492832f1166161c33c83b9078a0f1c1e4915113223f6c7e88fa71fa63e5432a864f04ae096c12c82290456089c52287b7145a03e493a8a97151a13a42408fd5001e12a40858f5e817f011426f8aa1017e2972022c00302ae01142c385750cf200a42c183c30afa00641e48189026612dc0b4899911f62714496933103f604244de889f0a3626e20b4c0250006055c2c18d1504ce05a40d2c3ad276505a61e185870aea000c33c83c9003201140148189026612dc2858d1502ae0f1c0d283a501f2087428b81691246240c329900a82d305a42c385750cf2120c22545178786161c2ba80030cf20f2400c8045005204cc25b85fb14da14b4949448389064de44e68a09140e182c2a386d323ee224c44d885910ee3f6434e862889070cbc8f3444b82d214cc4a98a95154607ec08486d3030a090e2fd92e2843b00942c18d1504ce01142ba80030b0e19e41519137048608747ec844b227621e210ec21d242a259a225ca671fb2194c7df88788487248c48188f7065a194c533421d841a248c1968902841b0cac1988532834b000c01285831a2a099c0ab93b2831306942ba8003004a160c68a8267034201142c38679031243ec1068a6f00520084012801914060cbc40a420d94ce280c3298a6e8313161c2ba8583078615f44cc88fb138a0cbc32990432052413c0c48f4a834b0eb42ba800302ae00942c18d1504ce06842c38679078615f49d98999138a3ca43299053205a41740c4c0371789055e1bd815713320e141c78a01009e24d20abc37b071a0e2c1c0892d1342013e10581a4808b15d400185870cf20f0c1e48045041a0e341c5892d0246062410e8157096e14ec027420d804a160c68a826706f6161c0148999070a0e3c5008935032236bc1b8872d05720cfc40d404f8b0e00a419f82b91cf2280a022c04502fa083400184df07860f1c027843f140629a4537894325fa2852027c04526fa05141088d150006161c0108019010e45448d0872f0e7a0edc06f926303f101161068d150006161c2ba867909be087422581570952013c1e383c922a247c48d093810e6a259c4c285010ca60112027c0210afa090c9c0804e889708742c38029004215f41e2831d067e05dc12182b923e2112c9678a5325e62502225c96705030eb49b9420d8006161c2ba867907860f2409184b70a7608740c4815723e2280c329891882af34542c38029004215f41e28dd504860ae49c081568313161c2ba80030cf2048c1e183c9096e14ec0be820d031108762ba857d0bb90836108858700524df415d8393034b064499e4189804a160c68a8267140626bc5378a150ca60c8c533415792ce4b3c4ba404f925226344c24045930224a436984748007000c26f804f14ba013c02280bf878a0f1c230846f017e2a02027c045009e055c0c4897525da11844bc418992ea11bc45f4157800606249e0875f02ad062600185750afa06242ee81a5063a0c9c68a915127821cbc3af91a108da289a0d2c3c3078a06940be8dce834b0f0c1e287f88313000c0d28189040a4f043af8a5727e223520d2c31d064e34548a893c10e5e468450941898006135452690dd00061d1c09483c30792293c286855b10a222143b7864b096e14ec524404f808a013c4a0846d12a211849698944809f01143a3800309aa07fc289855b10a221343f388850fa6013c1bd838f1a2a45441088345076e1cbc3af91a112be34540ab818913b227944f889d1064e36aa0c4c18914ae077c50941898b9211b49778a2682af29642368aa2809f013c00184d5008a055c289874703fe156c427887d0f4a213441d8155057e06244dc86d3030a430c3d0918123ee22ac8a48095006a03ac08887910f0221ac0578473217506261e18129079212dc29089ae809f0f0c0018129079213540228157096e013c1e183c9096e144c3a381ff0ab621343f980250b060f1c07c852104d24ecc1d682f1054e3c4c51941578a261d1c0ff855b10a222141e383c90c96129c88286cf0daa1b4c2808a2f15062a544c085c92455011652985750afa17740228a9b00db11c447392ed08c629e2022ca5307860f146e7802100320a8c0434003800601145348003008a01b487d894c81cf1d7c9f7404580da039c0ab804509a206240d2852d128506969e98942831308540b483c3079242340978531096e0a049e982ef0c964fac0c48a49046629bc53193290b8619f44204189a7a629b2022c06d02ae00841e18019078a36a404280451b9e2502022c02100320214268806d01ce055c6d4816907860f240978531096e01140c48201231a23620c4c3c3078a373c48741698e8a1d0c5514045a11a05a41e283c7041a07bc022860708be29f43058d1513c101168468045050208cc0b4864b034a08740c48841089623ac2e188d4889702d468a89f10b86276210ec8ed14fe02d499141a5a11a01141408233043a062452c88ed08e22a8a0c4c0210032)) (q (ReplayFast.packedGroup 6 0x35c45e885111ac909ae23f82599cda4682115c47315b9056601e808680db000c37286e9282501462d5805080d7263c477807514b5013e11182210dd60de2014c1510d2a4a3a00cc59907a5000e00184dd0032013c5294019809e00a400c404f8006137400c846d00d900a69f88258804b01dc75e402187fe3d9200cd261005201ac027802500320a8c46a40199a2a00842be824100060f0c00c83c50546233c04388c705aa089c3658ee31dca1004770402980520354001825902b108a62548f188053013c00c802101aa021c014800307860f146e786cb04d501ae027898900d622fc4ba846525a625e2035c3c51d2625e40018021078600644ba806b0112373c365822880d70f1474989790006138c2308984809f000c270802505ae01ac0278287045600842be824105420f1c1e483c51d260ee21e3c02907860f1480a840320250a1e010857d04820a840148975142627641138f9480d70b5c01080250afa090400183c50d96112c52b8975121e284c150806b13b2089c7cd80251426295c15089d9044e0f147498a4b078e0fb480f8593050d0fb61e183c708924072143c2270052000c34c85a70b962184143880f0fae48641f6444b80061b2c1e183c51ba10f2603b88ff044e241a1dcc00309a625f216bc3b911ee0b5c487402580060d0401243b9877223540388974877301dc03988be809f262448f8029004215d41e1857d00320f1452b80890bb601dc0278ef285af01d445b42d580520f0c1e2826b9de60ffc77a422b80520f0c1e2840d207908a601483c5078e3bd42248ef6809f3bd42008efc804b009411482d5138200a41e183c50546230c47d895f00e23bcc77a83ff134d009668a80250b06099c027802907863b1484e8641081a2922027c22905a900a60278d1500520c7401085750afa00648a885db045202249c088f684531384001404f800600a4151804f116e138c114404f800613840274229a5a64274995404f809e00a496984651229013e014800309c2243a014c22b009e0c740018587005215f413582bb04521a2c68a930684d709ac22583b905ae0f221dcc26b063a0ee2225c26b063a112c1dcc5750afa0a8c2ed83b8889709ac151925b13110f26511832513090ee6001868b0afa34543ad8213076e1b34170930685af11b49f842d580420064044426b804a013c2c18d1504d6008400c8155010a0f0c1e282d512de22fc4ba896312be01cc12b8eed07fe3baa16acd1522a20094027858304d6008400c8155010a0c749cd909d149201dc43c89ae8457137400141f58e6e1c520acc4dd14a502de29c883e809f0c740018d150eb602dc1db821303ea056402788bf016a258a0acc0030eb60edc0f391510465013e0fa831d1a2a013c001875b017e02dc1e483c701f243fc0ac92f1045604dc4c283c9078e03e44c89317130107d618e8d15009e000c3ad80bf016e0f241e380f921fe05641db821303ce0cac192915103ea0eac11988cf016a08ae1158a2284671a2c18c422b800628b450f931709a604e450d41f593a21f544e6415980061d6c1db821321fe253445d846f04b102de18e80030eb602fc1c880b7126a0cac49440b787920f1c07c83c51a2a0c7402780030eb602fc1c8822924ea08cc1bd81fb03ea0cac084822b1302061405b815913f2272447883ab016a02a412dc7750f4606d205bc1fb0006061428891f90f461e944278243016e137492a40b78006137405b42438e8e156a115c2a3132226044c4895f0a221b4c0c28745048507d60fd83c9078e03e41e292750466000c3458391009e1d6c68a857d141a281c4e69379133228142888185027208ac46582a322a24c1c18c836103ea41b4a0a422b816a46cc9fd4229845227f4195896a84530c941908966817f0e4c40d404f80061d6c68a80250b061b841ca83b703ca099c1bb4003809e000c8e68a6e809f02fc1e2804f078e0f2437182290005013e0278003239a298a05fc04f0006134452680bf22f24b4c470846514e902fe027800309be13445268da922ee00841e18019078a085405f404f809e08ac00184df239a29a2115c22b0006096c23791cd11b1096e115825991aa11a42398a4b25a6295a115c003009e137c1e283c7266a08a68e6932a843b0dfc2878e86839b1d2c48b40b7929a4f844738185016e1dd2027c04f0972000c33a839f09ca062629787188217459c9dc404f809e042c00141578a5e487a085d1cd1405013e027810b00520084012801927a62052085c04f000600a40108025003214e440a40bf810a373a027c2bf0006161c014804f041614f41d0810b039a41c40c882bb0742477c68a914d017d042e001804f074214f490240bfa2a22e42027c139065e0afc33e80030052006409980bf0216055c0fd804f1299055e33e832f02720afc00c80290266042c2c185750dde161c1e1857d079205943cc879b106a1f8c90b8157096e192c7b58189137a478c4d74189878e0b5416b8f67071214620abc52f0a7229a2085c3c307921d2c101925702ca192c3ce84b710a2142c9dc40bf8006042437783c3078e250c9d4843a809f013c8dd8942809f25044968d15004a160c1338021003222ec0428073008b21e476a4003808a000c4e4400f87264d0a001c00f004a160c68a8267008a15d40018a0d155202fc492832f0b0e19e41e383c90696) (ReplayFast.packedGroup 6 0x2164261860907be11744ef4517836e23f404c82a3118a2584100807106624a9a0dbc223043e06dc73489ce836f08440b0809900de274c10f81b7069214644e58e7f024227dc49789930daa060c2c18f130b0e231405485750f5622742be89ef12c2145c17c86711e7d161e03789d30a32272c73f89f7036e0d24090892f0b063c4c4c98577043e15fc151896113de17ec7ec89d70bb60be42e390208b0701bc4e981b7069214644e58121125e060c73f89f70daa264c0b080990ff61fcc3d588930aea231415189ef0afb1d142fd86fa8aeb02a484a84e313d514660db834900de14644e941b7836e08442ae89608243088c090839d05d515764f983270a2e27bc29bc7590b8a3f5a28bc06f13a61d7c15183b71326231427789cb073a24bc0548f2689df0aa428b41b782c201bc4e98223068a13bc4e5416180de274c0db806f13a605844978383132505862ae8339139e0d1c4f9867f12c20d1447e831d013201bc4e9822102c20a8c4f787590e92171435288830fca4a8c1a78fb482c315d44fb855d0672273c1a288fd026e0d1c4f9867f12c20c741bd809900de274c4628161040201c408192a913d614dc0e8457580de274c1c289928abb0dec03789d3044615744e582ed05d619d44fb83870ae9157603789d306fe0e0449791df13ed06de0db89ca813302641bd864b00de274c111855d13960bcc4c983830aeb04bc497416191fa04dc4b0801f0442005c462808300e205843cc87e525460d3c7604161840201c40b0455d813201bc4e981b786fa264a04cc1b7139602644fb865313e613d40db89cb013227dc32989f300de274c111821f269a273c28cc2a912c2145e111831f1f7513d603789d304460d044e784ef855213d204cc1b713960264497806f13a6088c1d084ef030e244c4e782a91f7913be04c892f23be0e840db89cb098b2584462806f13a6088c00f80171f7a0aa44e7833f11fa0bfe04180711d8d06de04c892f0c96088c1ce812f05e5061e15184b8813302644fb8187036e272c1cf84b905460bfc4c944b992c227cc4f783998eb217147f342ffa4f223120dbc1b711fa061c4f981a1004e005c15f832f021204cc7af83ad1ec106de0c389f3013227dc03789d30446087c73f89cb036e3aec4e7832305523eea0dbc09913ee39fc4e5806f13a60cfc4e782a9044613d20c3c09913ee192c1118187139606dc165810905a23eec1a488fc836f192c04c89f7030e01bc4e981a1004e005c26e89eb036e142c28789e70dbe20fc27088fd02660eb427741b7813227dc26e89eb03fe192c0c3806f13a6060c0db84e10f461fcc3d387e7139601bc4e981830342009c00b88fd026613bc18e8341139e04dc154872305fd061e1118347073e0bb204cc1a100de274c1118027003e087c00b8099073223f40fd84c5020604cc1a3934d139e264c28b81870f56227425c89ef054625844628083064a02a40388ea68a2f144c26e89ea898b0684325806f13a613bc1a383ad098913be111821f269a0bc44e789cb06420aa40848f7887330264377864b073112e63a2922e87330d24528806f03420e94082c22301db04a417840998c96088c4f986531396024447e8129068a0bc2048c0910a2627ac8c689da812325840fd89f30e8601bc4e98223043e0cc44c980ed0122273c6ed833913c60bc409c9344812301bc4e989f30e8607ec048899301da0cc404c91d681db1b540c187990f361fcc3d2887d238606e413886fe813315dc10f857f00e223141d6937f05461762048c33103f61d0c03789d304460bb417983390206273c0c383c70f4d01be4578223043e0884027800f13ce24bc2a3818509720e641c889f706e20dcc28886d303ca07b439a872d06360edc4e7831d068e0d141d489f311fa25843a1867f03f604dc048864b0c9a19441798103020a06dc3d387a30f3a1f9c41d877510b2058495190f72186452404c85e900de03b493841058972088c110800f125e0e6408289f68123088c110800f125e12e41c8837103ca0dcc39683b7068a23f410f81ed0e6a0c6c4e7839913ee0d1c4f98961063a013c4f388af012204161c78992812304dc0fd867f0e860ea43698511030a151c37e92e50aba226444e8893020e04143f388850ffe078c42c92a321ee1a948619149012217a431d85c124e112e61118221001e24bc2c48577139612e48a2837106e627dc0f2872d071a0edc2628feb0cf213bc1a4810911f913be1118221001e12e48a2837103ca07bc0f883730e5a0edc28b89f7098a24bc4e5838d009e279c28893fd09de27aa28bc9f7098a24bc4e5838d0b1215dc00b91f314a219e47f544ef9f0a14b44ed44c5925e272c1c68027002e194c4f9834911fa04cc0848f608973272c1118221001e24bc02789e7030a0dec1ca89f70a22131447e81fb23f2042444f87ad13e6137425c89ea898b272c26284df13d513161ca89f7098a194c27089f2898b0e544fb82230442003c497804f13ce1b4c1bd84748973013c4f3850f03fe215c121404f833a013a1ccc22304420e648a24483883e3482240c33927dd077612b860b03ba18a2225c1fb1e26144c3fd885304850fb639a872f072249241ba43c98e96466a1e3c67f026e1e743f3888502ca4a8c35383c5820648421e1d3331b2d0ee6262847e85af00e42cc90ec85ab1ac435e8740850f))) (q (q (ReplayFast.packedGroup 6 0x28a44c58921044e01c413e834f1db502660358b271336035400f8017004e39fc0418099069e09ec4ad827d80de087c110822700e23b6213dc0271cfe16242bb85850afe41a204cc5890aee16142bf906900de02d41d5800b1b4d01ae26184ef137601ac2a2892b03fe088c1108027228a267c0c1806f075615d41a783511cfe058447c89c30e96026418e8339133619fc1e38da704fe216a04cc02704461572035c4ef1376151449581ff044608840139145133e060c261806f0756087c7cb8fbd04fa09ec03589bf0e9a02644cd85cb12b60e644e1406b843e3e5c00f801700d6266c15185c11182256c17f88f880d701ac037457da85201ba277c4c3012209b41378f348987130c2be89bb054613ba2bec4c312b6130c1118221004e45140378279054a26fc109860b225215f42ba863a8afb0c74013806f1cfe058419c88f91386266c11381370cfe1fa22aec67505d9130e110929906e308847db42fd84420e0c9d942a18a2247e20dbc207279904ce3a2860e80d7089c4ad402780de088c013821f0442005c03582a30c6e0dc4150895b138e089c3a284c3001e0dcc49586cf0e5a0bf40db899702aa0e3408481331ee5130e31b806b0542271c3a2806f06e2256c11382a30446087c4cf86d505fa15744cb82a920210bf6037895b044e182c1d5821f02c2160c3ac89c311f2171433f90f71c9247aa150c3710c6e01bc10f82a10bf602442f482271f410a86150837100de087c110898f1486089c12b8f9085430dc431b806f043e0a844c7822709863e5a150c22304420dcc367800f009e0bdc037860b043e1d142fd82fd05423e8217ec06f0756088c10f8e67203640d411382fd12fe249c42c8511112647da1b8c637044608842be800f06e224dc515899b071e17ec7f4457d8afa266c2d380908afb01bc31b860b0756088c10f8ddb0b8215f44ad89c711f2267c4d987450daa15242e589c30cfa216c44285c506624fca2e5c223043e172a31dc2211f5115f611093b30afa290c111855d07060ce4175812f12a915f611180910aba15f41c2833905d604bc49d463780d60a8c0378221130e2a944df8637044e28941b88a3d070a4eca1b8c223043e08841b983710e6a4ae231bc223043e088431b8a3d001e253c1c78f968c6f01bc10f822104ae0e14806461383ce0eda307c87523ed182610591d48b970d049a645c18446087c73445a794560e1450744c380de088c10f8221001e0dcc1b8873503da4e8c18d82a1131e089c51542a180de17a41c78227126d0a0612b896c836f01bc2c485770b0a087c2bf89c720d208445288583076e270c33c8997067e194c4cd82271f4501ae2c485770b0a15fc15085c1098601ac4ad8075134901ae15085c10986005c00f80870aee15fc035897300e2243452885dd036e0a02035c2a10b82130c035846f0b4d130e00b801f010e15dc2bf88bd11a6130c52885830bba172c14045c180d6169c00b801f010e1314277c5890aee16142bf88c108de2692150c06b0b4e23bc2378a5a80d713bc4e382a100d61312277c4ef04420a842e082812766256a2e0d0ff0aee15fc36585dc89df01bc10f82210bd21704277838f07164e8c4998227164e24da277c5c10c1217a403790ff0446007c2bb821f0afe088400b899f12560dcc1b8838d0e6a07b44cb831b02c20d144cd89c3010623e411387430bba4f0c2774609870a0e1c49545c18bd201bc3b083ab0446007c10f8221002e003c2ae8f0b164e4f040b080830a320e1446089b7133623e44e180b50a8e062c1138071040217046d3451991a2267c28c89088bd3088c110895b071e0e144b6800f124d172e111822111920e041c688d1001e22e22e0c34f1db1169e54f85a71376088c110838f070a28ec007894a8b4f02444dd45a5842244a22c3c8f51d7625a2140c21f05024e020dbc21f044206da2c1c223275d15f61c3838f133d0586111834702c106de0db90f904da4d9a2bac5750afa267c1c4893a8afb0df41bf892a8aeb265c4ff8383126515762ae899713fe0e14505455d8aba0e041c5899e8abb271c1be8a4286ab3dbc1618fc681330d5417d82fd21d501be037829f0131146603884c48a2f1d4431741618ce20bb204cc5170aba058403780990aea1464472457582c201bc04c847308d629da2aec06f0a2e058404c88e914f611a454c451988ce237228bc29d00dd13d622084a5087d13be2c485770b0a15fc469893f12e6269405481b6898b088402244c380ea01dc45a41618ec247840b044b98a3a10da150c01f002e021a0dbc21f030f4e24751416180de026452f8161054229ac2318a4682c301bc46b809914be1194523409981a21884394409184424eca037c961036e23f40c389cf00de274c192809102c213bc4e580990ce23f6a0b0c09102c20d1c27a89ca812306dc47e8161003e005c04884b905460bfc46240918986061c4e7809105ce0ebc2ae44c3830e273c0db806f13a6272c1a584ee812306dc47e8161073e0e744fb8091125d061e261833913960d040b083ad030e1312261c1b711fa088c10f8ddb13c6009c00b934d062a0c4c4f9867b0e5e1cec0f381f3076e130c4fb91df073e24bc09989cb02120cbc7af44c3836e23f44f9813902c2026403789d30daa1d0c28b89ef098615f44c944c3836e23f42a4806f13a60e9c44c8893106e) (ReplayFast.packedGroup 6 0x2d414089650756009c005839125c225b2140c281063a005c111821f0afa0cbc190898b269a25a22bec281002e0c7447a8587064613844c542818fb2005c2be802700de1d7c1d680bf12b60a043db47d9802e009c45e895b124e02a41d68f268faf1b7c93947d59f4a09c47e347bb84e2402a2c3c223043e161a3dbc2211f4d0a860c282a08043008472147af802e25da3d6c2570fb2486a3c8c52903261dd23c7c0631c01116e063939f08b620ac22c478d8eaa20ca3c5c53703951e0636481ca8eeb08240e5476f844a44bc2d9810c8a573fac1658fbc8947082c3aa83a1032639f429584a28eb3033c01547298a721c620dbc525032606da391d09f0b790006000800902211c6e36f87128e03166432d926910fd1bfe39d87310d991bf62da93e28dd30e2c88a41418a7646b2001c00302811986001866083b3000c0ec4515800614520cdc003033519de00186768dcb000c9fc46c980064762087c003021d1af600193f68d77000ca09463b80064d022f4c0031aa9172e00188948b83000c911418d800606322c5c0032449162600191fc8b0b000c8de42b380060aca29bc00316c914660019140898b000c36441438006050a13ec003211d00ae001802a811b000c2c54083a7d23cda027c2d110e21aec8834017811a013c013801f043e005c262827d11820eb428c89c309c223e404183250b811466027827d1182009c00b83ad098a023400f821f064e3cec06d80871db909f6262804f0b1215dc2c2857f04fa0c94193906909c2270a271c41f034d09f6027808d09c614644cf84c500de009c1cf82a3138e26fc29b86d50c161d1413e84d31365147628e888e89c713140278997004e0eb437244c5811a013c111801f043e005c4cd84c5132e183c75d934d11f20cac29b82a31182020c2e044c5809e087c4cd808d004e007c00b84c500d6138c4e183310a6e0a8c4608083075a17060388edc8a6f013c4e1808d004e087c4df87590b8a0eb480b45198722009a262c5890aee16142bf899b00d641a2046c08d00de089c02785770afe1464046806f044e013c262863a8a3317744cd84e38446087c19e934c898b01ac4cd41218776388c01b917c811b01bc113804f0446007c2bb821f0afe005c4cd860f1d764d3447c820d011a0a8c04185dd2701023603782271336087c111934d138614dc4df406b8446087c19d8eba809f009c1d6806f009e089c035404f8a32088c10f8ebb0242013c2bb857f044213147c8808d1f4e17a42ee85db1422138c5108461142e3a4c26d9246898b009c03782570722283a090c04f0a3201bc0138221072204842e0806b044e2334507893704ae02a4791406b843e088431b404f8a3201bc111821f0442183c75d85cb009e089c035800f0dca232449980a91e41013e037801f002e013c5078257010e1af2027c06f119a02d401382230442013c0078395143a24dc51584c503fa02a40c2851100d21e2c9fd46e580de087c113831f1f29172e37285190446087c3078ebb0b960c7c1968a1114520a8c2718a2508da2882372c5190446087c3078ebb00de08844fd82270c6d1b8e2bb857f0bb501ae0378227043e08847ca8f91063e01aa368c4d50d2d146628c860f003e005c04184c48d7b087c110808d1f21131610f939b044213142e582450ca33c841388f908a331464307863b044615dc10f857f054617649a693ad0ca11a8e195865584ae3e9a328c06f043e4e6c32a82270ca23e5232ac02700de08844fd8a25120a17ec1958a2b1f4e0e5412b8a0e8c6f3e447d082711e4102361108fa7048a023228cd3ad004e0eb41cf83910c7601bc1118577043e15fc9cd8519054617649a68637044e28942fd8a2a8c6f01bc10f82211f2a3e4412b86368a3301bc10f82210a3213142e58257048a3e42328c325063e240231dc027075a18ea327d3671d8118ee00f821f002e02249c04637941e0c9448445e9843e08842f4460f875a009a2f4cf91048e3ed22e5c2211e350de639a837883c7078c21f45a79e66160e7da8271200d0d3e0ff834e8aeb07fc965455d8b2e205a0a6c75b029915263a48daa8a8f1b7c9a944ef9bfa4cfa17ec28d05f904861a281208987033c6c5442d81f633aa20cc33f1ba90e663ad841886e3148497f43518c3a10b2066c00304f201bc066404b8a8e012a1a7c747210d0bfe290916e85fb17c4859427f871a4a5a13ec549258109ee0fd90a083c7111429484368123165c2fe406b80de27fc12b8996804f078c1109299004e088c8a2806f00d6024451841e3935601ae03584b5004d069e063909882c3088c10f8137027225a46ed897a81bb0c748ef409986520f1c428406b84460884013914500d624ec037892b2532024612b837080d701ac04c8091004e46ec4d5409180d6009c06e822304424514037821f2532058404885752746089c5938a0e82c301bc1108257070640aa06ec06b04460884013914521fe25b44ad83830349026604c82230442009c8a288c105fa234204cc09900d643fc013822123c606944d54099804e088c11091450aea01ac87f831d03fa01bc05a80d50446088401391450756007c10f8017164e058473f80830132283c4b68a3f121219fc1138071026e0c046ec87eb0f1a078c0d380dc8133035400f801700d6009c73f808302c22c9c0fe806f0446087c0c183830132)) (q (ReplayFast.packedGroup 6 0x38d40fb81eb0aa6129c2498e411c621664306801901d644f49b28803101a20242eb815d10521e5c4388e17090a121c8559375089e061436987431c5a038c04a80bd01b6236c3b140ad80f637e41e583bb005e373400680051c6a0dd42078593093a0574253849307a639047188803101a202430680eb105e20a43cb887126ca1214243865d0226175c34f81850da6385c2278e2d012a1d8c2b58219083602f4056449d801a001471a8e250b26103c89e8e31093a374c720813d1c3512f67328dd31ca104f62cc813c8977374c72543ed800a129471a43c3894a3892006c3c3075a00321e1c0431c823884169833b80f637e2006c00d1c3907c60118268811f00448ba400d800a38d402184a9001901ee00284a91c69010e00284a71c69003672082d11bf1001619d928d000a0554047807b0e6615342a8873d095612f2002c3c3011e38e403d8e1d1c4a12ac720860d1bde00340d7804305a2001443f413d8596456a047c13d09561ccc39c850b0e2212ec09e84ad0a96142c0f581f11c52072c1f6808f0b5512ee25d86f31c7912ee09e84ab1c8110c617882f507220af21e7d0ad10061f7407486352226166485684f910120ca491b4225807237cc40040f58b66176a047c5510aa62fb45f7407b80f603d471c808f086212b403d8225015a142c0f581f10396101428587390e660f3a218c0f500f6023c33643cf8e2216aa07ac07b011e0cec28585510a9e154c36584bb2286350ca03859d09da12da047c2250e721ccc3b7863f021901ee2a6855101ea023c362807a811f375c70980f50a9a154425784ab092e1b142728df91c4a38c40aa803901d6023c71c843109d1023e71283bb1c26375c02382190676142c2a785530a9638a420183cf10061d8ca03808f23fd02e605c8d688daf14345d445d18072044c88183ce8b5715342a782870dae143c2868bd6897705dc25d458782fa12ee2a685510d9613921e1c3cb027b4a3419d40f58b0e04f418e8e411c2638f46fc859501ea086436185ab1c5a17441df87b910f612ec34c854d0aa20f0c27245ab9c8238f437980f50b2a113c70b85ab17d638a22d5c6c3043216aa2c3c13d1c82384c71e859504321bcc361860d0b0e38b42278e1717d638a42d5c3bd0b5642fc1388dee8b0f390430682191c7a17442c3460d8c6618d43068e308ba316ac2a58e288b0f0efc3618e410b2a1ed43dc883110f617444528e311ba6161a361c5e50bce38b42278e168c6315442a78e550ee23a3a09ec13d1c250f862a8854f1cb21dc474d40f58c6218cc07a8e30827b38e428581eb03e237bc00681af0206072c1f08431027a38e439f854d0a9e154c2028bcf17a214341f2851717ad0f865d083e10822375a1f0c5510aa604f45d283e1174d19b62858e411c4a37bc0068103110212dc306cdd31c3517ae2e185c7175d15f62c990c489f342b401c8df289db124401191fe89d3103c91444318492375a1f6c4ed1bf10cee218833b0a9a0fb43f48d0888630cec2a683ed1a12142c0f581f1166e19b21f6c54d0a9e0cec6c68cb309d213e421883ec89f3125c2a6854f0676363465984e99bde13a42278e3d04e2385a274ce2d09d238c21f6c54d0a9e0cec6c68e2d09d238c46e984990bd50f0e27c8df88677142c39c87330a9e1b0c2be866d06761f643fa860d07862f7408487110406192c3358d910aae0cbc92c43c38afa0f0c1f6850f0e491ec63d891be8feb15f433687e98a1621a23eccb95166515f62a987d90afa1434973457d8a9e154c2be8d7a8fc704bc74247b7963a143458a46c38f6e1b0a3f0c01b010d1ede28581f122e51b0e36183c307da1c96151846915791b0e2a7850f03420fb42bec4611a9113e60bb8e1c8787153c39281a107da0f0c27c854d1b2a13846cb86130afa38e2309c4e10bbd0f0e2a686130e4a06846ca8cb30cda1b0c081850b0e721ccc3c6860d07861d246ab8d96878715345c187b7071207ec2a8854d1b0e04e42a78d8d030a1ce4399855302ca458c3cf800d111616fc9f98d5707851ede2a6832b1899184e39281a10c251c96392854d0f6e1f646648e3c8fb3142c57f47b78d86040c28587390e6615442a785530f6e1f643a684671af235ec5bf850d0406360c1d091df0e2a20fc18e864b24b236023ecc54d0a9e443c361850b0e721ccc1d084af0e291ede09186c28e4b15342a783ed09f22f7a361c50b03d607c42a781cb07da13e46fc850b03e207ac0e5854d17be06bc6f7466d8a9a153c32bc6571b3236342888bde8caf195c5f2850d17b9184e2a786128caf143c2898d928c2713e41f6460d8a9a153c5e145eb9bf2161e32b8e408afb171462644f988ce2f842878d8e87db15342a785531af635f42878bd886eb011c02480ac867718342f5431b86320c6c19d82ba85ff13e472d42f9a7463e5a0a0c19305fe0f640a042e386720fb498e83170e5a184a16cc66d0e9e4322142c34727190a0606580cf0b110886168815f1a39067615e82b905b21da20b0c59b0d860b8a07cc19d0dd61da41ba85f703a603e2035c01700d501be1428725237d01ae2c3898f02c20a044b280270afa0a044b2806b12d2256c45e802700de088c10f822101520e441a2896d04ae3d0479c82f91e85161e1408965073e009a0b0c8f50502259401381610afb0e744934161917a08040b0895b00de) (ReplayFast.packedGroup 6 0x9a2395c7350e5a1b32392c7251d9210447f9472588161c462068ed28ccf199c17a47018d7a02b2058c59301611bf602385a910cd1bc60b7817900191b0e1688fea8d6f3ccc3508f368d5f0154964466d8322072a080c1ef03e6040232ec65d0cd91a7e23684611a61197634f865d19411a7e9868465197519b656f8ae48cbb11a4652464d983e308c2308c268c074d3c57d4559827a0ae21a1d1a1068616bc2ee4003894a156407080030c0603ba31ec46308c23712318c46317d115ae2b5863108c6393a318c56b1a2611b468846038b3a183430187350b5e0ab425d460d8c564c3a301c6030e5a18b415685de8c07000c00d8e450086180c22085f3086d180e31880428a97152c56a436f86de09a22acc03d011605e40fb86011a86000c2ce85dd0b5e183404594070ab218ac31684df003639149aa86030bc21b7c9ee46038dde180a318c4ff08811836001859d0c0217742d794070ab218ac316801b1c8a434c9ee4603888213fc376460189c2022a2fec469187917862f085fd1b5a119459645fd88de2c922f0cb111aba11a46b845598c26022a0acc6df033d01b603680428007129401e8e4502b215642bf85790112083c22080df000610dc051816f0019000e21380028baf028c22045d19e4e3f540d78f5e8b573cb47fd82711f59161e7d98f3104e2400a2b5ccfd19ee119c67d45698a2614345e7455d833206540154559807a022427084ba8aa71674408803d09d11546565846508de31522a7c5670c9a1732266c4cd0f0d153605184348a9732042378c7a8a87162c071453783d246da295c14500190a0e305828289e314ac7b044ed881a43c2274c68d2795131626284e9158e310c3468e6289d311b42318acf0d1a3152262cc4518c62b44230868d18ad123621486e7091a117a171c2af07220b8a25ed139087d10962448424897716742ee40cd819a0a6a24ec2890bed121e030805d001912160f790e72106187422e447581c20032227c03b05ad106e37083950e290fb613e812d16410fae050800c87c71a2c96643e18daa0e1c23a43cf993e0f0e93b8d4c86eb03ec2e04005800a1e3a1a9c0050df90cee002878a85ab001416a42fb800a501216bc00523e5032600280c8855b0014300417b800a05ea14cc005122108be0028d1e845b00146e5421b800a18f20fcc00527c907de00287a883d70014a0a41ab800a379a0d4c0051cbd068e002910882bb00141a9413d800a472a090c005240d044e0028536821b00148e940ef800a43f2074c00505310396002889081b3001489740af800a1ada056c0050989013e00286ae8097001486b4049800a03ba021c0050e81003600281f8800f00143c783f8800b0cec0218e41000a02b42cc8113001a15342a88633227a15649b24005800a0f840568599022600e41e9880910e220343cb88030fba001c2df815d009201a4006854d0aa2153c31a813d01d20b5c395884b055a4d9432e83a9035607ec3a1804b21520d3c6d940058aa2153c057804f000a086c2f387c7015a1664089803907a6202443888030fba001c2df815d0776003431a813d01d21cac9b2865d0f721d0c11788a0800b02bc0568599022600e41e9880910e220343cb88030fba003400280d90c6a04f4074884b055a19740fd85e081b3013c0568599022600e41e9880710d6001c00680d9089e18c42f280e50bfa457431286990bbd039602780af015a044c00680e503421f242e840e58dde03640028e350a9a153c2a080ad0796113c21f404f815a1664089803907a62024438880d0f2e200c41480070b7e05740248069001a03ac31990ab26ea44f4027848526ca07ec37890a8815f001c05780e5021a068c37881a90241068e0568599022600e41e9880910e20034306865c8243154c0249195015a385c22786310aba38a2086c219015a1664089803907a62024438880d0f2e200c3ee815d001a150c31a813d01d21cac42582fb055a19740fd83a9045a068c8e1812125021fea072c0ad0b32044c01c83d3100e21ac404887110061f7400385bf001a03940f586f10352043431a813d01d21cac4509364835302b42cc811300720f4c4068797100620a440480070b7e05740248069001a03ac31990ab227a12149b2804f035242a2086c00d015a1664089803907a62024438880710d602bc072810d03d717f42b4865c821b001471a86f5097a124c0248e4d1cae180c72340e5815a001c00686250bbe1a64306870081b312ec72640af815a1664089803907a6201c435880d0f06154c2a68093216e09c431280af01aa2c1a003c0ad007238e4072880710d6001c22780ad0b26385c6f78e3d0c4e42da003ce2d015a00e471c80e5100620bc40780d902ba044c00681eb0c4e17140fb8235089204341f58e9f000e1c042b4841a83ef01246838e8a83d71cfc399862f022602b41e5843f1a9905760ae8113100202b20aec15d008639020aec15d1c5238f4361860d015a16644018113077615442a98c3d187e25c41f187b882bb341c0244113815a00e4024800d0aa2153c2a983ff08161db471c8587008639747468599215a0f3c40688091ca61e5c43887711d0603ac31981110cb61a6427840bd9b6e118c6d140ad87da389203dc57b0ae6176a024c0051c6a0f0c6eb8def015a38e42a58e290806012403d8df9077600bc6e6800d000a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x84c3ad83b692670834196893292d309b427785f72131259e9d28fdc92cb17a422b496398ca11cc56949619e4206b47ac495fa22e427a4adcc7b12af320c2368c8092ab12a48bd494b92960fea4a9c92f02120f9231ec63d1b6211b46d64951870a1612136d29904d913c673c84f0929f14b4222494d929a3d440d88f1e929b06cc0d68f88929744041a949498c424cea473c1ed11cd07160e281bf0019251e66584611979251638281a890571cec41549438ade4592491c533124614cc60d8329167925069078325192924fe4128b428eeb064c3ba493d9f823ee2491c33112451dd629287749277307c1978b409273300c65485c5194d03ee99b80f781f603dc00649378a6624dc60f85c519f924de2e493de89ef13dc9b48c4f0b86314249ac5ef086924ce18f8b6a924f08341908c3491b7304491e8b3a8e9f1d3c36646bf8eaa236a2f7c5ef0d7d24564938914926330ec627846d189924be9c89313171a11845c9492da74e1a32495c5e90d1924a66258c4e924f439458c84691afd18c683b8630924b4a54a0d8af708ce2bea0ecc1d90dfd187e1f48002834f1db4923861f034d24464888c9e92470c9c5af492195622e142398b82922f245c2fb45318a624d2a48fcb4118862e84624844b186d24761b4925d057912f62bc85710b0212f2349c6932355246e6248c3718860f845d049198af215c42ed4917a40603c2456c0371159245658b8d7d08d63652488ccb508da32ca115ccb5045632ca487d0c10ff901462f380508c634d6c6a544b9897211121f2c3e517a218c45f945eb8bd62fdc2e48bac921b17a422e44f79876353c2e28d4c887b13f427b843c92172f842e28be29213440406c4907996a30142e28cb6920b2ecc643838718f1239e0f381c88a9f16442a7406d8eae01b218dc145063519de0138676908b191c473461d8e9221122a9c1ff217910963738424891b187424640038aa6000a2b2c6430ac9106e3aa841a82c30b740b048b18c8e22c2481c2a300d524061068e3687530ea465f48ff9ce6313247eccb315ba11a465645ff8bce17fa25cc4b9087d10de21f843711f7148422248f985e210b417a47e180261f8247bc321185d21662998b631a1e340c682885919e923d60c191f890c3218410f831291e715e400d823e91bf491446f448b89ca122c93a48f186260c6411187b491df009c2c548ed8a2635423dcc7b9008502be08780ae91a3234463d48eb99fe43621a7c387069d23a630d85b691cf0d8415b48e5890e08fa471c4e5093249d2421cccd16ae32446678ca5108631ca470cc91044e31ca46fd3b502252376370886691b71b7c02140fd81fa059246cd2b70e25235e6f2862e91ab3b1c1228f9691a73f2c45acfe704963b1a092cfcb1f2e091c7f34117824a045c01545c18eae22d20cac1950b8123465a88cab194a09fc5da48cf8c5e185430b81d8919b21fc8d048cb8a56498c75d48c98dfe18ba2ffc597216217fa463d0f11de523162688c089187346473848c189ca1a5496f48bf894e111245dd301117522f606c823c917746bc28c404b8af2160434b804a91730d4c3fa48b78c5e433c70248b59c0618ba43dc209017621ea2b4c5910df90a1e143856917ae143c6b548b39892310c2898ba08d930854071455d811215743784143804e073c0e8803b0d91029e0f680a7028522c61b6854d81f60af20cdc19b0a9922be9ab91468b0b1d1c89341ab84124d5c05d80e3035616121fec01b07f9226661d889919c122b601c8f1c87d300f41f448a5a31e1392450c2471f31227e30d93a68e2f1d4431787370e2d226e25387128fe31fc4208840d207d21fe39792888fe33bcc2058efc88fb11f47114029805213923a0cec104de3b1a37ec2490df909b69d98f3504da3eda2f6c74107b9112620285aa8443028443f403180620882155ce7707a108d689f82aa813717b404d84490fe208d244cc2271a4922561ff86408ef317d4132407980661de403c489180521112328cf1b008a0914328939a877b02343da813d260d01461de8050911f112440cd27f103211e2440cf2704e63f2a43fc6f1248921ee25281ca90f3092c2d3478b84c61e2c14c41f98e5650440fc4877a6e64e14139818690d3051c34b4007902a0d4c4348363000d21d62d7869680cf019c364486984ca098c2bc931890cf1d4438948618f6a0c5a42fc7b5229d21663a1871e90af2adc0398ba09097028413448478352437a355c7490d5521163a587431b8921062cc93632015161606085848edf1dbc77f4837823e00aa415c73510551e0e3c18298906740c4928906e90631bc486a48158bea2052415c5f90f6920a673d92c51ff11e2e00d878a902f42bc23f481586ca0992400c20325d51ffe266845300190f8e3ad83e28feb00141fd47e9890e08ea386c7070e191f7639a8361062d0b2e7ed8fbb05963d7a3e3c7c71d5a103c7aa47d9800a0fda3e4c0d904811f1e7a78f5308123aaa3dccd330d220232386c70d00850fe61a983f88f6b1a4c347808c8f5309a42c082bc8d7f17cc02146b38d661afc021478f9f9a102c7eb478b8046054a3c3c4cb09c91e0e1b1800c8ee3191c376476f881a4102266c06309991d8e774840d20491d0625284408e7f1d0439f8f068e831cfc20390548e7f10142088f028e7b1044778473982da05cc0064733a80e) (ReplayFast.packedGroup 6 0x1d7421f90cf10fe08942f7801b097102c646487f10ede02443ae89e70c5e21fc30a90ff10b20c5496d89cd0162284a42cc0910eba1dbc87f862f13ce23243f8892307224c541fec92713ea02c44de435186a20ff23f8c76f27021fc23fac4dd0121019e842933d20fa019a2ffc8c70bfd1dbe04884dd01221dbc3ae82170abe43fc25384a90c560a7c151919f09a246348bb83a5069a1fd442c88cf11b625a410648cf9e36301242cd39b119e3f347d387651e4d1fd687f83a5280e085c2df89d90bee0d8c8ac92db0b5e1fd484c8825136649b442c476f812213743b7809121fe0e4414f918d280e09944678a131809233e32889c48edf024426e809121fe1d7410b855f054623241c893ef053e12a4a0389b304ca1dbc3b18fcd133a272479348c981221d748f040b19dce265c138893e812302c40488757119202c40488757054601ac4674827a096413c37b90488bc70dac4f740ad974602a4564409b8eae0a8c035806d0459024605885d5054601ac2e9862b0eae1ad402180ad00da1b0414f877912b23a2411983bd054e04f40f9814924ca178c41385ef121a4fd415180910aa2280c2068940812302c431582a300d61ad403686c10c4a26dc48f939b14064d8c1e6880710d602444bf8071013525fe5858abb08962c024acca05016218ac151806b0d6a01b43ab8043053e1de44ac897b12d225fa508c2050485256605893f5057e281431582a300d61ad4036875700860a7c3bc85d50ba602b450889590ca2284e4b48c3a92b318946458959064a2d4a508c2a300d62842502c0b10c560a8c03586b500da1d5c021829f0ef23c6c5024a118eae1ad402186c1088a10fc2f784a90d76191c1784a0f8ebe283615190cf09dd282e112843f0c5e433c47d801b1c0915b601b856c940f179c2b649cb813e10d24e4c2a30c4a09c42f38ddf0ada3bca463c4ed1d8902c60588787a7021d7c2cbc2a3118d089695b8dcf219e0fe2058c62d0c5602c4151940709ca4294491829f044a1e1c1c8826512d2165c4e549698c8210340224787876e27fc0f4844512d227d2112c4e5214a248ca03862b139a26e411287870ca125061ff8eca8b2f25044e440b1854618942cb938101611fc6151862501631fc40588ac6918f433c2a845979416165c31582a3280e13945038f1b22b2154484c845d222e131c1b281a28b2f282c31586252736231c79394070b2e00dc85c880710d642dc7d38787a2b20a7c1d789d90f0e1e0a505c2a311022812504ccb315ba11bc64f4a078546272a502cddf1d8915462a885fc93e310ac01540a783e6029a49fceef0496091480740b1927e02c406d8ef31c1a3b72058cea71e8a00cc0588f3a927f3bf406d8f48816316a47a480b11e8924ce5cd8257173d2096412893f16c60cb45c3448f891e383a493c9f11685248e49389331245280e8788ec8940314446dd49ff8952129c17a49fd938a30124fdc5f71e351b5e28986d68b9f44942e749f98cca19cc0464927924e248a0f0d3c703c117fe7d3939b0bfe231a4d3c01d134d27de2e38cd0939b273460149f5996e30141938c8a936744444d948a38ce20e923edc7db114527ce56380a9174127c65c3832716d127be2fa86ec93db31142fd8c4893d7036447249e9818a1b221fac5bd07e90ae607b82b893cf1d748d449b3a7fe3a9a112c225136609b24f2cc3118ca0c8c61349e38ebe433a4f0c2110ebe0eda266c46f1805117e266845e93bf182c4eec5fb0265276e6088bff06462ff24ecc3b1102a010a4ebcc47185a0c8c60f4225844a22024eac5b10fe9274e22e865c93a3480c58349cf9f623cbc1388ffe92bb1bbc1d2431f865a0c7c64a409b9d963afc766809b1d8118863108e9101a24f624acc959181a25745cc8c13180218463088552939b2d441988ca89397300c606846f158127265ab8b5108de2aaa4e3cb5716aa2d624e2ccb706622d4a4e1c45d019e469a3dec94116b60c9c5a745b9835202321fad0a507ea2ca42dc8318827704ec8c187bc937718844dd4659853e19624dcc9b91681270619283311a5526f66288329185d26ee068829a8bfb2b1c2fe8c42937330b41948c46932f265c752824b048a3cf24dbcaaf16ee11a45b848f3851226c4171826511e6098a43cc8791e3526ce14482311362006c17182628e831d0476a49b185122a3a4d7cb67064e2dea4d5c04306a61a5a4d3c01b033e121a112d39b11aa09cc75182451e4100260048224934b4c1c88f47bb9e6e1eec7dc49a1a4060a924cfced1048a3e724cec03300723ada4cdc96b054926665bc85c516f517662cd85d8932f3d2475382491e7522064408fd886232de42fd8b7c85270ec41d78815249a4c54149804306221e0a4cac0f70579197e0cf80048cb30e4413145638cbe158c32c49938a42120a41bc131106d264614f8d18924f249c5a58323167d249e1978926931f0a34993498d92fa2d3243cc8790089262e0a482329313121c8d34985a34e0074413497b92f6261418f832b16cd24ee1518af2841b24ec1068b7b065a2d8246dc8db041a2d6c1968b4c927724ec623498596820c84616497f92fe26064c0832b063e2d3a4c0cb3b06422ffa4bfcb4d17fa25f61928c7692f733b45b08325183d25e62ce844492ef1d7c40d497581ee0aea4b8c75b103525be6298c4e92db489c0e98a8492d7)) (q (ReplayFast.packedGroup 6 0x3320d3ca2b1885033606f816f041e00341518a0b010201fc2f680a3019a13a49ac9203264e29c431d886f1f86144496340cd81be05bc107800d01460334280844c819b037c0b7820f001a0a8c06a886f059e0f946ad80cd098a0cb42e840cd81461cc4702854724cd02e606f82a31416020403f820f0eda09ac0d3847f07f626cc20f857b0afe0ae42ae9117019a1b9c43782cf12ba02e2437c9370b4e256a05cc2a301aa3f0c963893d0b224ef451380b90f76020c2f59339015621ba373c6e71f864b1c49e8a2d12663c6c3dd86a1142528ee107867726ae21ee256817e8f73169c02284090b551b9e49b85a717f919de3dc80810dce01fc1078123075a19da3dcc6e7024621ea2c8c5910b1e402a373c1770f711406913911704d21b9c2804a399a6a118c69747b982fa137c252820f054607543dc833f053a0eb415190f301761fa49b988c907c91ee61a2817d02e2137c26a84ab041e0cfc14e83ad076a193615180d521e6038c05d864d01821f6427884c50f721cdc9938376946f1ef43e34a35a5e6304a519c5c90b8a35b2518c2731e6528be13689b110ed28b660886ad1805282e2ce8a0a944f24e43568a270bd514461438997277a1fd428885ea9417319c00141999772282a0cac199032928ae620850f17411446288851318b528a62fb826c91c323846064a23981630342868c12935b288c55c49a999722edc4d489ad193218446594a25944a2eda327d3850c9e09bc9b94a27999a143c6634a25991632c465b83a9195d288e56b8ae315ca2b841d48ae892a31b544a84a2187121bb250fcc0118262ffc24f8c10943b144c58e47b78c364dea283c7b7162d092e39b85068203092c76840cd853604040664a1b813e2432400c32f10012476050891c8283240c0a04a198726471a30ec5550c39123e292848e8be30e5471742978be20a5a50bc06b054629524dfc06b054626fa4c3c06b0546261a1e3c329078d28562d8938e85b3149c16c4221813a0882509cc5f0a1e3192505cccf198614445dd4091931e02422b1c8710ac5265e4cb8bf517f614345f84a05859e483483d4a03990e2ecc2898c8085b7004c16d4a01831e4cf24fac98f008527ce096811d0055265e4cb85130a1e37024f7c1ed2679029e053831693cf31946188329168d02460488042852f0a5c974468f8af61a3c98346c39b6a200a167c9e7059e1b0c7b042cf859e0b347b849e79f963f6c1698f5e8edf1cbc3b749b781ee0ad2164c2c926e5070e4db81c319f9066e0f7819b08b1256684f8d1912b1276e3ac85e92131274e93181ca85030a0422e49cd802e25ca4e4c1c1037603ba4e2c01522691dae3b58ff70b223fca4dec75908b926de4db8afd08de346a4dbc47108da2bea4d9c5b5248d0d4e1a992468fb3357c3ec499d934e08fa4cbca011b8d1a9e3a586a692ff02d41d44039806600e4759495988b2115c067937a929b07bc0f481c8860b0c14183836d26aa00324a5d23112962f245eb494b871a0dfc69f47bd85a63db2164c7c705921ef47c982491f8925166ba8d7108ce35724a0cac7188a24fe2398c42924f11bc2368ad0923f139424c83f1099d2176305885c8c3b18743a3874d1b911d66065875880cf019c09681d0921337ec83c8d4c83eb1cc40fa48d981ee08ba0e1caf308e633ea0dec1c3037a00321b6c00d06da25d242ccea110b225342078f8f035a3d5a467c909047d23269d09386918f135c1fb485f81b63ca242ccf0520a2103c82d47f598da31aa3f8c23d0fd222c406c47c79dae40241248fa28f7b3b5c1648ec28f730adc98482fa8edf1cd439d87b88ebb480c84589ba8ddb3f947b081af1e51197e091912c82b308f406c86e102b10dbe2b785790af6471442f4159847a08ec3f480d9003600740ac424b849640020f8c0a106dd02462fa836b03e208ba003c00709c202422ffc62b00d917f63a888d88b9f2f442348bcc808f011c2d485ce8b072b242378c4c8ac3252c00d801d0cbd051e5698ac506462b0a003c0070ac2051c2c140078bfa051c048875f219e001a2fec561028e4e0461d4583a70230122b0c94f0ac1001e108829f13c217f46e780070c82011420785828bfb1f1c0038641008a103c7994561828e17fc0a3856105461d7c86785fc8bff1d7c5054561828e4e0225cc9f318050ff64a2863e828f024426f814687ab0f542b043eb996611bc56e4367813a0faa0a3c091054601ac10889e11a86051c75d93d505be12a44658445050213ba0a3d40706ce0244108829f13c218ac15184b9063e051c0b683fd12d219444eb4147863e350c108817f1dbe14dc0a389d510ea11744ec86510aa112e66a19407012208444f0862b054639fc1c884d5025221d476f853703462754376845d11f613ba18fc9db063e14cc1938c7687fb4ba43c143678122084414f89e1054601aca038d4306ce3aec9ea92db05be12a478d88cb088a0a0447e436786ce350c048829f13c218ac31284d510ea27644678f1b0bfd0d9e8ed862b07fa350c0488211053e278415184d510ea068c4ec84b9074a0d9c2228f1b13aa12a429b89d28973048c8c5817e87fb501c04889e10722350c26a8875034623ec376422581e608b2048c7f50121076631786150c2e0762058c7bd24150246048876f016212e43f8875d0c5e433c1128dcf00360fd44c783fc8973) (ReplayFast.packedGroup 6 0x1cc4831413382660dec4b5413389ba0d3418884450a1611743039359266a480c03f82a30bee0ccc0998cfb194a310c1958f1a826722546408ccb19862eec1ba8ccf065604240c2916302663dd43b28f7c86672d5c44a8b7686231174222850b266a104c3039359240617dc03f82a3066a0f34199889506222df45bc813316e90f361518203079a058c3cc879d107621442ad82430e3a1d346df885517f10f3615183cd112a27dc084889a879b01fc15183cd06563c6c43d43cd98f6340467c89dd19f90cd603f82a308960f34284833508da307a225c07f066622545a043cd8406058c3ce88510ab6090c3a68c6a866b01fc151850908da49ea127c233026a4d3415382f708264c44157925305ea0dec15f93f5088a142c34c82a309ba093c78d8333066a32946518c97241247d486c4335902623ac2369209198a1e6441d84f2866701fc1518332849f01fc151824f066a1fbc40590b90c820cce5a88b5708da2d62127c2a301aa234422585ab0c820f34401880d100a203c3b988230ffa0ccc23c84770e9a080c2ad88510f82093a225cca5176a32ac2258c9691a3225440988d111d72eec6618ccf11d6465a468c46d19a6112c5de4813993611b464e402186e600ec06f845d05464c3c2cd807b01c2008417a82f107224aba010c0df08ba0a8c987859b0bbe0dcc01d807f0c3e111403d9203266a038415c84dd23b614ec010437380fe022406f845d01c203bc03f861f088a0a8c03d93b50bbe1cdc7379359240614ec0cf8813068e0eb41a0878905720dca409c0df08ba0384077807f0c3e111429d80570546177c8ed84dd261e166c03d9203266a204c25488f9057200862fb88d10042255c44a897d1699225644a85aa92fb25f41ba495785463c6c4ab49f788da320a468c97b1e3623424e3ccab04fe2d423d8c39312d90e9e1d380b50f6126ce58780a917a9018e264806292df3534582846b1a89257e6538adb08e632924aec015003a021a069c3450115015602a80d2861725bc602429586160a524a9c5c71b9124a63a58928907b20f46a94939895224de2568444926712a425684428f0317d4133412ba10a446414c411b8412073c08d812b0f0124a63a68cd091df16741ee489b91362ed2473cbe1119711b45ef48af80fe0a8c4a9489b88da2ef243dd22116a121be6418c7f08c631ea2dac4611b490bf640a82fd0085054e2da90e080c7018c0a946fd8c4e1bf2420c8e70532239c09047d99bb60544107800c8f97367c2fd8d9a8f5f31ec6558c89093e325a3d4c07f0546271a2f1c13d0bc6010a09fcd2716e604fc5b34781838e23bc0de469386261a4c8a746e783de4cbca0b40b98172307a361c92918751446051851126a917ae2f58ba117aa17145e946ad91b20bc233bcf1b0b4e091c31b466792be1d72311c84121dd172e10f80650055162e5128cb28b13188c987455d84e63b1a2a6c0a30865150636085de820304047ea451189fe10d2207c0450c82103c2d34375981a0da62368c0e8143028407b83690f51083e05083690f6625d20cdc76f099d063607b837480ff083c06f807f09be1bc40cd818c841f01fc091820f0a224d5c0bf451180fe048c10780e3075a253214ac29500850fee39787351136453208cc33f1d764684397864511960eda05bc6e1016d03b650f8bfc819b19ac39440b998060e245d0407f819a0464013807f03e60304061858901be451a040c4dd0c6101fe9cb811900fe083c29580b909be03344ff811501d901fe05c939701020464013807f0aba03340ba86f10cce153417540b9819a4e5c05c80810232009c03f855d041e0edc14e872f2242453c8d5857b12e902e69cb8081054613842ef8119004e01fc2ae816f02ea137c06680b9041e172c14e92350532144425382cf10dd0dd615c93090ab106561ba85a6823304640ca80df0de10f9e15183fa823306541f38541024e046439c87af0b1519366218a331add0f9e05c83e70a8118ee132857924c9100e0228641080616aa2a0c0cd115d065626f8194820b04145164375880a102c7a7906504e240ba0cac195017639fc076410592721ab44fb40ed854607b427081ef019a03b42eb85cb020906561ba80bb0546175c0ca85410749175e00b936f12e51506151861309c202ec0f681ef0b960e54107829d0f060dd415184f70b4e31f46028cb7196232645db8cb3065a2c221bac0bb0172476c1d2819b032904162ef86570a8213dc80040ed8172111421f84a7014604141ba80ec819b05f406645779c323f9a288c26d088a15dc2888cb28aef31f46108cd919de089c17c40cd82ee0332288cc71196a2edc65b8c8b193232c4305874d0cfe0dfc3e5444d8e5e1cd46f8914c809b19042d380450b561b0c026429b88fe0a6c4dd932c87f743cc31840cd868a05c426f820f0546033405d8d5f0c61033606684a701721112066c2a309c2177c87a817109be135405c820f272e07bc06180c50fb20eb46e7833f076a08ec32693730ad60f941c4841c8173083c33b80b9019a020403f8123094a137c3c0819b802e260c4b9846d130d0336091887b094a2c8205cca3b01be02e451d92430aee15c42b782a3010201fc26a84df0de2491c0cd8630817312542568a3b02de138426a84a509be0f5c040807f0cee12ac10780df001a02e408282f101ee175c01540b98172))) (q (q (ReplayFast.packedGroup 6 0x2512055c0bd01560c743b682a300fe24bc01080d5053a4914089856b06560cbc3bf84c51ab61cec398932724762252089c07f017a02ac01084e5063a4e3414e807f054624bc4b58391027e044c23684610d3e0c9462b411382260c94314413f8ce20f8a05ec21300fe0a8c497813f07ca07ec055831d017a04e4010806906220cac198856b1ab60a7406f828512d610744a2839102ce058c3ce88510aa635b469d827719c5059e08186710d1d04fe055807f054624bc0b3813f26d9059e15180ab0eda01fc497802101aa0a74922813f0efe131499384490b4d04fe19583310ad64fd46ad4113a6e2318a05ec0bd107902ae151818d0ad601fc22785b50076040c151818d0ad60a74109876d00fe24bc010806901be059c9da9245275a021c8e487990f36044c02b88350f4a139425684af030204bc34c875b12d608cc3fc86cd07ca0dec3fe813f107a107433d81fb036a3f3453384c101564dda2dac2a3031a15ac109802100fe16d406f84e50ce225ac1c8868e8b6b0a8c0c6856b00fe113e1a384e4831b0a8c318818d0b6a040c227818d054616d4081816900fe491414e876d004222cc43d841c9167098c78d45b5831a0a8c31885b51ebe14ec49b45b5857e16d4450c4a9021516d60c682a30c62113e1d692f8831b0afc109807f115e037c22784e501be0a740c683ad1ebd06363ad82bf04260a8c4b58341031a1b1427840bd817a11b42da4085807a021244dcb77155e11cc5bc4893924e250243dcfd7080a3f3a439c29f04cd000e010800290b737b480048558a3613922c2c6d30a1a1612301c60308ca11bc688483f83de20c60f481ca904f0744111429b88fe26ec9eb829a90271d7c14f88ce8f5f1ebc654480f8952157a22cc827207640dc3799038852f115c14b84588bff1ad42ff480b91423f323fec1ed0f051f3e3aa87b384260eda37dc9611f2d0ba609e82e88d5b189c7eb469d8c4e3f62347c75b0dfe0f8c35646299a6e324469a8cdf04ee348a1b2c68b17160d941ae814c8507214c2a942778e8a17ec1c286d504ae09da0eec00b0bf61d2430583850daa18a434e81dc84ef077412382770f9e0a0a314c6d50e9248cc43988930c521a8437d42b185621a3a3b9c4df184d1b6e1d086da8ac742b4168856310111d9602c803d010d1d3602c80868e3f177c8a180068e2b0a8c8d247098042469237ec0592245021e043807f0111183e9ab872681b70084935407981b61bf2004c00900f1000e713800288eb037c23a40a3814620c2304c4872805181e8528d191b1116e639793208b1b1c24381821b0b71133e15191430903022c003407380e62b2223cc9d303a1117e14d8e908897131c45c43f98b3a03d21fbc8ad21710f3656a8c7b00ea2ff21e3c1f308bd0dd619f821105710dce7ea93b720010c161c8819e85d30c1415c42e58e3247ec9f6422385ca088c5dd42e5a31a2eda164c1392729088e5da889b08de0a8c55c41318e961d1c66a410b926e04c4109807f04460b5c90f810b023d088e06f82130287487c1f3412b8426038a08fc2a31221042e1d68213053a04ac136401f875a042c00f82a3188a047c2aa84a90262084c03f80d5053a300c2338c3d018e43cc16b81430c124214095805b18823a64262850d0e761cdc624883f123d047e00f84a9243e310a085c12f053a0ba41a3833905ca12a400f8103063a01fc15183b51682311460b8ba1185a311c1d5860b03f604dc33f8749078e487c62185450216216c45986cf0e29042e101810b02c9007e254921f06e604c403f82a3053a007c2ef84e5095a373c68c8223023e093a111c131042601fc1a58ddb044603cc2a1401f86e604c410986cb095a134c6e782c9003e00742a14373990a008419ac4ad1051093e109860f0a8504c6127803b007e004418e82a303aa04c46078c03066a11b4606939f118e373a19acc030546303c6088105066a11b460643358546303c3a4807f16764e7c603871f118904c61da895500fe004401f803b075a0ed412782a303aa0cd414e8013042604c4879837307f10cd626984dd06660fdc6e7831185464db2127c03b002600441278311053a0eb419a83738f0209b219ac3b5042643cc1fc43118622134419a803b0546075401f872508390cd601d8333842643ca188c03b049e0044164c21321e60fda127c03b26ae0a8c0ea83ad00760a7401f801100fe093c16484e5025a12a41a0823b030e4dcc9c38a2f0366373c5da42c9876a2552127c4d1075a00ec14e801100fe04c41a383410d721b1411d84cf03a628bc1648080826304c4471834a82670ad415b80230f650206151895a8043008444382a309a6177a010c081054600840ea8132826b47ec4fa41338546246403f92450bbe0a741338f1b026902061518919004202042ef807f0c3e1b1c92285bf053a099c0998135996a327c23684dd196504ce03f82a3112a2dbc67083c31a9a30ec6a883250c161d141958d250c5233d4240887305c62f2c3f9921b1a71020615185df0d8e1ad4360807f248a008406f808108ba4cd453885231269020601082a30102177a010c2a3123201fc92280210c3e10da070c9fb087d008615181d506e600ec016807f0c3e037c22e82a3261e166c2c6807b0bbe4cd4398920323224d6422380e10b7e01a4010934d046604d41278975062202fc09943118e6e) (ReplayFast.packedGroup 6 0x56c0af825a87d31864241430788a61bc20bec17d1e4d074e4058ff28333401c1238fa082fb3ccc1238f2081ff05f4040c08b02fa0eb414e813f018e49143c4826d03320eb41518081068e1284384810503a603fc11141d3903e047a0ccc081053a05f409f9245075a031c3c4834709421c2415192f904da088c08280ff9e664e747f34081894205f41da83ad234a0a7409f80c7248a1e24183918f25f203fc252849507d212ac35c868d226609b40cc80811fca40141698f6a81ff0c1c8d2817d075a128497c83b5231e0ecc14e813f248a031c3c482a30e1209b442d8223117e13c41fb80ff0926074c3b4841b06820664082900087ef0eb44b3831d0ed613c425b83f705d214e4401882f08b6271c652445b888e102c414845110661ef47f3430782fa469409f9245076a0eb425087090d360a740638789054609b408f84dd09a2146c1a5845b126a0c1c305469b82fa469414e813f248a0eb406387890546487c13689108c3b14840cf460b84da31f448385768a8b0a449d344a182fa1284450808a894300ec642817d068e022c043813f0d1a015c39d84a9243e247a21ec03b23910f163a886df035106464498c47188a3124326861d0a8a01fc5a081910bd6154c9988851109a307c3ce8885053a305c305843d07220b8c61689b90fda19fc84983c5116510f66248c3712361a6c91941918c9a064461b8c03189201fc5a08203188a27b41c2895126d616142858c4118761ae43c88f09094210f20c8c07f042631144b9819107264dac06393e711be4472463c4010b55231665380a917a5224e4a08893159e11c4631479f80fe0a92204d21d0fd620e43cf86810812468a318c631054613ba459c1fb2565026e315809a915f11c42318b1281fb1e7c07e418d807a063214bd2030bee0a5a44cc6192406270a448c59d18cd21764af92a115cd1fd614891a68f030a2440a83af07621a7c4f542cd9e6e3fac139900a85830b041668f5c897318640f08e96807f00fc222425f820a17ac05484b904be26ca35cc4e3083e4a2a34ec3ab10b9164e151848088fb16cc4d242ab9f9a3c9c35c840b0b2600dc06a8fd90d3a0aac23e84470aaa02aa35cc0211fad1a5e68c892c8ad70b7c931426f84de3fd22a1d3ff00ea01dc55844cb854601fc5a444758672322a1e1c7f51891072610581c8852b2cc455d425f8b8a2c32127c3b321e604fa0c6c05b010d04fe09f818d054603841da824f231e32d2127c13f031a0a8c07083b5231e4aea0c6c899075a0a8c0c6824f03aa21da127c13f075a0a7403f8021248a09b413380890af2097c13b8828831b084c14e83b5075a009c127826c827f0ed409f918f0319093e151854313621e0414a418d831a22641d682a303aa093c0448a2e849f0a8c0ea818d027e0eb4013829d00fe0ce41a08089089206ac45783e50ad60e2468c88e31ec1063609f82a31122107209fcc9f0546063409f83c2831b01fc127818d11320eb41da829d04260a8c1368267131e1e0471585790b0224644f58043060e21dc35c8697099611d20c6c8b3075a0a74151826d0176099c01093610af23fa41c7838919ea06346a848b38176207c044424f8026008c922824e914b0e3c2ba454380fe004c01192450a85226644c82a30d8522662308891876a463a420c94d10811186230889108ce11b461e489185463154231936c88c30a8c62b8c6308c23112137cfab04de3f7242dc26d010115ae1f2856b083a4db41c49372907b0cc45df41df8fa61f940ef4835a62a2762041c93d0f76020c138933883f312ac0fc455d9d46157476a47fd98fa0e3465c479b82161eca1e3c5f705321de498a83c700851e0e13687488eff0c941138250867b0cf4119476f8af6417c1204749a7560a8c47e4745893a169a35ec07f11491a7e0f787fc88bf034422f4375868a0dd208cc21102311a463c091b48cf7017468b43c78e760f1a323c395171d18f6010808a8c5323249b94067804e019a2fcc985223d029e97b80a687fb1c2c1fe436d8c8e0db21b7c57f06dd07862d881e08b6b2cec03f8ac0898306ac06f808921121cdc784444f903a1a341f48444889333ec67b856b08d224ea217c36704cd02b60568c04884b10d450d842e880f1d243a28d76880b101482284071df9101620284111de90cbe03f829d24bd0c4646a8fca860b1dbc35e84e4850b095c1c1835a84fb35442868d4884ef129490f418d85460a743e78285067213dc44c823d1f3d04fe8f2863081130a8c318808901560eb414e813f0226107209fc2a30c6202ac14e83ad01120384089ca29087d03869568946815702ac269808901560a8c318807f01c20fd444840e18546356c044807f125e008414e80e1027e0ca43c740e18c6210749b6833101c10226055803d00fe0224055811300fe0fa426992de827f1a7c51c411381561a54348818d04be1a2439d82a30c620f5c01e802100fe035410993b5275a021c71984c5053a0eb43b780ef02264d2421284ab095a0f946ad8631125e0bcc153891d027e09dc20e88430c7a1fb434f42779d324ef442d418d81561a4412f82a30d12356c39d807f125e03540c683310989063605582a30d121cbc01e802100fe084c1db829d01be49149d6827d0f063f5c78d810482cf0e74182413f8e761cd421c85f88113053c04441138e6a1cbc98140bd8c7a)) (q (ReplayFast.packedGroup 6 0xbc490180e31e3624948c68c7c8067378c03085b3048210f418484af095a499418682f704ba12643118033242608d2019c0331f9908d67e68fd31f7608d41e9425d861201848d382891f4e09e42d98de11e4e150c3128f1b1fb2179c12e856d1d8a187c7e64543861201848d382890b66378431e80f51d8a3c6c2cd85b300c2090418683090596378421e91a703ce4e646ef41c1837607040064073a7fe150c0398b42835344040d4450581d61e52280c2ad091b06a42ee4435933e17421acc3591edd07a621a8db909fa140445341cb955a5032048c367012100962e48024833b032c13b863081971ae425284ad092a12ac0088619281e480c22e81ef019e032c246866d21b6141439690cf03de141439a8605244e07a40e581f3054601ac0088e4511de469c35d801525be162c18d819d075a0d14278826d120a280c7f240cb80221ae430c845d1d2e272c2bc85710be6032c15685dc81971ae40088e970c321174065875f116d1b9e1d6826c8d73004435c82771342245235cc277094a12540088631266a1a3439d87310e6e1ae41098911052e24c41f380ff0a8a19da35cce4511de02ec009850512691aae05d850486c318649e5422d80860d841164011802209dc3558a0f12111aae13b818d0cfb0ccc318466da44e494c3738502802316742d888ef0bba0044269923888af204422b4621934e0902134c36b04d110062008e088c070d7416545f9841619b22f1c4851285162e29b8549895a001a01bc23d0fd239d445e4033806e00cc75143a79d8a382c75941bf863a18b49f781be86870a8c2ce8480837f0d0c316831d1246082c05f881b053e0e9c4c885b311ca36240df8cdd09c90e9e1a1831d1246429415184e5011609dc00343438c5a18ac2e98549054601ac03685d5008614549fa858b0d9e022c18e86c1053e0d0c40d8007095a169498383a7010626021d3c37b063a022c1d3865113190e9e5fe8c15167a30945618c1d1836080409b818b074d169631582a300d601b431682fb1316026a2c5c043053e1de22a4c62b0e6a0ab2037c18304ae01ba224c2a31591094e310858b04a60a8c55e8549166608042248bdb174601c46f483df17961ae495e85c917be2f648cc940f0e86180a129c62117462f842248bdb04a62af488685a484a72f842c5862108922f6c33e86991746242c355807f166622343e282531795162e31085f90a93162c5e54449979618842248abd054601fc5f085e31666170c2a4888d0f8a2e8c129c07704a511265e584d108911ae62aa846f11962af41518be08d3b0cc433f8e3f026e089c94d46218c42155434e88e717951a761518abd0c4211bc5e5469b821e0ab2310cbe309ba2f7a301c52f17c915262a488ca8bc7178c2d2c5a5166517e659985e386622e8a2c5c58b09be2f7a2a4c54909a22f6a2d2c07f157a2f2c2388be08b1701fc2378abc889311bc5ef43fd848e3e8a1ded09f0536029409a911706c61ffa1a1c23d0bf20ef2180cae915ae0c04572432788de09f215ecabd143a2c5a0e4c603089106de25784a71cd61c2425586c10b3618fc6a184cf0686137c1fe8679036e0afc2d885af03460e4488082a30fc218948fd88fb1d0226a444a8f1b1876353c1938d24836f1b046a1859b07fa19e42558709099e137c24b863f09aa39ac1a185af0c2e0a8c4ae84af094e06dc17582bd244e18b40e485e30de202cc222826d0b1506de38484cf02f216bc0db82ef2202068a1fec4ab0e12166c36084cf07fa1692011c15b045a008c28f80f68c17188415245db8e721bc402045cf898e26aa2ccc5cf1575159e2cd81a90bb5036606c823e85bb0e8416e451f8516098a28cc4ab000d13ae18785bb0482007411742dd8a7a190c1058755076e191c16e91d105751286151806b0a31056e14693148017002c0ad449f80161a721d3c00b074d121e0058776890b1c2c3828042889f1b84275441d90ba257c2378471199503a607489ea8837121c12043018e962aac34c820305ee04dc194867f060221449dc850b083a2bac22782230a1e2b8c36f878d15aa04240b292570f32192c3f2841b253e4a8a227d1df0db60d2a20ed3b90a160bdc2a9850d04462b8c0c987e315aa1ec424f8ad8860319fc19481370e961e743f3888524120c046158ac0811b166c10d808c87a316c431f42fd89a21db200cc59900324344402856710c5078e01b83d08147027c05141c990ea22c4021411b89aa221a077c265106a0a642bc8581028a21a200bc31d0236005c14e881f039208240f1808700b603bc24293350c61078e40f807f248a008401d816904c619dc08f41c98d2e18c200bc29d023601fc00b91c9007a072200bc31d0236207c14e807f248a4ed406f8021002e082405587890cee14ec222844f06761cec39881ed063248ec05841c980fe49148d586970391046e18e811b27021074104829d01761fa208dc31d083a082403f82a3053a447c87993570176046c49184a10d6a1d6c17e8651130221ba0e4c57903c5046e1ce811b0391107610482a3063a0a749ab80bb083a262411985de883b082407180c3018243cc18e829d05464e0494188790a3e0386070841c8a3f477c90f90ff0ec2147c1c988ce894301fc18e896b1245120e06d871e88b74adc8654453890e1f221fbc37f11e90d6678e82711eb5096e0c1835882b7) (ReplayFast.packedGroup 6 0x64c30c84c30912384428187350e5a10ac22a89f307de1454436801105fd0c9e10587e308922bd4193837d039f0eb40e7437d8c4a1abc3af820b017e0a7c58183c70caa2bba193c32b065a12e42708b1a84fb15541be827d064e0a8c283437d86fa11b429382a31b1e143c22682528a4f0df4236846f0aaa18c42858909162a186428782530ea20a7c1d086db0d5e2bbc8a68af5008605743bc884916050df66a4850b0aaa143c129844d12120e8432386db193e4efc69c8cf506fa12bc30f444d849e477a13ec55504fa11b488741a5834a3c6a1f4c3ad1e8d0e6e793866d1e6d0e660ac803686af1f2c65b426598a209948c68c6485e71b7c291878c84eb1b7c29383e884cb155413a896304ca31a213ac2a318d211b4623426598a20a8c6238ad3231a11bc63241df96922d2c2e18b4083732e5c4cc41838396502c60f406f84ca2e140378b8308da2dba037cb6f04ca2e142388ab109ba2e1c2e1806f171209945c28761049e487c3d9850b0a360dec14e8b531702277c5ae410ba63e0bca037cb4304ca2e1403785c716dd01be0c183b302162e1c1cc806e821701bc1328b8503060c7419c8b6902160a745ae81df044e1efc126410b830619d40854183830606e487f4183830606e61cf806e830709943e78920821709941d687190a5e2482037cb6316a601bc3aa818304ea042c12983891e5202a43cd8ab08217477c132915f03a2042c490418396a62d8c03783570766060c3aa839b089a1b8413681b9004613c429e82da889b2d4c3aa871307372d0c1328b850e061acc4238b870b8a163a1abc265170a43fc3e78b8308e62ac213ac1d11442094a0dcc7550be21b74389418380de2d4c0c18f290372094c0548ab103af093c3e741b980de14f4899418380de44cc5b18b53071214f4129406f96c62d4c5a18265170a0e541d083ad075e2db4129806f01522ac414e8b5d04ae060c0dac2630532004c00d808726ad060e7d38fb7104a189c0da85a71eb6008404791a70ca101be1d08253072a2db41d68b6316a601bc14e9401030609545b18f27104a06d478e916d00e63a8a0dac2d10cd61eea0c1c18306f609d43e887cd0f561fcc0dc81b506ae142c08182c30ba101be5b6818306f62d8c5a98b5d04ae09d43e887cd0f561f4c3f9806f26ba0d5c0eb8b7f036a36141618f4284cb0a8c55884b904ca0dec1ca83a116da094c5a980a9053e2d7405a825700de1f3413a42658eda2d4c14f8b5d09720a8c558877707362db412b8fa904160994420844d01c91dde93c82528edb2d4c25c876d16c60df41c48b6d0736094a25cc777170613745c4876d16c62e1c32984b90546022c0398ed6897312ac5b7876d054612e40458073000e3b144c888250d82373a25cc77717061b1425c476d8eda2e0c3bbc2a3156211bc5b7439b91ba0b741cd476d85462ac414f8b5d016a01cc25c93f52236094c1bd839116a62db444b806f0f0912e65b782a3042e2ac4268846516fe18648e0876d10aa501c25c8be71396275422e476d85462ac42378b8308ca50745bf47699176145a39cc0451e36057c1ac471f91ee3082065c0cb0c611c2e318868d12111c268fd8013014a17b235cc817269919b61628f24862f1cd43ee831705be08922f9c761042e203a067c0210c01021626e84e1115a13bc83a84ab0cda1ae437f88210be6063430d845d019e021235cc4e10c7a41d2336c0ff20e9186e346808889df3cac01a8f6280df1f4c3f9806e8983469c9bd862e881325bc4578d7f08ca2c62164c9091d2e13ba118c61b0c324b5a0a0c7470cda09fc1118409098211bc1018555057e2b04118834115d2194c23685c90d522b9c445865d10a60502118c46f0aaa08c420e875f053e02fc303423195821d1c101855515c20b243ce846d083a197442881418d5e0504118855a898315540aa82a3049e038414e881d00421a5c15590a509560f8c27244098cda130412782a304fe088c3a382030aaa11b40708c93053a031c40e8c0f18ea16dc010882d044e334480b840909a63302260c66d04fe088c23782030aaa2b5c23686af09822b8c560850d1c0e459c121466d865611bc1b4c55506d22b02260c9bf098219b457346af996a0a8c56e466d82821972134c5f504d1187e7f4829f0416210494c4605830647ba127c0ff049d0da61518c0d06d2300a2dbcd190b6e117205ccc1f017249ec7b0432f888a242209fc1030a1606bc41340ab81560cbc09f91a4815702ac19790ff0116278458340aba1fe02ac197c32f07ae0672274c2a306c1108616782f503850cbe01e83dd0c0a107c2108439031a13a43988619065e137c8c7808a865f12ac001803d010e0164092871911260cbc5118fe48c0b00f435780868be7022458340a79056029a1b6c42112c90cbe197826c824b03fc09241a386da068a2f3c1b70a8117667b08fcb05863ef22c7cfe71462401a2b6c5b124c9006635080188a8701fc4e8879e887b074475082528613252c913828685ef48046b9425d8eaa0e541e3424180fe2dba11acc9f0b9232da118c50d15c501e6017858f082201e2019c06100660a7c8d340339bc618f403082310b664994019825d00c20c2411a86c105ee480c120830d05e23c6c6418c7f08d64d5c56a42f780c2469a11ac5b300c208fc2d9926500660974030830903e6079c12085d9061a)))) (q (q (q (ReplayFast.packedGroup 6 0xa7410981b500ee007c1d8839d18d6261c29a8c63035614ec07e879118ba14342c341d7803e31ac10984cb049e25ac03b829d1832313c1658c39036a0e1412b90232692240200fc01f089a2eb200fc1d7185201dc26583890212098c3e7801f1ec1098e26581d7185204240d0807700fe0e5414e834f01fa098c622434f80ee0e5461c8c1904ae0eb40eb8c2909963d7c480832118660c4c7ad426380fe0b6c256826312d102663a181fb013209ea0ebc39f03ad096e94e807683eb37dc0ba808e83e30ad411889b682cb346444c414d99ea34242378af4827317d40f84103820611bc2388b9282072ad42368ab281fb00ec04389c9011d03763ad94108197224c1b08550812f07040474077996a463404b8699019601dc27240b7825e0e7497c409799a2025c66980dd193a0e5405b40dd812e334c66880dd01fa320a06eccd101ba088c03b8cc101962d648c68ccb040604e408481030f3a12240b2410399a20374111837f01962d6408481030e3a025c669918d19961e9c3fb87a107be096c6628c93054e1b7c0a64103812e334c66880dd04461d6c0658b59231a332c0818c830cd607d428787d7198907d6101855b21c60fda081ccd1012e334c07ec39f0199025e66880dd0446032c5ac918d1996080c3a385530a26213442787f30f4a21f407e83f7070e1b5478983e1069e36848e188ab0c6a196c04b90b681fb01dc66080cb16b2154c428879d0eb604e464e80fd19060d1c1c882e30f66324c5738c0f064a01c490440fd81962d64244827e81bb4fd4641918d1996037466980cb16b2050465340dd81fa4fd4641875b00ee330406e853f0cd6477c251844f0682331464e8dbd192503f69fa8c830eb601dc66080cb16b24634665820306f625c4489831d19260e04669853f0cd6113c0fa8c9d05f64c9473c87eb020603f21c0c381193a0b2e29d8a188197137c03f841c80ef01dc26a8b5880ef01dc268841c80ef13446658077194e093c8ef8cd30282320c1ce9349122101de268807719a6088c66587470196134c668827b10a21e743f3888505960ce41e442cb80ee334c66582230196134c668827b109a1fcc42888850fce1e743a382cb0793324c87b867f1c7e30ac60742cb859642ba065cccb044601dc6698c832662134c668407789a601dc2688cca80ef334403b8c83044624a406541cd865222ca065c5550196324c19c938d0839032e0fd8ca7079221442ad81cd019633121e4c3290f3a221471f8411079101de1118109057e055424483e909a6093c6538f5f181e04142ef808f00ee448c77e43e989a20fa2244c32b181d0fa65738ccb08de329a165c2a7055e3c4c64e41cf87d23d320a5c2cb039e052a242d0ff042e1d841dec3bd240509f691a81e904f9100e201847b8546473a201c81f042e1d842af852f080511464d380d88807146c87f82170546137c1bd84dd04ee001c3c084510722100c6ef88db1d89100e0038991080608340d24451934e204a225c2a312611126254841886d330341b484cd181910ae289861101523682214c6c10c7e250c2d785ad09090ff64a98d7683bb077461b43518af20d421f9cc8f1d724ee21f7c4d518b10e6e2e48ccd08de2ba2162c39b0f760b143ea43df86fe1812150c38d05410f5e39784ea857b1cd415e429385120a4a1e3c5ef0a210dc645684ee813b027428f436583ca1a7a069c24f01a502860f780a0841f07bc107433b849e3ff2118c2a304610c9e1a3868e86270d041b24307899e177a17fca0105b50b660cc8fd885af166c2c642bd8e5e112a13ec1450d25097615f8a0481430794050420f83ca083a123c2af0625090630182ce83d31564187822c839f0b141688f5c832f3f6c1fe900883273d7c7b682471eb1052e7b88fc905860b2a0a4c583187504760358b07083e047420f819706e2276c1ec843a823b0f5c21d40cb8dbe142c0658675219615540a4931109c6022408e869900fe1b7c95586aa82931b7c0358b071d520dc44c990630bd1047698884e305b2356a065c50b0aaa09f408e814901960a8c6a682410dbe093c3aa878d126233d42a3832b0ace04b63568fd8819709f40a486df025a1554318811d018e01fc151850b08da2e141298213049e1d5414e878d0f6624c44888ce904ba342c1ca832b021235047af825701960b5c01d8762829304b408e82a3029211b46ce4149825a23b45e5412d8aaa18c408e81490d1a142c13e81930e6e123c063814b08560a8c09685550bad05262aa86310a1609f408e80c7029608240c9800508560a8c0a4936f13e61dd20a4c50b0aaa18c413e811d018e052c2ab8a470291052e84c8737233905261518d4d03260f7c31892bf085610a4228814b025a11fc6a3848f02921b3c69281e90d021a0c6708839093d052e95f814b025b082419d881c823b09f42aa86310a16242408e86df0c323484865842900d627e41e28768823b155413e850b057a11bc6a8851304a6064c08e820b039d0476318806b12120bfc0c98619033a0474096837d078d04b6318806b12120bfc0ce811d032618641e3856f00d60bfc0ce819308fe0fcc003812d032e0c1c4e2412d8326436c096801304160cea096c9f113b5047630c811d025a1d644de847b06fa0fcc21589f2857b09f42aa82bd03262424318850b064d0f1e418845c86fb491c23f800685ff) (ReplayFast.packedGroup 6 0xa8c035812722fe18540274149811a16cc087867b0292079c9438de102a245dc272410f854601ac087862b0559052604691430b3a476c0468149001a0ebc2dc87191322084410b928e829317c40f28751011a450c2ce862b280e0a8c42581eb22ee05220f5c1651132427c3ae847f0d2a0f1a0a4c5bd112a0faa019c5b31bc206fc019408d854601ac315869b054602340f8859d000e25741a1862b029207ac03580f90ea207ec2a3823189aa12420fdc08d03e2167400380db0c5605240f584b70c560524386808d03e216741a1862b054601ac07c856f000e05e4151895d25863aec36841f182921d44246870703e211143708441222e000c8f187350c560234151806b01f208c424a81fa84631544328865c83f717742d882a300d6243422a858b09c907c62ee85b10ea2123436f94070c560234151806b01f210940ce830709be0b220f5c7510b36013c382848c829302340a481a7836e1462027c2a300d6043c02741498e32023415184a5000e2784045408d8292067401c83ad054646940f5808d0b72069c0a4862b00d602bc0f881f308ba01cc2ae8cad08ca2b720f8c52f251d07ae1d9862b054601ac0578149034e14bc2b682a3234a501c14f842f12d20faa0d3c08d075a1c62046c1490c560a8c03580af280e03e43a882d70b3602341e285b1084a18aca0382a300d602342d8859b02e3115c90f86308293476c25583ad0e51049e330917e81f315ec2c085730e02350a041c34701050396225814880eb0c7425682f5059e13840c180750aba2b5487f80e481db129438c40e588de320203ac31d12f6083463d83e312e23b1c2ce8bc10c1a0e3c1c182ad1a021b8467940678a7a19ac1d08718809730f4563846b1889011e8a1911f0eae0ac425081ea807305dc007c067001e012c14f83ad0ebe0cfc108807f234a05c425585bf0c4a0554334862f0c2a23a4217872505f2193c3a0826f0072011a033c075001e019c14f83ad0ebe0cfc1a4821100fe46940b880e50aee1fc443b40e5a80e10bc136406789be012c09383ad068a0cfc1a4831d01ca0994616867f0c96310c3a586a51116214c1328c4300fe2b1c102829f0ebe084423493b9187630f4065850b0c3221b410d86790a2e09d488f917f0b62019c0d340e586920994025864b067e0c7403f86a901da220c15387e501ca2b148c384d51599039619f84df01ca11bc61840e589be11bc07288830fca0c7407682a7230e0fba076c075001e012c14f83ad069208442bb85e7280e12ac0b8842f0e82103413740e586920994025864b063a1aa203ac34500fe01d460f8ac308de1dca03ac349068a14cc025864b053e0cfc18e807519da335c33f822701ca1a9444687c5049903961a28075069214cc3a584df19f501d61a483450a66012c325829f067e0c7403f807515e219fc07286a50e96137c57d40e5867e01fc1a28af1053e2bb4113831d11061f9490e84d515f101d6299864b00ea039412887c311121aa2072c0ed08de0392076c22709be11bc67840e589be336a007c4df00960d143af833f06920844072894322fe003c2b280fb046218ba007c21100960d141a480e51c760a7c19f83ad00fe152c0b8842f128645fc11e864b063a05548d284d5094e125c0f88265181a16d460480ed18261d2c10283f3001e03e436b41f1a6e64e1c0f887af001e0c220f8c39b0aed039603f833f00960a7c1d6875f0422469425584a703a2056425381d10446199433984a107f6039435f81f10c5230346018c0b0a1e21620f8c06b07a2111421282c8809713540258211075a0d143af833f00fe0d2426f854b09e206d48b08223053e03e43f891a5063a07ec12482351a860dd405989ad04ae11bc0f88ca884af329447080751d6907c6979846f03e109261328a351819012e0b883ad067e0d2414f875f042209b426a804a848708ec02e85b6846b4dcc0c38a37035a1bec1248eb2824f01fc8d2812683fb08d460241fb8ebe13c42f881b483e334b46bb8d6b1ae22c446738d6312fe2f5a093c12700820f640ce404b8532012c21741db85ee2c3a0ecc3b305d1072e309863c8107076c26e8083003d05063ab81d8810707c41d6829f074207ec1c9837b04161d5c0a081a501060f8c33184af094e11e4590872681070a8c0458045036a00dc4bd8007039612ac256808283f706fc78d814083e30e4c105829f106a0c4c344878a83b7007c26e89770d961d5c2cb4141981a2cec5fe8c130282300a0e6c46f183d06d60f882fa830307f42a990e30855058e2868a10820f14e4863401f820e318c622801f08de2b42083d18d189d007e0da8bad003e31ac26580d500ee0e3c0b1818118c61d1c127896b04ca0a74998827b183230a4428884d0f3a1f9c44287f3243630e41718c330cfe073471f90f725620ca4353810700d21cf42b4418182c6093c87f416380ee06d45d6801f18d6313c0b1850b0a26487c6314163836a095c00f8c6b175a0e3c0b187a5109e06044da8c628303132c0da8bad03f6007c1218c6a82c701fc0da83910a1230a414e84cb175a07ec00f8c6b042647e415081db0302317428e86eb18c60eb41d8933113d609942a9827f10a20c843ce8c3302c61a2c18c806926ad095e14e8c19003e31ac0da8bad099607ec61c921b0ff6214c4da90bd18c5075e1d68f1a836b313c03f81d70726)) (q (ReplayFast.packedGroup 6 0x9ec0e84219818e0a743c441d180ae01fc05889fd053a1d8446181510d7904fe01880210f1d02ae03f938d0419015e010807f0112031c0f5829d0d2e1e2402b90a5015604fc058867700fe0a8c00f846d13cd04fe01882aa815701fc02b8089053a1a5c8528031055602564dc89c1135d015e03f84e4806309dc03f803d010e015c0c6861b0e764b7a017cf291fd200c40178fe701563b1c03c8f97095a3d8404a8fe108723f9424e813e812b00bc7f380ab1d8e01e47cb86270822217c4478fdf0b7a111c40c4031895a12940e886ed04a500be0ce809f1fd612b47b080ab1d8e3fa4017843910be3f940e886ed0e321bcc55f82a300fe2ce40ea815f1f9500be04f8feb1fd216542568f610b3a02ac763802f1fc212541df80950bca3f8c01885dd046a1c842d18f97270608643ef4031813e3fac34c86cb00623f2a09fc26d027d098605281e6840f048c0b441b5840e1d7c05f81b483ef05ac29d816b054605e430c93cb007a11120bcc2a3029a11ec32e416b829a11ec1518a08829b053408d826302de05e42d3836703cd0536137814d0f76098c0ba81f7029a19041ac829905a21a84130826f03ee053408d876b0c4a42b42b18809100a21c43b3865b0cee153a0a6c1f704c605d413782a108f60a8c13f86f122b202741ae816b097a052c0a6427f85620a820fbc26302f20a84151803d04fe07dc158c29f06c909fe08d826302ea09bc13082990c4a164433b863706b216a43dd86a105a217344328871082a12544e7426f84fe0ac404284ab04de0a8415187e123f60ac44c782d484df098408d867704dd0ac6150864b04c2046c23d82b1058e19dc255864101ce0e7c1c8840b12350b1e15082b105461f8432c42b185461f841508263053e084415880ef04ce0e5471d42b185620a64130811b08f60a8c33b82c684df098408d85c104dd0656255819480470d7401142b184c2046c466826284c3046c2a282318ebe18ba08dc11b053e464208dc09f0562000c13082630462046c14b88948463098c001862305320ac4130861905464f2c01d843f083e033c6a1895d02aa0a7c2fb823106b219043dd89cf05a244f2163c9e513ae11bc0a342c1a27a273a130c003019e0982158c47b0c621864223800305464f2c01682b1052e027c2d586410c6e2254311890f07a50ac608d82628543278413142999e360a8c3f081e70546033ca0387e110e63c6a13fc17504c509be13785a684eb033c13a427b8c82102c2d3427588f61d5c506426f8c4a19042d584010c6d098e151808a84c3501c15187e1086d0946315862d04a1095e00382518b3a1402009d1170b3a1c242f682ad00261cca126d18d1a99092602184c706a5090e2688d62847f040c44d422b8bb20b047af82c71f7505064818140838f480c12141bb801a19320cdd1170b0d063e130813482431a841324109a80e1c840cd406389ce2eac36b850f1761017e037810904a500362e185c704c90016006800500be031c060930b13e50036254800d075a41f4002400d80d6003415286e5000900362568c851322001a002c20b000a1d6c1d88755076a27bc0de812f024612b42578445104a220422c8cb8800b321410580e30092207c091800527ea12b400683ad0d960d0417f8063024206f4222818f219e079c3c1418f854a199c48a400d8246082c024800512e207042b68063095e0f8a002c20b190a038c0358049103e048c006881b27de02fc0e381bb038212bc25680050ada018c26489f306a201ac09184450b42235c41287b5054a25241128315082e3c6c115400d990a082c071806b103e048c1d689ef001a06f40c784ad13e6111427283f10c6108d62ce914283f70c0c1d983b50fe1079e3af898f0c5d06c61d68026833f18ec14c411386aa3f62029c95d03ee1f840cf40278d96014c4b5829f21fe009c04f842080a71d6c36583b703ce009c04f805304661c9c34585b3047e007408982f50135044e365899a80a72944365863d12d6014c88f80070549023e9c58fda80eb01c46024027813e009c1a3896b2236014c52880750b26264444c88f304da197203ac09f004e0d1c4b5911b083a24241368347013e0bb4029843f0226445c146836b0559009e3658a5112e2023c87f8075004e014c0d8829f038506c615291a70b2501d6365896a804f01d4528875b0d9625c41db808f03ce009c8f682250fea08ca013d0ff00a6009c25485ff065d01d6365907a80a71b2c528896b013e000c2568075059e0bd47af818300a6027c7808ef112e23bec37b81b10e322f1a0f8cec71d660b4c76b41eb8036004c04341b780de1c7c195832519dd069e22084b1087d05c60f985370336139204fc4ab117e027c1518540813f1b0404f842905ce069c2ef4161894e12bc0e8409f8c7e16b436084a70b5e0f440b88497128615040d38161013e503c22a93af09c9027e3608541034e06dc2579407094e07ac078854d086609b421e809f02f6377a0f5c541036e12bc25383d1087a0b2426f807282e318fc2bf86c1280e15ec25383d10b36125c0b881eb12ca24348dc842483d7487c48a41718d8218fc2bf94070af6129c1e8859b078a10940b841a78c7e16cc0d3414982123d7a093c4a70875014e2588ea7029210e40938ea70b3a014c2f641498b3a0f74029812789363be2046c68b223d013e04685b30292) (ReplayFast.packedGroup 6 0x101420b887881b30a8c00540d780424e0205dc2a32726007a05ac2a300f6319c495405780ae085401086c913d24d5c05d805d0cf61fa487f921f0ec203642b7857910c21c1c3ee851b0ee1015e02b82a300424e7c4da86c280af00841518057270102be9c0809f011e3b5a045c02101150266852823309c9023638a85de80a7023423e403b80a600ec04f871680a700ec04f887f0ea200ec382870f054601ac04c403b8ea20a8c03585f1053e014c2df804f0c5600ec06b831d075a02bc38c871b10ce1de41368ddf16a22b6c6018c6f192e328c10083ab016a062c0768339191204dc3bf87c1090d03b629e852f01f2088a06bc03b00a6013c2df85f10ea2477c20180ef01da088c06b88db0a8e03e663d8c97194a32a45848ca281df0e7c4ff871881db100c01d80530c560a7c2f882a300d61a6c076911f0c0e1392076c2a300d61a6c31e800701da013c3a8863d04ae083440a8f1a8077014c027829f0be21d4401c89e1042239fc8ef837b01ae03bc07c803b034a1eec085835905a2046c3288c1e821705d42a440f98b66151c4ce403b8072035c73f84df00a618ac02785f10546197401d858b000e1c8422e403b80d603e432e8c7b12ba4f2c15d803b0295035e0878052816f0a8c035869a80a702dc27080b7007227841bd8211053e17c40778053034a169c06b867704ca1a843dd40d7853e02dc73f85f100721d448ef821113c20e64029814d0832151c1b7899c80a702dc01c91df1cfe137c108829f0be21d440298547256e1142029c2230dde0a8c31280d709aa042c9c082d900a600b401e83d503a5042e6008265181630345fe821d1811035e3a88546816f02dc1cf85fc816f17f41d68403016e139443f874e816f0a7c2fe83ad07420ebc05b85f10ea20a8c3038159090102de252845a816700e41a540999176010a044c14503ee197a005c11d049a02cc05b8bd32776329c005831d049e02245868cfd118a0e240e7400b801602cc04c8115016e002c04c87cf161a2314653811d049a4eec5e980b319fa0e247a64099994e02dc5e98d75071e0934005811d277602cc7f24089801602dc5e980b3049a35b41a38345067204546b98b791a5202646ba400b816e042c58688c500ee022467e824d1ada042c586811d1ace02dc5e9837b0efa11a46ac87a310761fcc00593bb0166035c6ba86471a7a1b641ad828507be4364279825519ca34a41538413067e42bc22f40d7811233f408e8d67016e2f4c1bd824d1ada1df43d5889d00164eec36986e909c235ca044c37b023a359c05b8bd3030a09341cf80888017002c085808a80172de40858b0d06f604746b380b717a606141268d6d03fe4eec05983ad118a3d1c6fa8eaf01ae002a085c10b023a093405b93bb17a602cc010824f003e111408084ad07f210d2085c24d03a2093448440b79a9a02dc6ba83a1096902de1268d6d142e04ac5868205194e02cc08581230bf234f41c2812f016e33f2097c24d1ada04746b3850d0da613849379104825700840d5410b849a35b45bc8203023a359c28686d3041602cc586812b19fa04bc1ce82ef1a7a058c1c2884d220a1fcc325810a825702cc0958a191a7904ae1268d6d16f204746b3850d071620046b98b0d016604ac1d6808b003e01c41958efa82570d3415f820b0166474448990331a5102ce08e8d67095202cc0c2818b17a605a469e40b3849a04ac0598ca7027e14ec6a6413f9aea2f4c1c780888167050c010829d19ca0eac109824d1ada01fc5bc8203025635d408e8d67142e0f9c87980e3035635640598ca717a604fc2c2828304e21f6a0a1c24d121204746b3853b17a606141268d6d161a04ac6ba8ca7118a229209fc11d1ace2f4c0c2824d1ada04ac6ba87470a160e341c38cfd1a7a0b8c694813f16f204dc3c9413f97a635d41c38d3d071a33f41718d29049a35b408e8d67027e35cc26a83a91ac104ae29c8d4c823b06dc095811d1ad904ae586824d004202ec095814303a214846ba8bd31ada144c010829d19ca093c10981dd1ab2038c0608ca70d22007c3d68d3d0dd60ddc91383b1093227ac21a41dd883e092c27141d1842600841f341438426008450b81ab0a4a050a095c52300fe2de414e824f05e63394323812b194e007c67e8d3d013a1a8a095c0210255047606a8deb0a4204720dbc51b243d04fe1bd8a50823f3fbc2fb8faa81bf008419940bd854603841f280df071e1f3c05e40df80420a8c469873f26d902ae33d812a811335b45e985751ae9015e26e85de806332442338c8c8043093c018802101123984055807f0062015c0f580891cc2037c9da93ad0cc619c4337813f12d60ec409a8f1b023d04fe03f81b712d60ec435c83f50bd208b206fc089027e11140188e610042129c055c75b0d9902260108057006202ac03f80df275a015c018866f0cc62434044413f895606340188057004202ae37f861a80af1374018c0ab006204fc02b802105fa20a209fc031027e11142968056827f02ac15186c300fe00841518d4d00de353c41e81d1079d02ae02b85550062008403f82a301aa111c09f8219015611dc6a6806f1a9e30ec27b8823107a3d2481f880503c502ae03f80210546025410680ab053a0b8c1e7869705b2007c1328c031892077460b421980ae00c44a741d1a3ca015a09fc031004220a409f81eb0432))) (q (q (ReplayFast.packedGroup 6 0xeb4020816500e60094758855d03f9009607283ad02ca01cc76381a100de0104056807f021e06cc0d685c904520092020c0650082067426f816501ca027c03983ad1d8e157483a807c8083059431580e50082073c0f084d5022d039602080e512b205aa020c165008206244c88147113203d20a3c14701e9010607a8041028f50740a340418082080c26f809f0b7e0594020803b01c20eb40d88065193e00c40378cb9196e07c43a1875308ea31f20a3c041040503d602080f1828e327a072c1650311010602082610082278c02081650dce21e420180f480830394373804081cb0a7c2fb404182ca019407280a501e2245c88b85f7002216c4003804106fa071c15990ae81cb019404f8f1b0f760d6439c82d102d6100c0728651113200441dc89690c82188c160416b880618c20b2c0ff02d5003e045800f03ed01f63118ed71d92189485c88071daa21ac85a4001800201f20a8c40f00221ee20a3d2d9006104762c88f1b0f7601142d586a1115103ce3128fd90c723f42065c0cb1f9903a603b81d1194211ac05540cb9d8a03a407980031fae00f40018627031a022c3b281751ebe21ec005847b033a07dc27480cb087207fc0be81af06e503ce27a819c81d33b14001803d01161d9416c84df01950266079812b013203cc507409981e604743188619028e03a404c81f30ada1172074c11d01e603a4108814502fe05341014147823a03cc0b2411d825603ce10690ff09a2100c10b8761077a051a074c11d0d2a054485790a501e609143b0821721fe084c16f80e903460d7c3034245825604740b290a4823b092c20186310c320934272824502390936125840304ea12b40b28006849717cc095424588fe08448d08ebb0e5e0af4322856b076d05963af829f0c62059450641df80d611c46854189833a001a066c0731d8d02de06680b7031204aa05bc66b25ea02da0c4c66b031102de05b8516837306e40ef4125824a4dca109c72d0425071e84581c6836f15c40db423f8e760f5a116ca150e41087e01c89e0843b142c18442198b9e010a10ac4ad0905084e39b8316836f16040db420d8806030a007c123001d06f60e481850ca6078a0d1c3b1052207a20b9c155011505b63ae80c680ff094c65b80a900fd036e0948418805f00bc7ee40c9856a0adc00e928480eb01bc03a803080cb032425680db00ca12a4222921f022f01cc1d6855d040501c662480710161034601981bc8193036c25680070952111414f840302ca18c2032c0db095a05dc0b68173000e16cc106895911320594068837d00ca422c0648695215e045c0d1420d895a12a426f84450c6108267d282711e49002600483008407002450441ff80121662084c0090c01005e00b810883eb002411f41e3801217820edc00903b505c600b8170830700240c1404b8012012a081c0090205032e00480ca83bb00240fa41d38012152a0e8c00904b5073e00482c8814f005c05341c9801244aa0e1c00910ad06de00b836c8357002496b418b8012182a0c2c009039102b600480ac82d3002420e41638012097a0acc0170609051e00484088287002414a40a38012028a08bc017022d04fe004895c826f00241e6405580120152097c01713e504b600481c282570024484411d802e0a0208dc0091125045600b8836821f0024888410b8012051a07cc0090aa103d600488fe80e7002403940ef80121972036c01700d903b600b83ec81c7002484b40e18012377a06fc0170a29036600b86ba81af00249e540d580122c7a063c009160d03160048b2281870024152402b802e00aa060c009158502f60048ad48177002457440b580122caa058c009162102be0048ac68157002456d407f80122c6a035c00915e9015e0048b2e8063002456e402180122c7200bc06b0013093c03f8021002e0a8c018805701aa00241fc889127621314252899e8013005c010805701be118400485b30155002603f802100620024254899e801301fc01080091d6609147ac4009804202bc00b809f0c4601fc15185df0d3200c416880091d9242b44048871082a3b442498ece8013008405782d101aa057c276800921e101fe00b82a30042084c14e807f21e6162203fc021042643cc00b82a30bbe1ad414e807f13b20dec02b81a501c101fe00b82a312d6177a018c031002e0dec15180270bbd00c603f850b002e015c15186e301c200c4488406380c6318436b8c5a80ff008400b850b00fe015c058859d088a19f2058c01700420a8c2ef86c70d6a015c07a8c67261e1c2c22284410ca20c442fb818f002501fe285801700ae0a8c00f807f08da0a8c49889cd00624db203fc01700ae260c6268c43017600c64bc80b4802f005c02b80310042310c19980ba806300841518017003e015c236833326d9005e01093810062005c02b821f00fe031c06280c301824a0c78d812b0e9101fe01882090042038a018c0570546036406b80ed00ee01fc84581c70f520c94018407f853a01fc06b8021017a084c3ad83e30cd602c41d293570e4e1f741af89ea81630084170860e80ff03b406b80d900fe02c414e8d190426015c03f84e5004200a424592dd02a249d4857869502024b7c324882925860a1a076c0d70042036407688b50f0221e2076c37b017b035c02b8213053a0edc68c87310d1a02f206cc12d01ae0084151807701b2) (ReplayFast.packedGroup 6 0x5bc738940711e2188c1b885bf1ec6047c7cc8ff122e242447f68ff7012618cc0758050806300a40328003027e006c004814d013e0014178829f2322350c218808b02de39c41b882f5280e4b6c31283ff1f5a281c7fd40298052002401292b70ebe0a7c86788bd01de03e40a69380805300a40048031214a1354004808b1d8a006c07088f31e3500c60148009006a00c4012800509ca036c00d40358052002400d8025000a13940948f5f09261294253876b006e00a40128005001213940aa801b057e01a413580cb1fa61fe489e40298076002400d80e7003600840148035011607ac09f875f05c60a7c86780550c3a1bc201ac035005200de00280250892139201ac029006a124c93a40358012264485240298052008422280090116051400d905f027e1d94123887f063500a60128029006a018c004801b000a009401b82af25aa139475d935f229e23cc1bc4037804a00841b4819b088100d60148025006e03e2014c01b000a009401a8029006e00240128021256e46140f3887901dd00de0108ea9219d00d600481008053265c19880db0781007602e93848013007400280250ebe00ec01c829f00120a7c1d6802104da17dc27a4009801203841b480ef1086433c098846f040a16fc5a88c89214632a200ec3390037007414f801b005200dc186830f006a001401280211a324a3c4608444806f006c01a8005004a42bc272401b806a022c014801b000a02cc49188e91d8a060c01b804102960a7c11e85bb0bc5010601a8025000a1394014801b00820a7c11d4041829e010201bc005016600d404589231d8a00a400d80c906ba3c6c0704035807200a400d8021006a1d7c01d8211053e00dc49c93d4806b00a400d813f113e1d7c14f827c806301a406583cb088a0082014c025003600740148031029a074c007822300d207741b4862502fa0b640c98035035e0dcc253819702960b4406580f3140e4a447d3403180520074012938100a6007400384ab095a00c400e8537000a00a49c082650296011c19186b702320c7c08581b501522e72023c01d074e00a47eb8f951fb201e47934031803a0014012808b09ca001c85283cb124612ac25680cb01c2060c78d814b048204ca014c01d000a0094a038d430052022c1a184e5000e027c0ac8215214a0f2c39092df1246454c065814b030500a6002801d1a860094014804f22d600c42c5800709761c84256861708ba061407c81bd011e0e9a018c005280e00940f5814d053e18ac13380ef06d2035c01684d5110e00c4035832d199a11bc05d4031800618947e683ff204e281c8234029803a0014012802900620464044858b029a32a46018c7b194a32ac111832d25e500c60028d43005245ac00e829f00620534a048c03191231bc113831f203100c600e80051a8600a48b5862b042200942c5800705721c84256845d006100a600e801b008e001400184bb0e42162c30b85af02ba01b200ec3ad003701cc00d801d004a03e410f808b270a061c9b9827301dd006e00d802880e700744f1401b803a278c00e8231000a007438b8e3b00421edc00d84ab086d00a6014801d004a278c0c24029803a17f44f18072803b001401280290b6245fc00e841704da074c03284f121d20b3a00ec029000a007403a808b011a096203ac00500521c8400380290b6200840028721087e387c316862b003a009410f83b305d2376c27240298042027c394809f004a00a4039818480530014012821f005212ec2d7861708ba07cc96f4073800a00940e481e301de194c166406b990211bc05e4047a3b60082014c005003a00842228025043e00a200ec0050166009400e814d008e03ba00ec01d00d623a4118406b803a001405980250f0d014e61381cd0181011e4f1801d804a00146a180b3013e09740c281c703a6053413680070e420a5a002c005075a00743ab90cf06760d0401280f9145e03ba00ec1b1000b00140358141004e027c14f801d000e12b4023839105e2014c315806d800e0094009845d01f219440774053804e0e443ab802103e60cf4315822f027a06ac0db80d8808f01ac0a0801d000e12b435a809f004e001401d8025004218ac03683a50b4a00c474b845d087220fa00ec141053e1ad402991a7003a026c0a0829f234e009c88f85d50ba64fd4171804701be0ebc4d3406b8eae033c8678178800b001406785c0800b26443ab800700d6264400380050c3208b2002c0270baa174c002803b0eae1ad4156806d01be0ebc2698560800b1d5c05f800f04164fd44bb829f132200141bd819f00e615b4315809f055a197c1198845037e3b140a581a5026d01ce0078991000e1d5c035d0cf03f1017637a87c68083017404b403185e2052c0c24025a31a0086072803900820084a0e807300fa03c2010c0730076008401280e5075a03d2010cd99004211bc6a8402580e6039414f8025006201f40378cb718fa01d46598c71180a1a7423a4031857e0e2c659810f0061009607283ad004a094c312808306820d1c066806b01ea059408b810f1a120e2c659411781ca0eb401d8041145e32e2087c46f193e0e2c67a406b81ca0eb401d8021006201ac1c580f581fe3b1a066c04101ca0eb40348a2f00e9009601280e500760eb41a380f502ca033207ac7fd071e0e24687407d81ca0eb4020855d04da07ac0f3402581ca)) (q (ReplayFast.packedGroup 6 0x4400a800909560e7400084dd11e6027c00c80ad00fe169c2e48064800300fc003800100ba10fa000c001007202fc2d386a10f7612ac01c80bf0002169c350806f0f75000602683ad007200fc003802b000200b401e8878805b00ac003803f0eca4b42000c00102120992000c02b007201241ac80bf009a0eb402c82bf008a1ce483a83370fde442c3bd8001007e001c016803d80ba4b42016c03907721ee2015c0bd007201241ac80bf00b20afc015802d010a0cdc3f7910b007a07ac839403d822203ac4e7402d807201241ac804d075a016415f89cf01d607ac43c809f00ba1ce43dd84f90c8100ae01c804900fa273c015802d0e9a41d2015c03900920d6402c82bf007e001c075802b101a1e5c030811080570094148803900920d6402c804d07220ebc1d883ad010e08dc11c803d00221eec07b823f021a42b4015804302ce19041ed80de807b00e40248359009a0eb402c8007013e0b842d388790afa19042cf803d014d021e0128291007201241ac8059009a0e441d783b1075a00fc00388d90022110404f85a70afa12c4320407d807201241ac80bf00b20afc03e8085066e1fbc28289ce810b00fc003806180c210fa03ec049010a0992037c019007d018602683ad009200e40aa84bf0e7101660048049007200fc00380bf06b20b440d387ba80af0824089404f90f204842d3404d807209b2024c03f000e24ca01fc00712b218c200cc007024d0056175822b00110046178814b0011001e24e80bf063a005400880071dbe09b401283af08321824845875d10f21ee40254007893a005405f831d00221ce40034011804a0a3c24e826d07621514008813f0146022c3b284450de213ec0b384a700310056008849d002a108c13683af076200fc04f85b3004a1d7433d8291046e012408a8018807f127400a8011084609b405e803f03820184097403f80220054211849d04da0ebc37e841f007e0e444d38114807f02f424e8015007e0a44026403f893a0054008842304da0ebc02483b108ba00642e584b3007d0136223804f095a013200ac011231a00ca008c011093a09b2008c011002a00941478291093a015c257809f075a21e40a885a707620ebc39c806f08323b7c229870509be01aa02bc3b1075a01642558099010e022c3e485db0e6a0f1a00ac4dd0eb6004433580250522127416a86b1094e0f1c13683af0b0e2cd432b86eb1145004624e8015002209b41d883af0f7602fc2d386a1063a0094148828f009200641ce839f00fa0f8c8aa805680fb01fc03e8f3480af02fc18e913110f202b402b8f34803302fc18e801904d90056008849d017e0c7413685b3004a19ec1d783b10522012400a8019801207a41624015804a0a4424e826d075e16cc05f831d073a0e440148099055a106c27f86208023127405f831d0f7609b41ac82d100120bc400885b3004a19ec1d783b107220a4407b822f047e0f1c0864011893a1eec1ac80bf05a2002418e80110e9a022c02c80150ede02642184011893a169c3dd8359017e0b4418e907510f21ce400c8011023902fe0eb826c803341d424e87450f76054400c8640817b0a3c01240b5804e00a2028c2cf05ea0022003c06f231a001a004c051243e14b400440b383060e340a140b1871a0e2c11140ab93760092054c5c90019026e7b682d12011025e0528134812701c42fd800a80f301c403185c900f1020626c848480e3024c6b8807109be2df2038c07118920cc46bb809309ba35c2038c07101023b1404b8d3f02aa024c6b8876121fe02fc1c880fd17ae05246804081812e34fc1d68081012635c410b91e8810301c404d8081075a3b1c6808bd7071232aa040c1550101025e03880970152026e0058347080e026a054c09700e202c410080ab1a5a4a9405440ab812635c4058800b068231246bb910d048502a668080931ae234b415493252546358c26b8d76813702c4100800b068e0ce46248d771a5a1714851409780e205cc7624093816211cc005408f88e211b405a400d801a007a001c00301d10236001816c8017000c0054089800606ea041c00303b5012e001804a803f000c00f407d80060d5a03dc003020501e600183fc80ef000c03b4075800606e2039c0030a8501b6001818a80d7000c0c84069800605a2032c00302c5018e00183c280bb000c1fc405780060c2a02ac0030bd5014e001810480a3000c096404f8006054a023c00302550106001811a8077000c03d40398006038a01bc00303a900d600180d48067000c063403180060312014c0030bbd009600180c28043000c02b401b8006370a00bc6f51fcd003e2f88755067e0bea004c00303be33d2003c00303e900160e580038042006c0048029013e000c0078005088a001c2d9867b0066071406882f4800b008400d8029013e000c1d1862d000a12ec00b81a9072e4d2200bc02904a216740018005004a008429493510882109c27e84e501da005a001c0290c56027c00294070012006c012806505ea0e4400180310b3a1c8411a849502e201b2018c02900ca0024001809f00360bd41d78391053e18b4010800711f6269c26040038006006c004814d044600a404f806505ea0e4401d82bf004a18941dd80311956268c65280ab0302325a001c0210052000c21f801b0012027c0028065088a124c2098d43027e10c414f91910116) (ReplayFast.packedGroup 6 0x1075a02d400240018002001c26e801109ba000c045800a80070024001400b803203846548b5106623b12004c0810049001607f8005000200441a48019001a01dc2e38ed2800b0eb40048005001602dc000801f000202dc091800f00a60b742bb400b875a0024038801d0036002415f8005075a01c400e801f067e0d2410387ae800b005c00283ad016e0082002c009057e004c1d680710016129c2788005002a0062005c009075a01c400b82bf0026008c00586c5003213c400286f8801701c41d6800a803b024c1c58fe88017002c0168027050e4aac10e40178012004c1d68017003a129c007c2bf25ea003c278401d802e00041a4833f00120afc00983ad0c8e1c6491f801c802f0d2419f8009057e004c01183ad00e200a425384f1002e0014015402d9fca02cc768402b802a01aa014c00b057e009c4a5838d12da01541439000804f3f9c7f280890a260152011c3ad0012055c038801309be4634058805f1ec100160fd828f05220012004c00901fe0d1c1a280218002007a00bd007002e402200fc05301c23b4a00ec0530aed006e26e80688033010426e80110002300a00ac01d26e5004e2f984ad0952111402340118022137c003401180020384000801100ee11c405d40118026022c0148ed2801b00040704007800201a2002c3b503b10006012800d000a1a640148013003600042f9801880030004002800d00261a6401480070956008a000c015075e0ec4002800d00261a6401480010022008404d80090722001c9c0801f0b4e3db4769828b051a445c0af88d92136427c2318b44800f001400680130d3200a400385a680471c447f94021800a0034009869900523f5a00cc00d0002006400286990052001c0154015800a1a6401490ff002a00340008019937600d2006c00d0032000402580411376427c9018761042e43fc88b83bd098e063a006c019000a1a640148001063a0eb4025800d1375006600c80050d3200a400585c500370eb42c74019801600142e286990052000400c89bb0066055c04981992099006600286990052005400580050b8a1a64014800105b23f5c049832d073e002200ac007001a0c7400090ff004d004e34c80a8801b0034003828b00020844009833f02324d7c2954013801a0a3414580050d3222040bd83b5068a05dc09c820f001213c410d84df043201ca006c0050d3200042c7801902ae01e400980090716194c09282cd001a12bc0b080b88027001434c858f0032055c03c8075000e004c2ae827906720054517838f0a62070a00cc28b000e004c1d9858f0aba09e4002869909ca011c00c8339269200545178055071e041c031401980021f641a54015802a04ec017401580023e5a009c0050d3200049c090ff09ca429400286991102163c0068094800f001c0ba808a800f0a2c00386f10115001e0f681e5000e03fc000801501420c6439783b6800f08848fd828d0516000404583b10de209241b1806d09be00ca002c01300460084003800512d1004e00380130042008c016864100360eb400c875b0d9a103c2d38e61118d00b604f840f190a0652011c013095e006400d83ad00461d6c36686850d0e00842d09139000e1bfc06e93c91051008e0108013003600643ad84dd0d6a04d405284a90886011a010c4ad0027008400d83af075a00643ad802d00620044011835d013a056c0098326806312ac010402d805a006c1d68019000e138426e873900f500b60848018804300b4010809f003600643ad8007004a022c0f584db0d6204d414d8194805b008404f801900360eb426e802b8002009e9c080408043009c00d8391075e00841d68001005a00ac85289d5003213740038035000201b2015c01b075a0044013839100420ebc01881f3005500c600c802100360eb435a8011075e1d6c26e8091011a0092016c01b075a004400c802707220ebc010800103da07bc119802b80762652013c01900360ebc3ad83ad0012052c0118001000e137405580348043006c1d783ad00321d6c003872b01ba1b341f18685002210b445c882880370064003801b0aba1044013858e803709b400c800701fe0884013898f0036321419a401b802a014413482d48033006407f8019075a00dc000887704c9006600c802521fe1d8400080312406427c24289bb098e025a00cc007011e006c2378020800f001c00c84dd02ae024c000802905b2099200cc00702ae01c404984dd04ca0eb40158fe901a600b2003c083000e04240338093001600ac49f80ae800f020c00c80b7075a0e7c33583af0eb6009400084e1000e004401189bb0065001e05b839f00120eb433585f109520b6c53882e5044a001a00cc093004a00cc0209203003200aa016c38b001100ae0009385006e4e6a00cc00101160cec02d84db24720b62003c2c51e350006003864b005a0004015803d0021000605f8019000e00b400084dd0052013a00cc00109be022a003c007005a0064000815701263cd2003c0390f76027c0128007007e1d9439187b8807f00e43dd809f04f500b618e8025051202fa00cc019007200b201ec5f3000100b625787ba8033006401587bb04da190c17092630002009410b8291051e043407d402b800243fc1ae82928033006400a878100ae0d6416180be8033))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30386 : (runProg 6 (evenMask 217) (s30386,get4 s30386 0) p30386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h38 h40 h70 h82 h84 h86 h88 h96 h100 h104 h106 h108 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s30386 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R (R Z7287 u18 18) u82 82),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),Z4376,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1821,(R (R Z5196 u84 84) u86 86),Z1821,Z1821⟩,⟨(R Z2777 u38 38),Z6132,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z178,Z3854,Z178,Z178⟩,⟨Z1148,Z4648,Z1148,Z1148⟩,⟨Z2096,(R Z5336 u86 86),Z2096,Z2096⟩,⟨(R u63 Z3036 63),Z6579,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z455,Z4066,Z455,Z455⟩,⟨Z1366,(R Z4839 u100 100),Z1366,Z1366⟩,⟨Z2342,(R Z5550 u100 100),Z2342,Z2342⟩,⟨Z3203,Z6828,Z3203,Z3203⟩⟩,⟨⟨Z618,(R Z4236 u84 84),Z618,Z618⟩,⟨Z1507,(R Z5024 u38 38),Z1507,Z1507⟩,⟨(R u113 Z2534 113),(R Z5794 u38 38),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,Z7120,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,(R Z7395 u118 118),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4454,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1900,(R (R Z5226 u38 38) u84 84),Z1900,Z1900⟩,⟨(R u127 Z2852 127),(R (R Z6192 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1218 88),Z4720,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2171 106),(R (R Z5374 u86 86) u100 100),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3086,(R Z6713 u70 70),Z3086,Z3086⟩⟩,⟨⟨Z497,Z4114,Z497,Z497⟩,⟨Z1397,Z4880,Z1397,Z1397⟩,⟨(R u106 Z2379 106),Z5586,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3235 63),(R (R (R Z6901 u18 18) u70 70) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z671,(R Z4268 u86 86),Z671,Z671⟩,⟨(R u96 Z1542 96),(R (R Z5063 u84 84) u100 100),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R (R Z2593 u82 82) u118 118),Z5823,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3439,(R (R (R Z7186 u18 18) u82 82) u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3741,(R Z7650 u118 118),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z967 u84 84),Z4508,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R Z5272 u84 84) u100 100),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2946 113),(R (R Z6232 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3986 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1289,(R (R Z4768 u84 84) u86 86),Z1289,Z1289⟩,⟨(R Z2212 u44 44),(R Z5405 u86 86),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3111 108),(R (R Z6749 u18 18) u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4152 u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 Z1427 96),(R (R Z4927 u84 84) u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2398,(R Z5677 u38 38),Z2398,Z2398⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z6933 u70 70),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z709,(R Z4304 u86 86),Z709,Z709⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5105 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2662,Z5868,Z2662,Z2662⟩,⟨Z3510,(R (R Z7218 u18 18) u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,Z7735,(R u65 Z128 65)⟩,⟨Z1063,(R Z4592 u38 38),Z1063,Z1063⟩,⟨(R u40 Z2035 40),(R Z5306 u84 84),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2992,Z6471,Z2992,Z2992⟩⟩,⟨⟨(R u88 Z396 88),Z4028,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1321,(R Z4793 u86 86),Z1321,Z1321⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z5464 u38 38) u100 100),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3154 127),Z6769,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z586,(R Z4194 u84 84),Z586,Z586⟩,⟨Z1480,(R Z4969 u100 100),Z1480,Z1480⟩,⟨(R u49 Z2510 49),(R Z5776 u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7042 u18 18) u82 82),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4340,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1770,(R Z5162 u38 38),Z1770,Z1770⟩,⟨(R (R Z2699 u84 84) u100 100),Z6015,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3560,(R (R Z7240 u18 18) u82 82),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R (R Z7291 u18 18) u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z786 79),Z4412,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1828,(R (R Z5202 u84 84) u86 86),Z1828,Z1828⟩,⟨(R u63 Z2814 63),Z6155,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3862,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u88 Z1156 88),Z4684,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2110 106),(R (R Z5342 u86 86) u100 100),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3050 127),(R Z6595 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z471,Z4074,Z471,Z471⟩,⟨Z1375,(R Z4863 u100 100),Z1375,Z1375⟩,⟨Z2347,(R Z5555 u38 38),Z2347,Z2347⟩,⟨Z3215,Z6839,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z633 15),(R Z4244 u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1517,(R Z5028 u38 38),Z1517,Z1517⟩,⟨(R u113 Z2538 113),(R Z5804 u38 38),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3394,Z7133,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3697,Z7433,(R u65 Z32 65)⟩,⟨Z923,Z4462,Z923,Z923⟩,⟨Z1911,(R Z5232 u84 84),Z1911,Z1911⟩,⟨(R Z2881 u24 24),(R (R Z6200 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z261,Z3885,Z261,Z261⟩,⟨Z1236,Z4732,Z1236,Z1236⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R Z5380 u86 86) u100 100),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z3095 u44 44),(R Z6720 u70 70),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4124 u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1404,Z4898,Z1404,Z1404⟩,⟨Z2383,(R Z5614 u100 100),Z2383,Z2383⟩,⟨(R u63 Z3244 63),(R (R (R Z6906 u18 18) u70 70) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z682,(R (R Z4277 u38 38) u86 86),Z682,Z682⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5068 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),Z5832,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3455,(R (R Z7191 u18 18) u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3747,(R Z7683 u118 118),(R u1 Z92 1)⟩,⟨Z980,(R (R Z4556 u38 38) u100 100),Z980,Z980⟩,⟨(R u40 Z1978 40),(R (R Z5276 u84 84) u100 100),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2958 113),Z6283,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3994,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1295,(R (R Z4775 u38 38) u84 84),Z1295,Z1295⟩,⟨(R u108 Z2224 108),(R Z5411 u86 86),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3115,(R (R Z6754 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z550 79),Z4172,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 Z1439 96),(R Z4934 u84 84),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5756 u38 38) u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),(R Z6979 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4312 u86 86),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5128 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2667,Z5872,Z2667,Z2667⟩,⟨Z3521,(R (R Z7226 u18 18) u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3810,Z7773,Z141⟩,⟨(R Z1074 u86 86),(R Z4608 u38 38),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z2039 40),(R Z5310 u84 84),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3002,Z6535,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z414 1),Z4038,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1330,(R Z4797 u86 86),Z1330,Z1330⟩,⟨Z2300,(R Z5478 u38 38),Z2300,Z2300⟩,⟨(R u127 Z3165 127),Z6781,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4202 u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1490,(R Z4982 u38 38),Z1490,Z1490⟩,⟨(R u49 Z2518 49),(R Z5781 u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3321,(R (R Z7047 u18 18) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z744 79),Z4352,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1787,Z5168,Z1787,Z1787⟩,⟨(R u49 Z2712 49),(R Z6031 u70 70),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3577,(R (R (R Z7246 u18 18) u82 82) u118 118),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,Z7321,(R u65 Z19 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z4430 u100 100),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u40 Z1837 40),(R (R Z5206 u84 84) u86 86),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u63 Z2824 63),Z6168,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1162 88),Z4696,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2135,(R Z5348 u86 86),Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z6619,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4086 u38 38),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1387,(R Z4867 u100 100),Z1387,Z1387⟩,⟨Z2358,Z5562,Z2358,Z2358⟩,⟨(R Z3224 u118 118),Z6852,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4252 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 Z1527 96),Z5050,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u49 Z2543 49),(R Z5809 u38 38),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3415,(R (R Z7173 u18 18) u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3704,Z7487,(R u1 Z37 1)⟩,⟨Z936,(R Z4478 u38 38),Z936,Z936⟩,⟨Z1919,(R Z5243 u84 84),Z1919,Z1919⟩,⟨Z2912,(R (R Z6212 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R Z272 u38 38),Z3922,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1265,(R Z4742 u38 38),Z1265,Z1265⟩,⟨(R u106 Z2179 106),(R (R Z5385 u38 38) u86 86),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u108 Z3100 108),(R Z6728 u70 70),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u106 Z505 106),Z4132,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1414,(R Z4911 u100 100),Z1414,Z1414⟩,⟨(R u106 Z2387 106),Z5629,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3250 127),(R (R (R Z6913 u18 18) u70 70) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z690,(R Z4284 u86 86),Z690,Z690⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5072 u84 84),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2623 113),Z5836,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3462,(R (R Z7196 u18 18) u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,Z7693,(R u1 Z104 1)⟩,⟨(R Z995 u24 24),(R Z4574 u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2015,(R (R Z5283 u38 38) u84 84),Z2015,Z2015⟩,⟨Z2976,Z6408,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z346 79),Z4002,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1304,(R Z4781 u84 84),Z1304,Z1304⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5415 u86 86),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3125 63),(R (R Z6760 u18 18) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4180,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1456,(R (R Z4942 u86 86) u100 100),Z1456,Z1456⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5760 u38 38) u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R Z6997 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z722 u70 70),Z4320,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1735 u38 38),(R Z5153 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2671,Z5960,Z2671,Z2671⟩,⟨Z3533,(R (R Z7230 u18 18) u82 82),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z158,Z3823,(R Z7852 u118 118),Z158⟩,⟨Z1086,(R Z4617 u38 38),Z1086,Z1086⟩,⟨(R u40 Z2049 40),(R (R Z5318 u38 38) u86 86),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u106 Z3007 106),Z6547,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4048,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1338 u82 82),Z4813,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2318,Z5517,Z2318,Z2318⟩,⟨Z3188,Z6818,Z3188,Z3188⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4213 u84 84) u100 100),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1494 u95 95),(R Z5013 u100 100),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2526 113),(R Z5785 u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,(R (R Z7052 u18 18) u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z750 79),Z4360,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1809,Z5185,Z1809,Z1809⟩,⟨(R u113 Z2739 113),(R Z6052 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3587,(R (R Z7251 u18 18) u82 82),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,Z7342,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4440,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),(R Z5219 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2840 127),(R (R Z6183 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3876,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1174,Z4710,Z1174,Z1174⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5354 u38 38) u86 86),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3071,Z6663,Z3071,Z3071⟩⟩,⟨⟨(R u106 Z489 106),Z4100,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1392 u95 95),(R Z4873 u38 38),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2373 u38 38) u42 42),Z5579,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R Z3228 u118 118),Z6878,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4260 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1533,(R (R Z5057 u84 84) u86 86),Z1533,Z1533⟩,⟨(R u49 Z2549 49),(R Z5813 u38 38),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,(R (R Z7178 u18 18) u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R Z7641 u118 118),(R u1 Z44 1)⟩,⟨Z961,Z4496,Z961,Z961⟩,⟨Z1955,(R Z5255 u84 84),Z1955,Z1955⟩,⟨(R u49 Z2930 49),(R (R Z6224 u18 18) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3978,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1285,(R Z4752 u86 86),Z1285,Z1285⟩,⟨Z2189,(R (R Z5389 u38 38) u86 86),Z2189,Z2189⟩,⟨(R u108 Z3107 108),Z6737,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4140,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u96 Z1421 96),Z4920,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u106 Z2391 106),(R (R Z5663 u38 38) u100 100),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3255 127),(R Z6917 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z695,(R Z4296 u86 86),Z695,Z695⟩,⟨Z1659,(R Z5083 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2634 113),Z5863,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,(R (R Z7201 u18 18) u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,Z7719,(R u65 Z117 65)⟩,⟨Z1026,(R Z4584 u100 100),Z1026,Z1026⟩,⟨(R Z2025 u104 104),(R Z5299 u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2988 u42 42),(R Z6444 u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z364,(R Z4016 u38 38),Z364,Z364⟩,⟨Z1315,(R Z4787 u86 86),Z1315,Z1315⟩,⟨(R u108 Z2275 108),(R Z5422 u38 38),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3140 63),Z6764,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z568,(R (R Z4189 u84 84) u86 86),Z568,Z568⟩,⟨Z1470,(R Z4949 u86 86),Z1470,Z1470⟩,⟨(R u40 Z2469 40),(R Z5765 u100 100),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3296 127),(R (R Z7037 u18 18) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4332 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 Z1756 106),(R Z5157 u38 38),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2695 u84 84),Z5967,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3540,(R (R (R Z7236 u18 18) u82 82) u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z163,Z3830,Z163,Z163⟩,⟨Z1129,Z4636,Z1129,Z1129⟩,⟨(R u40 (R Z2053 u38 38) 40),(R Z5328 u86 86),(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨Z3013,(R Z6563 u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z447 65),(R Z4058 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,Z4820,Z1343,Z1343⟩,⟨Z2329,(R Z5546 u100 100),Z2329,Z2329⟩,⟨Z3197,Z6823,Z3197,Z3197⟩⟩,⟨⟨(R u108 Z609 108),(R Z4224 u84 84),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1499 u95 95),(R Z5018 u100 100),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2530 113),(R Z5790 u38 38),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,Z7095,Z3352,Z3352⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4368,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1814 u100 100),Z5191,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2750 u118 118),(R (R Z6104 u18 18) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3594,(R (R Z7262 u18 18) u82 82),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R (R (R Z7288 u18 18) u82 82) u118 118),(R u1 Z4 1)⟩,⟨(R u15 Z765 15),(R Z4388 u38 38),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1822,(R (R (R Z5198 u84 84) u86 86) u100 100),Z1822,Z1822⟩,⟨(R Z2778 u38 38),Z6136,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z188 u84 84),Z3858,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1151 u24 24),Z4676,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2104 u42 42),(R Z5337 u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3037 63),Z6580,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,Z4068,Z459,Z459⟩,⟨Z1369,(R Z4840 u38 38),Z1369,Z1369⟩,⟨Z2343,(R Z5551 u38 38),Z2343,Z2343⟩,⟨Z3209,Z6830,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z621 15),(R Z4238 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1508,(R Z5025 u38 38),Z1508,Z1508⟩,⟨(R u113 Z2535 113),(R Z5795 u38 38),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,Z7122,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,Z7423,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4456,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1901,(R Z5227 u84 84),Z1901,Z1901⟩,⟨Z2855,(R (R Z6195 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z238 65),Z3881,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4724,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u106 Z2172 106),(R (R Z5377 u86 86) u100 100),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3092 u44 44),(R (R (R Z6714 u18 18) u70 70) u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u106 Z498 106),Z4116,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1398,Z4881,Z1398,Z1398⟩,⟨(R u106 Z2380 106),Z5594,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3237 63),(R (R (R Z6902 u18 18) u70 70) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z676,(R (R Z4273 u86 86) u100 100),Z676,Z676⟩,⟨Z1545,(R (R Z5064 u38 38) u84 84),Z1545,Z1545⟩,⟨Z2594,Z5824,Z2594,Z2594⟩,⟨Z3451,(R (R Z7187 u18 18) u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3743,Z7651,Z88⟩,⟨Z969,Z4510,Z969,Z969⟩,⟨(R (R Z1975 u70 70) u118 118),(R (R Z5273 u84 84) u100 100),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u113 Z2947 113),Z6256,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3988 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1291,(R Z4770 u84 84),Z1291,Z1291⟩,⟨(R Z2214 u44 44),(R Z5408 u86 86),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3112,(R (R Z6751 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z543 79),(R Z4156 u38 38),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1430,(R (R Z4928 u38 38) u84 84),Z1430,Z1430⟩,⟨Z2401,Z5694,Z2401,Z2401⟩,⟨(R u63 Z3265 63),(R Z6934 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z710,(R Z4306 u86 86),Z710,Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5106 u38 38),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2664,Z5869,Z2664,Z2664⟩,⟨Z3512,(R (R Z7223 u18 18) u82 82),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,Z7738,(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),(R Z4600 u38 38),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z2036 40),(R Z5307 u84 84),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u106 Z2994 106),Z6479,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4032,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1324,(R Z4794 u86 86),Z1324,Z1324⟩,⟨(R u108 Z2287 108),(R Z5469 u100 100),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3162 127),Z6770,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4196 u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1481,(R Z4970 u38 38),Z1481,Z1481⟩,⟨(R u49 Z2511 49),(R Z5778 u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,(R (R Z7043 u18 18) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z741 15),Z4346,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1782,(R Z5163 u38 38),Z1782,Z1782⟩,⟨Z2700,Z6019,Z2700,Z2700⟩,⟨Z3564,(R (R Z7242 u18 18) u82 82),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R (R (R Z7292 u18 18) u82 82) u118 118),(R u1 Z12 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4418,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u40 Z1830 40),(R (R Z5203 u84 84) u86 86),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u63 Z2815 63),Z6156,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3863,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u88 Z1158 88),Z4688,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2113 106),(R (R Z5343 u38 38) u86 86),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3051 127),(R Z6596 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z473,Z4076,Z473,Z473⟩,⟨Z1376,(R Z4864 u100 100),Z1376,Z1376⟩,⟨Z2348,(R Z5556 u38 38),Z2348,Z2348⟩,⟨Z3216,Z6845,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z634 15),(R Z4246 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1518,Z5032,Z1518,Z1518⟩,⟨(R u113 Z2540 113),(R Z5806 u38 38),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,Z7139,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3699,(R Z7442 u118 118),(R u65 Z34 65)⟩,⟨Z924,Z4466,Z924,Z924⟩,⟨Z1912,(R Z5233 u84 84),Z1912,Z1912⟩,⟨(R u88 Z2892 88),(R (R Z6203 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z264,Z3886,Z264,Z264⟩,⟨Z1259,(R Z4735 u86 86),Z1259,Z1259⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z5381 u86 86) u100 100),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z3096 u44 44),(R Z6721 u70 70),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z502,(R Z4126 u86 86),Z502,Z502⟩,⟨Z1408,Z4899,Z1408,Z1408⟩,⟨Z2384,(R Z5615 u100 100),Z2384,Z2384⟩,⟨(R u63 Z3247 63),(R (R (R Z6907 u18 18) u70 70) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z686,(R (R Z4278 u38 38) u86 86),Z686,Z686⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5069 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),Z5833,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3456,(R (R Z7192 u18 18) u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,Z7684,(R u1 Z100 1)⟩,⟨Z990,(R Z4560 u100 100),Z990,Z990⟩,⟨(R u40 Z1983 40),(R (R Z5277 u38 38) u84 84),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2965,Z6300,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z341 79),Z3996,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1298,(R Z4776 u84 84),Z1298,Z1298⟩,⟨(R u108 Z2225 108),(R Z5412 u86 86),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3117 108),(R (R Z6755 u18 18) u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4174,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1444 u84 84),(R Z4935 u84 84),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5757 u38 38) u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3270 63),(R Z6981 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4314,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1712,(R (R Z5148 u38 38) u100 100),Z1712,Z1712⟩,⟨Z2668,Z5882,Z2668,Z2668⟩,⟨Z3524,(R (R Z7227 u18 18) u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z149,Z3813,Z7784,Z149⟩,⟨Z1075,(R Z4610 u38 38),Z1075,Z1075⟩,⟨(R u40 Z2040 40),(R Z5311 u84 84),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u106 Z3003 106),Z6536,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4040,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1335 u82 82),(R Z4798 u86 86),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2302,Z5495,Z2302,Z2302⟩,⟨(R u127 Z3166 127),Z6783,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4204 u84 84),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1491,Z4989,Z1491,Z1491⟩,⟨(R u49 Z2520 49),(R Z5782 u100 100),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3324,(R (R Z7049 u18 18) u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),Z4354,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1788,Z5169,Z1788,Z1788⟩,⟨(R u49 Z2717 49),(R Z6032 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3578,(R (R Z7247 u18 18) u82 82),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,Z7333,(R u65 Z20 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4432 u100 100),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1871,(R (R Z5207 u84 84) u86 86),Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R (R Z6172 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3873,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,Z4700,Z1167,Z1167⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5349 u86 86),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3062 127),(R Z6624 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4088 u38 38),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1388 u95 95),(R Z4868 u38 38),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2364,Z5563,Z2364,Z2364⟩,⟨(R Z3225 u118 118),Z6853,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4254 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 Z1529 96),Z5051,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2544 49),(R Z5810 u38 38),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,(R (R Z7175 u18 18) u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3706,Z7584,(R u1 Z39 1)⟩,⟨Z940,(R Z4480 u38 38),Z940,Z940⟩,⟨Z1920,(R Z5244 u84 84),Z1920,Z1920⟩,⟨(R u49 Z2920 49),(R (R Z6219 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,Z3970,Z300,Z300⟩,⟨Z1273,Z4747,Z1273,Z1273⟩,⟨(R u106 Z2181 106),(R (R Z5386 u38 38) u86 86),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3101,(R (R Z6731 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨Z506,Z4134,Z506,Z506⟩,⟨(R Z1416 u32 32),(R Z4912 u38 38),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2388,Z5643,Z2388,Z2388⟩,⟨(R u127 Z3251 127),(R (R (R Z6914 u18 18) u70 70) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z691,(R Z4290 u86 86),Z691,Z691⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5074 u86 86),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2624 113),Z5853,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3463,(R (R Z7198 u18 18) u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z113,Z3762,Z7696,Z113⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4576 u100 100),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2016,(R (R Z5284 u38 38) u84 84),Z2016,Z2016⟩,⟨Z2978,Z6416,Z2978,Z2978⟩⟩,⟨⟨Z349,(R Z4010 u100 100),Z349,Z349⟩,⟨Z1307,(R Z4782 u84 84),Z1307,Z1307⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5416 u86 86),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3127 63),(R (R Z6761 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z562,Z4184,Z562,Z562⟩,⟨Z1464,(R (R Z4943 u38 38) u86 86),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5762 u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6998 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z723 u70 70),Z4322,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R Z1736 u42 42),(R Z5154 u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2678,(R (R Z5961 u18 18) u82 82),Z2678,Z2678⟩,⟨Z3536,(R (R Z7232 u18 18) u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z159,Z3826,Z159,Z159⟩,⟨Z1096,(R Z4620 u38 38),Z1096,Z1096⟩,⟨(R u40 Z2050 40),(R Z5323 u86 86),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u106 Z3008 106),Z6548,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4052,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1339 u82 82),(R Z4816 u100 100),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2319,(R Z5522 u100 100),Z2319,Z2319⟩,⟨Z3194,Z6819,Z3194,Z3194⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4214 u84 84) u100 100),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1495 u95 95),(R Z5015 u100 100),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2527 113),(R Z5786 u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,Z7057,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z751 79),Z4362,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1810,Z5187,Z1810,Z1810⟩,⟨(R u113 Z2743 113),(R Z6080 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3589,(R (R Z7254 u18 18) u82 82),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,(R Z7351 u118 118),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4448,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),(R Z5222 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2841 127),(R (R Z6184 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3877,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1181 u95 95),Z4712,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2167 106),(R Z5359 u86 86),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3073,(R Z6668 u118 118),Z3073,Z3073⟩⟩,⟨⟨Z491,Z4104,Z491,Z491⟩,⟨(R Z1393 u95 95),(R Z4874 u38 38),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u106 Z2375 106),Z5581,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3229 u118 118),(R Z6881 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4262 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1536,(R Z5058 u84 84),Z1536,Z1536⟩,⟨(R u113 Z2569 113),(R Z5814 u38 38),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3433,(R (R Z7179 u18 18) u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,Z7642,(R u65 Z63 65)⟩,⟨(R Z964 u84 84),Z4498,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R (R Z5268 u38 38) u84 84) u100 100),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u49 Z2932 49),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3980,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1286,(R Z4758 u100 100),Z1286,Z1286⟩,⟨Z2203,(R Z5393 u86 86),Z2203,Z2203⟩,⟨Z3108,Z6744,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z524 15),Z4142,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1423,(R (R Z4921 u84 84) u86 86),Z1423,Z1423⟩,⟨(R u106 Z2392 106),(R Z5668 u100 100),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3257 127),(R Z6920 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z703,(R Z4298 u86 86),Z703,Z703⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5084 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),Z5864,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,(R (R Z7215 u18 18) u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,Z7727,(R u65 Z118 65)⟩,⟨Z1027,(R Z4586 u100 100),Z1027,Z1027⟩,⟨(R Z2027 u104 104),(R Z5303 u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2989 u42 42),Z6455,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u40 Z366 40),Z4017,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1317,(R (R Z4789 u86 86) u100 100),Z1317,Z1317⟩,⟨(R u108 Z2278 108),Z5427,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3151 127),Z6766,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z573,(R (R Z4190 u84 84) u86 86),Z573,Z573⟩,⟨Z1471,(R Z4950 u86 86),Z1471,Z1471⟩,⟨(R Z2477 u44 44),(R Z5766 u100 100),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7038 u18 18) u82 82),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4334 u38 38),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 Z1758 106),(R Z5159 u38 38),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2696 u84 84) u100 100),Z5991,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3542,(R (R Z7237 u18 18) u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z164,Z3842,Z164,Z164⟩,⟨Z1141,Z4638,Z1141,Z1141⟩,⟨(R u40 (R Z2054 u38 38) 40),(R (R Z5330 u86 86) u100 100),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨Z3018,(R Z6564 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),(R Z4060 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1355,Z4822,Z1355,Z1355⟩,⟨Z2330,(R Z5547 u100 100),Z2330,Z2330⟩,⟨Z3199,Z6825,Z3199,Z3199⟩⟩,⟨⟨(R u108 Z610 108),(R Z4230 u84 84),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1500,(R Z5019 u100 100),Z1500,Z1500⟩,⟨(R u113 Z2531 113),(R Z5791 u38 38),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,Z7103,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z759 15),Z4370,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1815 u100 100),Z5192,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2768,Z6108,Z2768,Z2768⟩,⟨Z3595,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R (R Z7289 u18 18) u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z767 15),Z4400,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 Z1824 40),(R (R (R Z5199 u38 38) u84 84) u86 86),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2779 u38 38),Z6140,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z189 u100 100),Z3860,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1153 u24 24),Z4678,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2107 u42 42),(R Z5338 u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3045 127),Z6587,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z460,Z4070,Z460,Z460⟩,⟨Z1370,(R (R Z4859 u38 38) u100 100),Z1370,Z1370⟩,⟨Z2344,(R Z5553 u38 38),Z2344,Z2344⟩,⟨Z3210,Z6835,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z622 15),(R Z4240 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1509,(R Z5026 u38 38),Z1509,Z1509⟩,⟨(R u113 Z2536 113),(R Z5802 u38 38),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3392,Z7124,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,Z7424,(R u65 Z30 65)⟩,⟨Z917,Z4458,Z917,Z917⟩,⟨Z1905,(R Z5230 u84 84),Z1905,Z1905⟩,⟨Z2859,(R (R Z6196 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4726,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R Z5378 u86 86) u100 100),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3093,(R Z6715 u70 70),Z3093,Z3093⟩⟩,⟨⟨Z499,Z4120,Z499,Z499⟩,⟨Z1402,Z4882,Z1402,Z1402⟩,⟨(R u106 Z2381 106),(R (R Z5608 u38 38) u100 100),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3238 63),(R (R (R Z6904 u18 18) u70 70) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z677,(R (R Z4274 u86 86) u100 100),Z677,Z677⟩,⟨(R Z1551 u86 86),(R Z5065 u84 84),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2595 49),Z5825,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3452,(R (R Z7189 u18 18) u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3745,Z7657,(R u1 Z89 1)⟩,⟨Z978,Z4512,Z978,Z978⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R Z5274 u84 84) u100 100),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2953 113),Z6264,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3990,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1292,(R Z4771 u84 84),Z1292,Z1292⟩,⟨(R u108 Z2217 108),(R Z5409 u86 86),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3113 108),(R (R Z6752 u18 18) u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z544 79),Z4160,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 Z1432 96),(R Z4929 u84 84),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5753 u38 38) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6972 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z713,(R Z4308 u86 86),Z713,Z713⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5113,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,Z5870,Z2665,Z2665⟩,⟨Z3515,(R (R Z7224 u18 18) u82 82),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3797,(R Z7739 u118 118),(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),(R Z4604 u38 38),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z2037 40),(R Z5308 u84 84),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u106 Z2997 106),Z6512,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z406,Z4034,Z406,Z406⟩,⟨Z1326,(R Z4795 u86 86),Z1326,Z1326⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z5470 u100 100),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3163 127),Z6776,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4198 u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1482,Z4977,Z1482,Z1482⟩,⟨(R u49 Z2514 49),(R Z5779 u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,(R (R Z7044 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z742 79),Z4348,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1785,(R Z5164 u38 38),Z1785,Z1785⟩,⟨(R u49 Z2706 49),(R Z6023 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3572,(R (R Z7244 u18 18) u82 82),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,Z7296,(R u1 Z15 1)⟩,⟨(R u79 Z788 79),Z4420,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 Z1831 40),(R (R Z5204 u84 84) u86 86),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u63 Z2820 63),Z6159,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3864,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u88 Z1159 88),Z4692,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2115 106),(R Z5344 u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3056 127),Z6600,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4082 u100 100),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1381,(R Z4865 u100 100),Z1381,Z1381⟩,⟨Z2351,(R Z5557 u38 38),Z2351,Z2351⟩,⟨Z3219,Z6848,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z645 79),(R Z4248 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1519,Z5033,Z1519,Z1519⟩,⟨Z2541,(R Z5807 u38 38),Z2541,Z2541⟩,⟨Z3397,Z7159,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3701,Z7443,Z35⟩,⟨Z925,Z4468,Z925,Z925⟩,⟨Z1913,(R (R Z5237 u84 84) u100 100),Z1913,Z1913⟩,⟨(R u88 Z2903 88),(R (R Z6204 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z269 u38 38),Z3902,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1260,Z4737,Z1260,Z1260⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5382 u38 38) u86 86),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3097 u44 44),(R Z6722 u70 70),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4128 u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1409,Z4900,Z1409,Z1409⟩,⟨(R u106 Z2385 106),(R Z5616 u100 100),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3248 127),(R (R (R Z6908 u18 18) u70 70) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z688,(R (R Z4279 u38 38) u86 86),Z688,Z688⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5070 u84 84),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u113 Z2621 113),Z5834,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3458,(R (R Z7193 u18 18) u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R Z7685 u118 118),(R u1 Z101 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4568 u100 100),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1989,(R (R Z5281 u38 38) u84 84),Z1989,Z1989⟩,⟨Z2966,Z6328,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z343 79),Z3998,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1300,(R Z4778 u84 84),Z1300,Z1300⟩,⟨Z2235,(R Z5413 u86 86),Z2235,Z2235⟩,⟨Z3119,(R (R Z6756 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z555 79),Z4176,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,(R Z4938 u86 86),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5758 u38 38) u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3272 63),(R Z6988 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z720,Z4316,Z720,Z720⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5149 u100 100),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2669,(R (R Z5886 u18 18) u82 82),Z2669,Z2669⟩,⟨Z3527,(R (R Z7228 u18 18) u82 82),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z150,Z3814,Z7791,Z150⟩,⟨Z1084,(R Z4612 u38 38),Z1084,Z1084⟩,⟨(R u40 Z2047 40),(R Z5312 u84 84),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3004,Z6539,Z3004,Z3004⟩⟩,⟨⟨(R u1 Z426 1),Z4044,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1336 u82 82),Z4799,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2303,(R Z5511 u100 100),Z2303,Z2303⟩,⟨Z3175,Z6784,Z3175,Z3175⟩⟩,⟨⟨(R u108 Z595 108),(R Z4206 u84 84),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1492,(R Z4993 u38 38),Z1492,Z1492⟩,⟨(R u49 Z2524 49),(R Z5783 u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,(R (R Z7050 u18 18) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),Z4356,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1789,Z5171,Z1789,Z1789⟩,⟨(R u49 Z2719 49),(R (R (R Z6035 u18 18) u70 70) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3579,(R (R Z7248 u18 18) u82 82),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,Z7334,(R u65 Z21 65)⟩,⟨(R u79 Z793 79),(R Z4436 u38 38),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1885,(R Z5208 u84 84),Z1885,Z1885⟩,⟨(R u127 Z2834 127),(R (R Z6175 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3874,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1168,Z4704,Z1168,Z1168⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5350 u86 86),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3063 127),Z6628,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4092,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1389 u95 95),(R Z4871 u38 38),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2369 u38 38) u42 42),Z5564,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3226,Z6860,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z656 79),(R Z4256 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 Z1530 96),Z5053,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2546 49),(R Z5811 u38 38),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,(R (R Z7176 u18 18) u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R Z7586 u118 118),(R u1 Z40 1)⟩,⟨Z941,Z4484,Z941,Z941⟩,⟨Z1922,(R Z5245 u84 84),Z1922,Z1922⟩,⟨(R u49 Z2921 49),(R (R Z6220 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3974,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1282,Z4748,Z1282,Z1282⟩,⟨(R u106 Z2182 106),(R (R Z5387 u38 38) u86 86),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u108 Z3105 108),Z6732,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z512,Z4136,Z512,Z512⟩,⟨(R Z1417 u32 32),Z4916,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2389,Z5647,Z2389,Z2389⟩,⟨(R u127 Z3253 127),(R (R (R (R Z6915 u18 18) u70 70) u82 82) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z692,(R Z4292 u86 86),Z692,Z692⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5078 u86 86) u100 100),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2632 113),Z5855,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3464,(R (R Z7199 u18 18) u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,Z7702,(R u65 Z115 65)⟩,⟨Z1023,(R Z4578 u100 100),Z1023,Z1023⟩,⟨Z2019,(R Z5288 u84 84),Z2019,Z2019⟩,⟨Z2980,Z6420,Z2980,Z2980⟩⟩,⟨⟨Z353,(R Z4012 u100 100),Z353,Z353⟩,⟨(R Z1312 u18 18),(R Z4785 u86 86),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5417 u86 86),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3128 63),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z565,Z4186,Z565,Z565⟩,⟨Z1465,(R Z4944 u86 86),Z1465,Z1465⟩,⟨Z2454,(R Z5763 u100 100),Z2454,Z2454⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7006 u70 70),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4324,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5155 u100 100),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2684,(R (R Z5963 u18 18) u82 82),Z2684,Z2684⟩,⟨Z3538,(R (R Z7234 u18 18) u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z160,Z3827,Z160,Z160⟩,⟨(R (R Z1097 u18 18) u24 24),Z4628,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u40 (R Z2051 u38 38) 40),(R Z5324 u86 86),(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨(R u106 Z3010 106),Z6555,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4054 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1340 u82 82),(R Z4817 u38 38),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2326,(R (R Z5542 u38 38) u100 100),Z2326,Z2326⟩,⟨Z3195,Z6820,Z3195,Z3195⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4216 u84 84) u100 100),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1496 u95 95),(R Z5016 u100 100),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2528 113),(R Z5787 u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3342,Z7070,Z3342,Z3342⟩⟩,⟨⟨(R u79 Z753 79),Z4364,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1812 u100 100),Z5188,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2744 113),(R Z6085 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3591,(R (R (R Z7255 u18 18) u82 82) u118 118),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,Z7354,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4450,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),(R Z5223 u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2846 127),(R (R Z6188 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4716,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u106 Z2168 106),(R Z5360 u86 86),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3080,(R Z6703 u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u106 Z492 106),Z4108,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1394,(R Z4875 u38 38),Z1394,Z1394⟩,⟨Z2376,Z5582,Z2376,Z2376⟩,⟨(R u63 Z3232 63),(R (R (R Z6884 u18 18) u70 70) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4264 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u96 Z1538 96),(R Z5060 u84 84),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2570 113),(R Z5815 u38 38),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3434,(R (R Z7184 u18 18) u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,Z7643,(R u65 Z65 65)⟩,⟨(R Z965 u84 84),Z4502,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z5269 u84 84) u100 100),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2940 113),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3982 u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1287,(R Z4759 u38 38),Z1287,Z1287⟩,⟨Z2204,(R Z5394 u86 86),Z2204,Z2204⟩,⟨(R u108 Z3109 108),Z6745,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z530 15),Z4144,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1424,(R Z4923 u84 84),Z1424,Z1424⟩,⟨(R u106 Z2393 106),(R Z5669 u100 100),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3258 127),(R Z6929 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z704,(R Z4300 u86 86),Z704,Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5085 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),Z5865,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3505,(R (R Z7216 u18 18) u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R Z7732 u118 118),(R u65 Z126 65)⟩,⟨Z1046,(R Z4588 u100 100),Z1046,Z1046⟩,⟨(R Z2028 u104 104),(R Z5304 u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2990 u42 42),Z6460,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z374 u24 24),Z4018,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1318,(R (R Z4790 u38 38) u86 86),Z1318,Z1318⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5429,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3152 127),Z6767,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z576,(R (R Z4191 u84 84) u86 86),Z576,Z576⟩,⟨Z1478,(R Z4957 u38 38),Z1478,Z1478⟩,⟨(R u108 Z2493 108),(R Z5767 u100 100),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3298 127),(R (R Z7040 u18 18) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4336 u38 38),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1761 u100 100),(R Z5160 u38 38),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6000,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3553,(R (R Z7238 u18 18) u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z165,Z3847,Z165,Z165⟩,⟨Z1142,Z4640,Z1142,Z1142⟩,⟨(R u40 (R Z2056 u38 38) 40),(R (R Z5331 u38 38) u86 86),(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,⟨(R u63 Z3024 63),Z6568,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4062,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1356,Z4823,Z1356,Z1356⟩,⟨Z2338,(R Z5548 u100 100),Z2338,Z2338⟩,⟨Z3200,Z6826,Z3200,Z3200⟩⟩,⟨⟨(R u108 Z611 108),(R Z4232 u84 84),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1505,(R Z5020 u100 100),Z1505,Z1505⟩,⟨(R u113 Z2532 113),(R Z5792 u38 38),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,Z7108,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z760 15),Z4372,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,(R (R Z5194 u84 84) u86 86),Z1817,Z1817⟩,⟨(R Z2774 u38 38),Z6120,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3596,(R (R Z7264 u18 18) u82 82),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R (R (R Z7290 u18 18) u82 82) u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z785 79),Z4404,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u40 Z1825 40),(R (R Z5200 u84 84) u86 86),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2806,Z6148,Z2806,Z2806⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3861,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1154 u24 24),Z4680,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2108 u42 42),(R Z5339 u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3049 127),Z6591,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z470,Z4072,Z470,Z470⟩,⟨Z1371,(R Z4860 u100 100),Z1371,Z1371⟩,⟨Z2345,(R Z5554 u38 38),Z2345,Z2345⟩,⟨Z3213,Z6836,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z632 15),(R Z4242 u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1510,(R Z5027 u38 38),Z1510,Z1510⟩,⟨(R u113 Z2537 113),(R Z5803 u38 38),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3393,Z7131,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3692,Z7425,(R u65 Z31 65)⟩,⟨Z922,Z4460,Z922,Z922⟩,⟨Z1906,(R Z5231 u84 84),Z1906,Z1906⟩,⟨(R u40 Z2871 40),(R (R Z6199 u18 18) u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R Z244 u70 70),Z3883,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1235,Z4728,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R Z5379 u86 86) u100 100),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z3094 u44 44),(R Z6719 u70 70),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4122 u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1403,Z4894,Z1403,Z1403⟩,⟨Z2382,(R Z5611 u100 100),Z2382,Z2382⟩,⟨(R u63 Z3242 63),(R (R (R Z6905 u18 18) u70 70) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z679,(R (R Z4276 u86 86) u100 100),Z679,Z679⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5067 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),Z5828,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3454,(R (R Z7190 u18 18) u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3746,(R Z7658 u118 118),(R u1 Z91 1)⟩,⟨Z979,(R (R Z4554 u38 38) u100 100),Z979,Z979⟩,⟨Z1977,(R (R Z5275 u84 84) u100 100),Z1977,Z1977⟩,⟨(R u113 Z2956 113),Z6272,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3992,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1294,(R (R Z4774 u84 84) u100 100),Z1294,Z1294⟩,⟨(R u108 Z2223 108),(R Z5410 u86 86),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3114 108),(R (R Z6753 u18 18) u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z545 79),Z4168,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 Z1433 96),(R Z4933 u84 84),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5755 u38 38) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),(R Z6978 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z716,(R Z4310 u86 86),Z716,Z716⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5114,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2666,Z5871,Z2666,Z2666⟩,⟨Z3517,(R (R (R Z7225 u18 18) u82 82) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z139,Z3799,Z7763,Z139⟩,⟨(R Z1072 u86 86),(R Z4606 u38 38),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z2038 40),(R Z5309 u84 84),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u106 Z3001 106),(R Z6527 u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u1 Z411 1),Z4036,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1327,(R Z4796 u86 86),Z1327,Z1327⟩,⟨Z2295,(R Z5472 u100 100),Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R Z6777 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4200 u84 84),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1483,(R Z4981 u100 100),Z1483,Z1483⟩,⟨(R u49 Z2515 49),(R Z5780 u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3320,(R (R Z7045 u18 18) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),Z4350,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1786,Z5166,Z1786,Z1786⟩,⟨(R u49 Z2707 49),(R Z6024 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3575,(R (R Z7245 u18 18) u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z7304,(R u1 Z18 1)⟩,⟨(R u79 Z789 79),Z4422,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1834,(R (R Z5205 u84 84) u86 86),Z1834,Z1834⟩,⟨(R u63 Z2821 63),(R Z6164 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z194,Z3866,Z194,Z194⟩,⟨(R u88 Z1161 88),Z4694,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2116 106),(R Z5346 u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3057 127),Z6608,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4084 u100 100),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1382,(R Z4866 u100 100),Z1382,Z1382⟩,⟨Z2352,(R Z5558 u38 38),Z2352,Z2352⟩,⟨Z3222,Z6850,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z646 79),(R Z4250 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1520,Z5047,Z1520,Z1520⟩,⟨(R u49 Z2542 49),(R Z5808 u38 38),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,Z7167,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3703,Z7444,(R u1 Z36 1)⟩,⟨Z926,(R Z4476 u100 100),Z926,Z926⟩,⟨Z1918,(R (R Z5238 u38 38) u84 84),Z1918,Z1918⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6211 u18 18) u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R Z270 u38 38),Z3915,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1262,(R Z4741 u100 100),Z1262,Z1262⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z5384 u38 38) u86 86),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3099,(R Z6727 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u106 Z504 106),Z4130,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1410,Z4901,Z1410,Z1410⟩,⟨(R u106 Z2386 106),Z5628,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3249 127),(R (R (R Z6911 u18 18) u70 70) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z689,(R (R Z4280 u38 38) u86 86),Z689,Z689⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5071 u84 84),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u113 Z2622 113),Z5835,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3460,(R (R Z7194 u18 18) u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R Z7687 u118 118),(R u1 Z103 1)⟩,⟨(R (R Z993 u18 18) u24 24),(R Z4572 u100 100),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨Z1990,(R (R Z5282 u38 38) u84 84),Z1990,Z1990⟩,⟨Z2969,Z6339,Z2969,Z2969⟩⟩,⟨⟨(R u79 Z344 79),Z4000,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1301,(R Z4780 u84 84),Z1301,Z1301⟩,⟨Z2241,(R Z5414 u86 86),Z2241,Z2241⟩,⟨Z3124,(R (R Z6758 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),Z4178,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1452,(R Z4939 u86 86),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5759 u38 38) u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R Z6992 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z721 u70 70),Z4318,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5152 u100 100),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2670,Z5922,Z2670,Z2670⟩,⟨Z3528,(R (R Z7229 u18 18) u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z155,Z3817,Z7816,Z155⟩,⟨Z1085,(R Z4616 u38 38),Z1085,Z1085⟩,⟨(R u40 Z2048 40),(R (R Z5317 u86 86) u100 100),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u106 Z3005 106),Z6540,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4046,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1337,(R Z4804 u38 38),Z1337,Z1337⟩,⟨Z2313,(R Z5512 u38 38),Z2313,Z2313⟩,⟨Z3177,Z6790,Z3177,Z3177⟩⟩,⟨⟨(R u108 Z600 108),(R Z4208 u84 84),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1493,(R (R Z5012 u38 38) u100 100),Z1493,Z1493⟩,⟨(R u113 Z2525 113),(R Z5784 u100 100),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,(R (R (R Z7051 u18 18) u82 82) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z748 79),Z4358,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,Z5182,Z1808,Z1808⟩,⟨(R u113 Z2738 113),(R (R (R Z6036 u18 18) u70 70) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3586,(R (R Z7249 u18 18) u82 82),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,Z7340,(R u65 Z22 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4438,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1892 u38 38),(R (R Z5212 u84 84) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2837 127),(R (R Z6176 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3875,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1171,Z4708,Z1171,Z1171⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5353 u86 86) u100 100),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3068,Z6659,Z3068,Z3068⟩⟩,⟨⟨Z488,Z4098,Z488,Z488⟩,⟨(R Z1390 u95 95),(R Z4872 u38 38),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2370 u38 38) u42 42),Z5577,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R Z3227 u118 118),Z6871,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4258 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1532,Z5054,Z1532,Z1532⟩,⟨(R u49 Z2547 49),(R Z5812 u38 38),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,(R (R Z7177 u18 18) u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,Z7639,(R u1 Z42 1)⟩,⟨Z960,Z4492,Z960,Z960⟩,⟨Z1923,(R (R Z5248 u84 84) u100 100),Z1923,Z1923⟩,⟨(R u49 Z2926 49),(R (R Z6223 u18 18) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3976,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1283,(R Z4751 u84 84),Z1283,Z1283⟩,⟨(R u106 Z2187 106),(R (R Z5388 u38 38) u86 86),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3106,Z6736,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z518 15),Z4138,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1420 u32 32),Z4917,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2390,Z5649,Z2390,Z2390⟩,⟨(R u127 Z3254 127),(R (R (R Z6916 u18 18) u70 70) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z694,(R Z4294 u86 86),Z694,Z694⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R Z5079 u38 38) u86 86),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2633 113),Z5857,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,(R (R (R Z7200 u18 18) u82 82) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,Z7708,(R u65 Z116 65)⟩,⟨Z1025,(R Z4580 u100 100),Z1025,Z1025⟩,⟨(R Z2024 u104 104),(R Z5289 u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2986 u42 42),Z6428,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4014 u38 38),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R Z1314 u18 18),(R Z4786 u86 86),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u108 Z2274 108),(R Z5421 u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3138 63),(R (R Z6763 u18 18) u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z567,Z4188,Z567,Z567⟩,⟨Z1468,(R Z4948 u86 86),Z1468,Z1468⟩,⟨(R u40 Z2468 40),(R Z5764 u100 100),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u127 Z3295 127),(R Z7031 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4330 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 Z1755 106),(R Z5156 u100 100),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2694 u100 100),(R (R Z5964 u18 18) u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3539,(R (R Z7235 u18 18) u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z161,Z3829,Z161,Z161⟩,⟨(R (R Z1098 u18 18) u24 24),Z4634,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u40 (R Z2052 u38 38) 40),(R Z5327 u86 86),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R u106 Z3011 106),Z6559,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4056 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,Z4818,Z1341,Z1341⟩,⟨Z2327,(R Z5543 u100 100),Z2327,Z2327⟩,⟨Z3196,Z6821,Z3196,Z3196⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4218 u38 38) u84 84),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1497 u95 95),(R Z5017 u100 100),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2529 113),(R Z5788 u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3345,Z7071,Z3345,Z3345⟩⟩,⟨⟨(R u79 Z755 79),Z4366,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1813 u100 100),Z5190,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2745 113),(R (R Z6103 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3593,(R (R Z7256 u18 18) u82 82),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3668,Z7374,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4452,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1899,(R (R Z5225 u84 84) u100 100),Z1899,Z1899⟩,⟨(R u127 Z2849 127),(R (R Z6191 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4718,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u106 Z2169 106),(R (R (R Z5373 u38 38) u86 86) u100 100),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3082,(R Z6712 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u106 Z495 106),Z4112,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1396,Z4879,Z1396,Z1396⟩,⟨Z2378,Z5584,Z2378,Z2378⟩,⟨(R u63 Z3233 63),(R Z6891 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,(R Z4266 u86 86),Z669,Z669⟩,⟨(R u96 Z1539 96),(R Z5061 u84 84),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2575 113),(R Z5816 u38 38),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3437,(R (R Z7185 u18 18) u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,Z7649,(R u65 Z70 65)⟩,⟨(R Z966 u84 84),Z4506,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R Z5271 u84 84) u100 100),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2943 113),(R (R Z6231 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3984 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1288,Z4767,Z1288,Z1288⟩,⟨(R Z2210 u44 44),(R Z5404 u86 86),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3110,(R (R Z6748 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z531 15),(R Z4150 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 Z1426 96),(R Z4924 u84 84),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2394,(R Z5671 u100 100),Z2394,Z2394⟩,⟨(R u127 Z3260 127),(R Z6931 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z707,(R Z4302 u86 86),Z707,Z707⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5087 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,Z5867,Z2647,Z2647⟩,⟨Z3508,(R (R Z7217 u18 18) u82 82),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,Z7733,(R u65 Z127 65)⟩,⟨Z1048,(R Z4590 u38 38),Z1048,Z1048⟩,⟨Z2029,(R Z5305 u84 84),Z2029,Z2029⟩,⟨(R Z2991 u42 42),Z6464,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u88 Z385 88),Z4020,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1320,(R Z4791 u86 86),Z1320,Z1320⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5439,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3153 127),Z6768,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z579,(R (R Z4192 u84 84) u86 86),Z579,Z579⟩,⟨Z1479,Z4966,Z1479,Z1479⟩,⟨(R Z2504 u104 104),(R Z5775 u100 100),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R Z7041 u18 18) u82 82),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4338,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R Z5161 u38 38),Z1765,Z1765⟩,⟨(R (R Z2698 u84 84) u100 100),Z6007,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3557,(R (R Z7239 u18 18) u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z172,Z3848,Z172,Z172⟩,⟨Z1145,Z4644,Z1145,Z1145⟩,⟨Z2083,(R Z5332 u86 86),Z2083,Z2083⟩,⟨(R u63 Z3025 63),Z6572,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4064,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,Z4824,Z1364,Z1364⟩,⟨Z2341,(R Z5549 u100 100),Z2341,Z2341⟩,⟨Z3201,(R Z6827 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z612,(R Z4234 u84 84),Z612,Z612⟩,⟨Z1506,(R Z5021 u38 38),Z1506,Z1506⟩,⟨(R u113 Z2533 113),(R Z5793 u38 38),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,Z7119,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z762 15),Z4374,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 Z1819 40),(R (R Z5195 u84 84) u86 86),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2776 u38 38),Z6125,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3613,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30386 ok30386)
