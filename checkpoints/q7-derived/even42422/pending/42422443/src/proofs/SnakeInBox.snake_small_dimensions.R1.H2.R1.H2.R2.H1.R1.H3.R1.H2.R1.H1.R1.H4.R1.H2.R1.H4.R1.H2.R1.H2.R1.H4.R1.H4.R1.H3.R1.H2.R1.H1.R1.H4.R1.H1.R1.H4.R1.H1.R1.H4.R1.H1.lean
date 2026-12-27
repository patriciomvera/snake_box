import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s27570 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 1062977062656868412) (lf 57349)) (node (lf 86441664369572614215221262) (lf 79170474868752) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613961) (lf 8855446061760190873654) (lf 1613961) (lf 1613961)) (node (lf 139104127590573) (lf 990899676537126980) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268778631) (lf 3482023) (lf 10268778631) (lf 10268778631)) (node (lf 102815948431499) (lf 9150404799263056248856) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327135158341) (lf 138552827412566) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028021) (lf 9002677715489687502856) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 44532435656713) (lf 1135014318951071772) (lf 44532435656713) (lf 44532435656713)) (node (lf 64324987412501) (lf 1080949679992602652) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103053766813) (lf 891787499385962504) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672121417788) (lf 7748380189865518874644) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13745439023113) (lf 123158389325908) (lf 13745439023113) (lf 13745439023113)) (node (lf 137451504222362) (lf 9150512896649229615148) (lf 137451504222362) (lf 137451504222362)) (node (lf 1892455) (lf 1004410480183771174) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 882798990822244394) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3178833) (lf 9002956972751445442630) (lf 1597575)) (node (lf 2214797329) (lf 8265069165716397735952) (lf 2214797329) (lf 2214797329)) (node (lf 981897982089117834) (lf 1135009369000935482) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958123) (lf 1062958370959122502) (lf 1958123) (lf 1958123))) (node (node (lf 5033517067) (lf 3416479) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723149) (lf 123155503644696) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430036119) (lf 8043744299713359953998) (lf 14430036119) (lf 14430036119)) (node (lf 16577781975) (lf 1062924286098538504) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 13087703092) (lf 12013723795) (lf 12013723795)) (node (lf 12416622741) (lf 1080949679992766492) (lf 12416622741) (lf 12416622741)) (node (lf 1827023) (lf 1004384090159480844) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 909808493555843092) (lf 1007735) (lf 1007735))) (node (node (lf 12416393365) (lf 6641512492847125954576) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311917) (lf 102266661453876) (lf 68723839311917) (lf 68723839311917)) (node (lf 13282196226605860044900) (lf 1044928579018416170) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490077) (lf 8707908135768241799218) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 1482925) (lf 9298239956233342550032) (lf 1482925) (lf 1482925)) (node (lf 1071978770998018190) (lf 963883575726948416) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663525096) (lf 122610311200848) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9887652997286160605188) (lf 79169334018064) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7583834157) (lf 8855419023669752184856) (lf 7583834157) (lf 7583834157)) (node (lf 51133398212635) (lf 1117015860944044116) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018101) (lf 8560054939110678544396) (lf 17249018101) (lf 17249018101))) (node (node (lf 83418980840616371454885892) (lf 927848738104918074) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1107986125593821334) (lf 100067101294636) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 843843) (lf 1044957718492545036) (lf 843843) (lf 843843)) (node (lf 2105473) (lf 1062930883168305172) (lf 2105473) (lf 2105473))) (node (node (lf 14698111115) (lf 9297861653864642740240) (lf 14698111115) (lf 14698111115)) (node (lf 1614019) (lf 136351522422836) (lf 1614019) (lf 1614019)) (node (lf 2040041) (lf 101159298105400) (lf 2040041) (lf 2040041)) (node (lf 3244337) (lf 7748542339243313807416) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134560903) (lf 3195235) (lf 10134560903) (lf 10134560903)) (node (lf 1515687) (lf 8264916047727113371672) (lf 1515687) (lf 1515687)) (node (lf 102158438020456222141603906) (lf 117661569302606) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 1062972122370768988) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301723147) (lf 107212584943640) (lf 5301723147) (lf 5301723147)) (node (lf 133603213615283) (lf 98966515908636) (lf 133603213615283) (lf 133603213615283)) (node (lf 1810525) (lf 9298276037806919712880) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 1098955282677465100) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691192343) (lf 16107044899) (lf 3691192343) (lf 3691192343)) (node (lf 12416622745) (lf 981879282807078956) (lf 12416622745) (lf 12416622745)) (node (lf 1876069) (lf 122605479264276) (lf 1876069) (lf 1876069)) (node (lf 17248952545) (lf 1044926379994873894) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506840682645) (lf 810727103401459728) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027664488512300269574) (lf 12214337590) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772246187) (lf 122608700391484) (lf 15772246187) (lf 15772246187)) (node (lf 3440955) (lf 909834881834975292) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548869) (lf 3342663) (lf 909834882237677636) (lf 548869)) (node (lf 1826977) (lf 1134986279256588304) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 102260219052090) (lf 1663051) (lf 1663051)) (node (lf 1135039063399415980) (lf 1062957271447494724) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10268778629) (lf 3309941) (lf 10268778629) (lf 10268778629)) (node (lf 15771984011) (lf 8043618169236979400728) (lf 15771984011) (lf 15771984011)) (node (lf 51132995510293) (lf 131956428636256) (lf 51132995510293) (lf 51132995510293)) (node (lf 1117027414004498612) (lf 828737102253850632) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 79724123619464) (lf 13087637548) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325524299797) (lf 10469670940) (lf 64325524299797) (lf 64325524299797)) (node (lf 1135030266232520860) (lf 122604673957896) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719085) (lf 801722101559345172) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31337759285257) (lf 1008923977362178134) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026781) (lf 8265105209906579554348) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 1004418176765280294) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 9003074050948594499626) (lf 3178773) (lf 3178773)))) (node (node (node (lf 873778601320824964) (lf 3293521) (lf 9002956974950468698186) (lf 873778601320824964)) (node (lf 6509830161) (lf 981863889644453904) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 9298167921729048674362) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 122609103142986) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 15906218125) (lf 927825091759816728) (lf 15906218125) (lf 15906218125)) (node (lf 15101255833) (lf 8265123242996786741326) (lf 15101255833) (lf 15101255833)) (node (lf 2039929) (lf 8707908112678497615880) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 1080971125033140276) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319124) (lf 9298140883638609985564) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12987084341976450695248) (lf 122604942229516) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 115457138689183988937637950) (lf 1062930883168141332) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 83572547584016) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810909) (lf 12080119860) (lf 68723570810909) (lf 68723570810909)) (node (lf 1621361844068098148) (lf 97862910705714) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3440927) (lf 945857082320977976) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 13221666949) (lf 13221666949)) (node (lf 1876149) (lf 8043483061248158040088) (lf 1876149) (lf 1876149)) (node (lf 62127843434513) (lf 119852807913536) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679219) (lf 990907373118521426) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321394720901) (lf 963877532305375248) (lf 86321394720901) (lf 86321394720901)) (node (lf 167133284139052) (lf 9150666008041444212760) (lf 167133284139052) (lf 167133284139052)) (node (lf 67626072629275) (lf 1135043453861691476) (lf 67626072629275) (lf 67626072629275)) (node (lf 17249018041) (lf 7305739392490930634764) (lf 17249018041) (lf 17249018041))) (node (node (lf 99516339626131) (lf 524323) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279136309) (lf 9150404810258172526636) (lf 66524279136309) (lf 66524279136309)) (node (lf 106994141370981130044981282) (lf 1099000914021089292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 9002956945263654748180) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237069837) (lf 774698305040252944) (lf 51129237069837) (lf 51129237069837)) (node (lf 1613893) (lf 8855364995867386429492) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 1004410481391730744) (lf 7315742763) (lf 7315742763)) (node (lf 3227955) (lf 990893079265935416) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 11208417415) (lf 11208417415)) (node (lf 15637880999) (lf 6715425574329711493144) (lf 15637880999) (lf 15637880999)) (node (lf 133605361377491) (lf 136353267253326) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 1099005860212703327) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1171595) (lf 1080971123154092056) (lf 1171595) (lf 1171595)) (node (lf 133603213598867) (lf 819740898383806492) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718605909) (lf 122608834625599) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 9002893890470824935436) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838659591) (lf 16912449571) (lf 5838659591) (lf 5838659591)) (node (lf 1531963) (lf 1135001672419377196) (lf 1531963) (lf 1531963)) (node (lf 7315693637) (lf 1004423673115541524) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 1062940778772955174) (lf 3219847) (lf 3219847))) (node (node (lf 990879889489084564) (lf 819734301314039824) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15503843527) (lf 1116992771199598646) (lf 15503843527) (lf 15503843527)) (node (lf 68727060930605) (lf 122609640030268) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375425) (lf 1044942872669356092) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286739) (lf 3260747) (lf 1062957271447371844) (lf 286739)) (node (lf 1237135) (lf 119856431841296) (lf 1237135) (lf 1237135)) (node (lf 12175328519692063694914) (lf 1135009369000771642) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211023) (lf 909835982755938374) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187977) (lf 3424633) (lf 1187977) (lf 1187977)) (node (lf 3020251149) (lf 981868287690801176) (lf 3020251149) (lf 3020251149)) (node (lf 1761367) (lf 138554572243056) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 74772159889416) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 981891932693938220) (lf 1812111379) (lf 1812111379)) (node (lf 11363716797751741530132) (lf 131951865233436) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1826911) (lf 1004423672310235144) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975724) (lf 7231952420594004721684) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10330428896601853558792) (lf 1080983770423492698) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860085) (lf 9298239971626505338924) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577798375) (lf 1098969576328912934) (lf 16577798375) (lf 16577798375)) (node (lf 3375385) (lf 97861904072754) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3227987) (lf 1099005860212703312) (lf 4630585349)) (node (lf 15100813469) (lf 1134986279256752144) (lf 15100813469) (lf 15100813469)) (node (lf 44535523106831) (lf 688192) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194641) (lf 1004423676739420234) (lf 7584194641) (lf 7584194641))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040419471) (lf 981868287690965016) (lf 16040419471) (lf 16040419471)) (node (lf 1843353) (lf 981902372551442516) (lf 1843353) (lf 1843353)) (node (lf 13872528070710259515496) (lf 7748299120674179547148) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 29139004497941) (lf 927848737836482614) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855654) (lf 6862999537914772619308) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12987084341976450596896) (lf 1004411577950584844) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105567) (lf 8117450179329202356244) (lf 2105567) (lf 2105567))) (node (node (lf 85232590957988797898440714) (lf 6641530507245635469328) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516151) (lf 1116991671687970868) (lf 516151) (lf 516151)) (node (lf 1908967) (lf 1004411580500721714) (lf 1908967) (lf 1908967)) (node (lf 3211559) (lf 1098979471933276216) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 1543577607) (lf 1543577607)) (node (lf 1324114369164140578) (lf 6641602569237720039448) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1513271052884099088) (lf 1080981565829988416) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577896691) (lf 1062964968028889170) (lf 16577896691) (lf 16577896691))) (node (node (lf 6346382602072256233604) (lf 1080943082922860560) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 7600833263271384809500) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 9298140915524447191126) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615723) (lf 8707691942095406694412) (lf 8389615723) (lf 8389615723))) (node (node (lf 99516339626117) (lf 131954482479168) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542169) (lf 8043618180232095678508) (lf 35737953542169) (lf 35737953542169)) (node (lf 1876163) (lf 1004403881905946644) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 9003074038853966594068) (lf 8657969249) (lf 8657969249))) (node (node (lf 51131384569869) (lf 7895981161854204739600) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940565910645915652) (lf 1135006070466052148) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 1004418177973239864) (lf 7181262891) (lf 7181262891)) (node (lf 3424565) (lf 8560235107285029503032) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 1908873) (lf 8043591147639215128600) (lf 1908873) (lf 1908873)) (node (lf 1089990970954113218) (lf 15033172052) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676557187077582389332) (lf 6789032397843495747592) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1695887) (lf 878301993364799516) (lf 1695887) (lf 1695887)) (node (lf 1089973376486105234) (lf 8264979100320919928860) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 53332555767837) (lf 630578720997998600) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727732084797) (lf 1098955282677628940) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12282175639) (lf 963883583041880142) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550665770) (lf 119858310889516) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15638241477) (lf 1062972117538930708) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 828755795293700138) (lf 3318163) (lf 3318163))) (node (node (lf 270359) (lf 8855256889685120040976) (lf 270359) (lf 270359)) (node (lf 8486466157489704943750) (lf 119858981978166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788191944845590572) (lf 134155384815676) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522881) (lf 115454224498748) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 9002956971651933814852) (lf 1204357)) (node (lf 2214830105) (lf 138548129792016) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 131953878499386) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 1004418178912763974) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 3187075) (lf 5033271307) (lf 5033271307)) (node (lf 59926403964941) (lf 113259898847256) (lf 59926403964941) (lf 59926403964941)) (node (lf 12618104422856248672278) (lf 1008919572671791182) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130791) (lf 1098953083654209544) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 1116987273641484332) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025331) (lf 8265069172313467502620) (lf 134702591025331) (lf 134702591025331)) (node (lf 778319) (lf 1062972116733624328) (lf 778319) (lf 778319)) (node (lf 1153060609204256988) (lf 8707691946493453205524) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10268893333) (lf 1135030264486920288) (lf 10268893333) (lf 10268893333)) (node (lf 35738221977645) (lf 819754093865517108) (lf 35738221977645) (lf 35738221977645)) (node (lf 9076870068535266164902) (lf 882798991828877354) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244315) (lf 882803388868755506) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 9003074085033454960744) (lf 9463472261)) (node (lf 1008894837687255184) (lf 8855446040869469945872) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 100949364644900102929432590) (lf 16107044928) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731837160) (lf 1062972121162809418) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9887580933094851559428) (lf 878296495001272336) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15973302414) (lf 8043744270026546003992) (lf 15973302414) (lf 15973302414)) (node (lf 51133398278219) (lf 1008926169741606996) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259417144) (lf 8707610877302113878028) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 46732801155093) (lf 1008913531129298998) (lf 46732801155093) (lf 46732801155093)) (node (lf 828762948696850582) (lf 7896017206044386557996) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 843877) (lf 1004418175020449804) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 9002902902068126203924) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 702640712344371216) (lf 14698127515) (lf 14698127515)) (node (lf 565315) (lf 117659824472116) (lf 565315) (lf 565315)) (node (lf 1908965) (lf 1004423675128807474) (lf 1908965) (lf 1908965)) (node (lf 3162411) (lf 8707746009480191049784) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764852231) (lf 3490145) (lf 4764852231) (lf 4764852231)) (node (lf 1368199) (lf 7600833261072361553944) (lf 1368199) (lf 1368199)) (node (lf 50033618231379) (lf 1117024657037197376) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 1099000918718709842) (lf 16577880243) (lf 16577880243))) (node (node (lf 774704907278172292) (lf 878301993096364056) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 102816619602099) (lf 9150359765465805717532) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191345281055680184474) (lf 9298167939321234718810) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 945832893065166860) (lf 8255135803) (lf 8255135803))) (node (node (lf 810731505810817156) (lf 1597524) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416639157) (lf 11543248940) (lf 12416639157) (lf 12416639157)) (node (lf 1990891) (lf 891794096455729172) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 828753596270444582) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127663781805736230924) (lf 6715425569931664982032) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 56630687948871) (lf 9298167918430513791028) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726059) (lf 1062972119954849848) (lf 15906726059) (lf 15906726059)) (node (lf 3506487) (lf 9003002001051137835064) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1188963496369373188) (lf 3309933) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 90068884532266470469812234) (lf 9297969744653746339864) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056095482002) (lf 119861129461846) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 6789068426640514777096) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 44531361898505) (lf 927848736091652124) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638579221) (lf 927827290380304412) (lf 31339638579221) (lf 31339638579221)) (node (lf 12839492374438441861148) (lf 1004403881100640264) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329235005) (lf 8707908114877520871436) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642887) (lf 1135020368882270286) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 138550008840236) (lf 138001260109995) (lf 138001260109995)) (node (lf 1941733) (lf 1004400584578973734) (lf 1941733) (lf 1941733)) (node (lf 3227913) (lf 990885382684377130) (lf 3227913) (lf 3227913))) (node (node (lf 221199) (lf 8264979093723850162192) (lf 221199) (lf 221199)) (node (lf 1908935) (lf 927841584434233398) (lf 1908935) (lf 1908935)) (node (lf 139104127639725) (lf 1004413780731969604) (lf 139104127639725) (lf 139104127639725)) (node (lf 3227973) (lf 134148203872316) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 1099005860212703292) (lf 90117)) (node (lf 1319067) (lf 963849490866372624) (lf 1319067) (lf 1319067)) (node (lf 15637979273) (lf 9150666024534118629430) (lf 15637979273) (lf 15637979273)) (node (lf 1135039063399416036) (lf 1004423676336767044) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10268778631) (lf 3178869) (lf 10268778631) (lf 10268778631)) (node (lf 129205167038635) (lf 837753097870065688) (lf 129205167038635) (lf 129205167038635)) (node (lf 46734814781461) (lf 123159932829786) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863588) (lf 747672308961034248) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5435957257) (lf 878300894926897196) (lf 5435957257) (lf 5435957257)) (node (lf 33538930286613) (lf 1116978477548437532) (lf 33538930286613) (lf 33538930286613)) (node (lf 139103322218653) (lf 1004411577682149384) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245805) (lf 9002758786880050085908) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31337759301653) (lf 131954482479188) (lf 31337759301653) (lf 31337759301653)) (node (lf 1126002723126591642) (lf 963864884029325356) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7449944167) (lf 1004411579695415334) (lf 7449944167) (lf 7449944167)) (node (lf 3260685) (lf 8707746001783609655338) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3211601) (lf 9003002008747719229510) (lf 1204363)) (node (lf 4362346521) (lf 8855364976076177129488) (lf 4362346521) (lf 4362346521)) (node (lf 1053955576127045770) (lf 8043744288718243676218) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911055) (lf 1062972120894373958) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (node (lf 11611234445) (lf 131951596797976) (lf 11611234445) (lf 11611234445)) (node (lf 9076798001593970114710) (lf 8265105228598277226574) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 8117513223126915891208) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 107214463991860) (lf 12013756563) (lf 12013756563)) (node (lf 16443187381) (lf 1134992876326518812) (lf 16443187381) (lf 16443187381)) (node (lf 1843297) (lf 1004393985764278284) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 81369229656084) (lf 1007727) (lf 1007727))) (node (node (lf 12416393353) (lf 6715299469142098378768) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311901) (lf 837768492375031860) (lf 68723839311901) (lf 68723839311901)) (node (lf 1621357445551800420) (lf 1044957720505810986) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3522845) (lf 882806686598266936) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1155205) (lf 3391835) (lf 1155205) (lf 1155205)) (node (lf 1417349) (lf 6346382606463792283672) (lf 1417349) (lf 1417349)) (node (lf 8781650092016033906830) (lf 1008919572671742016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 127558314950736) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720907) (lf 107212047908880) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583670289) (lf 9298140881439586730008) (lf 7583670289) (lf 7583670289)) (node (lf 67626072694859) (lf 1135030259721961556) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712114409) (lf 8707628891700623392780) (lf 16712114409) (lf 16712114409))) (node (node (lf 83418980840616371656237060) (lf 963877535123947578) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 7600878308063751618604) (lf 1515577) (lf 1515577)) (node (lf 843811) (lf 1062926485121916940) (lf 843811) (lf 843811)) (node (lf 8658067577) (lf 1098959680724140052) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698373275) (lf 6641602564839673528336) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 138550545711156) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 101161445589048) (lf 1925227) (lf 1925227)) (node (lf 3326257) (lf 8117477220718175928376) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13355786375) (lf 3228003) (lf 13355786375) (lf 13355786375)) (node (lf 1368201) (lf 8855211858086892765208) (lf 1368201) (lf 1368201)) (node (lf 102158438002440724053245970) (lf 119860592590926) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 1099000919389798492) (lf 2007157) (lf 2007157))) (node (node (lf 5301723143) (lf 963877532842246168) (lf 5301723143) (lf 5301723143)) (node (lf 102816619585683) (lf 810733700471226396) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555817045) (lf 122605479125012) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315739) (lf 882782498147827724) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 16107044931) (lf 5838675991) (lf 5838675991)) (node (lf 16711622837) (lf 1008900880973955116) (lf 16711622837) (lf 16711622837)) (node (lf 7315726437) (lf 945837291984273428) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 1062940778772791334) (lf 3162371) (lf 3162371))) (node (node (lf 121506572181645) (lf 8264952072126085890064) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736546106338197510) (lf 927841584031465526) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9224444023324234301610) (lf 122608834625596) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506491) (lf 107757508788284) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 90119) (lf 3162443) (lf 8117477227315245695044) (lf 90119)) (node (lf 1269911) (lf 113259361976336) (lf 1269911) (lf 1269911)) (node (lf 58829979639883) (lf 1008908577555349562) (lf 58829979639883) (lf 58829979639883)) (node (lf 1135037413930598572) (lf 1062972120760156228) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 1053944578930204810) (lf 9297996766251510611992) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 64327672045589) (lf 136354475212896) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135041812513980596) (lf 828737103596027912) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 87970662170764) (lf 927848737165393964) (lf 87970662170764) (lf 87970662170764)) (node (lf 11363464596172608782356) (lf 117658213859356) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1135030266232520860) (lf 945830694914506760) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224653533) (lf 801722102901522452) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 84626873552489231146975240) (lf 1080981571400237142) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311931) (lf 9150548925446248644652) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449927751) (lf 1004423674323501094) (lf 7449927751) (lf 7449927751)) (node (lf 3277077) (lf 828760191998033970) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3342673) (lf 9003002010946742485066) (lf 1089541)) (node (lf 6510092321) (lf 1008885487811330064) (lf 6510092321) (lf 6510092321)) (node (lf 44535523139655) (lf 9298239979323086733370) (lf 44535523139655) (lf 44535523139655)) (node (lf 70926084186217) (lf 945866978798223434) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476787339) (lf 3408255) (lf 11476787339) (lf 11476787339)) (node (lf 129753983303820) (lf 7896134288639582126104) (lf 129753983303820) (lf 129753983303820)) (node (lf 2040023) (lf 9150593980134220103758) (lf 2040023) (lf 2040023)) (node (lf 66528440393833) (lf 6272559594774731063308) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15944596496403) (lf 878304194132918326) (lf 15944596496403) (lf 15944596496403)) (node (lf 1499191) (lf 9298167905236374257692) (lf 1499191) (lf 1499191)) (node (lf 12986944728738600452128) (lf 882782499154460684) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105595) (lf 1098959680723976212) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 684626313834856464) (lf 6107144219) (lf 6107144219)) (node (lf 68723570745373) (lf 98961684168756) (lf 68723570745373) (lf 68723570745373)) (node (lf 16175145191) (lf 122607492366386) (lf 16175145191) (lf 16175145191)) (node (lf 3490079) (lf 990893079265771576) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1613957) (lf 3244381) (lf 1613957) (lf 1613957)) (node (lf 1876101) (lf 8264843990133075312664) (lf 1876101) (lf 1876101)) (node (lf 62128917192721) (lf 131948912214080) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255332435) (lf 1004423677276291154) (lf 8255332435) (lf 8255332435))) (node (node (lf 95117487743109) (lf 981891930814890000) (lf 95117487743109) (lf 95117487743109)) (node (lf 167133283975184) (lf 6641602571436743295004) (lf 167133283975184) (lf 167133283975184)) (node (lf 104576584825608357357961242) (lf 8265123247394833252438) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712016057) (lf 7453313345080875483148) (lf 16712016057) (lf 16712016057))) (node (node (lf 86321931657349) (lf 548928) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558553) (lf 837764092986343468) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 1004393986301149204) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 9003001981259928535060) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537050976269) (lf 94567664025616) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459221260487139394) (lf 981883680853753908) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449960523) (lf 1004411580903374904) (lf 7449960523) (lf 7449960523)) (node (lf 3277107) (lf 1044936275599687736) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 13355901063) (lf 13355901063)) (node (lf 15637733513) (lf 810731500105793560) (lf 15637733513) (lf 15637733513)) (node (lf 120410953375891) (lf 138552290541646) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306044981) (lf 1099005867393450088) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13892706443) (lf 1135014318682636312) (lf 13892706443) (lf 13892706443)) (node (lf 837769598330101906) (lf 100066027552796) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 51133398294557) (lf 122609103093823) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 990868890010124300) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 16913031292) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 113261241024556) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852564549) (lf 1044916484390510612) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 9002956955159259398182) (lf 3227907) (lf 3227907))) (node (node (lf 990879889489084556) (lf 100065222246416) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15503909063) (lf 1135007169977516086) (lf 15503909063) (lf 15503909063)) (node (lf 13429788193594314408036) (lf 122610311200828) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408193) (lf 1062957271447273532) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 1098986069003206724) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 123154966773776) (lf 1826967) (lf 1826967)) (node (lf 12175256455500754599946) (lf 12482936890) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960527) (lf 1004413780866187334) (lf 7449960527) (lf 7449960527))) (node (node (lf 1253513) (lf 3449251) (lf 1253513) (lf 1253513)) (node (lf 7315234859) (lf 1080947480969347096) (lf 7315234859) (lf 7315234859)) (node (lf 65426781003847) (lf 138555109113976) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147447) (lf 990866690986704904) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 1008913530458210348) (lf 3422724115) (lf 3422724115)) (node (lf 11363716799950966136852) (lf 136349911810076) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 794719) (lf 1044909887320743944) (lf 794719) (lf 794719)) (node (lf 1153060609606975708) (lf 828743700665794580) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10330428900450345598984) (lf 1135026965952036954) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064438813) (lf 9298276000423524368428) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040911047) (lf 1099000915765919782) (lf 16040911047) (lf 16040911047)) (node (lf 3408153) (lf 990889780730888242) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3277139) (lf 1099008059235991632) (lf 1409392645)) (node (lf 10805780625) (lf 8855401004873196158992) (lf 10805780625) (lf 10805780625)) (node (lf 61028197556295) (lf 14362001472) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584161873) (lf 1044946171204460618) (lf 7584161873) (lf 7584161873))) (node (node (lf 1155085) (lf 1597475) (lf 1155085) (lf 1155085)) (node (lf 16040386703) (lf 1008889885857841176) (lf 16040386703) (lf 16040386703)) (node (lf 2039961) (lf 1008923970718318676) (lf 2039961) (lf 2039961)) (node (lf 113643749955258445950943288) (lf 8707529812508821061644) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 46731190542357) (lf 107214598209590) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 810742495222071340) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17248821469) (lf 909804096918732812) (lf 17248821469) (lf 17248821469)) (node (lf 2056439) (lf 8560172037099036901396) (lf 2056439) (lf 2056439))) (node (node (lf 10537361555) (lf 6862891436130552741904) (lf 10537361555) (lf 10537361555)) (node (lf 4362575929) (lf 1135006070465888308) (lf 4362575929) (lf 4362575929)) (node (lf 16175145189) (lf 1004413779524010034) (lf 16175145189) (lf 16175145189)) (node (lf 3227943) (lf 882806687403638840) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 2617319431) (lf 2617319431)) (node (lf 1324114368157466630) (lf 6715389545532692463640) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 12396716473473078771728) (lf 1080983764853276736) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846332147) (lf 1062972121699680338) (lf 16846332147) (lf 16846332147))) (node (node (lf 702640716170477700) (lf 1080971122617221136) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32439284441139) (lf 774704903452196892) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003542139035) (lf 8855446079352376918102) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615707) (lf 9002839847275296391180) (lf 8389615707) (lf 8389615707))) (node (node (lf 6641530511650192507012) (lf 136352529055808) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 66524816023605) (lf 8264979109117012951084) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925351) (lf 122605479100436) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 765703200144965670) (lf 8657969217) (lf 8657969217))) (node (node (lf 85835946946058649289785356) (lf 8855211853688846254096) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11953940565910645915652) (lf 8265123228703135580212) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 1004423675531460664) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 9002956965054864048184) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13745036271623) (lf 3178861) (lf 13745036271623) (lf 13745036271623)) (node (lf 127555698213000) (lf 8264952076524132401176) (lf 127555698213000) (lf 127555698213000)) (node (lf 981902380672499858) (lf 16107044948) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187077582389300) (lf 630578718649188360) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1187857) (lf 85766202220572) (lf 1187857) (lf 1187857)) (node (lf 1089973376620322962) (lf 9150422815860589019164) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 68725987057693) (lf 1004379691844468744) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558109) (lf 8117513225325939146764) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12282159251) (lf 981897981551394894) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 123156845821996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1908965) (lf 1098959680724262932) (lf 1908965) (lf 1908965)) (node (lf 3326211) (lf 8560118005998136262698) (lf 3326211) (lf 3326211))) (node (node (lf 270351) (lf 9150404794865009737744) (lf 270351) (lf 270351)) (node (lf 1630405) (lf 131953610063926) (lf 1630405) (lf 1630405)) (node (lf 13429788193594314358828) (lf 891820484734795844) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3547567) (lf 120952453726268) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 9003002007648207601732) (lf 1597573)) (node (lf 2214830097) (lf 927820693713305616) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 136351925076026) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 990900776048754758) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885804043) (lf 3219847) (lf 2885804043) (lf 2885804043)) (node (lf 4094009357) (lf 10201235480) (lf 4094009357) (lf 4094009357)) (node (lf 12618104422856248573974) (lf 1080977167783460942) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 7748515291257270468616) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 1116999921515298860) (lf 10403094675) (lf 10403094675)) (node (lf 12148170901) (lf 963856087936303132) (lf 12148170901) (lf 12148170901)) (node (lf 1843423) (lf 1098953083654496264) (lf 1843423) (lf 1843423)) (node (lf 1056891) (lf 9002839851673342902292) (lf 1056891) (lf 1056891))) (node (node (lf 88520954912905) (lf 1117024662070427760) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738221977629) (lf 8855256909476329340980) (lf 35738221977629) (lf 35738221977629)) (node (lf 1908841) (lf 1004410480452206634) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 990889780731052082) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 319523) (lf 9150593946049359642640) (lf 319523) (lf 319523)) (node (lf 100949364644899552838074382) (lf 16643981376) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507124990184) (lf 1098989367538212938) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9887652990688889487364) (lf 878300893047848976) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15973269646) (lf 8265105198911463276568) (lf 15973269646) (lf 15973269646)) (node (lf 67626206978131) (lf 1080983764853276756) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130805) (lf 6789167508031340363788) (lf 16712130805) (lf 16712130805))) (node (node (lf 46732801187861) (lf 1080971125167358006) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986675685277862) (lf 8855247897879028072492) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 876645) (lf 990868890211549196) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 7748542319452104507412) (lf 2023647) (lf 2023647))) (node (node (lf 12550627475) (lf 8043483056850111528976) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 119858847760436) (lf 581699) (lf 581699)) (node (lf 16712081641) (lf 1044957721042681906) (lf 16712081641) (lf 16712081641)) (node (lf 3244331) (lf 9002893914660080746552) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 4764917767) (lf 4764917767)) (node (lf 1892519) (lf 774702704428941336) (lf 1892519) (lf 1892519)) (node (lf 63228026200147) (lf 1135039055815114816) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846315731) (lf 1044956066809110620) (lf 16846315731) (lf 16846315731))) (node (node (lf 774704907479523460) (lf 107212584779800) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 100617462112403) (lf 9297933718055750565916) (lf 100617462112403) (lf 100617462112403)) (node (lf 9224371956933029675162) (lf 9298239996915272777818) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 990868890009960460) (lf 16980599027) (lf 16980599027))) (node (node (lf 810733704834072708) (lf 14362894422) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107974297) (lf 927836086473326636) (lf 101717107974297) (lf 101717107974297)) (node (lf 1925315) (lf 1004411578487455764) (lf 1925315) (lf 1925315)) (node (lf 17249050849) (lf 882796790993616934) (lf 17249050849) (lf 17249050849))) (node (node (lf 86322065875085) (lf 6862999522521609830416) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834057990151) (lf 9298239976024551850036) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 1098979471933562936) (lf 16040943819) (lf 16040943819)) (node (lf 3522871) (lf 8707908139066776682552) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1188963496839159814) (lf 3342701) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12550774955) (lf 819738699360550936) (lf 12550774955) (lf 12550774955)) (node (lf 51132995625029) (lf 123159664394326) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641320629) (lf 666607515668217864) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1140957193) (lf 107212853379100) (lf 1140957193) (lf 1140957193)) (node (lf 64325255864371) (lf 85767544635420) (lf 64325255864371) (lf 64325255864371)) (node (lf 12839492372788973043740) (lf 122604673794056) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68726792364093) (lf 9003074034455920082956) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429905047) (lf 117660831105108) (lf 14429905047) (lf 14429905047)) (node (lf 102816283967642) (lf 927836086876094508) (lf 102816283967642) (lf 102816283967642)) (node (lf 16443547845) (lf 1004403883113906214) (lf 16443547845) (lf 16443547845)) (node (lf 3260681) (lf 1044928579018129450) (lf 3260681) (lf 3260681))) (node (node (lf 778267) (lf 9150422809263519252496) (lf 778267) (lf 778267)) (node (lf 1630345) (lf 1008906378532257846) (lf 1630345) (lf 1630345)) (node (lf 139104396091621) (lf 122608700489796) (lf 139104396091621) (lf 139104396091621)) (node (lf 3260741) (lf 990907372917112892) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 1099008059235991612) (lf 155653)) (node (lf 1319063) (lf 1080943082922835984) (lf 1319063) (lf 1319063)) (node (lf 1908873) (lf 12482773050) (lf 1908873) (lf 1908873)) (node (lf 9298240007368016167084) (lf 1044942872669577284) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1122439) (lf 3195253) (lf 1122439) (lf 1122439)) (node (lf 12550758539) (lf 102264782405656) (lf 12550758539) (lf 12550758539)) (node (lf 64327135158293) (lf 131956025983066) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618513076) (lf 765686707470549000) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 720655664502898824) (lf 878301994438541356) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325524332597) (lf 1134992876326354972) (lf 64325524332597) (lf 64325524332597)) (node (lf 138553499295962) (lf 909801897895477256) (lf 138553499295962) (lf 138553499295962)) (node (lf 139105067245789) (lf 765693304540315668) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 18143619751945) (lf 138551552344148) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738222026805) (lf 1080958476085788716) (lf 35738222026805) (lf 35738222026805)) (node (lf 7986815079) (lf 1004413778718703654) (lf 7986815079) (lf 7986815079)) (node (lf 3293453) (lf 990885382684540970) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3244369) (lf 990902974870585418) (lf 1597579)) (node (lf 6509830169) (lf 9150512881256066826256) (lf 6509830169) (lf 6509830169)) (node (lf 1053962173196812426) (lf 8265105217603160948794) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1958119) (lf 1098987168514957382) (lf 1958119) (lf 1958119))) (node (node (lf 10403029131) (lf 3539325) (lf 10403029131) (lf 10403029131)) (node (lf 15906218155) (lf 136349643374616) (lf 15906218155) (lf 15906218155)) (node (lf 1843415) (lf 9150548944137946316878) (lf 1843415) (lf 1843415)) (node (lf 16577650871) (lf 9002956938666584981512) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 963877534721294388) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025301) (lf 8043744272225569259548) (lf 134702591025301) (lf 134702591025301)) (node (lf 70925010313297) (lf 1004400582834143244) (lf 70925010313297) (lf 70925010313297)) (node (lf 1007711) (lf 990873288056471572) (lf 1007711) (lf 1007711))) (node (node (lf 6789122479188201341064) (lf 6862873421732043227152) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661785629) (lf 8264979113515059462196) (lf 33538661785629) (lf 33538661785629)) (node (lf 1621361843598311524) (lf 1099000916034355242) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359007) (lf 909828284765143096) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 13221601413) (lf 13221601413)) (node (lf 1876141) (lf 702645109048705048) (lf 1876141) (lf 1876141)) (node (lf 62128917192783) (lf 1080977167783411776) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255348851) (lf 129757338239056) (lf 8255348851) (lf 8255348851))) (node (node (lf 95117487743115) (lf 13087408144) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583834129) (lf 8855446045267516456984) (lf 7583834129) (lf 7583834129)) (node (lf 50033349713947) (lf 1117024657037197396) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712114361) (lf 801717703512834060) (lf 16712114361) (lf 16712114361))) (node (node (lf 86321931657363) (lf 1008913531397734458) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558581) (lf 819749695819005996) (lf 35737953558581) (lf 35737953558581)) (node (lf 942187) (lf 1062972117002059788) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 8117513229723985657876) (lf 8658067569) (lf 8658067569))) (node (node (lf 1286173) (lf 6715389541134645952528) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 927840484922605620) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 122607895019576) (lf 7449976939) (lf 7449976939)) (node (lf 3162419) (lf 8560199078488010473528) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 1908903) (lf 9150359763266782461976) (lf 1908903) (lf 1908903)) (node (lf 102158438020455122562727954) (lf 123159127523406) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329415221) (lf 1062977062656868447) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1187983) (lf 981891931351760920) (lf 1187983) (lf 1187983)) (node (lf 133603213631667) (lf 8855247889082935050268) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057755) (lf 122606687084582) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 7748515293456293724172) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838659603) (lf 16107724912) (lf 5838659603) (lf 5838659603)) (node (lf 16711622809) (lf 1080958476085624876) (lf 16711622809) (lf 16711622809)) (node (lf 7852597349) (lf 1004418175557320724) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 7748515307749944885286) (lf 3187075) (lf 3187075))) (node (node (lf 720662262378037388) (lf 8855247882485865283600) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736550504384708614) (lf 100061195796534) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 122609103093820) (lf 1941613) (lf 1941613)) (node (lf 3522875) (lf 945863679390810172) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155655) (lf 3195211) (lf 9002920942854914785348) (lf 155655)) (node (lf 1269903) (lf 9664364560) (lf 1269903) (lf 1269903)) (node (lf 50033081278475) (lf 1080966172667019322) (lf 50033081278475) (lf 50033081278475)) (node (lf 1135039063399366828) (lf 1098986069003329604) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10268844169) (lf 3375481) (lf 10268844169) (lf 10268844169)) (node (lf 1417261) (lf 10201071640) (lf 1417261) (lf 1417261)) (node (lf 64327135043605) (lf 138553498501216) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982748852) (lf 8707691939896383438856) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 87970662170760) (lf 107213927120940) (lf 87970662170760) (lf 87970662170760)) (node (lf 11363716799950966136882) (lf 119857237147676) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 138553297944732) (lf 1004418174752014344) (lf 138553297944732) (lf 138553297944732)) (node (lf 139104664527069) (lf 8117369114535909539860) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10330320810210796666888) (lf 1135024766928781398) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064504365) (lf 9298122878036193493036) (lf 33539064504365) (lf 33539064504365)) (node (lf 6912794663) (lf 1044957720237375526) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 828760193340211250) (lf 3293461) (lf 3293461)))) (node (node (node (lf 872488965) (lf 3162451) (lf 990907372917112912) (lf 872488965)) (node (lf 10805813401) (lf 1080943082922999824) (lf 10805813401) (lf 10805813401)) (node (lf 61028331806795) (lf 9298276008120105762874) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129722695761) (lf 1004418179181199434) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476885643) (lf 3441023) (lf 11476885643) (lf 11476885643)) (node (lf 11476983951) (lf 8043708241229526974488) (lf 11476983951) (lf 11476983951)) (node (lf 1761433) (lf 9298167932724164952142) (lf 1761433) (lf 1761433)) (node (lf 70926621122665) (lf 666609714691473420) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 29138736029715) (lf 107214598045750) (lf 29138736029715) (lf 29138736029715)) (node (lf 31339772796967) (lf 9150666010240467468316) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450695200) (lf 1004410478438940684) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 882786896194338836) (lf 2105591) (lf 2105591))) (node (node (lf 6107127819) (lf 8855121781696298680336) (lf 6107127819) (lf 6107127819)) (node (lf 532543) (lf 1008905279020466228) (lf 532543) (lf 532543)) (node (lf 16175145191) (lf 882803389875388466) (lf 16175145191) (lf 16175145191)) (node (lf 3522847) (lf 1044936275599523896) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3277149) (lf 1105927) (lf 1105927)) (node (lf 125356406571140) (lf 8855139800492854706200) (lf 125356406571140) (lf 125356406571140)) (node (lf 1513271053890756686) (lf 138546787287104) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8255332403) (lf 1044950569250971730) (lf 8255332403) (lf 8255332403))) (node (node (lf 95118293082253) (lf 1008913528579162128) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369155863667114000) (lf 6862963500321660567580) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 104576584825608357357895706) (lf 8855419057754612645974) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360888) (lf 828739302619283468) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 99516339658901) (lf 1597504) (lf 99516339658901) (lf 99516339658901)) (node (lf 66524816023607) (lf 102266124582956) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 1004396185324437524) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 8707908119275567382548) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129237020685) (lf 7600833256674315042832) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459212463387459588) (lf 1008905279020630068) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7449960491) (lf 1004413779926663224) (lf 7449960491) (lf 7449960491)) (node (lf 3326259) (lf 1062950674377605176) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13356032135) (lf 3228009) (lf 13356032135) (lf 13356032135)) (node (lf 1515657) (lf 98966247473176) (lf 1515657) (lf 1515657)) (node (lf 133605092909203) (lf 14362001492) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528305913909) (lf 1099008066416705644) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1171591) (lf 878296495806578716) (lf 1171591) (lf 1171591)) (node (lf 1089973376620331187) (lf 837755296893321244) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 68725718605853) (lf 122609640030271) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 1044912086343876620) (lf 2072701) (lf 2072701))) (node (node (lf 10268893331) (lf 113255335444515) (lf 10268893331) (lf 10268893331)) (node (lf 67624059232307) (lf 11543412780) (lf 67624059232307) (lf 67624059232307)) (node (lf 15906709733) (lf 1044957719029415956) (lf 15906709733) (lf 15906709733)) (node (lf 3285391) (lf 801734196187250730) (lf 3285391) (lf 3285391))) (node (node (lf 990878240020267148) (lf 819734302656217104) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14430036103) (lf 12214501430) (lf 14430036103) (lf 14430036103)) (node (lf 13429734148749317144620) (lf 127558314950716) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440961) (lf 1098986069003108412) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 8117513256112264724548) (lf 1106053)) (node (lf 1826959) (lf 131951059927056) (lf 1826959) (lf 1826959)) (node (lf 12175328513094792527882) (lf 117660227125306) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449927759) (lf 122608834707526) (lf 7449927759) (lf 7449927759))) (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 33538124898317) (lf 1116976278525181976) (lf 33538124898317) (lf 33538124898317)) (node (lf 47834326425623) (lf 963883575726997582) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 1044909887320457224) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 1080971124496269356) (lf 5570207763) (lf 5570207763)) (node (lf 12416622771) (lf 138548935098396) (lf 12416622771) (lf 12416622771)) (node (lf 778331) (lf 1044957718224109576) (lf 778331) (lf 778331)) (node (lf 1153060609606910172) (lf 7748461254658811691028) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10330428900450345582600) (lf 1080987068958376032) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723570860077) (lf 819754092523339828) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577781959) (lf 1004403883382341674) (lf 16577781959) (lf 16577781959)) (node (lf 3424537) (lf 1062947375842558002) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 9003002015344788996178) (lf 4630618117)) (node (lf 15100813465) (lf 8265123208911926280208) (lf 15100813465) (lf 15100813465)) (node (lf 100949364644900102929465414) (lf 14630469696) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111225898279995991999184976) (lf 1044957722653294666) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 15944059559947) (lf 878285499884830736) (lf 15944059559947) (lf 15944059559947)) (node (lf 11409866894) (lf 1080947480969510936) (lf 11409866894) (lf 11409866894)) (node (lf 136354475983000) (lf 1080981565829988436) (lf 136354475983000) (lf 136354475983000)) (node (lf 13872528070710259515448) (lf 9002677717688710758412) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 29138736029701) (lf 963877534855512118) (lf 29138736029701) (lf 29138736029701)) (node (lf 93696104730989123407757334) (lf 98967589650476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17248821409) (lf 1004413776973873164) (lf 17248821409) (lf 17248821409)) (node (lf 2056431) (lf 9002893894868871446548) (lf 2056431) (lf 2056431))) (node (node (lf 10537361547) (lf 702640711002193936) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 113261777895476) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175145189) (lf 122607492530226) (lf 16175145189) (lf 16175145189)) (node (lf 3260711) (lf 7748515317645549535288) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 4764803079) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 774702703086764056) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1513271053890756624) (lf 1080987063388209216) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16443662547) (lf 1098993765584617535) (lf 16443662547) (lf 16443662547))) (node (node (lf 774698310208405636) (lf 878296495538143256) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 92487031301390908245950482) (lf 7895981168451274506268) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410684874907) (lf 9298167937122211463254) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 882782497342455820) (lf 8389615675) (lf 8389615675))) (node (node (lf 702645114753925252) (lf 13826023502) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524279119897) (lf 9150422824656682041388) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990887) (lf 882786897200971796) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 8707628905994274553894) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736280084) (lf 9150359758868735950864) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125357547602052) (lf 9298140896832749518900) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846266603) (lf 1044957721445335096) (lf 16846266603) (lf 16846266603)) (node (lf 3408183) (lf 8560280143281303289912) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9739988966106397196292) (lf 3195245) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 8855247886883911794712) (lf 1400875) (lf 1400875)) (node (lf 1089988771729391762) (lf 16643981396) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434528969722038816768052) (lf 630578719991365640) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1140973581) (lf 85766403784732) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 9297996768450533867548) (lf 1482805) (lf 1482805)) (node (lf 68725718556701) (lf 1004384089891045384) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366109) (lf 9002956940865608237068) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642899) (lf 1008919579315667022) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 131952938975276) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443613413) (lf 1099000914557960212) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 8707691958588081111082) (lf 3178761) (lf 3178761))) (node (node (lf 778273) (lf 102264245534736) (lf 778273) (lf 778273)) (node (lf 15637995717) (lf 136351656640566) (lf 15637995717) (lf 15637995717)) (node (lf 139104396091627) (lf 1004411581708681284) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178821) (lf 127550328799292) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 9003056050843736145988) (lf 1138823)) (node (lf 4362346525) (lf 7896134284241535614992) (lf 4362346525) (lf 4362346525)) (node (lf 120410416439435) (lf 138550948364346) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974511) (lf 1004423676470984774) (lf 1974511) (lf 1974511))) (node (node (lf 5033287691) (lf 3375485) (lf 5033287691) (lf 5033287691)) (node (lf 7315365933) (lf 117657945423896) (lf 7315365933) (lf 7315365933)) (node (lf 14430134471) (lf 1117005965339295822) (lf 14430134471) (lf 14430134471)) (node (lf 16577880279) (lf 9002893888271801679880) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 1135014320024813612) (lf 12013707411) (lf 12013707411)) (node (lf 16443154611) (lf 981870486714220572) (lf 16443154611) (lf 16443154611)) (node (lf 1827035) (lf 1099000913752653832) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 882786895388966932) (lf 1056887) (lf 1056887))) (node (node (lf 10805780629) (lf 5756068777307456864272) (lf 10805780629) (lf 10805780629)) (node (lf 68723839311925) (lf 9150404814656219037748) (lf 68723839311925) (lf 68723839311925)) (node (lf 66528037642343) (lf 1004413778987139114) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391773) (lf 1062947375842721842) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122437) (lf 3490135) (lf 1122437) (lf 1122437)) (node (lf 352291) (lf 9298167898639304491024) (lf 352291) (lf 352291)) (node (lf 1071978770998051014) (lf 16912449600) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753663541484) (lf 1099000918181838922) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9887652997286160605194) (lf 878301992559493136) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 130853293572238) (lf 8855401009271242670104) (lf 130853293572238) (lf 130853293572238)) (node (lf 51133398278171) (lf 1135026961187029076) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130793) (lf 765688906493804556) (lf 16712130793) (lf 16712130793))) (node (node (lf 83418980732527781374738436) (lf 1135014320695902262) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107986675685277846) (lf 9297969755648862617644) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 876647) (lf 1004423672578670604) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 945837291111841812) (lf 1958111) (lf 1958111))) (node (node (lf 14698111123) (lf 8855139796094808195088) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 123157382692916) (lf 614467) (lf 614467)) (node (lf 16712081641) (lf 1098976173398679602) (lf 16712081641) (lf 16712081641)) (node (lf 3309867) (lf 8560181064089500958776) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 4765048839) (lf 4765048839)) (node (lf 12282290311) (lf 7895981166252251250712) (lf 12282290311) (lf 12282290311)) (node (lf 63228026216531) (lf 1135043453861691456) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 1044957723861254236) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 13087473688) (lf 1171471) (lf 1171471)) (node (lf 133602945179827) (lf 6862999529118679597084) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956933029609626) (lf 9150666047623862812768) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 1044912086343712780) (lf 16980599019) (lf 16980599019))) (node (node (lf 810733705035423876) (lf 14631329882) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12416639129) (lf 94563637657644) (lf 12416639129) (lf 12416639129)) (node (lf 1990851) (lf 909808494965243924) (lf 1990851) (lf 1990851)) (node (lf 17249018097) (lf 891803990382575654) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572230805) (lf 810727102059282448) (lf 121506572230805) (lf 121506572230805)) (node (lf 56630687883271) (lf 837769590544482358) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943787) (lf 1099000916973879352) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 9003056044246666379320) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188963496839159812) (lf 3285391) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11611234443) (lf 100065759117336) (lf 11611234443) (lf 11611234443)) (node (lf 64327672045651) (lf 131955757547606) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664576181) (lf 7231790284410349322248) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 44531361882121) (lf 981891931620196380) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538661834773) (lf 981870486714056732) (lf 33538661834773) (lf 33538661834773)) (node (lf 139103322218715) (lf 882780300131205128) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419804) (lf 747678906030800916) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7896026202252887867526) (lf 119859854393428) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 137451504287914) (lf 7896134299634698403884) (lf 137451504287914) (lf 137451504287914)) (node (lf 2007269) (lf 122606687060006) (lf 2007269) (lf 2007269)) (node (lf 3293449) (lf 1062942977796046890) (lf 3293449) (lf 3293449))) (node (node (lf 188431) (lf 9664200720) (lf 188431) (lf 188431)) (node (lf 15637995657) (lf 8043744286519220420662) (lf 15637995657) (lf 15637995657)) (node (lf 132507057823917) (lf 945863680263340100) (lf 132507057823917) (lf 132507057823917)) (node (lf 3293509) (lf 1098993765584617532) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 9002902928456405270596) (lf 286725)) (node (lf 1319055) (lf 1116971880478670864) (lf 1319055) (lf 1319055)) (node (lf 127556637982856) (lf 927843783054721082) (lf 127556637982856) (lf 127556637982856)) (node (lf 1080994218402152620) (lf 1044957722250641476) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9731907717) (lf 3277173) (lf 9731907717) (lf 9731907717)) (node (lf 15772115115) (lf 837753099212242968) (lf 15772115115) (lf 15772115115)) (node (lf 64327672045637) (lf 138553095848026) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982863540) (lf 8707628889501600137224) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 720655664502898824) (lf 107213926957100) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325255864341) (lf 113260167282716) (lf 64325255864341) (lf 64325255864341)) (node (lf 123160135155868) (lf 1004413776705437704) (lf 123160135155868) (lf 123160135155868)) (node (lf 139105067180253) (lf 9002776801278559600660) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 31338296188949) (lf 981902379597906006) (lf 31338296188949) (lf 31338296188949)) (node (lf 35738222026797) (lf 1116987273641623596) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047274567) (lf 122606687223846) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 8707908131370195288106) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3260753) (lf 8117513259410799607882) (lf 1597587)) (node (lf 4362346513) (lf 963849490866536464) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 9298140900131284402234) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1958095) (lf 1099000917913403462) (lf 1958095) (lf 1958095))) (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 138548666662936) (lf 130303739125901) (lf 130303739125901)) (node (lf 16711950551) (lf 9298122896727891165262) (lf 16711950551) (lf 16711950551)) (node (lf 9150697582724241866934) (lf 9003001974662858768392) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7748434236364146507923) (lf 1008913530995081268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443154581) (lf 8265123215508996046876) (lf 16443154581) (lf 16443154581)) (node (lf 53332555735073) (lf 1004403881369075724) (lf 53332555735073) (lf 53332555735073)) (node (lf 974943) (lf 1044916484390223892) (lf 974943) (lf 974943))) (node (node (lf 1269787) (lf 684626312492679184) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 9297996781644673400884) (lf 68723570810925) (lf 68723570810925)) (node (lf 1621361844068098150) (lf 1004403883919212594) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3408159) (lf 101160438956088) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1220741) (lf 3490139) (lf 1220741) (lf 1220741)) (node (lf 1482885) (lf 85772107743256) (lf 1482885) (lf 1482885)) (node (lf 53331750412305) (lf 1135020364117164096) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679251) (lf 134155384815696) (lf 7852679251) (lf 7852679251))) (node (node (lf 95118293049483) (lf 107212048072720) (lf 95118293049483) (lf 95118293049483)) (node (lf 167130062749712) (lf 9298167903037351002136) (lf 167130062749712) (lf 167130062749712)) (node (lf 67626072694811) (lf 1135039055815114836) (lf 67626072694811) (lf 67626072694811)) (node (lf 17249018089) (lf 828739301277106188) (lf 17249018089) (lf 17249018089))) (node (node (lf 99516071190675) (lf 1135014320964337722) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772813337) (lf 7896026213243641315372) (lf 31339772813337) (lf 31339772813337)) (node (lf 876579) (lf 1098955282677751820) (lf 876579) (lf 876579)) (node (lf 8658067553) (lf 8560235087493820203028) (lf 8658067553) (lf 8658067553))) (node (node (lf 51129237069845) (lf 6862963493724590800912) (lf 51129237069845) (lf 51129237069845)) (node (lf 1728707) (lf 8265069185507607035956) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 882806688410271800) (lf 7315742795) (lf 7315742795)) (node (lf 3195187) (lf 945857082321141816) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (node (lf 12416508041) (lf 9297933715856727310360) (lf 12416508041) (lf 12416508041)) (node (lf 102158438020456222074355730) (lf 131955220676686) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867093) (lf 1062977070374420584) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892722831) (lf 1008913529116033048) (lf 13892722831) (lf 13892722831)) (node (lf 133602945163411) (lf 9297969746852769595420) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555816989) (lf 122608700391487) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 8707745985290935238668) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691175943) (lf 16644595832) (lf 3691175943) (lf 3691175943)) (node (lf 1116994424628740248) (lf 1116987273641459756) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7047258181) (lf 990873288258060308) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 9002893904764476096550) (lf 3195139) (lf 3195139))) (node (node (lf 8117288054694580748428) (lf 9297969740255699828752) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14430101703) (lf 1080963973643763766) (lf 14430101703) (lf 14430101703)) (node (lf 68726792478765) (lf 14965932092) (lf 68726792478765) (lf 68726792478765)) (node (lf 3350935) (lf 990899676335603772) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3244363) (lf 945863679390908484) (lf 155659)) (node (lf 1826971) (lf 117657408552976) (lf 1826971) (lf 1826971)) (node (lf 58829979607051) (lf 1116994970222854202) (lf 58829979607051) (lf 58829979607051)) (node (lf 1957999) (lf 1099000917779185732) (lf 1957999) (lf 1957999))) (node (node (lf 10268844169) (lf 3408249) (lf 10268844169) (lf 10268844169)) (node (lf 4094009387) (lf 83568521379864) (lf 4094009387) (lf 4094009387)) (node (lf 12544308438262509879316) (lf 136355548954736) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023543) (lf 9002839845076273135624) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 963877534184423468) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 123155772080156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138553499295900) (lf 990866691188293640) (lf 138553499295900) (lf 138553499295900)) (node (lf 9445872513900345131228) (lf 828743699323617300) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330428900450345598996) (lf 1008926176385433690) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064504349) (lf 9150666019036560490540) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040927463) (lf 1062972118746890278) (lf 16040927463) (lf 16040927463)) (node (lf 3326229) (lf 8560118010396182773810) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409359877) (lf 3195219) (lf 1098993765584617552) (lf 1409359877)) (node (lf 10805813393) (lf 1116971880478834704) (lf 10805813393) (lf 10805813393)) (node (lf 61028331806791) (lf 13825065024) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584194665) (lf 990902975072010314) (lf 7584194665) (lf 7584194665))) (node (node (lf 13624500363) (lf 3506559) (lf 13624500363) (lf 13624500363)) (node (lf 16040419495) (lf 8265069170114444247064) (lf 16040419495) (lf 16040419495)) (node (lf 2040033) (lf 9150666037728258162766) (lf 2040033) (lf 2040033)) (node (lf 66528306077753) (lf 7231790286609372577804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46730922074131) (lf 13087719478) (lf 46730922074131) (lf 46730922074131)) (node (lf 93694038668630720082395158) (lf 6715425585324827770924) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 106390194929471084095471648) (lf 891789698409218060) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105583) (lf 7748515297854340235284) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 9150269686876188377104) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 1080962874132135988) (lf 516155) (lf 516155)) (node (lf 16712016103) (lf 1004410480989077554) (lf 16712016103) (lf 16712016103)) (node (lf 3162407) (lf 1062950674377441336) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 9297861658262689251352) (lf 1368103) (lf 1368103)) (node (lf 1513262256791076880) (lf 981902372551442496) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7718199347) (lf 1044957723190165586) (lf 7718199347) (lf 7718199347))) (node (node (lf 95118293049477) (lf 1080943082922598416) (lf 95118293049477) (lf 95118293049477)) (node (lf 167133284139024) (lf 94568469331996) (lf 167133284139024) (lf 167133284139024)) (node (lf 121510733439179) (lf 9150566962934502342742) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 8560117989505461846028) (lf 2056315) (lf 2056315))) (node (node (lf 99516071190661) (lf 113262784528448) (lf 99516071190661) (lf 99516071190661)) (node (lf 66524279136281) (lf 837764094328520748) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 1004400583371014164) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 9003056024455457079316) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569877) (lf 774698306382430224) (lf 51131384569877) (lf 51131384569877)) (node (lf 1459221259480481796) (lf 1080962874132299828) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255266891) (lf 122607895183416) (lf 8255266891) (lf 8255266891)) (node (lf 3391797) (lf 1098979471933440056) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1908921) (lf 810731501447970840) (lf 1908921) (lf 1908921)) (node (lf 133605361344659) (lf 14630469716) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329169461) (lf 6272523563778688778248) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892706439) (lf 878300893853155356) (lf 13892706439) (lf 13892706439)) (node (lf 1089971177462849682) (lf 102265050841116) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 68725987057749) (lf 127558314950719) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727732084829) (lf 1062926485121794060) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10268893319) (lf 113262784577614) (lf 10268893319) (lf 10268893319)) (node (lf 94902964506261946789871642) (lf 117659287601196) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16443580645) (lf 1062930883168428052) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 828755793951522858) (lf 3293443) (lf 3293443))) (node (node (lf 990879889489035404) (lf 8264961079325340647440) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127008023109831) (lf 117659958689846) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314407980) (lf 129757338239036) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3506497) (lf 111056043720764) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 8560235113882099269700) (lf 1138821)) (node (lf 999887088542466190) (lf 136349106503696) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12175328519691862294538) (lf 123157785346106) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194347) (lf 945864779774967878) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885787659) (lf 3539321) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723179) (lf 1134990677303099416) (lf 59927477723179) (lf 59927477723179)) (node (lf 12618104422856248672326) (lf 981897974504915022) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130803) (lf 1062924286098374664) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 1116987273641295907) (lf 5570453523) (lf 5570453523)) (node (lf 101716973740181) (lf 7896134290838605381660) (lf 101716973740181) (lf 101716973740181)) (node (lf 778327) (lf 1062924286098661384) (lf 778327) (lf 778327)) (node (lf 1139548161054703836) (lf 8560117993903508357140) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 84122774184073) (lf 1117015865977405536) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860061) (lf 100067638165556) (lf 68723570860061) (lf 68723570860061)) (node (lf 15503777959) (lf 122606955495466) (lf 15503777959) (lf 15503777959)) (node (lf 3490073) (lf 1098976173398392882) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 9003056058540317540434) (lf 4630683653)) (node (lf 15100813457) (lf 8855419019271705673744) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929465358) (lf 15033172032) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731837160) (lf 1062960569982378058) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 24740957921293) (lf 774698305241579536) (lf 24740957921293) (lf 24740957921293)) (node (lf 15973302438) (lf 1134990677303263256) (lf 15973302438) (lf 15973302438)) (node (lf 1794139) (lf 1135024762163740756) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164280) (lf 747674507984289804) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46730922074117) (lf 981891933365026870) (lf 46730922074117) (lf 46730922074117)) (node (lf 101717107957911) (lf 810742496564248620) (lf 101717107957911) (lf 101717107957911)) (node (lf 1153045214564941984) (lf 945832893937762316) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056415) (lf 7748524305053594992660) (lf 2056415) (lf 2056415))) (node (node (lf 12550643867) (lf 85771570872336) (lf 12550643867) (lf 12550643867)) (node (lf 1597507) (lf 12080283700) (lf 1597507) (lf 1597507)) (node (lf 16712016101) (lf 1004418177570586674) (lf 16712016101) (lf 16712016101)) (node (lf 3309863) (lf 8560172056890246201400) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3473761) (lf 2617368583) (lf 2617368583)) (node (lf 1499303) (lf 94568200896536) (lf 1499303) (lf 1499303)) (node (lf 1728595) (lf 1135030259721961536) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1098993765584724050) (lf 16443662515) (lf 16443662515))) (node (node (lf 774704907479523466) (lf 878300893584719896) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 92487031319405306755432466) (lf 8264916049926136627228) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956933029675210) (lf 9150593986731289870426) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266907) (lf 76971183144972) (lf 8255266907) (lf 8255266907))) (node (node (lf 810733705035423890) (lf 688163) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 66524816023577) (lf 9297996777246626889772) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892547) (lf 1004410478975811604) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 828753594928267302) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663781805736280076) (lf 9297933711458680799248) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 8855446060660679245876) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1062950674377728056) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 8707854095871248138296) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188959098322862084) (lf 3244397) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10994736873683535806474) (lf 9150395792063801491480) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1089990970752647314) (lf 16912449620) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676543674628493180980) (lf 8707493781512778776584) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1140973577) (lf 13087506460) (lf 1140973577) (lf 1140973577)) (node (lf 33538930286643) (lf 10469507100) (lf 33538930286643) (lf 33538930286643)) (node (lf 12839492374438441861204) (lf 1004393985495842824) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727329366077) (lf 9003001976861882023948) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159239) (lf 1080977173353726030) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124557991190806554) (lf 136350985551916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15906676933) (lf 1004396186532397094) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 882798990016872490) (lf 3211529) (lf 3211529))) (node (node (lf 221207) (lf 837748701165731856) (lf 221207) (lf 221207)) (node (lf 13356277897) (lf 138550679928886) (lf 13356277897) (lf 13356277897)) (node (lf 132507057873069) (lf 909834883244310596) (lf 132507057873069) (lf 132507057873069)) (node (lf 3195205) (lf 129749620490300) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 8117513257211776352326) (lf 1204359)) (node (lf 6509830173) (lf 8043708236831480463376) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173398212802) (lf 8265069188806141919290) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943823) (lf 1044957722384859206) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033385995) (lf 3391869) (lf 5033385995) (lf 5033385995)) (node (lf 7315234829) (lf 119856968712216) (lf 7315234829) (lf 7315234829)) (node (lf 16577650887) (lf 1135020364117213262) (lf 16577650887) (lf 16577650887)) (node (lf 16577880247) (lf 1044909887320621064) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 878301994975412276) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573461) (lf 1008892084881096732) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827031) (lf 666609717040283660) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 891794094777925652) (lf 1056863) (lf 1056863))) (node (node (lf 10268876937) (lf 6346364587667236257808) (lf 10268876937) (lf 10268876937)) (node (lf 35738221912093) (lf 837768491032854580) (lf 35738221912093) (lf 35738221912093)) (node (lf 66528037642341) (lf 1004423674591936554) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440925) (lf 1098976173398556722) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221568645) (lf 3539287) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 9150666003643397701648) (lf 417827) (lf 417827)) (node (lf 1071978770998050958) (lf 113255335444544) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541480) (lf 122609640030288) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9887652997285959254020) (lf 79169132453904) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362444817) (lf 8265123213309972791320) (lf 4362444817) (lf 4362444817)) (node (lf 67626206978123) (lf 1080987063388209236) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130745) (lf 765688907835981836) (lf 16712130745) (lf 16712130745))) (node (node (lf 83418980840614172431630340) (lf 13087752250) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107986675685179542) (lf 819749694476828716) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 942183) (lf 1044912086343999500) (lf 942183) (lf 942183)) (node (lf 1153058960071049438) (lf 990873288056635412) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 12550627467) (lf 9150287701274697891856) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 131953475846196) (lf 680003) (lf 680003)) (node (lf 1974505) (lf 1099000916571226162) (lf 1974505) (lf 1974505)) (node (lf 3178801) (lf 909828285167910968) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 9597689991) (lf 9597689991)) (node (lf 15503646887) (lf 8043555118842196099096) (lf 15503646887) (lf 15503646887)) (node (lf 50033618214931) (lf 13825114190) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 1062970465587028060) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301739535) (lf 927848735823216664) (lf 5301739535) (lf 5301739535)) (node (lf 102816485367955) (lf 810733699129049116) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956382669815962) (lf 9298240000213807661152) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 1062926485121630220) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 963864884029161516) (lf 16711622839) (lf 16711622839)) (node (lf 1089999768121016514) (lf 1004413777510744084) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249018081) (lf 91264834306086) (lf 17249018081) (lf 17249018081))) (node (node (lf 88521223348365) (lf 98965710602256) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736550504854511682) (lf 102266795671606) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250187) (lf 107758515421244) (lf 16846250187) (lf 16846250187)) (node (lf 3391803) (lf 9003074058645175894072) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9731907719) (lf 3457393) (lf 9731907719) (lf 9731907719)) (node (lf 15772000427) (lf 8855256894083166552088) (lf 15772000427) (lf 15772000427)) (node (lf 51132995624981) (lf 136353804124246) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028069) (lf 7748299118475156291592) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5435957261) (lf 1008913529384468508) (lf 5435957261) (lf 5435957261)) (node (lf 64325524299827) (lf 1008892084880932892) (lf 64325524299827) (lf 64325524299827)) (node (lf 123709890977949) (lf 1004410478170505224) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658288700) (lf 7231871355800711905300) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 123151745450019) (lf 1253401) (lf 1253401)) (node (lf 137451504287898) (lf 8265069181109560524844) (lf 137451504287898) (lf 137451504287898)) (node (lf 1876165) (lf 882796792805621798) (lf 1876165) (lf 1876165)) (node (lf 3326217) (lf 1098971775351881770) (lf 3326217) (lf 3326217))) (node (node (lf 778263) (lf 927820693310537744) (lf 778263) (lf 778263)) (node (lf 1908933) (lf 8265123229802647207990) (lf 1908933) (lf 1908933)) (node (lf 139104396091565) (lf 1004418178778546244) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342661) (lf 1098999263142838332) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p27570 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d961158f6482bb14740ae503f878240fa87ac3c121e943ce1e390f2a17f08a485f50cd8ba24332854c3c5215142ce32f90b2a13b0f1484e50818772420284ac3af212942861e290a0a1230eec848507f808a41fa82bc50120ad110e290844289af147426b512587820f52213c3c5084d10861e28420883f0f1420f443d8a4210f2220c521088111c61e3847088f30f1c23c4473878e11ca251c51f09450fc61e183f088470f142114425878a109223bc3c708ed137e28e84de89b7147426d44d98a3a136226ec51d09b914de28d8536a21b0f0c88650ed878e43b2891c0491025448630e863ea23f063c88ec8550f2b224c3ca47a78f4e080288dc03707a144663ec883d90b620f23ebc8930fad445e30e8638846708cc0865115836e0792889c67507a222263fe88889ecf044c5814eff9dfe3d9a3c6c78d111144462bb83d4a21f17d42fd855ea21b01b42cb83f0a21703b4074802887a30ee41e850a382e20cf27b2c5130eaa14b2780c75509e204cc80d90a3221511d61e384749dff3bfc780848d1ec93bfe24284811dfd442e10e838903520752884c4852029405e2468485202d441e3a685172206116442088431152228442888390a5a07c424c51058e9a13c480d821f10ba07543d1c7f30f45440e0d786d908b2132a298c5130a61185e30c86170abd440642a88919126224280dc513043e13c42964c539896314422c8c52981f3d2c80d848320692c0e1dc8037027e431c1e844758cbe11d2579cc0f16062bcc1c38ad89ed706d406381e49ecf3c0c7b584831ecd11d60928474a1ff2c4c2788c8aa1fb3b6475684831da943ee1e285e10abd303e6078b6707122d5287cc2030416069287bc2090426069287ac04b07a943ce08f8476a1e3147c28d84b4a1df00a414281bf070143b628e851f08e143ae13d837c85ab08fc16a50e9845a0692607c393073e303a873c3c7023e11d2872c6e106fd438e61d8b130712306a870c3c708e9437e2c380550b4a01e4809c86f0efb213c3be5007a00e40342159012a1bb1b841c050db836e07aa86cc5e1015e0a2a86bc22f019a042a761c57d063a093275ecec31d7a0a4c76f4ec3853a0a3c7614f7d85363df286ac5670b492ec615b8b9d8c4a18842af43cd87720f3213cc23d012e09e25cac56707a129ee07f81031ce129a653d8a6914ee2e541ab8b9c94ef0d2c1a78bb094d329ec53b8a69069a29aa869c04702a543466428c9109ca3222867c03507a5433611e80a104f10f4e2b483d28ffb213c3fe46858afa1a123c6c84f0f19432e021824ca1930ee40e690812126431e3ff878f8fce1e3a862c13b03a910fe28d80e7087d430e072810aa1831d241da50bf8a261d44225852ea17b0ee42b483cea17703f45095089812e422285cc6db0eae1cfa85bc3c30a42147c1f840db846e036a85ac0a104ed1f1644c87c4a167049423c433387620cca858c031079e01d4857c7770fed3b8e018802d1dc542b601883cea1570f0c03380f107e1426e1e185212136361a854c0a90841429e28f8179005206cc10b50a58896111450550a390a61e76450879c8db71b7436d855e81b7039408640d781ae005c06d50a18152108a84fc6df0a021c52833c52101e2419a84ec0a90849426e03683f0a133140438b410981ca042284bc7ef10b3216c42c50958db206bc1b941ef8cbe049417741ed83da080c0f75093860212340898140a123163402e83e48eef226c3bb508f8c3a18f2846c6e10e7d422e41b88a90f21422601680fd0175421e1e790858be2420e3fc8877911621da3b6c76d110e19da405c6a502f60cf20cdc80b11321fd20cbc19b032e085a840c56b006e12341e9507f8aba153c1ea507d843e080429687a5115221423c5c87d0f1541ee2668201108622843d3507982c61a440c986b920ef1e5c42d8894a0eb081c10282bb0e720cfa839c5d90abe009414550718c3a0aea363c3b102c21a4c19a86b90fa622a4446415d8dbe136a0abc15d0032055a35ec0a701a1190635e86c70e7d17ce1e290708bdf17cc29d85ee8c7718ec3978640a0e317840578422a0df3ebc1308f62a0db1ba41be506b8a7a168a834c11b0232085a830c58920ca16943d7d0610f5d419e313843e8e33148431384428e2f1c5c3958718a0a30c7c828505f8a4210fa14bc29720bd201e42788069003226440547658eca2002832c0070002162412950639002418644c886890270f0440947b991321ee282fc0070006172413b48338eda20ca435c0090002200e2c383e28ed31da443547cb8eda1f2a3e3c76910051ec63d8889b0f8d41763b887bc902715ec1ea47718ee2204a82dc8990f5d1f263e487bb91161eea306c5890b4905e60ba817900511826306854d0c1141660bb8173005105b60b7816d0051415e36f81b909b5415631e856d0c7d2fa63ee88a911392a5618b8a81823a0bba03fc07f010e00a2346c27d05711a1e346854f0d0d29ee5408a9506aa0d2453d4a9595022fa41a38a9495030d4c1a2835115013df614f82911ef90e361c68c08a0a718cc3188fdaa0a3047432b82eea09f081410581eaa09b15943578670a097412c8268f8d05fe3f3a826c30505ee3e7a825cf911f4e0bec7fc5049840e08340f5504792ba11644ad50458e56410e0db837ea08318c43199000a07f01141ea503d8082056a81dc22b0769) (q (ReplayFast.packedGroup 6 0x1844430521782f6128a527c4e5149d48561128192a4271a4435a521182c2058c5a3520f82c2482a0d9c1b303c948360b0816317dd482e3a69169844a45a2904c5e916ed481e00a801d01b14816111839d0e920d441da509589fe14da657c1b7070132763698755035e133442488410fe21f9444e87f3212a0bec37f4a3b993a111c5174a25944a337451f8447195d2896512844b089232aa512ca3b088a2892901c62701e211028ebc16b23ad480618d9178a3ff06dc87251fd868a27ca8fdc6570d11421e0d584eb21891e7e0db90a681ef144c0b190870a6103d60d483af043603dc0e980f501f61e6e3cc8795031503de3cf879b0f2a1dcc07b818aa3f3014c12a51db8c4e476a8fbc131043207528fac7970fb11e4e0c783730fbe1e4a8f9cc8b09e62c4a8f8c173067147be21b881d903a215a8f6c2d3212947ae277822523c947a67708e9981f63a628f3c11d05d5479689391e3a1121bfa8f0c7db0e51424e3a39092a3bf442c15d51dd878e0f1426c41f98c1e07e28edc0f1057547660db81e8a3af1a5419951d5a0ce436485651d38cde04ec7a551d18f2a1e628e7c1a102ad47362b383ce8f471e8c37f51cb841a13728e4c76910bd471612b82b7056a1ce48e251c784ae0aec8e2c211067d42b607890aca3870f3c8e0c0bb237f1e1c3ff51bd8b4a46ee3b487f6a37301c48dbc24f0b3609ca8dac2a7211d46ce07380910219465630e9194a363101431f51af808a44428d6c03b00be00a28d5c3e7087946a68449126a34f083408651a582663ab28d1c1b909fe07aa8d0c54d0ab21a228cfc03d0af209328cec84310a5466e3d087eea33315f4344519784e218ea8cac76122b1464e3ac85ff211d46460388406a31f1cd48a5518d906e2144298518b85c600a28c4c2630569429e13d90dc81930324853437583520dd28c3c1b3036a00a21bac39706e946160db90dca30714c488e8194a30302fc2f8887b8f0e21ea8bfc5fd222d45f634e873ea2f7196439f5179808e09328b8c1b722e145de01a80bea2eb09ec8a59173841a43720ebc1a90712075a8b8c27b229645be39a8380a2db06a41bac6d506e9052e38088870fd505160a58145005145ae12b833f042241c289ec8631076126a899c75b227907e606e81f9226545a6298911d0325459e19f8a68a2cb1da443a5163856a0aec310828aa2c308440d245e384fe178a8afc3b52182064a8aed059067d456e37584dea2b316fc31f51578266063a8aac5fd0abd454e06580c50051454628784dca20f1844883514f8082034a174c6e503760ba41c1514d81ca452e13d82b8914b024406d47a78f3a1e9a3d1c7a3114945260488108a28f16fc31d5145835e1b641ba514385c60ce286bc0e521ad45060b8833ea27f023c11943fd81ce110431f83fd0219424e849852ea27b08c42818536a27706e426e5139841a041a89bc3fb021944d609981d4a2670dd413a82b8a2631fbc897c8590a6144b607282b8a2570394858510781be10da881c0a901b1432611b8536a1831e5c3f750b583561b4c22c84caa163187415c50ad8c4e0ae284dc8330ff5424e3809089910e214a843c77310a101861f8840680bf017c0308216a0fb0804432503b8ad6444a068c6bd01a22e5607482b494ef187415b48b1824a197c17848af81660422456c51320f922ae1dc908691531a4488348a7877242c2296c74d0a591b1e1a786c691431454881489f80622e521eac3c507a9226e1a38a7691330eb486043d387720f4a449c51f2135222e1dc90ac910300dc864485b8ba242d2427c2992111200e1dd8802908f00dc8494277847a09da20cc3bd083114be289852e87bf0eec1ef43e587760f9219ac3b10669095611d825484a308ec12842538476094a20ac3bd08290cc61d88330865f0ec41974371875e0dc216bc23f05ad1fce1d6903a876b0eb41da43cf87720f3a1e5c3b90795118e1df846287c30eec1f043e387760f8a230c3bf08c1119e1df8466899b145426644378a3210da3d2c7f30f491fc63f987f08fcb1fcc3f247db8fe61f6a100c85b04011e8642d87a0903f216c40f47e790b6211a3cbc85b0f2d004e3f380128f871f9c3e147878fce1e1a3bfc7e70efd1f363f387cc8edf213c3b74829909e20a23c2c84f0f0921fe440887e903b220440e4835912620d23e8c8930fa120ee449883a910f228444f48439142210a3efc8a10fbd1f3e45087ce90c322a4430477391521dca420c8a9108120de4548836902f22a440b47dd91521f723e9c8a90fa521f643e8886909b21f442641b1911606c2425c88b109520964458824901f222c40747c191161f023c0c88b0f01208e44d88228f5b22643d6476391321d8a416c89910591ca6458872890cf22ac3944865915e1ca2431c8ad0e51218645387288a93218c2a4485f90c215223d6c85f0a911eae43385488f5321942a442018f5608023d2c7ad04011e663d482008ee71e9410041b18f3206c2009c77300251dbe3b780128ed71dac00947678ece004a3b1c763002544a6024912486ef0ebc1bb436f875e0dba1b9c3af06e50dd61d783748997145426544978a2e125a24cc5170931126e28b849a8877146421d44358a3210d221cc5190871104e1de8412882f0ef420b4411877a1042232c3bf08c9449e289852c8a53144c294452b8a2614aa888c3c12221) (ReplayFast.packedGroup 6 0x4c6628f851d25e54c5654887370e6208241078715262a492c0f55317823a056298ad3151522055a98acded1cba08241078d6d03d2073c5234a918e6e1cc45488712a6271e3433b530b8e6e1cc438a4a8995124c2698593091cd54c2e72e851b2626147454f4a899cba146c28e930b14da2a245488a4994924c5455f84f315854c5627384ed158d2a4628d851f15212a269858a6d1cba1cdc28d851f0412083c6f681e9063e0dfc5448a918d0212d2544c51d262a2a44544838b15854c5628d9313a6262b1c2748ab2a6271394987c4e3156d4c2e985930f05ea084c39d857d210a4c4c19e86570d154c4e6ea90511b764c4617b8deca6174c2c987cdd51bda4c3617a830305ee35b497c8dbaa6170bd439b87310412083c0f5924b0e294216104820f03d1007628e85212152107c2f9842125da35042e185531b46007473390b70532387c1dd8569210a433a984c7370e62198c3895307808e4a2a55ec14d22f12aee28d851f0a422aac55d84451579431e863813ca0c34184982c73d0e6218fa97ed1231c0d4bc620f8e34a0c3146c28f8c7b20c2147c2908e43088a318295fc48d090639ac8b3d2fb1c9d418628f8c7c9a4b15643054d23823e11e2306cd410ace34a495f8d231a4200dc97e83d10fee1da430686a9006e4bf41e887ff0efe1e3c878817f1a4a35241848b030126003403c8cf29a4b15d434386890e1a195432b8d3d1a7234940e7811505fa0502691d2bf1a82159c28d851f22ce4bc40188cf3033e098c25a8d230d524182978d2f51a72159c98292f10efe1ffc43883d10c1a11ec35492411a794c1628d8209041e14740ab81eb0e1a14128b3d2f51a7235042b3851b0a3e35248b3848107a21ffc3fb877f0ed24bc430693018d5212d297ac51f0a3a4bd297cc11d21a5459e95f82130e621cec0188cf3033e09b41318d270d9a459a95fcd411a52159c398873b25f200c401b8cf31a424afc0cf9300a5ff1b3487852f985ea35042b392f91a4e4bfc1e887f70ed2183435486af1a920c9c18e8d211a4a044c581930382fe43c297fc7310e764bf469092ff260343c419386cca5ff4bf4690851f0a3a0c9c0a38d4908e6120469c52fd891a120c6a48d3925f7195487652f99a52159c95f52f783ca141a97ac11f08e54afe17a832106460c546908d491a4a00dc246864902260f443fa87ff0ff61f143c792bea5e70f1c85952f18a3e14840bf819f19e649fc03c8d3100a6443469152ef8af245e2976c51d0a42175c20f460d8ace147c290923f1a6244343068d22a5d72de45b984e516e14ba659184e516394b9e37581c30701193632686d505ad293e28984ef0cce14b4525d1010d6929265248a4f149542363ac908ca5cb0d7419f52e3a376168a89cc20322714b8602e8252a537026494d52df8a8a119296ec463001a0f9296cc45709c24b6296dc6df09ad4b6626b84b918dd4b5e2ec8606a5ab1a842af52d38bc21092968c17f09694b3e28281b90a1d4b360dc84dea597171c964c62d0bd94b1e2c492c580a6094a961c0990b8e1052960c58700aa0f8a8fcc58923f1485e352921685030a040df837aa3f70c7c8fd42cb84a60b2c3d9c7c10f654afe43e82d7108e0e5c33b52bd876a4aa435a52bb8046035295cc49d08814ade08b864f08c94ad638692b38aea1a2a958c5c70be14abe1c58b32a55b1b1434452ab8d8a1a1a954c7f1112d309e6138c2909ce2bd2953c2d70f9a1eaa02bc23b0136015c00952a5a0b6094a951c6cd0d5e2bca950c18916054a7e2e485eca53b006401180d2a53712e420b52998b0e01542d1807708920f8a94bc5872529404e80985a2a52b18cc2d151658b0e168a3dec5a322ca17b213cc2790f7a1e149245293a15e0f42948c03107a242bc03b528f900e1ea2946c34f06ae2cfa945c57d064e0932944c5530c154a1e2a98602a50b1da486a52838aea1a0c2ac8602a50341dc0c74f67891a3d9a93fc05500f149f63578bc0a48b0dac922527b8caa439a93cc769247d49de02a818900f149be01b83d124de1fda93ac097017549ce3b485a2a4e3141426784a2a4df1da4936c62f0b4549ae41e8864a4d317243d652678c6603fc50a5265954a497e92f8bf4a4c70064892512fa25e1f62930c4b91619497e1a5834f187549764d1834d134d42762eb909c8ae315c4894525b8b0e0f7a92cc4cf2139495e05085d1082d40fe2bd903ea4ab175c301525398b20d3c5f3525196ce0d2c5a4524f8c5e17b2926c08d14e9492e2bc82a921952e9e1c48ba6a493025c05f48ab8ad222aa923c6c304e549161d98b9e84f30dac2e48278a48715bc344503d83c640f2920c70d0d0d446688c922295cf2b7c56e838b15cd48fe2c390d494f312748734a73823e0562538ca7314e2139453c523d8af600fe01f9124a47719548795239873a226291bc3af0daa218291ac7d30fd111b623684a2a4671d742de8638a2f719748bd52318d260b4c1a48330a45f1b54380468d8052442c34650c98ec24322916c2b9057609fc12d855ea4571cb439c8638a4531a440b1849aa3df08a406f91ef0a61489e85783cca44b1a440b1874d044a063c3c88797106e225424d86b907ae166c20351e58e8e4792911c69502d60cd2910c1630d22126290fc53124361f6c42e521d814e0362907c34f241d486e1a781610d260cd290cc3af0daa))) (q (q (ReplayFast.packedGroup 6 0x287422c8a1e80af39ac1928057006234541e9826d1ba9211e04c8e34902b05fc20f43c9813a016420a85470025015e07c817f083e015a0e3c11d0203011c0ac40579cd6015c32381010ad60f443fd887d0ce2071c37693151cb9071e25c86f5218e38d202bc1011cd615ac1e887fb10fa1fd43e287ff01f233bc28f85110a3a393c1e390b31b76015c97a8d6c80af19243c7856b07720c0442381130cee19d410c81ab0c9a0b5c16a84ed09960e5c0b0884510921f5c3f287a52436015c8b641019cd615ac1e887fb10fa1ffc3c787f50f8a0ee407c8cef0a3e14740808e4f078e42cc6dd823f0c920f2472e92f51ada0c0442381130cea08640e382d5102a13cc33b48158a36147c288851d0a42332c654816b244229c43ccc83b0f310f2673587fb10fa1ffc3c7856b07921bb428f851d078e42cc6dd851b25ea14246b681c5108d0f26735851f0a3a0f1c8598dbb0c9203e40bf851b260219c2080ce6b0ad60f443fd887d0fea20b407c817f0c8e1184232811502020f4c1e48671083f1aa487843d381f205fc398873b06864bfa1e4c0f90a36147465c8163044a1d1c0a1d11f224d040607c8e6b0ad60f443fd887d0c8e1fd44168465022a35b4087884d02fe040401d83c905ea054c0e2814309f504062b583d10c8e1fec43e81010793050c33b41018ad60f443fa882d0c8e119408a80f908c21fec98e810102871be46f64101909a21f42b583c909ee489433840f9883e38d40a185c701f2381c0808e5d102a393c25c847b144a2b04735864708ca003c002841703360f4a560c8151c9e040497e4a258b8e20c4419880f0ff6105c00183d2902b040472e814301f2381c28f851d078e42cc6dd92f51ada00dc244811307a61ffc3c7813d039e37b23c6c063216d0c962468481158235b2080c14301f2381c2f290610e6e1cc428d851d0a0a141c0e281011a82078c6b68711006e4afc97d83d318de393c3ff845f0f1e04f2080c51d0a36141c282814301f2381c2b4841f1c6a171c2f28099006a46041508dec81f3050c2f287370e62146c28e80f9064a040235bc7370e62146c28e83258e221412080c1011c9e03e473581430bca107c71a87370e62147472e870f08fa12e437a8cbc8203147428f847321da153c93140f9a2ce15ec33181430bca107c71a83bd064a4184677873d0e62146c2888521007e34548918d6d21ee045401783430d8a0fcc72186371c3e1254249842b00aa1e3440a880d0efe1f1c03a83e301e6040407c8543144a004c35b809f11221e623c6ce43083e38d41f98e1f0856050c961903f1a811e0e2a5928882871e0c6a08e670a3e14740a18e4f078e42cc97a847321da4bec6dd8d6d0032043c321854f1cd60c043c68e5d09164494703856b16051e36180851b0a3a46bc44085050a0e381c37681c50ad619dc3c6884682871e0c6a08e670a3614749938e6b0c8e498472e91af0a0a141c70386ed038a078c6f6856b090235b418480372626050a930d3271cd6107c71a84b908fa4982993ce67157a4bf672e841f1c6a12e4930847f08f64bf46b65261883e38d410a851b041214742908cb9192e390c21584471c3e44dc51447839cce107c71a851d0f062af472e92611c0e4bec7279325897211ec6375323865a36ea930cabd0aea107c9308e34a63f03f42158a1ea4c33974059851f0412083c28e9125224600646b681e708e607349308e4e957b1c3498a47839cce0c9473587831cba4c6c55e931d263d4c862bb9128957b4bd47278647083e38d404c83250a36147402385792222381c01a856b09020f443ff87fb0f0e21f433b86ed0a12071455e828d017d4c761828deca63702cc563c51b0412083c28e92f69103147c28e848d090a381c7279111003211ca3c1ce6b083e38d404c8e67263a220498d8d6d039a02fc3c1878b158d4c7e0d08dd4a63b00cc98d8d6c910339ac440931b883e39ac97a8e4f08fa38d4985c73725b122061468d6d1102381c2bb930a9103122c0e68881210236ec3ff93190f1e393c08a813ca6170c94025824d06c200fc87b4ac7806607342458143061237b220fcac71c9e147c28e85210842107c011855908f12b1e28e8521158e42a46a04ac78412083c0598ac703d64bb47338ac71cba4c2c830851d1bda1bec0e88b2308b22ca2985d2ed26162b1e5638d6d25da4c5498780b30e6e1cc438882ab260d46063768e67038a460298ac51b0a3a1412987c51d0a424c2605785e1084d433e32b82f0958f2b1c863d2ed1ccd2b1e56390c71512381a863c033022a0efc24190c7219d2b1e0e58dec9493292455f4aad8a3a1484556845915512b0697a8e4e9493111456043258a3a0c9428d8a4915871bb42824a4994920c9483087370e62146c28e8505153e2a6c22c8e4f21da19543884a898a3a1484210841f002e15348924a7181c2038c3b14a5f91221ae2524c51d153e292483092f5153611647274a49954e35b4192870d1cd629248d78e07091a2a6a524cded1ada08241078d4103ca072c52343258a36147472e9315158639745638a5f2612146c28e931514922a2439b8209041e37b40f581e90df60c947338a71054e0e441ce838115052b1e9848e5d0a36147498a8a49151208241078ded03d20e9c1928a6c94c315f48654a5f8a36147452f84e514c12b0e561930f158d29c628d851d14e1) (ReplayFast.packedGroup 6 0x36942668dbe89f710bc1e4801108f600d400e856707a21fd441687f70ed21fec426853d0b4a0f4c2e885c7003a1abc27d81a11bb2369c2668d9489f7007435785450972119408783d30a3a1bbc86981c509f619a45dd46ef86360c846d34011a5ea00746fc8e0f1bfe1594323847d0dde1abc6e488830022171c2e88e0b1b3615e41528771864245e2008c4b9077a4a6c408877110661ea400884649107147c29085890b0e1bce6c0910d1be91bbe70792f51bfe00742b28a1d1b5e11f425c8647077a339c288888308c211940088165144a4a6c408877110fa1ea433885830b0a161c37786f3227928962e385d11c1613346cd4a1d88fa191c1e98883905a220c33886f91bc126ee28f85211b26443471348a38a3e14746914881823a0bc2424d2f51c950f2621783c9006a00b47018d110a4b15fc01f43c99cc64bd47258647003a15947188099109214949908e030902147c28e852118da31bc62f83d108be102c1e487f490934bd4725801d0e7a1cc428f851d1cc2390431b862d190a31f422c8c728a4b08f411f8d9f1b7213362bc82a52401130e6c5910d1c3910be00e842f2246149426684c31c050f2640083bd07921052261c035003a159c97d8e4b01320ef428f851d0a42130c6368c6f18be255c1e8845d08be102c3fa83c98ec61eb402683db0791130e01a801d25f6392c04c873d0e62147c2618e6110921164317863918f921262e38567082e211e40087f5079d130e97d8e4b1092211c33180b30412083c28e85e51102130c6438327177607ac6f583a91619130e28d851f0412083c261845918f632043a386fd1146216480d81eb1615220697d8e4b0a36147429085ff137611646418c63110232124ddc51b0a3e148463d8c6118fa22062228e40908f147c28e8b7108b22dba266c5250132211c2b38035099a0f3c3ff878707ba02fc424c28d260d0f7628d851d09d60f72266c0b30999211e97d80b30e6e146c104820f0a3a37fc25c92d9190613c40f58b0c8c9700d405f85cd8f0e1ffc1e7458b8bb21812292d2fb016638b47188df908f6133628d8209041e14746378c7109ce07ac584442fa5f602cc10a8209041e14746b48d5f03ce359425c842f163a11ec6ab923d19ea358408380fd137510be6af8d6925f6359425c873725b2146c28e83dd89e2320a1e9c4b9256d0f262c090b71c3909e601e824c825f147429090a88203224443140f9844a1e940974057a07e146c104820f0a3a448c97b401d803a381c02b80f9224635b207cc01d1c0e015c07c817f0a36147c91e84b51a2a1b140c48dd4803b015c97d8e4f003a146c28f80f902fe12d43628dd508f6397495f8d6d0e6e083c9838047064e0a340ac8157023a07140f18dbb06fe35046f682f70202399c15292451b45040601a8569079e09e43ff8da30f0e4c3c42380be803b1cf410a8101003a00c468a831f84c60aea080c0570ac215a4733810106460c7c32b92ac863f0404109873b063e09841a0431f9b76015c08083232496350439b82150412083c1bf826d1a2a041407d89e113da0b4c4fb410180ae03e4109873b1baa04046dd833d26220c7c1938d6d1bda062468a83b317ca0cb41318d8c863f375407c8b9906962eaa080c05701f205fc104820f0cae0c7495a924b1cba35046f681eb03a24c34571401d80ae4bec72780f902fe00740878115022e35b46dd831f0201007600e81ad8a3a31ba097c42f0a4a1ca200ec3d10fea0f4c4408e1f00ae4bec727851b0a3a06b409784bd098a397471a8ac3003904be07c83d30a36147c0bf84b5025e10ac721412f81f20894416876500ae4bec72783bf19de144471a930f1b4608f4538812f08c614fc321864f07ca36ec1e4864b00b641ea1e4c0570a3e138427284e7196e2c6c340918505e20474842412f877e117409741ad87a21fd41e988811c3e03e402b851f0ff221dc40087650ffe4bec72783bf0a3a148464a896d02c6124c72183dd0ec60f8c04a853d0b1606b42108e34835b06b407c822500ae4bec72783bf19de144426184b9079239743d28abd0e52399c3a887470bd50f7602b92fb1c9e148428f8c950926117407c816312da08941df8cef0a2201641ee87ad0b8628743d2820110ba212426684b90b8e39748938e670e8e1c3464f44cd8dae33bc2888e35099a4c3c2928da30b9a219250ec51d0a421314978497f80ba16341f1488180ae146c28f80f902fe12d43628dd504261cec290910d07f6363419f8d151c86062402992911ada111c828932317f10f4e02b851b0a3e03e40bf84b50d8a375497d8e4f077e084c39d851d0a4232e46598c9912fe117c22e812f1c3e44341fd833f1a2a2fec1a38189179a0c9c6b6412f8a3a14841ed83d90ec61eb404a840d0b86109c71a405780ae381c1e988811cba04bc735873d0e6e1cc428d85211c8646bc733870f0c6e1bd46618c9f088a331a440c04522221ada1e9c0571c0e100402b8e0707a62a2471a43d387a6015c7038e4308560fcc70f43d588e643b400f8555216d0f4e68a8d41042a08242908e43020e04de07e8a0a825f0f0473580f90a3e14741e98d6d026e12140978e4f216643b423988811b76153c83f801907e61004733823f07aa35047218e1f1a2a38d41dd8055013210ac3b5880f25850f4e73592f51c9e11f472e93210d6d0c9628f851d0a42)) (q (ReplayFast.packedGroup 6 0x1052004d2f5264237fc00e80b3042a08246fd810b0c6603fc0f34007805a00d40038e0b0a4a3462003d2f5006a00b400e873d0e6218e4004800700560c92004cdff0a4a3432003c563006a002400180070a3e37e444185c70c5e0a7c927887310021eb420b845d08b632d20f9c57f21e9079e28f851d03cd016e0f9805b0e7a1cc431c80b3003a08541048e450216499a02dc3c90cc6004497a805b051a1cdc107873b0af248041bf866107a60a6c1488d9687a71cf410a907304b60aea1dec29b1bc1016e0089321003a0f242b292f500b637e46ff8883077a191c20582a51b3608f42e885490f76216a02dd2f5003a159439b820f0af2124c977920105ea0dfc21983d308be0f443fa87ff0ff61f143c3887d00b610c405d4433812a00fc219443181fe38fc6f38db50c8e10c2249c73d042a0a9415c445f803a159497a84811c5a34341e783fb1c7e1fd41318e190eca362421dc42b12fd10ce04c80971b3910c633b8117072e0b5a217d3210a36147420585ff0a09102e6f08663003a1cc439d92ef06421b346e483b30d5e2d9a1e4c011001a1cf439883c90c722af46f8842f262a17fc9778b5906420ecc6ee43c9801a00440f983c9085e102c55e8e3c885f0a3414d93071be1102e2059321082b2af4707440b813200742b38abd1c8e0f3c07f91c087934bd400e8e531bde0f243198e4487a7159c07d91c2879302cc10a851f0412147462983b31bb209b468c8105079107ce008800d003a1cf439885e50c720f4c2e380990ac6146c28e829f249e21e43c281f287a74bd405982150a3e082428e8e2d0c5e379462983b31b9a09b40828d07079303ec0f343258afe44920f9c0bf038a141a0f3ca2d146e116451941ad9c4644346c7419b8d26218203ace590d5e374202dc0bf2492025404c8d9d007f17641454011a636003600e842f001a35a46af80111aea35a46ab80b30412083c0f3803f1aea35a46ab8487035900fe02c84870aca00d41e887fb10fa1fd43b283bd19c6147c288851d097212fc6b283c72166353c11f8649007e1aac35687ad0b96102c432883d00ea125c24c805b07c501d628d851f0a42328c2738b1680b3147c29085890b0e352c8868d5a807f192433886f91aa5004600e80111aca12e46b080b3042a082428e852107e610046ad8cf5020e4c7a008c3c101320ef428f851d2166353c8768473047e15542a7810f003e00fc85b8cf51ab63584016842b00aa1d9c3e392c0801b10bc05982150a36082428e85210792003497a801107e6100408380591c7e3864686842b01fa286c51084e3143d016621783c9001a004402c847d1c8e02cc10a820907e6100471381071a3a10ac07e832480b310bc1e4800d2616004600e8e3d002201d402c86af1b9a03e60d090f080eb38f497a8e2d08fa33ac05982150e62146c28f82090a221cec28e85210d9a068471483f30802384c683810701fa286c4d58a2b1452289c21881630dae12f424980f880b338f497a8e2d08fa02cc10a851b0a3e082429084b5198238a40cf81071475004697a8e2d1c7a191c00e856508fa0efc0c687370e62255c3d488070efa00442bb870f1c721bd463b40119c5233ac05982150a36147c10485110a3a00fc1f98d07020e384c01680fd144e01549608495092610c403a8a2b145212f425d80f8801b0f24217801d0e6e1cc497a80110772159c01a800d00b238b471e847b0c8e0f443fa818d0f5a08f411f8d9d1b6613343878e390dea25a20c6c51f0a4216242c38d85221a384a02cc035003a159c1dc92f50a3e14442908099031a33b472c8059090e227c3fa87ff0fee1d9482d88010efe1da420b8415097e066c70c910d258e36220cdc58700aa10cc0f983e4831b00d423d929b03360f4202cc01d0ace4bd472c8d0d090e0fec1e88e190fea20041e98414801b0f242178011006a00742b392f50a36144428e85210a8a00346768e2d1cb2026424383d10fea1fec43e818d1a1a067c1fd8e190876016402d8e3f0856318c6328a99098213942938773209a1e440c9443ba5ea0fec70c87651c5a200c1e9c42b1c7d063697a80fb031907ce2d280790d561ab49359220831b121c01a856707a21ffc3c380b903a237a2006c5450a7a0f242178011006a00742b3851f0a4211ec1e887f5105a0f4c71e818d1a0e07cc232800d07be3614886840687bf4a943fa41f3806a159c23d83d10fea416c3b2853d0a3e14840f992c11c2644349628d8483e733ac23d8511143a184c25e86d7006a159c23d83d10ff621f43ff87870fea20b43b2854509ca19c435586ad10c22194428881f03e610ec22f8495102107ce0f980e107be14c222fc81f0402149c21b418d885e0f4c71e8ceb0792004401a801d0ace11ec1e887fb10fa1fd441687650a8e151429e83b90a2213ec36b84bd07f6384c0c686131022117c249849514e2287427286710d5a219410085271c51287628d8c709023151429e92dc87bf00d42738810831b0fec709819f00e233ac28d85110a420f7c1f1849500b238a46328a990a4e47440c644fb806a159c23d83d10ff621f43ff87870fea20b428e8521256e11946d9800f021e318c0cf803b0a36147427d86af1b9a0c5c714815319060714408c447017113ee33886f91bc90f4e1e4842f002200d400e856708f60f443fa882d0b8e17441e984fb1cda) (ReplayFast.packedGroup 6 0x126c41f87a510761fdc3b48583098a131c0c6886325da1ab4006862b0b51027628f8521020d026e018853907a21fd42a08543009e1d8c04d809d031a4c3c6cb40598b0e162426080f900b21b1425f88830062061c2c285390a7e146c28f851125f612d425e817f090604541e884fb8fea1ffc416878f0efe13362318465027a06ac03e8079043601440278799093513062cd80750b0e162422f8071025243dc0c485870b1213044dd84bf110600c40c385390a82150c28d851d0a424bec87884bd0d52120c08a83d115662aa455887f50ffe1fdc538878f0efe1da409e80790b5206ac27380510ea222b225fc5870b1212fc22f84c1137615ec87a44c180b6166c1838074897f12541f9805b05ea161c2c484bf13761b142bd86890cae36c417e8de2897f016c2c383091bc5016e25f88830b0e162402d83f304c2360a25fc5870b12125425f848d090626ec97d84bc897f161c2c4805b0a7216041308d83216e0fec449804d092e040c94841878a3e1484674910d19c9060e3fc88770bd5041e6d8910d1af1016e2c4858708be14e408393190306125c0c384950252062487b84bd097e220c02d831d14dd016e1f9805a897f045424192a0897b147c2908d89221a386224ac59b00e9061e2cd80750e621cec2cd86cd0306146c28f812921ee12d20c1c107263216242c3845f0a7214fc1fd8e19092a016425e84bf030626ec35784012226220a0c1c1070b0e125402c858908be100444193190b0e0fec70c84bf097a045467485850a7214fc2a085430a220f4458187f50ffe061c0c1882d0f1e11942318141093606ac41f87a514e20c742908bc4897f161c2c48483090a220c91e89ba897b00dc2008882820f16242c3845f092a016425f8d8304c616242c3845f092a016424b8189097a12fc39b8731041e1cec2cd90f10d9a016c537868104820dfc6f18ab714b60e54543405b8b0e4bec70c8589092e1cf410a87310412166c2418883009640fc8888e151a62041c006863700b512fe2c485390b02147c28e8521221a42dc1fd8d7919ee0fcc00f81130312220c581848308e6362225ec09321ed12ee85b804d00f1125e28f85211a06443467b44958b361056094841489271b3425a445f8a3e14846e5910d1af5116e82d8774877b15642a7860a847f1cf410a82ba81f31b1407c4075882a007403a83bd08b6117c6b8903f1aae159c97d8d650afa0164021873d0e6e1cc4107851d0a4242a46af85c7047e09341518d530c720e043178c3918320e145df423f877e0bd418e83231a9e354411f864f022e1eac3d487cd0ffa0b54445832d19ea098c6a5445fa07e355c2b392fb1aca0efc2be805924960aa4386831d0c12182c6a786290b8608fc32791c90b45116e20a83bd08b6117c6b8924b06c20d8c878445f8bca1adc03a445b803a10541de80750e621cec3668d751aa21abc22d8d711aea1cdc3988d530e221bdc649445b9aea3544357851b0a3a492c17a83292632359432385050aca01643768673235e22149428d5688674434139441580ea0ef40f1851b0a3a141a1dec0071a420f241de440b833e43c21decd27077a351400e873d0e6218e431792f51a72147c28e8c53076634a21dec60d264234b20d6c23d0ac649a203ac7370e6201d438a81ad00ea0ef420583270d0e4c1c19384b30e7a0854104820f02ae0ae415181ea8817102c7368e630df637c2205c40b0dea1be46f7440b9cc21bdc6f543bd835a01d4003801d0e7a1cdc398820f0c72102c20a83bd1a7a3984151862f1bd6367c1c08c5b18560ecc1c2836b0dde2f6a20ac73d042a147466d862f1a8a0a8c15c43bd882a18bc6a2812f25ea0ef2218c351085f063c20bd0c10769102e39e87310c72011c00e873b25160f24366840b0c5e39b46ec86af17260b0462e440b8816105628d851d21a1102e7308e631ba618bc3578ce087931cf410a826105750ef671c84b91ca506b66b480751ae2007439e87370e62146c28e87150c7218bc8684075800e1cdc104820f0a3a01d46908d69008642741548d5f035a3b0c6a7837f03d2354c06c92fb014e35946a684b906d60a3c5a841ad800e01d46ba8d210552492c0218d690e6e082410781e91aa603640538d4d07020f241de8d4e80eb1cdc398840b035a1c4c03a801d0e621cec9768d351bca38f492586f906421b346e686af192506b6193924b0c1a448c69640758e6e1cc4389840b0a3a01d49258d291a924bd437c8d390972321a03ac01d0e6e1cc4104820f0e760c6c190837f0d9a01d469481eb1a92349c35790e280eb1cc439d83210d9a1cdc389840b0af2007428d851d055206b430592eb0ab2176445180751be20a3c6d240758a3a121c63a86af00ea371425c86f9190d102e00e87370e62083c39d8d3d1bd6492c154832706360c843898e6306fe1b346e986af18362ddc1ca8c9287a747242d041ad8af20aa430585d9235e06b21e4cd75003a1cdc3988209041e1cec18a81e91aa60e049518d50877b1cdc398851b0412083c28e86f906d607a43898c26835b083c39b8381003a1cc439d8d9b1c0634b46f0924b064e0c6c1908e0f0d9a1c4c6d78dc90df20dac3578c2c80b718b407e81e6800f001c987873d042a0ae2008c66d198d003628f85210b12161c0d64009823a054a003c00d0022016c01a800726420ef40049321085e)))) (q (q (q (ReplayFast.packedGroup 6 0x88c0c743e589ce449a1eac8e30abd079e425883083af075c0f38bab02622a3a0f3c13b026629aa0ebca4515be04e457d41a38bc202bc2808424831b187c2af418781be11243088438830b029c145418191424674295413f843a075a09ec74d242503e62158c66813b1d34112918d2441004e97d8013042a146c10485210b3601d4094809d01f248f413090f7260a04f409f8d0d1a12043431981e71936111c65f413f8b3601d40c48dd11b9e0854104810d0c66040c0f3413d842a082455a810d151e0b144d540f98b3601d404e80f925f6004c02c8dff022a098c67f802f04c237240c492770ef61e2c09f83031bc104b69748b1e81f304f409680f90ace004c2cd8075013a00dc08a818107a21ffc3c7826319f633cc1818186830300c402c8567013a4a4c93b413d81f201642b380130b36060403a8263013a00dc67983d10ffe1fdc3bf876902790606009859b000e02740c0818504c633e20c3c1cb0281061600685670b36001c01983d10fee1da42d286a9025201c487b90f083030984009413d801a1694354930324fd04b607c80590ace4bec3318013001a166c69c8007006602741e887f50ffe1fdc3b2877f0ed204b42d285a30e96098c686805524fe0f949109213106e2232096c59b000e00cc02c8567013a0f443ff877f002600cc93b813c81f3016407c8495006e027497d8013025a04f61318d0c825b159c1e887f70ed21ffc3bf87f50eca4a6471f40f9825a01642b380130b3601d404e8037022a0f443ff878f0efe04f417a813f02fe166c03a80370ace02741e887f70ed2003407c413d84c2098c9258d1924ee3762096c567001a166c03a809d24dd004e2cd8075013a06040098d810ace06346c9813d0c86107c58182f5025a1aa48cc412d802636042b3809d00b2166c09683d124f21fda09ec09d00b2004c6c0859b025a159c1e887f70ed2060409e83d5160504f604e80131b02166c096856707a21fd44168181030a362423287ff0f1e146c28e841f027a07140d181870a12362a20fc09d00b2004c6c0859b025a159c1e887f70ed20f560bf90f10d5248fa0c3c6ed013a004c6c0859b025a159c1e887f5105a06040c28d8908ca06346c987f910ee068c6c581870e1a36146be8d8f074a4ac20d1c09d0a36139c638418d813a004c6c0859b025a159c1e887fb10fa06146c481810c8e063458188150ce906361848d7c830f01641dd800d261e4bb46bb81ad1b1d025625c92df2535004e0c28d890302027409480590a3a148404a923d19ee361c0178a891b0a10ac0098c970ac612e46c78d8b235e2b1a009c0550776003428f851d0a4210ac4b68c95192e4b0422e88090f8e004c207885e812b06146c4809d00b20eec00685211b2615943238d8715123614215896d080233dc04a92c10b864a3a04ac02f00b201540c28d890c8e15940c0809d0776003428e852112da4b0464b88090f8e004c42f8095081e109c6c24185813a04a402c82130a3e1cec28e85210b360f1c22b90b3068206146c084011b0e4bec876847300b615640118343084e36142158c9517f21a540b591190931061628f851d078e42cc6bc8181013a146c2cd8567025a4bec8768d930c860c048898b030d524b420c0c51f0a3a04540898d8925e635e2096c03700e9041e28d851f0d8a068c25a409d813a166c083812d030212341308d92830309846c0412d825206040968d80830304a42468d93025b098c02d4107825a027402c92fb1bfe36242b3803704c2098c6e881291a1a43dc083412d813a0164241847f090a36047078e0304c609840968563157a382a096ccff005e04a487b8dc9020f43c40c486a921bd027687a854f21da15ec04e85770d6d03e620f85a4813b027473184851c950276245847f1cb1026e017927680b71cc428d851f0e7643dc249405980b2159c04e804b0ac2449202cc59b00b2016c04d80751b0604a424b87310a36147c39d851d1c2a4c14130845f21ee062425a8abb0d9a4bec25e845914922ab204dc1f3013a0ee402c8497113e1fdc3b4800d0a36147c04d81070969026e02c805b1b06166c03a812904c243da02dc59b00ea04a402c8497013612f41df805b137615f407c8181002a012c85b809d0aaa227c3fb8769025a43c4344832321ed06062cd807500b626ec2be80f9013612f41df8059092e00bc0949125013a227c3ff87f70efe1da409690f102fe43dc19186890aaa12ea096c00d020f1aa486a40f9813612f424180f880b7026c25e859b00ea121404d805b0979026e28f851d07a9016e1e1805b0b3601d404d8059092e00bc0c38511077e041c35486ab21e205fc1f9809d09f6227a083c059092e00342d2886f0ffa227c07cc3f3013b147c29086f281370454089809b097a197c04e405987f6016204dc51f0a3a043c08a84790979016e28f851d0c8e192425e90b3013900362c085890b0e003424b878d0b12161c006849700b3098c6c1400d8b3601d42c3858900b226ec25f88830062016c0c385850a7214fc288848d06020f443fa87ff105a1e3c3bf809d263212f40068115099900362c4858700b226ec02d8301013a4c6425e84bf110600c429c848d07a21fd4416853f025a11940c285870b1212fc44180591376016c184848d025a026c0c381810a22161429f80310a720f443fa882d0602027498c84bd08c6) (ReplayFast.packedGroup 6 0x41f242fc74d044a14c242dd2371119201e3db88072121215e90d92350769212e1a68a52907f0ed452f87ec906f029c15a4831a23e14c240aca55058a267a408c5890b45200e11583a68fe741a40a947ab8fe6270a3c7c9cf058a2d723c6c211020919967b290970a490e9e3aa91310a490b8e5b38177858a2752026c04d02ee0e9c3328293053a1cbc39a87390afa15cc38886cd20063eb47bd82af05c61e3415f824910211e3612487aa85c70a741714665809a05dc1d386648f1705ec12b833e8ce7095c2a146658e5e1cd439c857d0ae61c44366866516ca2e445c7867307661bdc7ee46738afa19ca332c57d0e721cbc2b986cd0aa21cd4332878b16d209241d982c5167a179c7ee89d707360c2417f8adb1e2e3e3c657811d055e0a1403f84ba8f171cbc2be87390ae61b3433286f71fba0ecc5ac46658ae63eb43328b69172609241a98b3c8ccb15f49048b590492199459a43a78afa0e9a379c13915a51bbe07281048d571aac4e540c18d261ae205ec0c1000602f231ac0310c691aae1628b58874f15fc2b9826104da0e9c14e8fe91ec23a540298031053a15847fa81030c6b01dc857888a874f1cd43978711049209b41d386ab0c6a1bdc59e8b69058a0e6c4eb83d315b518d6318857320610f7e8808530874f15cc801878d0ae60b8e3188ff482ef01340bb857d05c61cbc39a87110aa21cf42b990391fb60c141d9824916661bcc5d9829b051e0b0c1ca83ab1df23e1c4ee8b9f15be029c157822f056206dc25d821706fe048403f42e3809a0b8c0bb433781ca0ad2171c7350e5e1c442b9826d049240e419b828f0de63e1c16082c305620e9c5d98a09074a0b8c58243a787560e9c56f82e313b90cde2b9826d049209842a787350e7a1aac2f383df058a1e3c1588635167a275c1cd830905fe2b6c7a68fa1036e08bc54a8337042d18d61ce83a313860b8c56543df96d22ccc18482ff0cd23d347d08b6706be2a52125c85710fe18d20bbc573200101362be83df009a1bbc39a872f0e22166c39c872f0d9a0a4c14e829f0c5e15842bf824b04921e2c0bb82bf1006204625d881106a60d4451f808d159120465e089e506ae4932401c263055e3a147bf8f770d5e16a443787fd098d05de2a8854d18b22ebc3d5835506923b847bf8a9317ce029c0c290a302ee462a3c5c57f05260a7431785611f463dbc157878b1ead1f363348c8e8f57316c62c8669175d1bbe2be862f0e5e2d942cd87350e721c443668b91171e1aac31786738cca092459d46658cd20d4c7d843df8afa0f7c026859b0e721cbc36687350e22199414782490de60b041618673055e12ec37783a701222822377c09113b919ce7ba8f89060a49f2332c59b0e721cbc36685510a9e1cd48028faf0d5e092c1248bc105f60c1c7ca8f29023a2204177817721dd0f7e026872f0b361ce42be86cd04920f7c35586331f9a40cc1d983051665179e3e685e7073a0e145ab45e796960e445b443dfa00a3ebc3578b6717820d441a28a651692095c8a043d381ca0b8e117810c809b1bbc332857f0afa0984136824b04921cd43978711053a19cc149829d053e18bc2b08c9112c2258c5df83df0bce013417183d28ccb18bc5ba43d39fda3d6c33286690b120f4a377c57d0f561cd439787110686098413682490afe1bbc37986330586404475087a91ed11bbe2bf86ee8f77029c06a478d97221e345c247ab8e6a1cbc2bf857d04c209b412582490e221eec35586331ed21eac40147f3858a2cca3d5c56120663a8480880530f563bbc08480fb13ae270c33792908f571eac3f948038e6a1cbc388854f0f9a40cc17f83091f3a22047a047f3870232bc0df80d88f9b2cf49578b308f771cd4397857d0e2209b42bf83430ac23fac83790051d2e014c7fb863302062e443c692908f57029c06a80f30f5300c43ccc053258e1e4622d80768f1f0e0410682b4894308bc0f242e38c6615843c5404d8c6615442a685610a961ce47ad8e831ea6040c2638031014e06143fa87ff0fee1d943bf87690c4e4a6403b807d0b523d74026817f0d520fc4014836709420b8c1a0478b8b121e2a3c6c66f0cce2cec1b18b8e8f17168c434886f20b61ff483283ce8f0b1f1416b43df9daa3adc1ef8e728de71bcc1d383a1175d1bce5ed839918b51bbe7f5906f07be3a5a36bd2e3079d1aae39a872f0afa092438886aa87bf16241ef46ab8d562e42363d05b258d1ade18a837e8d5b08bc08246ab96760e745b2467590c2223435a43df898e014c1ef46738ac23fdc2bf826104da3f8c7af8e910b12222c8dd85a08ce31cd4157837c8c572e74916461f844a460a306c39d193903de11280f68303138c0c045d18e86293a2e5c563259116862b1926c8b1f111c8f745858e8e47aa2c1c4f523a5118e2c7846287cb087c1f245818ace446a2bdc03507a115262b492b08a8f158c965454589d642d2296c5130a59117e3a686c682ef05dc22f454382e24b92236c69d08d9150611890948a7f08c48d145278772227a11ec23d10b514963aa87f289f7147482b44cd8406083408544c78ace222a262c4cf08491306834815a897f138c7b244bd8d260cca25dc57304e5125e13d92e6892b029c05182b8892714bc40e843888f306e426d44638ba615b42af406780ce085a22fc25d067d11762c48252884f14840738216883f)) (q (ReplayFast.packedGroup 6 0x1a4c44280c1097a02749098ce5093621842cf89570226191c3da887d0f96193433b40e18c1e189c1588491074e039421a875101220384222810d168608bc0b085cf95a233ac5bd4435a51a4942070c225158221543eb860f0c4e0ac424883a70122039407087510c42189402687350e7210d45b3891b169233cc4018161106204a43568bc10b9e0cdc338824705c20a14194837f02f2195410191370945173e12785cf065e2d54168838b0c8a0ca2356c139170d10d61128ac110aa22443078627056212441d3809101e603843a882c716822b0c8db8b50874f0b8c4e2834f086904ae418805310aa00bc44880770d72038e4b4877481c3189c54a860f0c4e0ac42488343086a03cc11287511582215444880e11702038c5a140e18c1e189c1588491068610d4026809104c20cdc1128ac110a20394079817f06ce1d4428986210c4a1cd40958b671232245c5a48cf3075a0e9c0b0883122d200bc33882e106fe069c0db877301c22b62338caf3030a1ab2095c60f0c4e0ac42488343086a08945608855112203cc3a88b4101c705845e28ac30f320302070c0e301c204aa163c17f0ea20b1c59f8aad0f7e2f1436380c08c8b19f45c945cf85c219c221ac2250ea2144c17189cd138a1a4c37d8445076205845608ac310622154428823b100e014c0178891102e21840c3843500ee030435a86450b9e22dc3ba859f0b3a1eb2158c257009a1ce44e391c514960cec83a82b115aa1e3c04890cb02092b5616e82d9173a00948b1478f85c605fc631878e938f095c31086250c4e013439a8343138e1e3c0728091066e2b54222810d021233bc1018ce903092b561ac83430ea22b54683c09107a52b561128ad502c61bcc4184ad596be2b545588b388f1f08943a886210c4a189c026860f05c627342228ac110aa22443c783ad058a200c66d89d10edb190c672876c8f1f0894560885511221d445af8ce50f1d271e1ac834304ae18843128627009a1ce40bd8341138e0244681d0cb021133de1e3865f0abd271e11289cd0f5611145608851102e33dc4e48cdb10060b941c289c699ef0b140c3890707ae157c32f9216949308949089169106200bc03b804f00aa014c5244cf59586483c8dc80c091ab23542af4cf39236157a677c90b0abd244e489855e99c31a540b587350e7220ec3eb8ce099db039489f477b85ba428a3b6cc2710aa2244428851302c61a44671921310621ae4430877b0aca1bc4184876c99d70894099911f203533a6172837e99cf181c3884ce582c6027490984851061132e36c81af09952df611287510c6611145c0907916f9338e1128c2710aa20ec3ca869102c6126c905818f07b600bc03b4ce18932475c22b82d10cc1336e45c855e998f0e2c36a86670dfd330e649866d178533068fa8332997b137c10584a28a5704e411281610a5532de3378bc0996b0e844014c9f8daa0dc264ec3a106ae226264dd1a9245d325e1ce866498c7318c1ab835314a1318e52a8355166528861eb8a2098bb1fb41da4585844a174433387210b0930b6280913a98574a0435a4c278e9a14c25fdc45709452fe65b984a516dd14ae88f852a809b18740264bdb82f60d02590c16b09312b965ed8b2115c92f6e0988133179d2c8609c8b208de72f6c3798aca97b704c40998b368f331e644184bc981f6074a512ceed0d5e3bc2403c80714492f160b0874b241e48543198797112a03025ccc3b10d2a47849114b69935a0afc5494b6586ae0d2c6014193a116064a5abc4f307461992125c22504952d461a680c096970b64872477784160d023b3c161097904ae09580770eee1d9a59ec4dd09ae06f4870404d8af2013258fc7350e5e0e7c389850313792c764f882bf17cd2c6e1cc880295b731645498c5515a71d345614ac7a182107a561c225243d2b063a8853095771d442944ab789fa1372559d12f24452ab65b18a55044a2ab2558c39b10052ab652a8b63167e2d6c5b38751088a487a554c5030e250e961d28b0082fb41a40be424b8ea2092c2984a95888a2daa524c53110aa21443eb8817087229245c04417844604c41cd841703212a3e091821695130d441a58b2e8df7111490746f78df61bdc7ec4a87838606ec23b4a6f8efa01da52fc19320ee1ad252dc869149f416c5124a4b82f60cfa524d21b168528ee16289ca939b2d6c16289cc944f1cd43978714944b16349704a21903e10e24e2cb3f058a271222dc45b258d07c610e83a311310656098818a832306540f88190943f04ec88241d583ee075250ed10d21560ad250dcbc913ca111c5eb49d793d20d244ee49c385820b0c50049bb91c625fe16082c3140d25b60dd807e92d3416c22e4963a0a63f343178fca92c3088c8af495780ba1172471ca3f057e3162456c1c30705228e857807c906f03543d7c0e9106d168e2c492c70f5e168a42bc74f0446215a44fca15103b0afc622844718a906c63348a4b0a6100463348010826b1a4c2e84111853e3ad204fc2bf18aa311462c822901be111c3a68439103a14c2039c6690e86037c28c82210d6a22544468797103e080491b8861031e064c21b8111013e1b4c098813500e606c43b54893975e0afc4f24885844a1a4c0b0874d0a6221543ca87d7112222123ccc02f0f31221625e818f06021ad2441c1390cda0c4a43fc7430cd21ad2431c69302c2) (ReplayFast.packedGroup 6 0xf6c47183db07b20d0c09585230c3a189c070804d06ce2c7404f8a05113e187465a8a41081f19f434a409f8e9a148c30e86270c1e0afc114881d15b6309c42a878f013d0f6e070897f0ea2038416182c107b20d0c09586270c1e269c4f488bf13fe230411281610df61114613921f1062014c42a8851005e1f5c264881700ee12f440384390eea044c53843d98c3a03844dd873902560b7412b83430c3a189c070860f013a2da4188c61d01c2224c29186270622281444f8b1a862308943a685230c3a189c070860f0e720afc04f881d07ae309c42a8891083e31446728c4a813b1d3432182c10586269c45f89ff13ba23041128445184e2154428883b0fa2224440b831114061a440b1809d19c633941ec431182f628041a0866d02720b4418843d98936484c9058831022a1dd41ec83db0cd600bc4168a710f5a1d8c232840f086d04ae30e80e1009a2e7448c89170256236c160834d1275236e46d834f125904ae483812b122f01345ce861d122e0382095c919009a2e74079861d0c4e03844b2874d0582253c46d892d088a0894613869302c21bec0958ac2923301344838b9d0036039439c825712320cec56a824c9233006c02683590499245e4a982c11335241e0268b9d01c21874461c8c312a20afc46948c385820b0c4614797897a1f643e988590f2e2234296818f09161ad245bc21d07360ed244bc14703491dee1ad877a8a6308a42238530910b13bc64b487d843a0e8c44c92a90ce1075610c81d50769216e1da813302c22b1a40ac13304460e8c27a889903ab1fb43f787950f4207523e5c1610d2630aa3dfc35117811ed63da8acb07122cc23dac39b070a2b323ccc85b24251db639a873905ca1db41a0478b844a309c880878a8f1f1324403478b8e9a33d23c2c1a9071e43123b6c20b0705174611285d08de704cc61541538082054a302c5d30c091bc60db82d906fd1a5639a872f0d2907560ea818e8d8f48dc36a83970d5b227437f46ab834e137a34ac7110c47174c303418d8c46063233dc2e106fd19c63a186670d69038630e80e116e9107e0bd841f242d179e1a882c68b9f338462e40e181c2229435542c784460b1a16ec35905b913264488ce10cc6484a217c1390cda30aa20fc65f068101be12c806e85c70d1455842dd84ae0b72163c131073610ba158c25706820cdc172818481c303845b94233808205520e7c09104ae05ec19b834105ca061408440e1809a03840e782c705c608cc20f84b30c42189446a8a5d0b8202443228a510922294c1a2822b1582215442e87f105623382248c25706be09ca20fc4b314a90b8e2598814858f12ac0e742b18cf248e453341cf81c2073c16382b1046703943138445012208cc52c42b18e72183c3978735009a189c31286210c3a0b8c5ac82b104562b0442a88510ea21874310804d16ee22441d685130e6a1cbc3078693069a218440186b50cc61bc46708ce717190ac65ac87390c1e1cbc39a804d0c4e1894310861d05c608ac560885511220b1c3a882b116810e9e33e836d8e6a1cbc38842b18e7219cc12b8a6514ba1a44158834318c60b7616e833a85631ce43398a6504ae024440186b90b360ac413942e38ea2144c6778cf311aa157c2228673120e243c48283ad04560d3434a8ac11006181c42a88511122218435a86630de21c4448e42c78c421894313804d0e720b8c4e68815074e19cc4e28693088a1d4416382c504560d344e88ac110aa224467086630d690b1e1d884450ea2144c39a860f13922d7c11480df0b1e05ac560840910aa214441d88610ee612640d384c908ae137c5b041cf81c2189c0e78445095a29620e7c0e1039e013439c8751095a2954532822b158221544288891058e0d0c1a6878b14a50b1e1d68621095a2994289861d0e6a1cbc3078803058e294c34988610d6a198c3788ce714cd0b1e39c84ad04ae292c158c3591a0e29441cd8a42839f12b440a40e181c2073c1b692110ea2189c026849101ca0ac4222809116b62d0c086834b045e173a158c2250ea22b0442a87d70f2a1704048841f173a19141588a89167e0d1c59942b1a422089439a88310562200c2f382c719c22ce409c8b828c8b1cbc39c83630cf61b322f3cb2f02722d12158c2b1167d107e9088907121e24141a58803083e488c8eb824f05fa09cc1b189028923073c90886210c4a01343978739138a17041d3849106860d1c366867b0f55124602686250c420e9c1128627139a111456088550fae1d4441882b1058a200c4e88ce123ae19ec17e87aa85632d7c670867b05610e9e66d82c5120e157a1b6c4ab01c10b1e32b86790bce410c37942b1966604e45ae41cf809a1ce412b835f06760cfc1088ad50b8209e413940e1844a1d4431382b1086a038490882c70c6611145be8b5b139a2e045a1807101ca03040868895112e08bc42c87970fe22b447b2818f039e1492163c0e10562484421a82250ea2144c31086250c4e01343078ac11062215442887d7058e2d9c5c58b4919e60eb416288030d2a475c3218a490d5a2184089836d0f0a1dd2163c0e1044a2b0442a8891056248443a8843522d218843128627009a183c1d380f314920b1c3ba83ad1006416c2488ac3258e0302248c225120a2d0c5a3876d0abd0e9e1128ac110aa22443eb883b10a21d4421a88310a2627141d383b11586))) (q (q (ReplayFast.packedGroup 6 0x222c01888a293ff00dc246903a824b197c09249b393fe2bfa008cced048226cc0084435886a29524ffcc0b07262d8a4f9c4e718dd27661238028909710d44258a648f970d3c3e549d787120e7c5a649d1872630124e6cf4509023cc24e3c2410492181a4e2c34d06ae29f24ddc693066126ce2e0872f0e720d8c4d749ad935a2bc41c38ad6935f1a0436649ad873e0e245a9496d8ea625824b4c11f0cc1255e13d8cae92a747cc87f8cc88fcb06f48a841b18e9a06c21efc74d07be04f23edc0ff1da51ca61d7869306920b4c39487db0fca254625e894f83ee0dca496c66709de479248ec3911809246e53d8ecd01f63a2a48cca0907522772039c3550d22058c039425580ba095248bc4f52269241e1c78391160923d61cd8385136523ce27f913a83b304c40ec42b1856230f2446c223043226d243fc88d10fd238e2e9860291b743746064477a53a054a092c12508ed1c3e27e870e9187230c46d8a0706aa269a46dc35106a626ba461cbc113ba0d5c4d048c19182275c50348c191820d4c1a689d8918347f45e048bf829a43a244fc44b1871225e44b925d06ae0d3c4f44897940e26bc1a589f2912b19a43368a309127224c1ce83a31361224e4e0839b13cd20fe1018536903b1d3c3a58a048d5708741cd86aa88bf18cc22f48178e6a1ce465e48159f9e3c4c1848fa68f6313cc64d47ad8aea180a3ccc1bf12d91e3e3a983b48f1b1d3c1da478b823e0552197c161065d1dce2c983f08df73fdc3178ff48da31b44319862f1d411b4674f86311d511ae607387188d571d3c41f469594fe0d34549466b96ca494a07cc63101f1041611780cd02091936102878c8bb73ec478783011f15173e5358a4507522a5a2cfc7cf0fd516761c2839b073a2bd2163c163058d07661cd88b7233607622c2c4ed190514c62b4863483a708741cd88b72336074a264c5db0845126e05280a3042d119616991d68873101c25683f0874f004425880e10c3a0e9c21c82bf0582285221cc0e1074e10e416189fc88731ce4008861d01c20e9c33986270e6a183c62c8c55163a2814622874d0a260ec4349822901be14c42c7885510a2102441d84ad18a205ac24c877308ae1aac629442f82da225c01443a799da0042125c6910d8d073e10191a6813f2b7c3368afa813b0d5c40a401181c2187404e801104962a4c56282bf114a26b2008c09f114a027c008824b013a18740268cdd18aa1d3c111861d132a2e743108739197e188c1d38c01039e0b74669811117ad0e9e1ab874f04461a4c0b0842f074e2f5a04fc0110496027430e80e111c610e439c80e10c3a01344618b9d013e119415f82230e9e28b42528a330222224c16e867d163a2c7c2e744658c3a30e221ccc55057e28e2008c439114a10e4026861d0496038439c88e311862e7404f8011057e29041118c9d0fda2244516874f0cce484c2528a32813f0d5404f82dd11250046313861d0496311428c8c5b009a03844618b9d11c610e439a860f0e72312c0088465094a3142232c667140a08843a186910222224c16e8465013e1e64606411182c61a441aa842e802318741258c4b18b6013407088c3173a238c39c8b010022224c16e809f02222f9a21cc24b013a187431080e1009a1ce466e899519be31543a18b9d07420afc1ab822314720ed43f688910e8632fc333867124261a4c66981cf1801107e30e8622881f4a0435c42b189da30d2125c0e1013a0b0412588a5186d092e07082c302570b044fe41118e8604aa008c04d0c0a0bd40708ae502ae00443438f5121960442095c2190266199c3e540c18432455a04fc34f06ae2f9a04ec61d0c42038439c812b013a0394060824b15922a4c048809f021a29fc117834d149a0e7c33284f11569092e060809d01ca04ac30e86210e72092c62c875501220ac46018b6502c204341178b2d19d63312125c09d0122092c060812b0c3a1ce416e840f069e2d945f3440f8e72092c09582dd01820274072861d01c201340868109045e30e43118bf3083e093c1578261081e215a20fc7af048e0362207c29d051e3dd2188cf7d1d79092e04e8091013a013468140c181c20b0461d80e101820b0454640c186221d4407082c1013a0394313824b0c6611145f18091069e03040868895045e216457c901b187d092e188824b01c20b041edc34f17c1092e04e80e105820c44095861d009a0f6c20782f501221d4407082c101ca190c30e8621009a1cd4307860504960a74147841f087208bc08280c308ca06148b182611ee911961709042883f0eac20f424b85ea0b043078c3d044a309c42a87d710a21d4416085130bd216141258be507621a4c0b08bc5243e12f44308831258e044c3d8864c88730894613885511221f5c42887510a262ba447a88f3160a0ec43498161018212f44309237106216742cf81130da24a9a20fcbeb02c233ac62643db86ce1e2c5f04311813a04ac31087390563024404fc0e5021a042410282b0813b1874070809d11c6027430e80e116d20c4404e809f0a46187431380e1163a0d3c44f878a86230274095861d01c22da430e80e10e720b7412b889306aa0c4204ec0e112fe038416182c1134e027407082c30582027c31389ff13d211141ecc34f0f15027607082c30582269c07082c3058204ac313860f0e72095c16e809d06aa277204fc61d01c2) (ReplayFast.packedGroup 6 0x34ac2b984f71c120014289851901fe113c4108801160637dc4158787105a1d940f3854d0a2a145c7028b1d1be60fec67e884f005a366405784c51bfa191c233800f01760a861508dde83cf13dc0f385731c09203e14680d683cf13dc0f380048ac3144c41984a518e1079e2a78e0103ce15e470441e78a32144c31681e7089a37f441088270eca213458e8b311be6122c53c8d5489ef00142b084f7101e15e45a280371692121c1e587f5168620b42304b498a9e158472f8d67159a208441187650fee2c741e58e1b090229e47244b458af2158459983cf16871fd43fb876510462c745668e5f1ca23884243849d10652b3628c85130c5a1132419c51718d9203e27b80050a9e158428c8513101e00d459983cf0fea1fdc3b2880110462c742dc844d0c5a15e47288e211c6e133c24e8470901f00142b0880f0902118441987fb0795203e2bc800509ee2d1427085190a2e144c4078b1d1686123484087f7104611343168e511c421274636480f8a9a158428c85150a2620143b28825101e1fd422683cf0c5a000c2098acc9687153c28c8513168611343168e511ade29e47104b438a9e15342b085190a2a208441188010fee131c1e7800308262d0c5a48e2b14f238425a4c54d24b2385c5a3c3fb1a152d162a785610a32144c2bc8d430c5a113441088230eca1fdc59dcb1d21020f2c2408b3a963f03cc31984528b73146428a8b1e89ef00142dc857309ed2d0e6ae92591ac52cee69b8d1f14f234ba27bc5611a262cec72d8487020613da59dc56100622ccc726854f166e43cc6b5848d167d2cde28c85150a26133c719888b0fea1fdc40088231606104c227844d1cca026405080f30c5234fc6d082a701ae140430445b9800a158459b85b9007a2cec24684811ad639340cf811f0492056259dc5190a262cec1e54b3f8a2a145c2898cb1094a32e259dc7f710462ce6318844c966314542898b30966712045994b378ae615e47324b3387a2426c2304acd9cbe350c71b92591ca1118628a85170c8e118227bc5190a26113c56683ca884f191c2a885150a2e119c08781151aaa01040f1802901a605540b7819d084d079e28a85170c8e11f427b81e708c113de28a85130dea11f427b4b318dea13da597c487091a386c6ac8b05833e28ca04dc0fd15f90016002809a9607146428a85c70821026e581809b1cd100165818e6910421d9458e8e25000a0fcc7064b03960a346c28c8513160620144128103089d2c0e5828d1b000a383428c851716052c160028e0d160a100c7344b05960a20843b280051c1a2c741fb8e24963b146428b925a960b026c2028e688137144c28c8b1c800b026c6ed80051ae600dc58283cf0ace09bc7344b058a32145c28987f50fee1d94411844d0c6639a41fc84051609026e0028d73006e1464289809b1cd2159c596409b800a35cc28c851707f210147128d1b00aa0f84404877f01352cb61e787f710462c7258fc09908252c0e1fa8b02963b18cc2264b1b86ae30aa582cd1b1607389402a83e0800b00140f98e0c95ff209443640058a32145428b8513008e2c0c6a38b051cd2159c57f8d1b0c66113441088230eca200441687f7079e000c002886b0826389471d83c300c602a4014811f023a395c6de864f08cd2c161388aff1a352c0e57f8d1b006a146428980ff089e208c13887f7239a39a257fc03102062bfc03b80531b221464289844f10461fdc26382651cd12bfe28c85130ef2209422742d58c9e0b5257ec02d00ed2be6025857f04992bd62258449178d2b062fb915494a3187454440398ec244ac5288ac1211e415406d8495007217643054af1815e4b4a574c04d20a92b9600c92ba95ab18748388ad5056d2b7e8bd82ec95b7199c65b4ad78be62b5c2114ad998ee2edc3348c7495af03a415c4ad581d20a2a568c7430daa0dd45f486fe959b20943fc4acb8ca6194439f4ac78afa1a2a0a8c14902a2442a562c75d211d2b0e3a384ef0cde1b548f18528958344ac3b091b514a12ade34c86970abd2ad630e85b78bfe48ca2d7c75d221e1a5c33c86cc8b2b0a948e243fd8b5e16dc36d407d87ce480a03dc61b0eb208bc1fe400180fa000403d441786a2105a040c5950e7d01be040806e947f0e441ce8c08939f13a422c90348f571eac59d49c3939e270c16282bf1709273e4e78a00945b28fc15f8b8e871b0e345168b37070a2d3a516c399070e2e8a1c6cb5d071a2eaa4e7ca2d0582273a4e1cb5d1386312a526ca4d20392ac65b3897f18b12ab62748667181d253e3f687e90fae1f744a783328b5b16b42da86da952b004c00e4a898b7a1d7431f4a7b979e2eac16289e094e34b3c250850e94cf2be46038397188d299627884e315f922a627188a89467078c519488d8442223252ec31b25f1292e36f8ab685bb1a7c16e4767869e1d9a3bdc69f0ef511b636f8c2c82eb1a9452540d982ea11b201cc0392266036252cd083079529565b58b73088a2dd24c8c98b132211644c149d796b2275c5674a53890a3b92528c2372185293681b84831e9d26ce90b84b483ab04cc0ea49ad935a26ca3c8c02d00a61e42524c6cb080d29167888f1b09023c52521c11509062c0a520ca41091a120c7e94a419f7612147da4a39947239f473f84811d0128e651c848d09063a9251cce9d090a3a6a519c0410f1519de32386769147)) (q (ReplayFast.packedGroup 6 0x1b7c26f41e7887a1c6439a91ca80c7043c05080050a32145c2898ca300c632b433384ab195502a60e1915a80c70284001802b021e144c28c846d1632145c65184ad0a2e144c28c8ca3155e04cc2558cab0152018a087c0a10056003c0f385190a2a144c64c8cb913020f9c0878817072b11a40c641e78142145c2898cb2814312bc2528003000a145428b84b103ce333c0508ab90cce33448998b250266018c1ab8c4e83cf129401580050a2e079c0e8c75b03a1079e63f8c810cce31b20e8c4fd107e292a087c43d20be12741f7820d09be01ee37186e70abd012630d905e8057079c252802b00060014289807b1cb60124702848718e10126015800300f6396c00780050a2631c4892848b009235aa03dc3ff001e0f140f38513005600140e8807b072a14642898c650a2a320c20e81e700560f1400780050a22127423584d508d231c40c6810f090e11046b38d3b040e039c85d91ad1a1d01ee28c851318ca145464183e1093a11ac2348c7100f6043c24380411acd0f86289839598e212042438e4883a3001400783c50056079c28c851318ca1454641841b1c02144c28c8c650a2a320c2888ddf0df2323436f87170e26134439783951a560744587847920924ae21cac5190a26319415390ac8543127490141e78a2e144c63d802b0006001428b84af096230cc4198c7f153a0d5c031848b021e0ffc72d411f8a2e144c28c84af1945043e246848b1c01018e39381f503fe1c7c207402b80560014031810f0a32145c2898ca3095e13f464a8ca50cce329a087c0050006018c267920301fb0fcc1fd83f91a26381472680310ad62cca031c02b0a2a145c63c402b80c600aa05dc34f10162ffa031c4a501761074002800f000603f403184cf013612342408d631c9a043c69b83c5023e0a841f3840503cd0a8628990bb080a342a087c1e30082143c06980e7095a0f9c0ab80110881026e2898c7080c700140318005001e000c267810f054203f41e2841d01350a8689483ff1c9a12146b5409b87ce000c00780050a32145c7028dfd1be610142428cfd1aaa01541f088090efe047c25181790082026c69541e78c9a128a087c4a5021d047e2c8869d0abd043e28c851300fa326207ec02b083602ee031800481530d5c62140638a32144c63284fd094e317c635866718d100ae25285150a26320a001c0bb0152018c00280030056145428b811f1a56079c6fb8acd104220b407e8dfd0c8e11842338485021e045c6aa903d063636b207ec49d01f9079e3168426823f02ec0028003005618b42b285190a261134411882910ea21bc2d0853d054217b205dc3f300c502a603183f3000a000c0158e01000a000c37a862d0aca1464289844d104620a443a886f20d617aa031c005000600ac03181f31be5018e001862d0a32144c58e8805104a1132015c62d0aca2b34213882110461d943fb8b1d21020f2c85e888b090e1204015803507e20e541e58481111602ec5a380a9078a0f2c243888b2102127407e8d671a1e047c031802881fb145428b84cf18f102ee2408e17165e3402050c5150a2e32c203dc18d087a110405480ef0051000e0f980050aca145428b80a1000603f401a807b16660f3c71b8e510fea02ec3b28e5f163a133c710849d18f103f60508003000a159407e848116661184018882f1a2e1f1c58e83fb1c4103f66a185650a22394405d8e5f0ac212346b7804103c628cc0bf819f033a066468b849b01a603cc45140bb8aca13842438b430795000e00185190a2602ec0188035055218cc22688210eca2c741f840bb800a159428c8513165901ee01a88470b71000e00780050a32145c28980bb01fa000c227844d01e618a430386230b8615642eb81e701ae01ec05b8b0723562c2a0f3c5150a2644cc2368c8280f7159428c85151a66104440688010f8e1fd459d40038aca146428a882110461d9440087f7163a0f3c4459081079600ac0018035090e120420981e70c0e0e541f891030152428403d80d487e334bc1fd8cf0872b34cc7178e2b1a0a2c146ae41e78ab2175c7158e1114f2357207ec0050aca003c28c85150a26182c30485c30ab2175c314844d1042208c3b288010fee2c742089081079638446ae848114f238aa050ce09014234ac07e8df3163a201441285190a2618cc07f845281fb028469580050aca146428983fb19fa03f431981e708a61abc4158dc70efe098457e80531afd0286154800f07e20284303860b0eb2166c89040a18a32145428985c30baa175c2ec8df71b32028420c880d0f8e208c58e8df3072a2c7c06b4395887e11b41ca443f8a32145428b851319960f9c65443958a32144c6ef8caf087e0f9c5bf8cad072a307a21fc5170a2630945c4839519a90fc600780050a32145428b84f70b86154c2ea85d30bae17646fb8d990142106440687c7163a37cc1f8913311e62cfc25284af19a2199c66743f181ae481c21f84a507e113de28c85150a2e181c305913301ae432425284fd1942427430d843e89a3181c305861b0eb21b7c39f869d25a913162a98606801f15fc00744278a32144c581844d104620320f3c5190a26040c2298aff0b51007e00f8154801f15e400740bb8a2e144c5fc400f83ce13dc00285190a26382400780bb10422ce205dc54d100220b45818df70152496485084251bfa1344213400f89ee) (ReplayFast.packedGroup 6 0xe7c4e0469d973a157c2ec82b8813715d432a809a8cf7174c2ec912c8bdf476c26485f3056d17ae3fc88770bdd117622e85eb06960d1c5d746778cf219fc2af463d952e0e4454145eb94ea0d145494177956228b44bf81768b9b476c2f945b9875230422d0d0410df511765cd8a7f06a22f9a193c57d064e1a2a13bc29304ed114601a83ce84ef172422e800b04ed10a622884290be5164652c85ee8a171f94285457b852200d407f927489ab156426a4561892a03522a0c7590c7d0fbe2b380ff07dd14fe39687390c7d14d601f80ab0575064e0b18193245114c630d87728a23039415d41858bb20a9c0c244f78d4a2f6a26ac27f1761134657890ad0841133e12b82ba89873ffc2468fe6890b15342ac868a88d72b9c2ce890715d911a61698f8a88cf147c8be44618eb24562229c54f0c05113e13a837082f705ec3528257068111363358ac8887f1c841b944358dca19ea213c27506dd063e1c8818e883b2904522441b95b22b6c6614419824a485a209c8dd0051104620887bf154910461a9835714d90b5608b82d4881f3be43578efa881b175c2124403951a2f841a38ba882fb05f410b43f5909610d21f7c5cd01790f361a9839d0cd20c3a18fc173151e0c6634d833c85430b6c19c41f5a30e07920cbc033039602fa09bcb4116b20d345bb4113a0d200ec260815903ba065a086c5c90be1042e5848c7709e631c207cc0f91a221cf410a831e81f303e403a802f03ea01c4089801d001a390439e82150e62082428e85210c7e043431981031446233c4688077146e1dd43bf876310e210342d082a11c6103e610a8e41026e08240858d3d01fe03e4701803504261cec132826f04e20cfc6e98d1103ea01dc31a877f0ad61ffc73183cd0d860c64460413781f2380c72084051a2207d40188103026e39849258319244e01da09bce4101f2380c2028d11020607d429840f99c821cf410a8731041203e409792ed1a7a3984085863d01fe18c450a40f99c6204dc73083f51c3a390439e87310a4218f407c4137a35e0fd470e8e410856085410485211a7a042c20181371a210c6618c8e63064e4bec6b484831c950fa608180768633123424088491ad10a869768e6083f7470444541f58a3e1484029805509850706240857b111219da089c115022636e498c8e4a837b268c4d282d31341063e1a482d30d261b5443f87d30fba25420a5c4e91141047e8ff81b721b607a4020931681cf210c41c40bb827208940c740a18c4a1cfa002c6170c7d000e28c8003000a145405d8517094a3282001c14b023e02ec0028003014244cc2a081b907e21cac26e86830a9a428429f40a18296047c05d80050006198c393851903ea07fc38f80e70eb614dc11a8b071532317c61780a118d1039e05d80050006198c392851903f607d438f851701cd047e05d8005094e047a0a5c0bb000a000c33187250a3207ec0fa871f0a2e13fc27e80e7894a12c46538b17192a2aac0a58c4080c7070403140bb8a32144c0028c6481371d743ac8682800b001428b851318f60a8428980050006026c396872f0d82145c63d84ad013b06f425a4005800a026c29985350eb61d7c3958003094a145c63f8c6d0826103c0dc847924f607a2002c005013a0fa4252843e800b026c1f4809d0a2a144c28b8ccb06861cbc39683e7095a001455f8125017502761f4809b0e5e000c33187270a2a07d40ff871f0a2e144c04e8ccb07ce12b42208abf01ce297c0818a34813b0fa428b809b0ec214542528ccd0c621d6c354809d0006198c1f786870d060c642ba8dd687d3026c1f485150a2e144c665875f199d0fa6252809b0006145428986c119ad027604d872f0e5a000c33186570caa02741f4875f0eb606f41f7c72d0e4e14540fa871f0a2e33446278ccf07de4af428b8515189e0d0c213834d21462ff21f7c5150a2e0e8c1c58b25208a308a1f4c513013a145404d872d0e5e000c32a8517037a332a04ec09d01361cac39780030caa0fa426d820d0882145c28983e718f5027604d872b0e5e000c32a83e908f2136c10684410ebe1d6c34383e70e4e145c6368c8118fe2c2c619809d08321dec5f743e98a2e144c1f48c7b0a66026a1f4c09b00061954397872d037b0f9c002c0050881026e1f481bd01350fa62528833037b01f41f784112266103c03e81bd07de000c33183e90e6a106c29b8203046a11348ee84db0caa10740c6444d8e4e14540fa81ff0e3e145c21386f3157110fe25884278a2a145c627835715710fa61f4841d8afa000a1f4c00307de144420d8537040e417c22083e9159643ec856441b88220fbc03e85150a2e13f463c4419869a21f2209c51709620272208c3ef00fa145428b84110a8231e2208c07d081e0fbc25881bd00fa145c04ecc331902027454e440f8a2e2c2a1f8c6530caa11e21f7c07d07dd0e560e186eb06fd06f628b81bd0a2601f463d41bd80fa06f20ecc35103b106f628b84af18fd052e1d180fc821f08140f240fd89ea1e8c48b40a182662c6a031c1bd005100ae0a583b48007146428a85130056028400190671951003e21e87190e72001610884a2800700ac001800500c6003c07e843d0e321cd410684de801f018c015810f087a018c1e380a1001e0e541f7410f821e000c00283f907e60fec7028d130ad6121c59b8e5a87df145c2898c7a87c3))))) (q (q (q (ReplayFast.packedGroup 6 0x15742a8868307860f141e3800309a60d3c11885370e5e10f44aa842b085b408423d9022869f257c001896b09a606e40cd855d0aa21a0c4b383c3078a0f1c2779023206a10ac06d861b0d72003c4c881cf8896231206dc0db08b225ca001c3e10005036e4bc897510fe25c40e784ad11bd000e0cd80030aba1544341896707860f141e3896b0a0a25743a186670da6036c22c895b242e003c254892f12aa213c1d88693069e10b433a40db8006259c1e183c5078e408472a842b12aa186c00784b112ca256c42780db107a4882125c039078a0f1c1258967088615742a8868307820f0c1e283c7200e40644ae845912aa003c4ad41d580720f141e38773127d066e2ae85510d06259c1e083c50336110c806419b80720f141e3824b0aba154434183c7078a134c81481d512ba11640cd41d58aba154434183c509a60f1c814847b0a0a07520e7c693039d134e4b384438cce25aa1f0c039078a0f1c125c0a9127d07561e083c5078e402c81384812055052e22c902e827f0d344a640fd89620552073c7330e25023638f90891ec900e64b3813f0e861b542ae8551011a1a0c1d783c3078e03f401c84ff12b22574333851509d2039c90b895b0d22273c0a5884510821f9c2998891113a036c43286b10dfa2594307859b0bca18da073c959027e03f401c896709fe2574497869301ce256c25484e90e86213c1a78671111e221c663894c807300e447b40fd92ce04fc4ac895f01fa25320e7c34f0ba103f636a822b0e4d039e4cb80e7029500e60e2855d0aa202343418967004e0f0400d83c701fa00e4286813f0daa0e5c4ae895907c22ab42a281550952256a09fc08d12d500e601c86d5129a073c0ea808d130a03f44b3813f096223aa07ec96b09ea256201cc1cf07860f141e384d304961a3c399873909be135c10684e101fa110c01c808d12ce25ac4ac895512ca1d0c33385190b1a1b1a269c3c5078e1cac29984d68497073c0468967078a0f1c12591dd09be138439a80fd03aa25ac4ac866715a209d489640fd835202344b380270042009400d896b12b223143a183970cce086c07e84b10825092e0e782030a6e0f0c1e3820b0946147427084d30e7e183c046896712d625644ad87430cce145c12541cf811a25dc36781ce87c3259c4af896b12b2087c49641cf811a259c4af8959043e25ac1cb892c811b1d2c04681cf07c11e1633688f2839f02440e7474b8e960f1c04684fb11ed1d2e046881709c220bc4b3895912be23143a6821f2036214c3ce87851242253415f8241121107561c4894c833712944ad408d92ba066c3ad9133011a14dc4a6823503a904fe3a7813e83ab259c3a780270042009400d895911ee104c2758389027f0d5c0ea408d833602344b2894d0072464c46282bf121102360cd913311ee02344a640db8e960f0c1e3858d10ca1a44349882912b5023604682c511890236270819b12ce08dc04680b3218502361c4821d004e0084012801b027e1e743f580db0f1a02341ab84128337066c41f88a923262442454c8a912fe232a454c369004a156c146828b225520fe0cd88cd129a266c36c85150eb20ebc4b383c3078e2564454895b242e24bc349834d107e19942ff83871211266e2718958919b066c4a683690aba1544012855b0aae464c489828b057e44ac466483f8e9a3d9442a8851112221845a8860f107d265e22c8b20904f0f041e188328337209c1d7896707860f1c4cb895912be25942c6895d118a22a428984e30db242fc0cd895a932f20844aa8519104e0ebc4b383c3078e25644af89650b1a257445484e3088a1b644ad8abb0337485c428819b125d25fe15f894c92ef0f141e384df259e135a4a8c3c1078e403c246902e92033d0c2408f2c91fb0f0c1e283c71e763cf42158f368023004428848fb85822532418c225106123ce115835307bd0f963a683e490fb21f445a48dd845e033437748d1858a24ea467c39d06a614923e4c3c3078e1a4434987c8899f039426748a184ea0b4464f44cd899a1282444c35703e121fe1e183c71262485c4b8487d9042237a41cc0a9128d04f63a683c3078e1ad409e8693107121d67b2894c8c9f0d5c4a641178c9e045a427c0270042009400d84128f93247c90b892485af1a6c19d4117822e0dac16b87c92199212e162894c8ee702a4286475f8ee61d7a424c01122591636308880512a909562c68254908f1b34421c7330e2120fe2cd8638907324f490b898c90430f0c1e286b887c30f141e383e08c370f0c1e2861a8073187401c44ed89da208448048338122101a417c4fd102d1e9e0b083b10f4e47da415c739056d20a690b892e8a531d342944827904e265c3a8899a904f1d2c3a68994904320844cc4825888e112c4bb482189ce264a40bc3c5078e4b6a276c81709da13cc4c7481791fe139447e480d901a13d42798980901b23ec27788fe90133bdc07d8ea689ff13fc0dc48058c4e0f0c1e2843c8f8f16ec203461b8c3610f20dcc1b923b91ab61e183c702c2058c35647bf8d3645aa3d1c22d029a07a23bdc69b05b2095c19d41c18ad60702356c933242e25ea0aed0cf1162048c0ae45458da615143a1866710821ab23b9c3a308d51d7e235859d174d1c9e1c5892c8e4b1c2c383873e8e3f0e2c91747198ba6175439f46fb8a964a1a379c3a70a21150630e85408dcf) (q (ReplayFast.packedGroup 6 0x26244bd813d0272052a05ac1430036000c06d80b50966009c17a8159095e0f1c1e280a900420f041e18163027e25144c081390296055420e86cb080e01c44a6803900421d4c07e415580720084001855d0aa21b14361868b0e1a3c5c3168f188297008400183c1078e3cf478986c5120104fe0a1800301a6036c25984e1007204f409f911d1575050e00184b3109d04fe01083c10786485409f9190816b000c25780d305ea00e40108003004e006c1e380b51312263c259898102b2239c09c84591e2a3cf436586331e8d02d606d84e101a60bd401c80210006157401385510ab60f042ab801b07860f1c2598159027a04fc2038071016a212c47083d511ca21f422c88fd1f8e1b144a8413f8b82000a09ec03907860f14222844b10fa04fc09e88c70d7225ba09fc9711042232209ec0390ea2008411281630272050a06dc0d301b60f1c1e284d70e5647741018537102e06e41e181e701520bd401c855d004e154400d815b0d1604f409f844512de23e42c18978827f157417a85510d16006c013815b130226642c188fe827b157417a85510d1600844a6859d10063fe44c0866f1331036e17a80030aba009c2a8855b0aae006c09e84af0966056409f80db131225ec1ea898709c604e479f413f8072073c4af40db8036009c17a800309660564257802107820f0c06d898111c225f44cd80b51f9201c452440db8072008409f8459131e23943a880da827f0f041e3900f205a122479e413d800612cc1e182f50042000c01383c100360f1c0ac89590122101c36186cb0839036e0b18139106102d601c8751004245a430f81390d5900e60018a51000612cc2578983132a23a405a894d11a600e449d80d3131605ac01082bf0eaa201448a882501b620c205ac0b5000500e6001835f007103f61c289608073000c01c80b58b82209a01cc039016a23a41e183c7242e262c0b1894d0006008446980fd00e212bc4ca875522d2201441240fd8786000c1e085c1080d036e09c8241125102d63df800280430084001855d0aa2156c2ab80b5129a02442e0803901fa23a416088d50482124446b834511b102d600184b3004222d4001884b14a223a201cc4b30005008600184af01b603f409e8039004202d449d4039816a24e2010c13d01a600e4410813f044a00e44108021129a0d2c4958931126624f41c586d5088a3c0427790930bd223c486b8904827f089401083c7129a0d2c4958931126a24cc22281811e0224dc27d88f0827b000c2e080db0922000a07ec00307820f0c3e340db812200e2069c4ab0005023e3ab89ae807300e40108343011e000c05a88bd129a294446840b586962532047c0030aba009c12b824105e20b5a01cc021004a156c1458343129a47141a588bd057e2412010c94d06960d44010891f007224ec12082c1120900e6528800280430d0c001877b0686154400d91c504f60932007c69b067d000e4b3800f0c9e023c47b89590072000c8ff82d1001e00844b380b501a6003c0bf80db0aba009c1e183c713660bba069c03900061b84378892e816b08943a6869302c21e5a01cc039127d023e01c893f004e003c0bf801b038a0554010822512ce1d3406d83c107860f141e380a912b2141c09984f11e8a3cc425a8481242e1f2c497402181b6257a007c0db0072259c0138021004a0edc1e0801b078a0f1c49f89591166257c0ea84130152266c256895b001e1a4404788c5045214b442a883b106a03f424c88f70a0e034c0b28169202a3bcc01a80b7016a1dac3b187810fea3fec1e781970ad6123a047c0210036009c0128413095a003c4ad80db12be07544cd808f01fa215443a40fd807224fc0db800312ce1a4406d895f03aa266c3a689590aba15441e3883b106a22444cb892f16961a24490866d1ffa1ad4181848e811f008400d8027004a104c04780f312ce12b44ad8691001e036c4af81d513361d341e383c5007224fc05483c1078623dc28383e5203e4054751885500aa229c448856b0ace1ac206dc4a5000644cc007880512aa12c447b8959004e0084012801b0826055409988fc801f036c4ac40038006257c25280fc80070f0c1e38523027e052c90b834f0006066c1ad84b4800704f400186d303a9000e4b3894d027a000c4ac84ef0a522154448874d04961ac41d68853110e214400785190dfe1bf443083a10ac6184430986150f790d3e09f892083370f0c1e392170072259c34786910f92250c16c90a30969052e4b3800312b204f4277852910aa22440cd892e827f259c0018959027a13bc294885d0fe2233c4a6413d8496259c0018959078e0f1401c89470152264c271852910aa224409e855d0aa21a0c1e1813f127a485c0a5898c8497259c221895883ab00e41e283c7127e02a44ae419b8d2604fc338400f87860f141e380fd001e255207ec95912ce110c4ac80030aba154434183c7205e036e1f090468007256400181d512ce110c001824b0aba154434180fd03360f1c06d9034833700e41e283c709da203441c40db8496000c0cd855d0aa21a0c1a7842b01fa00e44b383c5078e20144a080a901b503f62ae85510d06009c1e0801b078e10b4269847b01fa303a269c02700360f1c81a848901fa3d22216c02700360f1c2438481091a03f47a2434f87860f1c1a784870902407a1a7c3c3078e10b2001c24b0336) (ReplayFast.packedGroup 6 0x3f600380fc8413001c56f41cb800e1fca0d6c0070e3105f60038724825f001c0be4113800e1902050c0070141041e003811281f3001c18f40e3800e126a04bc007159501e600384c080eb001c846405f800e0f0202dc00700bd016600382a080af001c834401d800e1cfa009c007042d003675b82631ce5001e11f8075000e00dc006823f239a0072006c23f0fee1da40098007003a00342b392948027001c0e580570d52004c71f92fb25ea4c6472380591ac1004e02b86a90026101400e800d000e435443780750ffa120c2c04057800e004c202801d0ace146c28f840b1ac24b4402b4007800e100400940079bf6004c1fd8df5000e37e4215805b0a42004c6338633080a007202dc0130e7a1cc48d840079bf6004c1fd83b9000e383c294930f25da04bc6cd8e0b1a5a0a642e48405003a00340d688730b95001e00980930b3a001c696812f1bf2004c1ee80f9157a43c41fd823f1c161aa46fa801d152a158c0068dfb0b4a418c21d40078b3a01e411f80070066016a03cc099012e156a02dd2fb0b3a37fc08a801307f637d411f8a9500ba041c6e4823b049e0efc3b787b704aa0cb42be8daf063a195c141868880b314744ff40578396290c71f92fb2632391c1dd8db480271cf410a8013041e1052009c3c9042608240d280130b8243c2009c0130792016a009c013047e0072009c3c90b3601d420a807907ba03e400980571b91004e176859b00ea06240098059005e038a176c3c90b3601d420a807907ba0bb407c40798412084c0d2800d25f6146c28f80370ace01e46868483060612d203cc0370412084c0d2800d0a36147c02c84b50d524354437877d0ffa01e42938189090637421e8c43504050eee2b5855c87730ee41dd8df486071aa48de83d085db015c67f41cb87920c0c39e8215039637746e2830900ea083e13282ba83970c0c2c18da70cae0bd439d82130aae2a54127833f05de006482882ed0afa09346a8801d0e7a1cdc3988209041e37141c082a50546376469391150c72072c3178b108aaf155c2b783030b06157c6d3458385ea163417e830305fe164c2c1807504e233e41328d7b00a60f7407c86c307fe43c49208dc902fe37646e785690206229a2c9cd750b2610522c6c3030b1a0c046e28df104da33ec017826f003a2a541368cfb00a61b14878817f01c7038c03c459d87ba015c07c459384de37722c6c3031b8a160e137807486070c0c11fc265047d0c0e03a83070606160c54a8df08b0701d41838583060637c22c1c07505f20c0c17a857d049e0d0c2c18dab050715f439d8213067e1cf439b820f0cae2b1c17782ed00320e0412682830992034e13983fb01a5160e34486571b55157e36191fa8abb0c047b34095900220b404a455b9bf24c3c6cd45578426082436190f1080a069228ec6430c8e19248768db688df088c23743dd87ba1384104820f0e6e1cc428e871503d6492c270820f0a3a0f743d185568823104461d8a8d06aa2ea228ec51b0a3a15446418c8d09d231c22abc4e1152115462a884ef09c6321a2a8cc7709ca31ba2a7c2670a21139e27384f3190d151625c847f18dd0f7628e83dd0a6714cc27889f28a672c342718b088a5b15642a7860680b3014c02a80588a53191c3248dff263236ba1eec51b161e146c1ee8c708a1b1a6434b8739085a48ca16ec25705ba091c12481730786126227fca890b7a191416b446f82c610c2035c6e308de11e2033c06b00cd13d611690f903c903be077802889db033c063817889af1ce439786cc89ab18cc08180010efe21c4269c5a90a72169a040c5930101000e001869c8993000c33b44998006477a247c00309a901ee001807a80c7000c03141f5800607d2002c0030009032600180c888c7000c8c343fd80060ff222cc0030b5d110e0018ab682a3000c0a8443f80064572217c0030b5910b60018ac08827000c4ec43e580061e621f0c003085d0636001818c87ab000c23143c780061a321e2c0030c55051600181448787000c5ce43c1800646b21dbc00322a50d3e001910e85af000c30b42c780062ec2150c0032171092e00186da843f000c82c416d800605b20bcc00302f101fe001807e8053000c01442038006157a0f4c39123d9050e3f687e90fae1f740a141e78e6a18fa046c7490119073e10f81ce80df03b403741b98e9e06e20b9c17305410766001910a83ab0ec443141cf8e8e1ec20dcc357058d066e10c8916832f088c0ec418386a61aaa0c0c517173105ae1aa888282d313943064165870a241a0adc34b10ad05568568a1c82970e141a28468828710fc199413f8b9a0cda09ec627099103f635d86c10e7d036e29e818281a71a642cc40b5840e08340f44039873a2c52013c4eb09ea13c466c4025872e2eca010c4df09b21b7c287401b80360e741cd8b2280372f441d18ae28007009c00d80390042000c06984b3129a1d4c06d802511ae24944918903016a058c67590d711dd009601080db129a00e41628753004e000c25984af01a615742a880250ab60f042ab83c5078e090448788d5121a22e40b1882119d6242c4768445045e20c40708129225a0d8c1458a4101524764340850481b7009c00184af003615742a8855b0aae244c1208926816b006c01c82c51175009e47d803880370bd400180270036034c06d84e1095e12cc0ac8143016a))) (q (q (ReplayFast.packedGroup 6 0x18ec006809b06420c8c1368151048e0a341b183a7056e1af4017817706c2134c1ac83430b42270c0c482bf037a46945804189911a20744f88a0510b626f2095c12b057e0b0c61c402f853a0a6c77c8efb1d7239dc7598565258e014c01785a30f6e0b0c5374151851a0d8c1d3800d0a2105367a982931ec504be75b829f1ec5026e006809b14ee003404d828d0bb2091c30e849915aa0b7c1238a7720e2126429a820d050e43943c1409b848e0034146812f01720aec24c820d056e026c29a82df21c902e631280b8825f00341468363062a0e9c15d82b7041a14d4872809a809f1a9c0d6400d84ca1304130815109360c44006826307a6095c157812f009e13d404fc2c1246629a2027c28d025e13040a8825704c2098c1e993070c76126c02782c10966027a097c12f02a218ea097c24704b2130413081510936003413183d3049e04bc0fa822d09a60534234829f1e52062474b414d853a0a6c75981891ced04be14684c102a20c4412d82ad04b2072486c800d048e118c124825704c2126c1e99307029a0c6c0a48095082612ac144812f0886080c0f086cd0e56198426e847282a30034260825b02a21504260800d04b615e414680ad1a4a000a0dec0ff01f63a420a8c579051a02b42968002815b083410381e502a24bba04dc5790b150036260800d06220abc12b82610936026c13183d3015a18ec02740b7853e03ec74b404f89360a34160804f053e3a5c07d84b31181013e57c804f260e15f425989c30d12195487e404f86b6013a056c0ad222e48cc3ac8687013f0a6c14e840f1df60c145e0404f896605da006c28d013615e4126801925de098c13083d304b6095c04f861d05aa013c0068291037a182c02c88c1057e02dc57b41bd8ab217642ea800305de1134742837d05323db407d81bc801b095c12d828d25de15e4131826109820f4c127800d1d5a06241ee828d25de3ab42bc824d003215642ec85d500060bbc1be82991d8a0be40de82bf14d5013e146809b15f2098c13084c1009d0b5604f825b051a026c2bc92ef04c60984260828f05360b541d985410c1615642ec80031d5639bc14c81890b9d0b562bc84c1051a1154167c5d907b9027e146857904c2130416782d5051a096c13080b904ae026c977857904c613041e982c1053212cc15c800302ee23042c583c106b60afc05b809f1d31013e7638e891f5a370c6e08fa3009e3e9a16ac257051a026c2bc826109820f4c05682cfa5ae1152056c2c1076612cc46082c3074a045204dc09b0c76130404d82610936095c13183d3049e02b20e4c1bf050e104a056c0ad0a3e0a7c74b8ff701f6410450a40ad853a0a6c1d98ef91cee0724777409b815a096412b825b048e0924131826109820f4c127828d07ba15642ec85d30006115410380e907c20b3c04a88970c7e026c14880fb1d090b3e0f9851c815b13041e9825b0492098414683dd0ab217640018455041a0e4c2a080ac8137092427f863b0c520bd476e800d1dae040c44b817f09aa00041ad87750ef20c7404d87c50f823b1476c82d5069a0b3a056c28d049213fc1d3863f04c60a3c14d83b3081602b473781031d7d02b612c825b0ec21cac12484ff0c760a341568421037e02bc05691d5135a2bcc5338447144a026c1d084df14ca142477544218a36104a205c4210815103e14e829b081d147e76e8ed71dbe003431781c9020627c41a6834b09a9126e24d829d05363b421adc35b1db9147620384ab02a90e4e147829b07663b0475f86330725115622a828f05363aea28dc03f050f06ec14342c188ba134c16082c313d20d1c4ee44d389a60b045b444d3934e0b0c5494095812a0b0c44b44c1851a0f4c02183ab0ac1126e763829f1f5d11a600681891d59115676382911edd113674281891e0910f67498a39021510ee7f08fe71e3a15147f243d384ca0f4a1c9c393160110ae34084238eae1c421d5c04d074e0f0c32290ca87270eac1c988db18b50f4e1e9826302110f4e131828d07a610ac57c857f084644b421ac3a70c8a0f0a143c28707a110ae14684070b2e10ac896815509560e9a215c3d308470a34021921c87a309241e844158e661cac36643a1882a0e841cf8b2288430e8437340518062014c0284415989a0eac57d412b82562852205c9b5075628220e4c6330206281205cc7390e5e01341d385d30c0a1324366405180ee18d43ba85392549013e2b3802d01f618cc22888a30c6a1ffc3fb800b00a2013c3c387c30ed2208c05c82cf09a6115410e83570f1a19943f781c904010f7630385410c150ee61dc82c30f510f262bb860a80b3110c02c43c18e12025a1dfc3f908790eee2b386d68773159c2d1435b8d5e3b82196c567085621ac1e7431f823a00a20e6c1cd063e268409d899c863f04cc09c89b0839b26ac4f08131137105061a68bc0822b0afc1618bae812b19ac34a844c806704540e68033012a1e240a04303837600a2176c34b06ae2fd2150c2490482182a14cc20722c10a0e072801284ab0d1c234423f86b622fa0dfc285037e45bc15c40698aee000a032c06900ca004a11dc2a314c1085e0118158842b0d142924213842608547a484871e5d085623d847d1e69084e4e68f4a832b08741a88194838718c45ba40a9884610842ef84da80cf070c1c0837f0be633dc0544007800e019a040c0070101) (ReplayFast.packedGroup 6 0x6740cc80e28923033c063816d21d10d2661d83491751123e37b8fdf0df23f5a246c175096912262df8272890b078c8a74483912624644da447fa1060f3a16ac21105a911ce4e489d506ae267a223cb7316d6111c4e544698e66166206dc3cf01b60eea233c0cf018e10fa22fcb0918620e2460942bd8c4e03c415e4081803a0204353445b81a20cea1bfc5670ad23f6a14fc20d05790a161be837f050a0c0a013c02709de0a7a22cc91d187911565d2838b17b10e861c2839d1839006e00d83a11755114e605839118ad11264fe8449185d11368168f85204a045c7cd444b827604e4523403980722ea457083a3178500ae5d58ba317a22f34571875f0daa13cc0154039807230f41d48af680730e6c01c444195e2419a087c20b021d10f6833910c85130384288428782f20fec251421380ae0562091c2870426122c14441218246048400944358eae1b321f0c43507c10b9e1738340832304c40c84435a14a28542238c6688632ed45df8445177902b650d8af5015910be24287ac87a706ac1e94421a5ae0b1a209cbbf13be112c5de402f8c0200ba207c7570e25102e22085f287df038489643e1942631942248c88835b1aec36081ad0f590f766388a0d089631ca1edc54b09890f2e068843e87331564229423d847a417492b42dd86b20b72161c7b507320b0a02cc5f500b10e5e01a83ca859b153424742c9801a0b3211fc00d059106fe372839682e70a8c0b9417181d206fa0b7c171047d022e224910680df05bc03740858116021401443d384321e9a0fdc03103f50f4611184308597003416543cb801a0fba1dcc391158506f64fe81bd186d0b5e2fe842d05ae16621d5cc3b187a199c61843a79f663c4c2468fce824f195c093428988fe0a2480c43a5891a0f2c8df857a874331341d48afa873f439c26f4141873e0e845cb814117510e861a48bf518760b8c589434986a60d245f0439f99162ef41a98c36853b0a74552439785c20df21c9cc3b0cd230f21c3c75d0d9900ae10e874900550c168a3830522920a9c8954025804a2e7a0b2c1650b7108961128a8c850f303c143910904250d6e291810b09de13c458a43058b7e0c121a7c42f00390c6e2fd8759069e092c2334305863600343ac830486ab16f43ac863b0c7e186422c431b8b7e18ec33d860b0af218ea0fac1f500390c4645883f9242d073e1cb81ce824f195409340e1801a0382182c0e10c7d0bb604b92428327295c5ac8b6f16ee088c0c942d5841602c410f42cf870e0e7c57742c3870e0e7c56e42c18a66320c63884eb161d0afe2648710853f138c594429d954e2a140c78a7c8003404c000429ba4ca04bc4e28a8c825f04bc92f429381a2428a0bbc3830dca05da064c57322f100ce7898fc71d9a3efc0198fc88187030c06442918dd622b2147c7590c71079e39581e6851718743ae844300390a262448212850f084c2468c0e84931754372820283eb119c3508202839326e45008a2b16ae28c20dec447185d069651889e1145e27b40c789f680b318742fd805883131d8431f41778dd2080a0b9c0430f750546241848d1de905367578eb509023ac2097c2ed07b50456901930881a31a8c34f8202817314d415b40b78bb2080a056d0a513c502ae09381d8813f117c569409b8d7e1b2400e40958c460aea03bc1610bcd013611681e4805f110c366402d83320674009400d813e0254017802d001a0a34026857304e216fc2e0917901a213d404d80ab0935013604f8095005e00b4006828d04e602b401e809101260c4424d824d0a9a013403b409f801a00b404a828d219612ec0488043106d0256017800d051a091c04a80b70b820e9c04f40b7812a091c124802f001a0a3421a809f813e052424c40ad815a0aec83880b8812b091c006828d106e0254006828d016d0256123800d005a09cc048828d106d00b6017800d051a09bc136811515f20254016809b8af202b415d90710c450256146811515f209b4137800d0086432c925804d0136025208ac00d051a0d8c1d382b7051a0d8c1d38321048e00bc006809b013d034689c84a0813f0aec24c82070365026e28887ba805b00340164095801a02540a6809f01360ee47bd829320010256147829d1eaa3e1c74383b91f0500be006828d005e15cc138826f0b7e16c42e083a7025e034415d82b7040e084404a9179034a02ac96b849a8157134c146817711860d5408a4095851a0e9c15d80ed056e02ac103824707c2104c2108173012a126a097c28d005e003405bc5c10de5027e74b82931d09026e7bb82931fd5019e1c086e907a100be006828d013600bc033803d04da024c126854d0af201344078311093601de04f82bb0932084405591430515019e017809b02a20a3457c800d01a200b6033812f00ee00b405b818880ef3a5c14f8e72805b01dc028802d1da9034602180d083133b741dc8ed482a315e4146800d02a229dc29682c682a30a342bc82ce825706f476b407780a6014403b845b1fd100be04d812b005d019e14e829b1cee3be475c83b91dcd00be04880f3051a2be400691db0a220cdc07288a50e5e1cd402683a70bba18941e183ab049a45e42489139002e04fc8b1837f00ce07bc32b8711005e29c4097843b00a210f2095c0910136492c084409b813618ec006815104e60244095408f88561ccc04741518136)) (q (ReplayFast.packedGroup 6 0x14b4194829921f215e44e381f308ea188c96b824b0bae019c26f905f07c20084283812308be1122010c4f502de025200ac033000600941ed852d0c1200543ad84a50af248044e383210042013a030c2cf13ad00862bc8338802b00cc0018025138e175c2bc92d70c460c84123920126420bd430486ed01d6035c3c5801501ce0084030809d07c1008616a833c802b1e2c283801500c60082075c9c70bae15e496b8321048e480499082f50c121bb4296814908da12d407590f310160f840be8449001a045a030c29b00c1045e22683f5022e3efc9928fc682fb078c030800d07e905961ac823082432d6451d8b74812b2b9406b918505e5022622082bc806700cc012852d02c9020644f89fc806700942bc92d70a5a00cc13282c6806707cc012857925ae14b40198263058d01867e38fcf1f66070476640338006091c01285790c0e175c1ed86090496188c194852d011200cc3ad84a5080e10cc07582db010100ce06b82470af2181c2eb82f507b614b411c8061012a0f84203843307da1274248850702460a6c019409581d603c40904061848e15e430385d707b614b416d80eb0462018412e8272811300941ed86090af2092c04480250c12000c2bc92d7230a188c194852d087a0bcc57281ed096a05f424f8406800700949778003004a0dac049852d012a05962bc826108410256258852d0c120a6487c8579049a181c31192d70032175c86e82f102c9000e012836b004a15e4303824d00324b5c31180030a5a075c2318579049a006496b852d0c12095c19c809522e60bc20ebca6906ce0bbc2ed906d15e60e34161866d03ad118e13082b6887b095c246433984ae0ce410880948007492c001438b8246270a1b5c00d0f55000e01292ef000508c612b81748007009429682070af2181c2a9800283b3095c15a40898eb62aa2012c2410049020e0ec83c3057100962ab847d0af20aa41528083004a0e6423e82a50af21bec154808903d6011c92a846b04c609940f9843c83d715e428f4089804a0e6423e82a50af2180c2ea8caf055207ac44080470a3a42b42358263011107ae1cc86fb0a3d06ce5e18ba907162e82012c5570c0211f415482a5004a020e0498083095a011c0f984f0804b0a9485682a908fa1e7c300851d004a011c2ca846b23ce098c12c8463011208c428181ea81130f8448d8fa71ee23e34825836b13b500960f6850303e60092041c22d02a23dac0d98089010600a228ec59514d1059682f816488fb155c2ca82410a3a055c534847d0aae0a940f990ad004914762ab80930a3a0a6415281f30ab7024c15a8259215a14e6132825b08711476256809326420914152824309e342b4235910d04ca101a012c3e1074e205453d401b804a006c1be841c85f30be42ed44c58a72285a03cc04700f1075e0eb8f1a88fb11f42ab859488fb09042588557094a055c53482a9054a07cc23e88150962055c2ab83a714f511f629984d514d2055c20e81ef06fa176c871847d0cda1f6a25cc12105d5122e2c28c8c88fb23d427884c509162074501888d022111267f98ff91fde3fc423e84b90a390ac62248c38836b0ac457b40b1836a02c20e4ca19187a0b14648416587c205920c6c01b02560722075c0eb031a417a2abc1f302a915361628af6878f09641e34539858a323a262c4c5140d122e4d289a707122672243c48b090d01fe13e807e827b476c09e449180c612420f2c27d060104f629c813c820f041c0f2415584da0552293c26723b50026004802485d30b1c1748300839f278c4f389b1039e276a172c2e50a4d05561378154861326a454682c515450c060ec82b482cb05947918ff906023e4204fc24f013d0bfe18488091e4a0bfc786454b947a27bc0c789f88613202418483011f25151651c80fb029910f6252843d080d14e62f98b9482ab0a940aa4533977e054e4ef82c51751002602081530012046c1bd44c389860a7a0aac24102a90bf60d081c682cb059478583091f3d059617e82ff1e8505562038579215a05942558155221a1554163416582ca098425682c70aaa0552294c01b004a0df40914487890e3c72293c281043d148e023826108d5148652e90d302320d02055c2b5041a0844055451f8006081e106820703c905961b3824304c220ac0b2451d945231241628cba88d70adc16382b50e721cd40ec811d12d10b9e0ec82b882cb0b1c15a821105ce0762077c63d070a0e745454025804a11ac3af8164804b1d7c012846a81d703ac077451b97522bdc1c78c0481cf1cb407345098a1e4b3c0d0804c89ff07840ee801289e728e426091f91dfd085e00b821689e328044dc838913ed13ae32e8cae89c730dc2718c34843f087c1a044e597a213945e544dd947e31341c28c2088ab138c2778bd488a71154229839d070a30a222ac45517590df6973812506f9130e5de84f115c10df61be837b0cb62a1a14fc4c31e4906fe59584e9164d007e0df837b07860a7a00ac015003d135663984d398620b1450641179f023e648048117201d13164fd8389137d11fe23f85ec8983293480b8f4709023cca248c07b09bd054624884f4829b05340a88a531dd10b3e16789d115ed0c1e051802c85f73a2407d8ec685f30be418382fb1e110be679582f91f2d128601b80311cf5126e1258710825704ac07f81031ce50666068914081c7) (ReplayFast.packedGroup 6 0xf42a18158815702ac05c9049009e289c10740b9809e02ac155850115e2090c40982410156013c8c9828d22661bb40e2826504de09c42e0856f0d1219442d891a1025a0fe40849203007b0f8406a810b007a3f8c05c8fb2807b00f44558ee3006a39d2085ceef1f9a3a8407d88c0807b14ec2e3803d1ddd03567df8fef01730ecc1a440ab809e02ac1208265144e08ec15b40ab83c6033c2e0856f0482099411d86890caa195c05540a78e5a210a027d0d70035011e1c291ec8087187414785b3051e16ac0218759051e16ac24d86c32341010e3ac849b09920bb201fcc3118260e145db403d8132192a012d24910f6043200fcfa51f523eac9928fa2800715e4001841f0171000e01f8047007a15e402184890006007c194858b0cfa0f0c0124003807e00f40218489008e15e4027831d05c20b1c2c58379081e000a027c04f05c21082027c01f06521c342c540438af20c54085801e807f15e417485d9007e1874303403f8af20ba42ec8499037600fc87282a0802315e49258043029a05240c285d9014e1b84027801101a9013e12c825b009e080a0a6c0430af2053424a8609060a03520a6c61d0c090526021924b0af22124572841f05cd051e34d91c6817705841a380ba825b0cec32b820282570ff42114123824630dc1118aa0824708ac112411786960d445cb410f8212006a085c2a50af24b5c130826f0bb20a948388ad5041a042c0f386b682170c141528af9000903ae3a9846e81cf087410c8a6a81b31f0c16440b78aee055201fc02305be00fa052c75307a1028e5b68b7109d22de2050c261051204241518261066d026e7cd8fc905ee1132046c419101501b61d0845880331c44234849a800b029403684ab0142001400d85790146093400c86c5011a026c1c5406d8036001405b80a10aea01b206bc25723b5026e38380e1013502de00280028143001405040a5800a00b2050c3630646000a042cae50109001630e8461000900be0508a56800b006c002872f005d001600d83bd0b7e2ba400240a38af21dc2017c3bd0f0615e4130802e81432ddc5a08ad316e5027605484d8811b14b4870406d8a5a1a22016c609003700b42ff801b0aea155c2fc87030e12023404e86890782189c0f980a109620f84049870d0cae43ac2ca82a50552156c0369049028102862ab801b0aea00b42fc87030e12023404e851d0d121954386865721d6165415282a900da090c1319189015641240ab409d8bf217fc4e3408d8992110c050408580820562036c91b13be27ac4fe814b13e9018e2598686805b00b40a3801a80930b144d4402f816e0ada016c5f7003615d412086872566194c145402781d6009a00dc02f003617fc001402b86f60a04181401b803602742fb82a080434a748a780a5014600b4119401b83e60aa400d809d096216fc04984ad080e01b4010835d068600bc2848063031a048c23a82a50a520df4015402183ce1794139829902a243e488682a505520124287852900420e04204812b08ea073c26d8123145228ac50089f702d228c2036c0930b7e101c25681a104e6443415290ac8057143c2f2802b09860a7c4a9835b090e47a42a5402b8a1e00ac08582ff0349018e0d0850903d9008628785290bca0dec17c84c300c5006e04e85bf022602742df801b04da07cc0178261080e079c29f82a9048618a42f284b507d612741f3842d0cc2039c1a1836706560b94010850f02460632010c1ed09c2008403681bd010a137409586651455021651c8eff029a13cc2a2879080db01b426e812b1fea3f8c74887a91ebd01b62608a391dfe1514029c0530b120b2a010c0630a8a02344f1401b813a16fc0178243054a0aa40f9802107f6098c29f82d702260fec25a817501ae0364534808500da006c058c41b1f6101b60f6810f24e202c2010c09d005e1794244853f03ce101c0368597085a052408b81570a1e0084096812b118505260c484a50a61045e65784b5093a198498b811700c6137409588c3145e22547d84117883a151446141138c3a062206bc21714e60a1a04ec02f0005018e0318112805f155c0174063977a2edc2778bc2805f018c2e0802e80f7480c1f040638482018c03d80d70b8212cc20a84ab095e0e6415281f30af20aa492a81ed167a04b4160847108763ffc7928ff31db602747bc4063896612bc25585c109ae105403d80d7042e055c1cc90e708f2103412182a505520564824811d20be0f84825806280f7035c03d4113822e2f3206bc5fd0bee16ec056c443070d01ee2578505015a15b437d807b07320f5408940ad81ae02b428785050df60e6420a84ab259a11d4194924b03d5035e28792cf0a0a1bec1cc80ad029215b425580d68293105425590e7259902b62bc925480c700cc0568062805f1054017840e8163081c0584147835a4a0a019c03308aa2f642748bd2825b055c29440ef81de0e441ce834717b902364ee89e7011a276a017c5f90e1600ba08bcbd1174602345d540eb89ce122a073c31705f9035e03d839e813b15ac1d240958eae0afa041c4e31861019e01883ba80c73fcc7758f85052a1132013c12d004e06fa027c2e1050900ce2728bcc804b0aec05c820d21c9008648d81cd09063c3a00ac11d150213ac1754003802a12b42588003004a14b40498021029e051c2bc92d7010500861b0860907b6)))) (q (q (q (ReplayFast.packedGroup 6 0x3d3a005c00b1ea200cc79a801907f600dc7404019803200840058f511e8600ac74080458c6201ea010cf3901e6008401988328043002c7a880331e6a15a42028e8100aa18d2005c0210032002c154810e80173d3c00c8e81001a00cc79a80111d6a03ec2b3800a80670ffc01984011d0100ce0198eb5008a0c92020c01b13a500ce7a780b301f600cc7a8800d00e200ac7a18109008218cc4e9404180e2043a019c62f01f602cc038802b02122852005c635001607ea015d147060a006c01580111d6900ae02b80191d0216fc07d802b04c23c6c006830513920ecc795402b9e9e0064740862900a63c0a00cc01901c2098c15b84051e9e098c781858904da3c6c00c800d0122024c01580331ea2158c317881114c621a4438905b0f8609441a5823e8067098c001402b812609b478d826301c2003420291970af2467c04685d9015a0fd416c845a8007000c8cf40198032100479a4019801a10147a7856700663d44317804100320a8c7958f0700564a7a020c4051e9e00cc7a8862f0ace00341e7847f0fee14f49394033880a3d3c2b3800d054a0aa47838eb500320f3c3ff878724ea03cc00d402b90e61ee414b40219e8600841328f0280430ffc79a83f91e7201745278775004209c4740402180620fa2004c00915ca0104010826106010086015802103be076c0049179097601940198307028900ce00480848057098c3d7924b00120324020819f0042076c0ef805b04c609b40f1930700be0c7c8f8802b14d2135c15b402b8c761c5c066800d12c62e42004c00704c2091412082a30552148c15b87af090a289c95540078012038c004914f03b6077c0638145000e01ba004c0d50012034c00781c88013090400484770082090453982a3238a414437681df224600cc015809b01b61a1a04dc2730d861a1a015c1db03c60a8c85680c7015202740ef80410056090406a828d04c60adc397801f0a6e114c03683e10aa21132019c1db03c601041208a73054642b406380a9013a4714828802b0dda0354154828d14d211740748271095e0f842d080ef0066026a074c2a3238a09045349247054647141208a6903be010406dc213064e0acc32980fc80131bb415180d5238a091412082a9008211ac13280db0012078c06683b30805036e8e2847703c603342d0845c806f00c401b402b805603b405540d58b7e0aa431d40d3848211da066c48f1f623eac37a8fae817f09f41578739048610fa05ec21f0682032c32640b9844e226200ac1b7002a0dea055d18f21d5029e00d863a811f04ac047406180c2090428d80a715de0e1457040a787120e6c5d0409984822ea2046c2a50a690226154801080cf098c0014057860a006a01ac0350009010e2b4847e806f18bc2b1800d00ce14f423f403584da028200cc037006a3ad2007c00f009e00f489980190086033402b8e8d1f9a18ec4b1807b8206285202bc3fb1f9a18ec03d4043809e006400781c51da200f47ed81f31f720e5c7e64019807a003c0f980191f6e3e8c120804f008618bc5df8c39070a00963cf8c18803309040078019007a013c1bf80250086198c89986ed0c5e1e7c5df8c891872306406d8385006e0c4c2cf8524804b0094067800f007a09043768fad00ae3c5c01b828d115617241518f7280af078c0ef8a731faa047c7e8847b007d0096007803d009e0dfc00c828d0dda07140448ecf006a015c7e280251ee6068c0f684510fea1ffc3fd87f90eca1e1c4268877017e02f42f8800b0a7a1714578803d1faa1bb40e284b709f6427c1f884f914f21d042c783e31f79022602782ab001e00f4027837f051a1bb40e280890be221cc43c87650ffa131c04680571ce23b3419683fb1d91023600c800f009e00f41bf828d0dda029c0d185e1015e289c82481ed011a13ec2124089801e00f4027837f0032090414686ed0b86171c04480a70346289c82481ed042e026404684fa814f3b2c7df862d0bd6114204cc4251f8502262e385c30032003c120804f051a1bb42708a27209207b410b808d09f610947e08fbf08f60222046c4570caa023453c840a811b11b491d8fc0811315a4316859080af02642a4887b22ed006600c80cd099a00640279133007a029c21a84b5048208bc38b81dd0506084405581048033015c899804f007a029c21a84b500321d6484c8717001e09040f9808d080e02ac25181ef0112104c53d83a7007629ca044d04b04c602241f040ab8416081410884ed020d02361f3849d07c23f1c7d98fcf090229ec40a81c72095015e899803d009e029c21a84b500321d6484c800f048207cc405808d024a0f9c1fd88dd07c23f1c7d98fcf090229ec0e388148033013c01e836d048a126c12d827307f60062007c241009e00f40078a690eae211c120800f14d2013c33c867f078a03a41e18757213e00f426880570406096c06940578dba178a007d133087a00f43ab869b0d9a19fc02b87050496097c34d8467209e003a02bc03d0eae1a6c36686790cfe0f0c00e403d809e02ac01e80cd06da09940b982b6807b013c055812b0482013c055836d007a081c107403d809e02ac38b82ab03460db48c99133038a015c1df8211014e1bb42b8828d04ca09bc138833f021200f202bc04f01561c5c0f081dd0ae20aac0d180a706da464c89986ed038a041c02b905f020a0a34132826f0486) (ReplayFast.packedGroup 6 0xc240048045026200ac035802d00e2088417a8049002a30bc5f0851901be0ec40b0879b035206ac60284971869005600c82f500920c240048045026201ac01582c507362fcc6e1816101ea00a460c400980320c2404483510056003c0e4806b044248e43f68795058a005401682f5006e00640078071025200ec0c593170012057c0b08084811300540158019001e01ac01682f50612024c01d80c3011202dc08c811d001202747c58319180a0b4c5f040c385ea1ce439a8957180a02c45f091e704a902c612b91c504fa10fa049c01500320c2401bc0370001022600c8411028e100a00ac02b0032003c0e4802100d600b417a839d00ba30e413d9171013a05c44ab90ad238a005410381ef0e661b3c39a8c2f00922f8406782b70c220a1c1278181186501ae015801913fa01ac1ce839b1432003c4db406b80320c24044806b00e227f41a8896d142902260b0816313d608c4507406b80320c244fe8351142a1d4c17a802b000e01141cd88b701361fa423b87dd00d609d413d827f13ea06a41b782d105a627ac12b84bb08b500b617a8007008a0064184802d06a20e6c04d847705f500b617a8007003200b423b8019000e01ac13d806105f61044201869b017e471a035c01b055500b600c8309000e0114098802d00020184026c6e1005100b600c8309000e011409882f500590116588854d136d00b601c8000800f006446e800f01120724003801f04ae09042998049008a1354337802c808b006446e8089061200de09c84d4805b39e4005842f0d0e3c642e08f1703e600dc788401f84e6170412182410032003c25d80a900ba0b34044860311ba10447448faf008a3e9a003c019001e001c12082730976090c054805d00321704004c4110099001e00c808911ba002412b8259001e0904122824303e6001c10b80b7063e29cc08c809d00ba00b415683c509fe01ac268801f009311742018117009100b60448019001e237401682aa8013003c46e82af0482091400488e30555022600c800f14a223742df824103e61044343841b1fba3eec747803700363f7a03cc29d14d90066049801880070a940014051826a2db2026c6870161006600c85bf04e6095c676863b0112006c00c8a5119da00344e5813712350066676802b0186013403c819f03e612c425983e1048a001c06682cd033200647458f591f66246c02840cd84b214e2064c02303c9031e3e68bbe803300641a482c5118101e60268ced005642b413e91db04b2051406180f1033a01e2026c4b119da01340e480c30056024c03184b30532106c00580c713fa277c5068a130192285a063c0c7058a2efc6398c89191e03261a98884818f2ea46188c370276227c1dc8af722e23012012c39b070a0094588404d812633b401590f9214e0a64061824503e60f14026865f0cae196433984b905d608b411a929d018e054c0648c7116120f7461882e317d903262a2841d13fa0d144f540c7942a1514639404d99da00ac0498299048a0f142ac90f9214e030c149804d18722efc60c814b17e50136676802b01260a6412283c5048643e485380c302a6031c856862704fa0a8c05b816d009a049c03082f8818f33b40158093053209141e28559052615540f990f9214e030c25884b307c2031c01e806102823e9a063c43904b209ca061cced048200aa05bc3c7093102be2548c36811b2f240c8408586322fca033c1c502ae019420d8687001501960e280651536112c5364065826204cc5db404b8262179c20b81f700e222bc0e940438bfe48ac020c5ff0eb20d3c31c403582ae0102018c25b049100060188f1d00ce3c8c021826d1e1e000477e80350b3618ec794862f0ac600340188f1d0afe012c408886910e221b43dc905b0f8621dc13b85471e0a3c8405785e10796019412080e121b212641fb82df011901960188f1d00822be41518ead01fe0b244f8834513c9010e0008efd006a3ca431785630b4639ea000c0350b3618ec794862f0ac600340188f1d0082010c73d810313a609841208f0f13ca0fcc78f8587252e0004438835101b1010e01884011e3900c60188e7b04c600c473d8efd00863c9c03283fb1e3d019601a8f290c5e0192021c031080a39ea018cf23006a3ca4018800d0086171c79085c91e0a040c2b4888b0fee208c31884288083452402081f31e3a024425080351e520a341518f050b920212033c3ff1e4d01067918305006a3ca400681c2806b00d40208091235e0422020c0351e4601042008e7a8083006c0068103139500d62bc80b7003600d473d806704f100d678e8f23020600d413280511df900d605b801b001a3c8c08180351e1e038478e8f270ace18cc451804102fe2a2423940b780a6024408482a907dd004600680111395019652d8064813704c404d40ad81ca09ec0ec40ab84f60ae439a8028815309ec174409d84f60dec10680aa805309ec0b883810376090c01482590601026e1a88f0e811f009c01c8ff2811b43641ca8114810b3c8c021c631008501ee222885e80df2954182844680af1a0402b40658ace459202dc75b00b5017e11780c280bb01b40d9405b8dbe1c3a02bc363011d015608086b280a7014c008c09100220422029c2a7229100ce05b860280570034090402180421d4c3a48c90804330e43a28c3c803330e4647834d17e5002e00c800b07f2)) (q (ReplayFast.packedGroup 6 0x27d2046c067008a27f450a807713d6090401c8533026205840524079815627d203bc067008a00240498359061214cc01c813104ae0b341ac824501a2148400040678b7e029a001c50d0b7a2b143ae861d0d9a025c216825b04e6000c53b406380362b12026c0311629012e56285fd0a1a18743ae801d04f6092412d8a76805b00b430e875d0a1a0072016c03107520bd41848131005900de1308245048602a2005c0310dda00dc17a80090016012c0318366809709ec12b876d0d09002e01880090dda0bd48e7800a80831bb417a83930cd2031c1628a1680170bd420d84d50276002a01bc00904f6118a018c067009a012c03382f50062026c01b8061180a306c4fa821d0e9e1e3416287ed1832224430e80430082166c34786b30cda304a025c2f50062026c01b8ced0112301460d8a850e9e012a033c2f50062026c01b8039187a3074649821d04f61e343f687d700ce072419b807904ae2fda033c27b187a29dc858824f04ae096c1068bf702b626ec55382d100320e0c0bb82690e5645fa018c03705ea019c03b8039183a09ec03c81c90c3a1d74562850d14ee00742fe803080f309ec61e8345043a0c14676914d066e32440108aa70e6a093c3c7813102c21fb43ca87d7032a0cbc03882d10706069c89c80b303a501de55a8079011233b46028c19150a1d4c03b4079956a002403c808d180a02ae1628c18811b45d437086250c42155c04a4079956a00241b2830902620bd44fe839b00f1019e0148bdf17ee2ad4044804913d500de0338037011a00a455a804913d602846768a7c814302340148ab5009227ac5f08bf30ea606a417a817f026201fc0e980b3015502360d482f5013602840bf8131011a2f845fa83670e9e074c05980af23260022057cbe10e9e02ae5f080b1082d0236098821905ea026c1c781a901ae095c0558087011a13dc16880bd0f1a02bc3f640bd82620bd404d8c8f058a1d4c50b81d3082e02cc058c07102110236098838f011a323c0758c7e811b08641c781b90f1a31f463087ef058a2164507807b114a31ea043c25702620bd404d8c39011a27f419b851104ea09f439c8087071e06a41b787e1015f1f44185408d81ae30bc28c8257026208641c781a906d20bd407a815f02c630cc35284f71162128c1eb8187103620643ca879d011902860508a8d01262f82050c08b05ea026c1c781a9014229f455282570f1a1fa43ee80ab06120cdc288827504fa1ce41b7808785a202f4043821e8157095c166861d008601042da80d0814333b404989eb17ea012430e80430082166c347818281370d0c00c8410806f0bd4195809b0142022c01b83450691022e10d821d015500de050809f05a60e3c0d4800d011600dc0558a170d2612f43c69231129e07f43f787e9049e1c8c36c881f0fba476c508836f141609d411e843714ee0adc1f0813d03a1027e1828ced013d02ae5468ced13f900de0d4838f0142022c169800d01e602ac3f787e90286207c3ee81fd06de47b41b98275047a1c8439190ad0662093c53b82b7056a04f410680af058a00da057cc8518ce292c1f08436815703cc16981a9071e028404591d7015607fc0b380b10fc6207c06680af042a1e346458aa5095231fa057ca8d187630cc918824f23b630bc06787290e9a02ba067c6110c2a08fc3d98252819b0b4c8eb871b0e421b3c1da83311866093c16680cd0c3a1d6402185b503e9033612791db185e30e4061c807030d02c6169838f03520dbc8f6837304ea1c6c39083b5066230ec61a824f14ee0adc15a813d1872083452584d3143e30da045c2d3001a1f643ea87d3103e1f7c3f4836f23da0dcc13a823d0e3642b41da8a8d185e33b44fe808b232630e2050c2d3071e06a417a813102c2226c0a180a1015712f41998c3b0e3a22da04dc2d3071e06a404d801906aa002404f8219026205841a380a106661c843c940a185a60e3c3ea87cf0615027e169838f03522a34551821d068a1e3c3f687e90fae1f741b7837304ea1c8419b824f0661026e169838f03520d0c1b2809b151a087404f861d15460c243c780a10fd2099c3ee8427066d027e1b285b70612153c050409b871e0bd4098807986ca00b2033c38f03520da417a8c3d00ce324c0148bf7068a0b4c03c8365154e04c40b080010286479c45b8021060a36a407a8a1880f32fdc1c7836905ea00640a58aa723ce026a014c35f0d3600a2033cc3d043a0bd41c781a90d521d3c1a983b50fda1fa43eb87dd00f22fdc033809386ba006203cc6a906d20bd419582d324621d9c1b7824f00f209d46768a7703910046008809180560a2413380a080230034004801f01e601840448acf16b200441cd83a3166a2de4370842b010b2294042408981ca02aa02fd1c504ae02fc288401f80120064044801f0126435c091822f01ca00345ba8a5716e60a245ac8b410ea2093c12c834b012246cc377806f00be2acc5b74093914a002203fc1170805007e11780e5238a095c07c828900fe007a044c009114a002400c90d701c2133c042c00d01c22dd452b8b4116e62ddc04f8510801300ac004806b848214ca024cbe1058a2fca01dc275047a42b401bc08b185d0056168829080130bd400c8309005600240228131002a00dc01c917500c100de00c802d82ae000200ac02b0e720054014c2430161005631387350032) (ReplayFast.packedGroup 6 0x2e00585bf0016005618280a68017000486b800b09a9003e00b80c88017002c00090d7098a003c1848223048214cc010816b0b3e0132007c0010016007c86b834301260d842998021001e1fb43e880250392010401380150091009e0058001003e435c1b08533004a07240208021001e1fb43e88093068627ac00ac01506190096000801f21ae0d842998021007a07cc0aa80250b422852012c001003e07cc0aa879f0016435c1b085330042003c3f487dd0fda1f5c049834300920b1400a8c8f183226ec8f6824f190a476c166850108da289c56b40218002435c1c2839d03921e7c012400f8002007c86b83430a4a003c8998027044e284a007c001003e0d84049800b21ae0d0c01083b5044e285c0e48a1502a627ac0c7803713e9002e00090d7001e000c1a1800b06c6004c00083090a66088c90281c922661e7c0138385004b009416289f4804f1e3c2928c88801f000c1a1800b06c6004c0148305156a012c02e8525001e088c1da88990e3a2fdc5e18c1d191a05841698cc1004d003e4d480b9154d000e000801f060a000a005c00b005a004c00090d70611002e00587ed0fa20004007802d003e0d8c86b84d50a660e7409c866f002a0c3a016c30500c5005616882d3013a01e2007c00b001e088c0b08c770fda1e545288014804f058463b9195002b000400f81c906c603940828bc300e204e40c5400f8fd21f740098001001e44cc3cf804f0eae0d8c84f8015182e2ef40238c82802b1fb43ca8015177602ec63740158fd21f743f78859097e00fc60991ed176d004e1b28018801700a400589eb00c60122005d0d7000300b4000802700522bac5f08bf7001600540f8400b804e00a4009800b19da090403f401580260004013802915d608640168bf717c200c43f687ef0fa21e8401a8bdf04f6090408b8b9702622fb43379087061e00545f840358f4200b4000802700522fdc5758013006206a40cd8bec804f004c000803100160c140168021004e00d41d78039043206a40228be117ee2fd49068bef0daa222428b86910fde1fa410092370fba07e2022c01300160c1401680310002009c01a80390432008406b82570a22183c02287dd0fbe1fa40298c3b076a0d0c02f4053875e013461e8c2f18661b5428c869110cd01361ab878c808b002c12b85110e720cdc13a8035060a00b401880010026009c01c81a906ea0dbc02682d117860d6419d403980422c4457b8b1515d62c4c585822301ae0d5c3c685170d222c1c90c87e8806b0004005803515de02b45754035804e004c005803504ae0cdc288827b180a306c60a81b917420d6405f40358002002c0448bde804f004c000800b008a00d4044802715de301460d8bdf03e2095c11884f70fda0d6416887d1174204c41e64035808a004c01380010062002c182802d004200d457b8223076a2bac3f4825709ee1f744508336806b01140098027000200c4005803500710116000802d009a2fdc0b28bc28073004c000800b060a2f84118808706b22ea201ac1a903e21fbc3f487a10fba066c1ba8275066e095c5f64027868608c409740138002002c182802d004233b45238aa3151a29f455383ad01ae095c0148a99066e2a9428c861104ea09ec54286d506ea1f743ef87e910ce07c4348834304622a72000c03100160c14016802119da00045238a8d154e022c1208a6d068a22dc04f87ed0fde2a143e887a104f629b40328a9b0cde421c1878015153d000612080010062002c0098af680030584018800b060a00b4010822306960ed43f687e90fae1f74022800104ea090401c85e717420dd45e1401399da019401a400180160c14016912d0c42000415582450c0500061a5800b060a00b4010822300620ed43f687d7066e096402280cb018a0edc0298241215a44b431090a101660d2c182802104460ed43f687d7066e093c911873501ca33b401c8001046e1f94285808f004e065c21840018396004c000817902622ee2029c34b00160c140168021044600c41da87ed0fae0114676811b000209040328038808b09ec8a683370e6a093c12c832f05a20e0c1f281bb076e44e2018c00b01120182016c241005a002c04480610dda00e40188ba9065633b4536811701ce0c145df8753076a1fb43ca816101822eda01cc32b00c233b41828a4716222bdc5778ae10446045c0b0878f05a61fb43f487d70fba0cbc199824f0e42113c19b402d801602240308ced060a090401680d704ae00a419b8511027e026c13a80530e7200e45238b1115ee2c4c5778b0704461e3c3f787e910b21f7403d9145161e2c34525805b09fa05743bb4039801600b412080290136035c04480610dda33b41828031177e2f045368ba9176a039c3c787ef10b201ec4528bbc805b0904005808919da2f7c5758a7d01422e5a005c00b00ce0114376803100d5002e0338009039201dc1208533011a0124005802d06ca30ec0c78037180900b6005806700ee02340248241007214cc0048343008a0c241b3813102c200b43958735012e301410482d31b5203d204bc7350dd6452c0da8c3501ba14541e9400b80ce01dc0468049008a090401c8533004200240058365061204c40b083d08017019c02281c9011a0b1403b8049048214cc647818f00163062046c067048214cc03b81c9001201144f5808d06120d9450b818f0016))) (q (q (ReplayFast.packedGroup 5 0x14d488b40078002000c006835f16ee2d643a7809314ae088c1ac8b350d4a2dbc0888b6c800700040708003028e000c528800d0002006452b8b4102c2000c070801f00122dd40088acf0a2208645ac824f0ea60d2c3c787ed0fae488c5b784a716e633ac5b640038002006407080030012144412b80848007000400685bf00062d0412b82dd22d609cc8cf922a800700040068b770032295c5ac8357060a272c8ca8b7307b201bc081920300fa0f5c0c940018002000c00580070b7e007a005c0030b7a003a003c3430016001c8ed8c2f0a320004001803d187a166c61d8743002a2f841d88693002e30e43088037180a1b541d58054802f16fc0014015800616fc0058001000600f41ac8ba901262a3461e8c3b000e476c61790d713fa252c4a48c390562184401b8c05075e01cc619831102f5003e000801f0d96000a003c003000209a413580068007002c0008017002a30ec001800f13fa03942a78104801f002c00a8c3b00060d8c5d4802917c2006c01b8c0505a6003c02e8ac51872004c5468343002e30f40108465065e093c8ed82b7185e09d464f87e3103e030a010c00b002a30ec0018363175200a45f0801b006e3014169800f187a1b5402e8ac5187200343ec87d5103e1f7c0f4803b06e1006e00580151876155c00140158002005400f830500360054000863b003d005600a826105990056005800f187a000401180151872435c4fe802517c200dc0108c04804b005c005800f187a252c4a480d704ae024c16e8c2f056e2a345d4861101be09d413d806d180a0ebc0398c3302f60b444588c9f242e28843f140238002435c053800b0002435c4fe8103001e30e401982b10a4e1b4200bc00f00021874310801f0066005a010c18f0131005e000861d001630e439a8957001e1684120805c801f002c00091330f3e07cc61b8c050a260ebc010801f187205541a190d70ea227f40408229001e1ce4307872f0e6a1894313862106da289c84f8095185e198c2708c351876037c1ef90bf092606bc619885110ba0f5c3d2884102be2fec265400f8042002c0009133186e007c86b8081068607cc0aa8c39001e2f8400b80251876004c3ab80570612427c5d48c31010614aa00bc017004602da012c00b000244cc61b90d713fa08a41308693001600048998c370ea21e7c60283af0a26476c2f782bb185e11b406e80ed0c2230d40d786d910c207544288a8d0a5e051427080b4801f00840058001226630dc86b808113fa30e43a8879f180a0ebc06b8257012600a4617800f0bde0adc1848c3b01be11b413a807b186a21440d786d90fba03dc1bb8c3305a205ea010c61d0085) (ReplayFast.packedGroup 3 0x28a002d195000200345bb800516b2002412d824f0b7e001c00180e116e600bc1b08b3500162de43ac911706362db43c28b6e80170004006800306c22cd40038b410d26001418289cb16b2089c1a181b0800b002412d85bf001a000418280030a8218ec08983bd00de03c4034800480130004070846100020034182919516e6272c5ac822701c20adc0018b7900122ddc56285d907920012004c001001a000c1a1800700a22d02003c00104ae0a2401585bf0002038412b82bb0422001c1a082d100060a24015800d0126295c5ac822306b22cd41af8b77068600245bc839d247219a43f687d10619002615b875900ea)) (q (ReplayFast.packedGroup 1 0x24127825b16b2089c002801306c61d74562805914ae2cd42f28b7902c21d241ce92390fda1fac3eb8887066a0cbc347872105a600743808b4d0dd6) (ReplayFast.packedGroup 0 0x1000a02440014005800200340038b4100060d0c07083051396))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27570 : (runProg 6 (evenMask 217) (s27570,get4 s27570 0) p27570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h82 h84 h87 h88 h94 h96 h100 h102 h104 h106 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s27570 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R Z7730 u94 94),(R u1 Z3 1)⟩,⟨(R u15 Z741 15),(R (R Z4852 u96 96) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5647,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2797,Z6555,Z2797,Z2797⟩⟩,⟨⟨(R u84 Z175 84),Z3830,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1057,Z4989,Z1057,Z1057⟩,⟨Z2144,(R (R Z5806 u38 38) u102 102),Z2144,Z2144⟩,⟨Z3004,Z6747,Z3004,Z3004⟩⟩,⟨⟨Z371,Z4188,Z371,Z371⟩,⟨Z1298,(R Z5145 u96 96),Z1298,Z1298⟩,⟨Z2384,Z5995,Z2384,Z2384⟩,⟨Z3201,Z7062,Z3201,Z3201⟩⟩,⟨⟨Z567,(R Z4660 u106 106),Z567,Z567⟩,⟨(R (R Z1497 u94 94) u95 95),Z5395,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2594,Z6256,Z2594,Z2594⟩,⟨Z3375,(R Z7446 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,Z7786,(R u65 Z27 65)⟩,⟨(R u15 Z763 15),Z4879,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1919 u102 102),(R Z5692 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 (R u87 Z2847 87) 127),Z6595,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3875,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1096,(R (R Z5025 u38 38) u102 102),Z1096,Z1096⟩,⟨(R u108 Z2224 108),Z5823,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3061 127),(R Z6867 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4388 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u82 Z1328 82),(R Z5175 u106 106),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6032,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),(R Z7120 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4737,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1515,(R (R Z5523 u38 38) u102 102),Z1515,Z1515⟩,⟨(R Z2669 u20 20),Z6339,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3456,Z7630,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 (R u82 Z901 82) 84),Z4902,(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨(R Z2028 u104 104),(R Z5726 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6640 u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4007 u96 96),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1197 24),Z5048,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2304,(R Z5848 u106 106),Z2304,Z2304⟩,⟨(R u108 Z3109 108),Z6943,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z484,Z4484,Z484,Z484⟩,⟨(R Z1393 u95 95),(R (R Z5343 u38 38) u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2516 49),Z6092,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3264,(R Z7156 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z659 79),Z4767,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5557 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 (R u84 Z2693 84) 100),(R Z6449 u94 94),(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,⟨Z3547,Z7661,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 (R u82 Z998 82) 84),Z4948,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z2104,(R (R Z5790 u38 38) u102 102),Z2104,Z2104⟩,⟨Z2961,Z6696,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z315 15),(R Z4096 u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1268,(R (R Z5106 u38 38) u102 102),Z1268,Z1268⟩,⟨Z2348,Z5872,Z2348,Z2348⟩,⟨(R u127 Z3154 127),(R Z6991 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4609 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u84 Z1434 84),(R Z5368 u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2541,(R Z6144 u104 104),Z2541,Z2541⟩,⟨(R u127 Z3298 127),(R Z7350 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z710,(R Z4819 u106 106),Z710,Z710⟩,⟨(R Z1787 u36 36),(R (R (R Z5599 u38 38) u96 96) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2745 113),(R Z6496 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3593,(R Z7689 u94 94),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R Z7741 u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z746 79),(R Z4858 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,(R (R Z5656 u96 96) u106 106),Z1871,Z1871⟩,⟨(R Z2803 u102 102),Z6563,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u100 Z182 100),Z3848,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u87 Z1065 87),Z4997,(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2154,(R (R Z5811 u38 38) u102 102),Z2154,Z2154⟩,⟨(R Z3015 u106 106),(R Z6818 u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4280 u38 38) u102 102),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1307,(R (R (R Z5158 u38 38) u102 102) u106 106),Z1307,Z1307⟩,⟨(R Z2397 u106 106),(R Z6004 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3214,(R Z7096 u94 94),Z3214,Z3214⟩⟩,⟨⟨Z579,Z4680,Z579,Z579⟩,⟨Z1503,Z5404,Z1503,Z1503⟩,⟨(R u49 Z2598 49),Z6272,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,Z7488,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3694,Z7807,(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z767 15),(R Z4884 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,Z5704,Z1977,Z1977⟩,⟨Z2859,(R Z6604 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),Z3881,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u82 Z1121 82),(R Z5029 u106 106),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u108 Z2275 108),Z5828,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3071,Z6881,Z3071,Z3071⟩⟩,⟨⟨Z459,Z4412,Z459,Z459⟩,⟨(R Z1337 u94 94),Z5186,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2475 u44 44),(R Z6060 u94 94),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3247 63),(R Z7126 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4742 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1519,(R (R (R Z5533 u38 38) u96 96) u102 102),Z1519,Z1519⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6407 u94 94),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3463,(R Z7637 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 (R u82 Z905 82) 84),Z4916,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z2040,(R (R Z5733 u96 96) u106 106),Z2040,Z2040⟩,⟨(R u49 Z2921 49),Z6659,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z284,Z4028,Z284,Z284⟩,⟨(R u24 (R (R Z1204 u20 20) u23 23) 24),Z5054,(R u24 (R (R Z1204 u20 20) u23 23) 24),(R u24 (R (R Z1204 u20 20) u23 23) 24)⟩,⟨Z2315,(R Z5852 u106 106),Z2315,Z2315⟩,⟨(R u108 Z3116 108),Z6973,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z491,(R (R (R Z4517 u38 38) u96 96) u102 102),Z491,Z491⟩,⟨Z1398,Z5350,Z1398,Z1398⟩,⟨(R u49 Z2524 49),Z6100,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),Z7162,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z680,(R Z4788 u96 96),Z680,Z680⟩,⟨Z1712,Z5563,Z1712,Z1712⟩,⟨(R u49 Z2707 49),Z6456,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3557,(R Z7669 u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1005 84),Z4966,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2121,(R (R Z5794 u38 38) u102 102),Z2121,Z2121⟩,⟨Z2978,Z6707,Z2978,Z2978⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z4112,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1280,(R Z5116 u96 96),Z1280,Z1280⟩,⟨Z2354,Z5918,Z2354,Z2354⟩,⟨(R u127 Z3165 127),Z7000,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4617 u38 38) u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1447,(R Z5372 u96 96),Z1447,Z1447⟩,⟨(R u49 Z2547 49),Z6156,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3320,(R Z7381 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z720 u94 94),(R Z4827 u96 96),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u100 Z1797 100),(R Z5606 u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2768,(R Z6512 u94 94),Z2768,Z2768⟩,⟨Z3614,(R Z7694 u94 94),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3666,(R Z7752 u104 104),(R u1 Z15 1)⟩,⟨(R u79 Z751 79),(R (R Z4871 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1892 u38 38),(R Z5662 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2814 63),Z6571,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3860,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u24 Z1079 24),(R Z5007 u96 96),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2189,(R (R Z5815 u38 38) u102 102),Z2189,Z2189⟩,⟨(R u63 Z3024 63),(R (R Z6832 u94 94) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4296,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1312 u18 18),(R (R Z5162 u38 38) u102 102),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2401,Z6016,Z2401,Z2401⟩,⟨(R Z3225 u94 94),Z7108,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z589 u44 44),Z4700,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1507,Z5416,Z1507,Z1507⟩,⟨(R u113 Z2622 113),Z6291,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3432,(R (R Z7581 u94 94) u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3701,(R Z7831 u104 104),(R u1 Z39 1)⟩,⟨(R u79 Z788 79),(R Z4888 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1984,(R (R (R (R Z5718 u38 38) u96 96) u102 102) u106 106),Z1984,Z1984⟩,⟨(R u24 Z2875 24),Z6616,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z244,Z3886,Z244,Z244⟩,⟨(R u87 Z1171 87),(R Z5037 u106 106),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5838 u106 106),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z3092 u44 44),Z6895,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z471,Z4440,Z471,Z471⟩,⟨Z1363,Z5328,Z1363,Z1363⟩,⟨(R Z2479 u44 44),Z6068,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3251 127),Z7133,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z643,Z4754,Z643,Z643⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5540 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6416,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3500,(R Z7642 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z939 u20 20) u23 23),Z4938,(R (R Z939 u20 20) u23 23),(R (R Z939 u20 20) u23 23)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5740 u96 96),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2940 113),Z6667,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z294,Z4039,Z294,Z294⟩,⟨Z1235,Z5080,Z1235,Z1235⟩,⟨Z2330,Z5856,Z2330,Z2330⟩,⟨(R u63 Z3126 63),Z6980,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z502,(R Z4544 u96 96),Z502,Z502⟩,⟨Z1406,Z5358,Z1406,Z1406⟩,⟨(R u113 Z2528 113),Z6124,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),Z7172,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z691,Z4793,Z691,Z691⟩,⟨(R Z1736 u36 36),(R Z5571 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2719 49),Z6472,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3566,Z7675,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨(R u84 (R u82 Z1012 82) 84),Z4974,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R Z2130 u106 106),(R (R (R Z5798 u38 38) u102 102) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2986,Z6719,Z2986,Z2986⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z4140,(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨(R Z1286 u81 81),Z5134,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2361,Z5955,Z2361,Z2361⟩,⟨Z3184,(R Z7021 u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z544 79),Z4628,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1469,(R (R Z5385 u38 38) u102 102),Z1469,Z1469⟩,⟨(R u113 Z2570 113),Z6164,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3326,(R Z7427 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z727 15),Z4835,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1817,(R (R Z5620 u38 38) u102 102),Z1817,Z1817⟩,⟨(R Z2778 u38 38),(R Z6532 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3619,(R (R Z7712 u94 94) u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,Z7758,(R u65 Z21 65)⟩,⟨(R u15 Z759 15),(R (R Z4875 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1897,(R (R Z5677 u38 38) u102 102),Z1897,Z1897⟩,⟨(R u127 Z2837 127),Z6580,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3866,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1086,(R (R Z5021 u38 38) u102 102),Z1086,Z1086⟩,⟨(R Z2212 u44 44),(R Z5819 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3049 127),(R Z6838 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4307,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1318,Z5168,Z1318,Z1318⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6024,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3229 u94 94),Z7116,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u108 Z595 108),Z4720,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1511,(R Z5514 u106 106),Z1511,Z1511⟩,⟨Z2645,Z6311,Z2645,Z2645⟩,⟨Z3445,(R Z7590 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,Z7852,(R u65 Z62 65)⟩,⟨(R Z810 u96 96),Z4898,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z2002,(R (R (R Z5722 u38 38) u96 96) u102 102),Z2002,Z2002⟩,⟨(R Z2907 u88 88),Z6624,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z269 u38 38),Z3988,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z5042,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2300,(R Z5843 u106 106),Z2300,Z2300⟩,⟨(R Z3096 u44 44),Z6930,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z475,Z4456,Z475,Z475⟩,⟨(R Z1388 u95 95),Z5334,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u49 Z2509 49),Z6080,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),Z7144,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4761 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5553 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6436,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,⟨Z3517,Z7650,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3762,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 (R u84 Z949 84) 87),Z4944,(R u87 (R u84 Z949 84) 87),(R u87 (R u84 Z949 84) 87)⟩,⟨Z2084,(R Z5750 u96 96),Z2084,Z2084⟩,⟨(R u113 Z2953 113),Z6672,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4072,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1262,Z5086,Z1262,Z1262⟩,⟨Z2343,Z5865,Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R Z6986 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z509 u106 106),(R (R (R Z4596 u38 38) u102 102) u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u84 Z1422 84),(R (R (R Z5364 u38 38) u96 96) u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2534 113),Z6135,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),(R Z7336 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z697,Z4813,Z697,Z697⟩,⟨Z1782,Z5583,Z1782,Z1782⟩,⟨(R u113 Z2733 113),Z6488,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3578,Z7684,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3816,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1048,Z4978,Z1048,Z1048⟩,⟨Z2135,(R (R Z5802 u38 38) u102 102),Z2135,Z2135⟩,⟨Z2992,Z6736,Z2992,Z2992⟩⟩,⟨⟨Z360,Z4160,Z360,Z360⟩,⟨Z1291,(R Z5140 u96 96),Z1291,Z1291⟩,⟨(R Z2372 u38 38),Z5984,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3196,Z7034,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z556 79),Z4648,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,(R (R Z5389 u38 38) u102 102),Z1491,Z1491⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6244,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3353,(R Z7440 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z732 15),Z4845,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5625 u106 106),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2788,Z6540,Z2788,Z2788⟩,⟨Z3635,(R (R Z7717 u94 94) u104 104),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R Z7731 u94 94),(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R Z4853 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1860 100),Z5650,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2800 u102 102),Z6556,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u100 Z176 100),Z3842,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1058,(R Z4991 u96 96),Z1058,Z1058⟩,⟨Z2145,(R (R Z5807 u38 38) u102 102),Z2145,Z2145⟩,⟨(R Z3012 u106 106),(R Z6768 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u24 Z372 24),Z4260,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1300,(R Z5146 u96 96),Z1300,Z1300⟩,⟨Z2390,Z5996,Z2390,Z2390⟩,⟨Z3208,Z7067,Z3208,Z3208⟩⟩,⟨⟨Z568,(R Z4664 u106 106),Z568,Z568⟩,⟨(R Z1499 u95 95),(R Z5397 u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2595 49),Z6260,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3376,Z7451,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,Z7793,(R u65 Z28 65)⟩,⟨(R u15 Z764 15),Z4880,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1920 u102 102),Z5693,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2849 127),Z6596,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u82 Z1108 82),(R (R Z5026 u38 38) u102 102),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2241,Z5824,Z2241,Z2241⟩,⟨(R u127 Z3062 127),Z6870,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4396 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u82 Z1329 82),(R Z5177 u106 106),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2454,Z6040,Z2454,Z2454⟩,⟨(R u63 Z3238 63),(R (R Z7121 u94 94) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4738,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1516,(R Z5525 u106 106),Z1516,Z1516⟩,⟨(R (R Z2670 u20 20) u36 36),Z6340,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3458,(R Z7633 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3735,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u84 (R u82 Z902 82) 84),Z4905,(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨Z2029,(R Z5728 u96 96),Z2029,Z2029⟩,⟨Z2912,(R Z6644 u104 104),Z2912,Z2912⟩⟩,⟨⟨Z275,(R Z4008 u96 96),Z275,Z275⟩,⟨(R u24 Z1198 24),Z5050,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2312,(R Z5849 u106 106),Z2312,Z2312⟩,⟨(R u108 Z3111 108),Z6944,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z485,Z4492,Z485,Z485⟩,⟨Z1394,Z5344,Z1394,Z1394⟩,⟨(R u49 Z2517 49),Z6095,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3265 63),(R Z7157 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4785,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5558 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,(R Z6451 u94 94),Z2700,Z2700⟩,⟨Z3551,Z7663,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 (R u82 Z999 82) 84),Z4949,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2107,(R (R Z5791 u38 38) u102 102),Z2107,Z2107⟩,⟨Z2965,Z6700,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z318 15),Z4100,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1273,(R Z5108 u106 106),Z1273,Z1273⟩,⟨Z2349,Z5882,Z2349,Z2349⟩,⟨(R u127 Z3162 127),(R Z6994 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4611 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u84 Z1435 84),(R Z5369 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2542 49),Z6147,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,(R Z7351 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z715,Z4822,Z715,Z715⟩,⟨(R Z1788 u36 36),(R Z5600 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2750,(R Z6500 u94 94),Z2750,Z2750⟩,⟨Z3595,(R (R Z7690 u94 94) u104 104),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3661,Z7744,(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R (R Z4868 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1885,(R Z5659 u96 96),Z1885,Z1885⟩,⟨(R Z2804 u102 102),Z6564,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3854,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z1074 u81 81),Z5001,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2155,(R (R Z5812 u38 38) u102 102),Z2155,Z2155⟩,⟨(R Z3016 u106 106),(R Z6822 u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4284,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1309 u18 18),(R (R Z5159 u38 38) u102 102),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R Z2398 u102 102),Z6007,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3217,(R Z7100 u104 104),Z3217,Z3217⟩⟩,⟨⟨Z586,Z4684,Z586,Z586⟩,⟨Z1504,Z5406,Z1504,Z1504⟩,⟨(R u49 Z2606 49),Z6280,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3417,(R Z7567 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3696,Z7814,Z35⟩,⟨(R u15 Z768 15),(R Z4885 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1978,Z5706,Z1978,Z1978⟩,⟨Z2870,Z6607,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z232 65),Z3882,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5030,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5833,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3073,Z6886,Z3073,Z3073⟩⟩,⟨⟨Z460,Z4424,Z460,Z460⟩,⟨Z1341,Z5189,Z1341,Z1341⟩,⟨(R Z2476 u44 44),Z6063,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3248 127),(R Z7127 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4744 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1520,(R (R Z5535 u96 96) u106 106),Z1520,Z1520⟩,⟨(R u100 Z2679 100),(R Z6408 u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3465,(R Z7639 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3745,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u84 (R u82 Z906 82) 84),Z4917,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z2050,(R (R Z5735 u96 96) u106 106),Z2050,Z2050⟩,⟨(R u49 Z2929 49),Z6660,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z285,Z4032,Z285,Z285⟩,⟨(R u24 (R (R Z1205 u20 20) u23 23) 24),Z5074,(R u24 (R (R Z1205 u20 20) u23 23) 24),(R u24 (R (R Z1205 u20 20) u23 23) 24)⟩,⟨Z2318,Z5853,Z2318,Z2318⟩,⟨(R u108 Z3117 108),Z6974,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z496,(R (R (R Z4519 u38 38) u96 96) u102 102),Z496,Z496⟩,⟨Z1400,(R Z5352 u96 96),Z1400,Z1400⟩,⟨(R u113 Z2525 113),Z6108,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),Z7169,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z688,(R (R Z4790 u38 38) u102 102),Z688,Z688⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5567 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2712 49),Z6460,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3559,(R Z7670 u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1006 84),(R Z4968 u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2122,(R (R Z5795 u38 38) u102 102),Z2122,Z2122⟩,⟨Z2980,Z6708,Z2980,Z2980⟩⟩,⟨⟨(R u79 Z341 79),Z4120,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1282 u81 81),(R (R Z5118 u38 38) u102 102),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2355,Z5922,Z2355,Z2355⟩,⟨(R u127 Z3166 127),(R Z7018 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4620 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,(R (R Z5382 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u49 Z2549 49),Z6159,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3321,Z7387,Z3321,Z3321⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4829 u38 38) u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u100 Z1799 100),(R Z5607 u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2774 u38 38),(R Z6520 u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3615,(R Z7695 u94 94),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R Z7753 u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z753 79),(R (R Z4872 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1893 u38 38),(R (R (R Z5673 u38 38) u102 102) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2820 63),Z6572,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3861,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u24 Z1080 24),(R Z5009 u96 96),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2203,(R (R Z5816 u38 38) u102 102),Z2203,Z2203⟩,⟨(R u63 Z3025 63),(R Z6835 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4300,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1314 u18 18),(R (R Z5163 u38 38) u102 102),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6019,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3226 u94 94),(R Z7111 u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z590 u44 44),Z4708,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1508,Z5417,Z1508,Z1508⟩,⟨(R u113 Z2632 113),Z6292,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3433,(R Z7584 u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3703,(R Z7832 u104 104),(R u1 Z40 1)⟩,⟨(R u79 Z789 79),Z4891,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1989,(R (R (R Z5719 u38 38) u96 96) u102 102),Z1989,Z1989⟩,⟨(R u24 Z2878 24),Z6619,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z247,(R (R Z3938 u38 38) u102 102),Z247,Z247⟩,⟨(R u87 Z1174 87),(R Z5038 u106 106),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5839 u106 106),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3093,Z6899,Z3093,Z3093⟩⟩,⟨⟨Z472,(R Z4444 u106 106),Z472,Z472⟩,⟨Z1364,(R Z5329 u96 96),Z1364,Z1364⟩,⟨(R u108 Z2492 108),Z6071,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3253 127),Z7134,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4756,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u24 Z1617 24),(R Z5541 u96 96),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u100 Z2685 100),Z6420,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3501,(R Z7645 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z940 u20 20) u23 23),Z4939,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R Z2055 u36 36),(R Z5744 u96 96),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2943 113),Z6668,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4040,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1236,(R Z5081 u106 106),Z1236,Z1236⟩,⟨Z2331,Z5857,Z2331,Z2331⟩,⟨(R u63 Z3127 63),Z6981,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z506,(R Z4548 u96 96),Z506,Z506⟩,⟨Z1407,Z5359,Z1407,Z1407⟩,⟨(R u113 Z2530 113),(R Z6128 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R Z7296 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z692,Z4796,Z692,Z692⟩,⟨(R Z1737 u38 38),Z5577,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2727 113),Z6480,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3572,Z7677,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z146,Z3810,Z146,Z146⟩,⟨(R (R u84 Z1021 84) u88 88),Z4975,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R Z2131 u106 106),(R (R (R Z5799 u38 38) u102 102) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2987,(R Z6720 u94 94),Z2987,Z2987⟩⟩,⟨⟨Z353,(R Z4145 u96 96),Z353,Z353⟩,⟨(R Z1287 u81 81),Z5136,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2364,Z5956,Z2364,Z2364⟩,⟨Z3189,Z7023,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z550 79),Z4632,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,(R (R Z5386 u38 38) u102 102),Z1470,Z1470⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6167,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3327,Z7431,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z728 15),Z4836,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5622 u38 38) u102 102),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2779 u38 38),Z6535,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3620,(R (R Z7714 u94 94) u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,Z7765,(R u65 Z23 65)⟩,⟨(R u15 Z760 15),(R Z4876 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,(R (R Z5678 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u127 Z2840 127),Z6587,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3868,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1090 24),(R (R (R Z5022 u38 38) u102 102) u106 106),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2214 u44 44),(R Z5820 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),Z6842,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4308,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u82 Z1322 82),(R Z5172 u106 106),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6027,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3232 63),Z7117,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z602,Z4724,Z602,Z602⟩,⟨Z1512,Z5518,Z1512,Z1512⟩,⟨Z2647,Z6312,Z2647,Z2647⟩,⟨Z3451,(R Z7614 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4899,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2003,(R (R (R Z5723 u38 38) u96 96) u102 102),Z2003,Z2003⟩,⟨(R (R Z2908 u88 88) u104 104),Z6627,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R Z270 u38 38),Z3996,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z5043,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2301,(R Z5844 u106 106),Z2301,Z2301⟩,⟨(R u108 Z3100 108),Z6934,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z478,Z4460,Z478,Z478⟩,⟨(R Z1389 u95 95),Z5337,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 Z2510 49),Z6087,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),Z7146,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4763,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5554 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2690 100),Z6440,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3521,Z7651,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u87 (R u84 Z950 84) 87),(R Z4945 u106 106),(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨Z2089,(R Z5751 u96 96),Z2089,Z2089⟩,⟨(R u113 Z2955 113),Z6691,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4080 u96 96),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1264,Z5087,Z1264,Z1264⟩,⟨Z2344,Z5867,Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R Z6988 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4600 u38 38) u102 102),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1423,(R Z5365 u96 96),Z1423,Z1423⟩,⟨(R u113 Z2535 113),Z6136,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3293 127),(R Z7343 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z702,Z4814,Z702,Z702⟩,⟨Z1783,Z5585,Z1783,Z1783⟩,⟨(R u113 Z2738 113),Z6491,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3579,Z7685,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3817,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u87 Z1051 87),(R Z4980 u96 96),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2141,(R (R Z5803 u38 38) u102 102),Z2141,Z2141⟩,⟨Z2995,(R Z6737 u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u24 Z365 24),(R Z4164 u106 106),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1292,(R (R Z5141 u96 96) u106 106),Z1292,Z1292⟩,⟨(R Z2373 u38 38),(R Z5988 u94 94),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3197,Z7036,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z557 79),(R Z4652 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5390 u106 106),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2575 113),Z6248,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3355,(R Z7441 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z734 15),Z4847,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5634 u106 106),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2790,(R Z6544 u104 104),Z2790,Z2790⟩,⟨Z3637,(R Z7719 u94 94),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R Z7732 u94 94),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R Z4856 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2801,Z6559,Z2801,Z2801⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3843,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u87 Z1063 87),(R (R Z4993 u38 38) u102 102),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2146,(R (R Z5808 u38 38) u102 102),Z2146,Z2146⟩,⟨Z3013,(R Z6782 u94 94),Z3013,Z3013⟩⟩,⟨⟨(R Z400 u88 88),Z4264,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1301,(R Z5147 u96 96),Z1301,Z1301⟩,⟨(R (R Z2395 u102 102) u106 106),Z5999,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3209,(R Z7071 u94 94),Z3209,Z3209⟩⟩,⟨⟨Z576,(R Z4672 u106 106),Z576,Z576⟩,⟨Z1501,(R Z5400 u106 106),Z1501,Z1501⟩,⟨(R u49 Z2596 49),Z6264,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3378,(R Z7470 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R Z7799 u104 104),(R u65 Z30 65)⟩,⟨(R u15 Z765 15),Z4881,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1922 u102 102),Z5694,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 (R u87 Z2850 87) 127),Z6599,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3879,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u82 Z1109 82),(R (R Z5027 u38 38) u102 102),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5826,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3063 127),Z6873,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4400,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1330,Z5178,Z1330,Z1330⟩,⟨Z2468,Z6052,Z2468,Z2468⟩,⟨(R u63 Z3239 63),(R Z7124 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z612,Z4739,Z612,Z612⟩,⟨Z1517,Z5528,Z1517,Z1517⟩,⟨(R (R Z2671 u20 20) u36 36),Z6348,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3460,(R Z7635 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 (R u82 Z903 82) 84),(R Z4910 u96 96),(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨Z2038,(R Z5729 u96 96),Z2038,Z2038⟩,⟨(R u49 Z2917 49),(R Z6648 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z276,(R (R Z4016 u38 38) u102 102),Z276,Z276⟩,⟨(R u24 Z1202 24),Z5051,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2313,(R Z5850 u106 106),Z2313,Z2313⟩,⟨(R u108 Z3113 108),(R Z6960 u94 94),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z486,Z4500,Z486,Z486⟩,⟨Z1395,(R Z5345 u106 106),Z1395,Z1395⟩,⟨(R u49 Z2518 49),Z6096,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),Z7159,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z671,Z4786,Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5559 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2701 49),(R Z6452 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3553,Z7664,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z4950,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2108,(R (R Z5792 u38 38) u102 102),Z2108,Z2108⟩,⟨Z2972,Z6703,Z2972,Z2972⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z4104,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1274,Z5112,Z1274,Z1274⟩,⟨Z2351,Z5890,Z2351,Z2351⟩,⟨(R u127 Z3163 127),Z6995,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4612 u38 38) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u84 Z1440 84),(R Z5370 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2543 49),Z6148,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,Z7356,Z3318,Z3318⟩⟩,⟨⟨(R Z718 u94 94),Z4823,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1789 u36 36),(R (R Z5601 u96 96) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2753,(R Z6504 u94 94),Z2753,Z2753⟩,⟨Z3596,(R Z7691 u94 94),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3663,Z7747,(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1886,(R Z5660 u96 96),Z1886,Z1886⟩,⟨(R Z2805 u102 102),Z6567,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u84 Z184 84),Z3858,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1076,(R (R (R Z5003 u38 38) u96 96) u102 102),Z1076,Z1076⟩,⟨Z2156,(R (R Z5813 u38 38) u102 102),Z2156,Z2156⟩,⟨(R Z3017 u106 106),Z6827,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4288 u106 106),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1310 u18 18),(R (R Z5160 u38 38) u102 102),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6008,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3220,Z7103,Z3220,Z3220⟩⟩,⟨⟨(R Z587 u44 44),Z4692,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1505,Z5407,Z1505,Z1505⟩,⟨(R u49 Z2610 49),Z6284,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3418,(R Z7571 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3697,(R Z7819 u104 104),(R u1 Z36 1)⟩,⟨(R u79 Z785 79),(R Z4886 u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1980,Z5707,Z1980,Z1980⟩,⟨Z2871,Z6608,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z237 65),Z3883,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1167 87),Z5031,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5834,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3082,(R Z6890 u94 94),Z3082,Z3082⟩⟩,⟨⟨Z462,(R Z4428 u96 96),Z462,Z462⟩,⟨Z1343,Z5190,Z1343,Z1343⟩,⟨(R Z2477 u44 44),Z6064,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3249 127),(R Z7130 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4748,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5538 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u84 Z2680 84),Z6411,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3467,(R Z7640 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3746,Z88,Z88⟩,⟨(R u82 (R Z915 u81 81) 82),Z4918,(R u82 (R Z915 u81 81) 82),(R u82 (R Z915 u81 81) 82)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5737 u96 96) u106 106),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2930 49),Z6663,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z287,Z4036,Z287,Z287⟩,⟨(R u24 (R Z1206 u23 23) 24),Z5076,(R u24 (R Z1206 u23 23) 24),(R u24 (R Z1206 u23 23) 24)⟩,⟨Z2319,Z5854,Z2319,Z2319⟩,⟨Z3119,(R Z6975 u104 104),Z3119,Z3119⟩⟩,⟨⟨Z497,(R (R (R Z4520 u38 38) u96 96) u102 102),Z497,Z497⟩,⟨Z1401,(R (R Z5354 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u113 Z2526 113),Z6112,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),Z7170,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z689,Z4791,Z689,Z689⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5568 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2713 49),Z6464,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3561,(R Z7671 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R Z4970 u38 38) u102 102),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z2125,(R (R (R Z5796 u38 38) u102 102) u106 106),Z2125,Z2125⟩,⟨Z2981,Z6712,Z2981,Z2981⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z4128,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R Z1283 u81 81),(R Z5127 u96 96),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2358,Z5930,Z2358,Z2358⟩,⟨Z3177,(R Z7019 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z539 79),(R Z4621 u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1454,(R (R (R Z5383 u38 38) u102 102) u106 106),Z1454,Z1454⟩,⟨(R u113 Z2568 113),Z6160,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3324,(R Z7412 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R Z722 u94 94),(R Z4831 u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 Z1800 100),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2776 u38 38),(R Z6524 u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3616,(R Z7696 u94 94),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,Z7755,(R u65 Z19 65)⟩,⟨(R u79 Z755 79),(R (R Z4873 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1894 u38 38),(R (R Z5674 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2823 63),(R Z6576 u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z194,Z3863,Z194,Z194⟩,⟨Z1084,(R Z5010 u96 96),Z1084,Z1084⟩,⟨Z2204,(R Z5817 u106 106),Z2204,Z2204⟩,⟨(R u63 Z3037 63),(R Z6836 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4304,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u82 Z1316 82),(R (R Z5164 u38 38) u102 102),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6020,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3227 u94 94),Z7112,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z591 u44 44),Z4712,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1509,(R Z5510 u96 96),Z1509,Z1509⟩,⟨(R u113 Z2634 113),Z6304,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3434,(R Z7586 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,Z7839,(R u1 Z42 1)⟩,⟨(R u79 Z791 79),Z4894,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1998,(R (R (R Z5720 u38 38) u96 96) u102 102),Z1998,Z1998⟩,⟨Z2880,Z6620,Z2880,Z2880⟩⟩,⟨⟨Z249,Z3976,Z249,Z249⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z5039 u106 106),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z5840 u106 106),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R Z3094 u44 44),Z6900,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z473,Z4448,Z473,Z473⟩,⟨Z1366,(R (R Z5331 u38 38) u102 102),Z1366,Z1366⟩,⟨(R u108 Z2499 108),Z6072,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u127 Z3254 127),Z7136,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4757 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,(R (R Z5551 u38 38) u102 102),Z1629,Z1629⟩,⟨(R u84 Z2686 84),(R Z6424 u104 104),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3503,Z7646,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z941 u20 20),(R Z4941 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5747 u96 96),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2946 113),Z6669,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4060,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1259,Z5082,Z1259,Z1259⟩,⟨Z2339,Z5859,Z2339,Z2339⟩,⟨(R u63 Z3128 63),(R Z6982 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4592 u38 38) u102 102),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1410,Z5361,Z1410,Z1410⟩,⟨(R u113 Z2531 113),Z6131,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),Z7305,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z694,Z4797,Z694,Z694⟩,⟨(R (R Z1763 u102 102) u106 106),Z5580,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2731 113),Z6484,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3574,Z7682,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3811,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1023,Z4976,Z1023,Z1023⟩,⟨(R Z2133 u106 106),(R (R (R Z5800 u38 38) u102 102) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2989,(R Z6724 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u24 Z356 24),(R Z4147 u96 96),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1288,Z5137,Z1288,Z1288⟩,⟨Z2367,Z5960,Z2367,Z2367⟩,⟨Z3194,Z7026,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z551 79),Z4636,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,(R (R Z5387 u38 38) u102 102),Z1471,Z1471⟩,⟨(R u113 Z2572 113),Z6168,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3351,Z7432,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4840 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1847 100),(R (R Z5623 u38 38) u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2781,Z6536,Z2781,Z2781⟩,⟨Z3632,(R (R Z7715 u94 94) u104 104),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,Z7767,(R u65 Z24 65)⟩,⟨(R u15 Z761 15),Z4877,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1912,(R (R Z5679 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u127 (R u87 Z2841 87) 127),Z6588,(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3873,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1091 24),(R (R Z5023 u38 38) u102 102),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u108 Z2217 108),(R Z5821 u106 106),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3056 127),Z6847,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4312,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u82 Z1323 82),(R Z5173 u106 106),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6028,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),(R Z7118 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4733,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1513,Z5519,Z1513,Z1513⟩,⟨Z2652,Z6320,Z2652,Z2652⟩,⟨Z3452,(R Z7616 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3722,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4900,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2024 u104 104),(R (R (R Z5724 u38 38) u96 96) u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6628,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z271 u38 38),Z4000,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R u87 Z1181 87) u95 95),Z5044,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2302,(R Z5846 u106 106),Z2302,Z2302⟩,⟨(R u108 Z3105 108),(R Z6935 u94 94),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z481,Z4468,Z481,Z481⟩,⟨(R Z1390 u95 95),Z5339,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2514 49),Z6088,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R Z7152 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4765,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5555 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2691 84),Z6447,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3524,Z7657,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z951 84),Z4946,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2095,(R Z5752 u96 96),Z2095,Z2095⟩,⟨(R u113 Z2956 113),Z6692,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,(R (R Z4088 u38 38) u102 102),Z300,Z300⟩,⟨Z1265,Z5103,Z1265,Z1265⟩,⟨Z2345,Z5869,Z2345,Z2345⟩,⟨(R u127 Z3152 127),(R Z6989 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4604 u38 38) u102 102),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u84 Z1428 84),(R (R Z5366 u96 96) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2537 113),Z6139,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3295 127),(R Z7344 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z704,(R Z4815 u96 96),Z704,Z704⟩,⟨Z1785,(R Z5587 u96 96),Z1785,Z1785⟩,⟨(R u113 Z2739 113),Z6492,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3589,Z7686,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3823,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u87 Z1052 87),(R (R Z4982 u38 38) u102 102),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2142,(R (R Z5804 u38 38) u102 102),Z2142,Z2142⟩,⟨Z2998,Z6738,Z2998,Z2998⟩⟩,⟨⟨Z366,Z4172,Z366,Z366⟩,⟨Z1294,(R Z5143 u96 96),Z1294,Z1294⟩,⟨Z2377,Z5991,Z2377,Z2377⟩,⟨Z3198,(R Z7057 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z562,(R Z4656 u106 106),Z562,Z562⟩,⟨(R (R Z1495 u94 94) u95 95),Z5391,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6252 u94 94),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3357,(R Z7442 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1854 100),Z5638,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2792,Z6547,Z2792,Z2792⟩,⟨Z3639,(R Z7722 u94 94),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,Z7740,(R u1 Z6 1)⟩,⟨(R u79 Z744 79),(R Z4857 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5655 u96 96),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2802 u102 102),Z6560,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u84 Z179 84),Z3847,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u87 Z1064 87),(R Z4995 u106 106),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2153,(R (R Z5810 u38 38) u102 102),Z2153,Z2153⟩,⟨(R Z3014 u106 106),Z6791,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4272 u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1304,(R (R Z5157 u38 38) u102 102),Z1304,Z1304⟩,⟨(R (R Z2396 u102 102) u106 106),Z6000,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3211,Z7081,Z3211,Z3211⟩⟩,⟨⟨Z577,Z4676,Z577,Z577⟩,⟨Z1502,(R Z5401 u106 106),Z1502,Z1502⟩,⟨(R u49 Z2597 49),(R Z6268 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,Z7486,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,Z7804,(R u65 Z32 65)⟩,⟨(R u15 Z766 15),(R Z4883 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,Z5701,Z1923,Z1923⟩,⟨(R u127 (R u87 Z2852 87) 127),Z6600,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3880,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1112,(R (R Z5028 u38 38) u102 102),Z1112,Z1112⟩,⟨(R u108 Z2274 108),Z5827,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3068,Z6880,Z3068,Z3068⟩⟩,⟨⟨Z455,Z4408,Z455,Z455⟩,⟨(R u82 Z1334 82),Z5183,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2469,Z6056,Z2469,Z2469⟩,⟨(R u63 Z3242 63),(R Z7125 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z618,(R Z4740 u96 96),Z618,Z618⟩,⟨Z1518,Z5531,Z1518,Z1518⟩,⟨(R (R Z2672 u20 20) u36 36),Z6404,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3462,(R (R Z7636 u94 94) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3739,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u84 (R u82 Z904 82) 84),(R (R Z4912 u38 38) u102 102),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z2039,(R Z5731 u96 96),Z2039,Z2039⟩,⟨(R u49 Z2920 49),(R Z6652 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z281,(R Z4024 u106 106),Z281,Z281⟩,⟨(R u24 (R (R Z1203 u20 20) u23 23) 24),Z5053,(R u24 (R (R Z1203 u20 20) u23 23) 24),(R u24 (R (R Z1203 u20 20) u23 23) 24)⟩,⟨Z2314,(R Z5851 u106 106),Z2314,Z2314⟩,⟨(R u108 Z3114 108),(R Z6971 u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z488,Z4512,Z488,Z488⟩,⟨Z1397,Z5346,Z1397,Z1397⟩,⟨(R u49 Z2520 49),Z6099,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3267 63),Z7160,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z678,Z4787,Z678,Z678⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5562,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),Z6455,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3555,(R Z7667 u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1004 84),Z4951,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2109,(R (R Z5793 u38 38) u102 102),Z2109,Z2109⟩,⟨Z2977,Z6704,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z335 79),Z4108,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1277,Z5114,Z1277,Z1277⟩,⟨Z2352,Z5914,Z2352,Z2352⟩,⟨(R u127 Z3164 127),Z6999,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4616 u38 38) u102 102),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1443 u96 96),(R Z5371 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2544 49),Z6155,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3319,Z7361,Z3319,Z3319⟩⟩,⟨⟨Z719,Z4825,Z719,Z719⟩,⟨(R u100 Z1796 100),(R Z5605 u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2762,(R (R Z6508 u94 94) u104 104),Z2762,Z2762⟩,⟨Z3613,(R Z7693 u94 94),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R Z7748 u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R (R Z4870 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1891,(R Z5661 u96 96),Z1891,Z1891⟩,⟨Z2806,Z6568,Z2806,Z2806⟩⟩,⟨⟨(R u100 Z185 100),Z3859,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u24 Z1078 24),(R (R Z5005 u96 96) u106 106),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2159 u44 44),(R (R Z5814 u38 38) u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3018,Z6828,Z3018,Z3018⟩⟩,⟨⟨Z406,Z4292,Z406,Z406⟩,⟨Z1311,(R (R Z5161 u38 38) u102 102),Z1311,Z1311⟩,⟨(R (R Z2400 u102 102) u106 106),Z6015,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3224,(R Z7107 u94 94),Z3224,Z3224⟩⟩,⟨⟨(R Z588 u44 44),Z4696,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1506,Z5415,Z1506,Z1506⟩,⟨(R u113 Z2621 113),Z6288,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3420,Z7575,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3699,(R Z7822 u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),(R Z4887 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1983,(R (R (R Z5717 u38 38) u96 96) u102 102),Z1983,Z1983⟩,⟨(R u24 Z2872 24),Z6615,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z239 65),Z3885,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1168 87),Z5032,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5835,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3086,Z6891,Z3086,Z3086⟩⟩,⟨⟨Z463,(R (R Z4436 u38 38) u102 102),Z463,Z463⟩,⟨Z1362,Z5327,Z1362,Z1362⟩,⟨Z2478,Z6067,Z2478,Z2478⟩,⟨(R u127 Z3250 127),Z7131,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4749,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5539 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2681 100),Z6412,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3498,(R Z7641 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z917,Z4920,Z917,Z917⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5738 u96 96),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2932 49),Z6664,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z290,Z4037,Z290,Z290⟩,⟨(R u24 (R (R Z1207 u20 20) u23 23) 24),(R (R Z5079 u38 38) u102 102),(R u24 (R (R Z1207 u20 20) u23 23) 24),(R u24 (R (R Z1207 u20 20) u23 23) 24)⟩,⟨Z2326,Z5855,Z2326,Z2326⟩,⟨Z3124,Z6979,Z3124,Z3124⟩⟩,⟨⟨Z499,(R Z4524 u96 96),Z499,Z499⟩,⟨Z1404,(R Z5356 u106 106),Z1404,Z1404⟩,⟨(R u113 Z2527 113),Z6120,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),Z7171,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z690,(R Z4792 u106 106),Z690,Z690⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5569 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2717 49),(R Z6468 u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3564,(R Z7672 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,⟨(R u84 (R u82 Z1011 82) 84),(R Z4972 u106 106),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z2128,(R (R (R Z5797 u38 38) u102 102) u106 106),Z2128,Z2128⟩,⟨Z2984,Z6716,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z344 79),Z4136,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1285 u81 81),(R (R Z5129 u38 38) u102 102),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2360,Z5942,Z2360,Z2360⟩,⟨Z3183,(R Z7020 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z543 79),(R Z4624 u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1468,(R (R Z5384 u38 38) u102 102),Z1468,Z1468⟩,⟨(R u113 Z2569 113),Z6163,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3325,(R Z7423 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R Z723 u94 94),Z4834,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1808,(R (R Z5619 u38 38) u102 102),Z1808,Z1808⟩,⟨(R Z2777 u38 38),(R Z6528 u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3618,(R (R Z7705 u94 94) u104 104),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,Z7756,(R u65 Z20 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4874 u38 38) u102 102),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1896 u38 38),(R (R Z5676 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2834 127),Z6579,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3864,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1085,(R Z5011 u96 96),Z1085,Z1085⟩,⟨(R Z2210 u44 44),(R Z5818 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3045 127),(R Z6837 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4305,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1317,Z5166,Z1317,Z1317⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6023,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3228 u94 94),Z7115,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z593,Z4716,Z593,Z593⟩,⟨Z1510,(R (R Z5512 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u113 Z2636 113),(R Z6308 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3437,(R Z7587 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,Z7841,(R u1 Z44 1)⟩,⟨(R u79 Z793 79),Z4895,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2001,(R (R (R Z5721 u38 38) u96 96) u102 102),Z2001,Z2001⟩,⟨(R Z2906 u104 104),Z6623,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z261,Z3987,Z261,Z261⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z5041 u106 106),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2295,(R Z5842 u106 106),Z2295,Z2295⟩,⟨(R Z3095 u44 44),(R Z6921 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z474,Z4452,Z474,Z474⟩,⟨Z1370,(R Z5333 u106 106),Z1370,Z1370⟩,⟨(R Z2504 u104 104),Z6079,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3255 127),Z7139,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4759 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1659,(R (R (R Z5552 u38 38) u102 102) u106 106),Z1659,Z1659⟩,⟨(R u100 Z2687 100),Z6428,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3505,Z7649,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3761,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 (R u84 Z948 84) 87),(R (R Z4943 u38 38) u102 102),(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨Z2083,(R Z5749 u96 96),Z2083,Z2083⟩,⟨(R u113 Z2947 113),Z6671,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4068,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1260,Z5084,Z1260,Z1260⟩,⟨Z2342,Z5864,Z2342,Z2342⟩,⟨(R u63 Z3138 63),(R (R Z6985 u94 94) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z508 u106 106),(R (R (R Z4593 u38 38) u102 102) u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1413,Z5362,Z1413,Z1413⟩,⟨(R u113 Z2532 113),Z6132,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),(R Z7332 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z695,Z4798,Z695,Z695⟩,⟨Z1765,Z5581,Z1765,Z1765⟩,⟨(R u113 Z2732 113),Z6487,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3575,Z7683,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3813,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1046 u23 23),Z4977,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z2134 u106 106),(R (R (R Z5801 u38 38) u102 102) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2990,Z6729,Z2990,Z2990⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4156 u38 38) u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1289,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1289,Z1289⟩,⟨(R Z2369 u38 38),Z5968,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3195,Z7033,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z555 79),Z4640,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1473,(R (R Z5388 u38 38) u102 102),Z1473,Z1473⟩,⟨(R u113 Z2573 113),Z6236,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3352,(R Z7434 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z731 15),(R Z4842 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1848 100),(R (R Z5624 u38 38) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2783,Z6539,Z2783,Z2783⟩,⟨Z3633,(R (R Z7716 u94 94) u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,Z7783,(R u65 Z25 65)⟩,⟨(R u15 Z762 15),Z4878,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1918 u102 102),Z5683,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2846 127),Z6592,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3874,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 Z1092 24),(R (R Z5024 u38 38) u102 102),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u108 Z2223 108),(R Z5822 u106 106),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3057 127),(R Z6866 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4372,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1324,(R Z5174 u106 106),Z1324,Z1324⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6031,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),(R Z7119 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4735,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1514,(R Z5521 u96 96),Z1514,Z1514⟩,⟨Z2658,Z6336,Z2658,Z2658⟩,⟨Z3454,(R Z7617 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4901,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2027 u104 104),(R (R Z5725 u96 96) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6632 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4005 u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1196 24),Z5047,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2303,(R Z5847 u106 106),Z2303,Z2303⟩,⟨(R u108 Z3107 108),(R Z6939 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z483,(R (R Z4480 u38 38) u102 102),Z483,Z483⟩,⟨(R Z1392 u95 95),(R Z5341 u96 96),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2515 49),Z6091,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7154 u104 104),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4766,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5556 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 (R u84 Z2692 84) 100),Z6448,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,⟨Z3545,(R Z7660 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z961 87),Z4947,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2096,(R (R (R Z5789 u38 38) u102 102) u106 106),Z2096,Z2096⟩,⟨(R u113 Z2958 113),Z6695,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4092,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1267,(R Z5104 u96 96),Z1267,Z1267⟩,⟨Z2347,Z5870,Z2347,Z2347⟩,⟨(R u127 Z3153 127),(R Z6990 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,(R (R Z4608 u38 38) u102 102),Z512,Z512⟩,⟨(R u84 Z1429 84),(R Z5367 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6140,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3296 127),(R (R Z7346 u94 94) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z708,(R (R Z4817 u38 38) u102 102),Z708,Z708⟩,⟨(R Z1786 u36 36),(R (R Z5589 u38 38) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6495 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3591,Z7687,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3829,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u87 Z1053 87),Z4988,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2143,(R (R Z5805 u38 38) u102 102),Z2143,Z2143⟩,⟨Z3002,Z6742,Z3002,Z3002⟩⟩,⟨⟨(R u24 Z369 24),Z4176,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1295,(R Z5144 u96 96),Z1295,Z1295⟩,⟨Z2378,Z5992,Z2378,Z2378⟩,⟨Z3200,Z7058,Z3200,Z3200⟩⟩,⟨⟨Z565,(R Z4657 u106 106),Z565,Z565⟩,⟨(R (R Z1496 u94 94) u95 95),Z5393,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6255,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3359,(R Z7443 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z737 15),(R Z4851 u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5643,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2794,Z6548,Z2794,Z2794⟩,⟨Z3641,(R Z7729 u94 94),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27570 ok27570)
