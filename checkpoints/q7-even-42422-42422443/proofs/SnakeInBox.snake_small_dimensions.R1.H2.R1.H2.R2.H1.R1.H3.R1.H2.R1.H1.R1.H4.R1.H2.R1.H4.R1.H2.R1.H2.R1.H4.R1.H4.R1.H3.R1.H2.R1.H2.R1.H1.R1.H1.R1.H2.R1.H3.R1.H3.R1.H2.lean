import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s37497 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1056865) (lf 828737101985267720) (lf 57349)) (node (lf 2214830105) (lf 927841589735833654) (lf 972886377069330470) (lf 2214830105)) (node (lf 1630403) (lf 8265105201110486532124) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 801722103908155412) (lf 15638257863) (lf 15638257863))) (node (node (lf 92918464454789) (lf 3522871) (lf 9002839847275296391180) (lf 92918464454789)) (node (lf 129205167055019) (lf 1080983770423492698) (lf 7969876246530466807864) (lf 129205167055019)) (node (lf 100949364644900102929465358) (lf 8855274919476792344620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 134155384815652) (lf 7584211023) (lf 7584211023))) (node (node (lf 79724190736521) (lf 3514795) (lf 7748461254658811691028) (lf 79724190736521)) (node (lf 7718002739) (lf 119856431841296) (lf 9002956972751445442630) (lf 7718002739)) (node (lf 1761367) (lf 131953878499386) (lf 1761367) (lf 1761367)) (node (lf 138555110105330) (lf 936849883938816056) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 84628054144109948558278664) (lf 94568939094040) (lf 1044932977064558628) (lf 84628054144109948558278664)) (node (lf 12416630952) (lf 14630469656) (lf 12416630952) (lf 12416630952)) (node (lf 778327) (lf 1004384089891045384) (lf 778327) (lf 778327)) (node (lf 16846250203) (lf 1004418179181199434) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1204363) (lf 3326211) (lf 7231970428395444469768) (lf 1204363)) (node (lf 352291) (lf 1080966176089964602) (lf 7453331375972059414570) (lf 352291)) (node (lf 98531217821735768159698950) (lf 6862972514117985091624) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835899561) (lf 945860935041040404) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476885643) (lf 3293509) (lf 8707754992490189996044) (lf 11476885643)) (node (lf 3020201997) (lf 837748699420622864) (lf 8560262128882793775160) (lf 3020201997)) (node (lf 62127843434513) (lf 8265105209906579554348) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194665) (lf 122609640030246) (lf 7584194665) (lf 7584194665))) (node (node (lf 5570453523) (lf 3457393) (lf 7969876226739257507860) (lf 5570453523)) (node (lf 4094058517) (lf 8265123208911926280208) (lf 9003074071839315427408) (lf 4094058517)) (node (lf 1777753) (lf 16107044948) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 936852082962071612) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627467) (lf 774708756574732316) (lf 972880879511109668) (lf 12550627467)) (node (lf 102816351084699) (lf 1117010363385823256) (lf 102816351084699) (lf 102816351084699)) (node (lf 9445746397715736690848) (lf 1004418174752014344) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 16980599029) (lf 1044957723055947856) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 4630814725) (lf 3424537) (lf 7748299120674179547148) (lf 4630814725)) (node (lf 2751782921) (lf 113260637093966) (lf 7231952437086679138354) (lf 2751782921)) (node (lf 15772278987) (lf 131952670539816) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 105014769303588) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720901) (lf 3490127) (lf 891794094777729044) (lf 86321394720901)) (node (lf 1062952877763674252) (lf 92368640737296) (lf 8707800054874742849596) (lf 1062952877763674252)) (node (lf 1080987069898670224) (lf 113261375242286) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1085498367919587536) (lf 972882534281707562) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5704425491) (lf 3383707) (lf 8707809040083765051412) (lf 5704425491)) (node (lf 11363716799950966112292) (lf 1080949679992307736) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 136904298930391) (lf 138555109113976) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775554745) (lf 909834883244310596) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 103914654638229) (lf 1134996726765027356) (lf 972888576092618788) (lf 103914654638229)) (node (lf 499757) (lf 6715389547731715719196) (lf 499757) (lf 499757)) (node (lf 1990891) (lf 1004396184787566604) (lf 1990891) (lf 1990891)) (node (lf 1056891) (lf 1044957723592818776) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13355786375) (lf 3326245) (lf 828739301008523276) (lf 13355786375)) (node (lf 15570763945) (lf 131952334995540) (lf 7969930286427460468786) (lf 15570763945)) (node (lf 15906513093) (lf 95669054717996) (lf 15906513093) (lf 15906513093)) (node (lf 132507057873069) (lf 114355585286180) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731956875) (lf 3424599) (lf 8707628896098669903892) (lf 9731956875)) (node (lf 925743) (lf 95667175669776) (lf 8707800059272789360708) (lf 925743)) (node (lf 981902380672499858) (lf 9298239972726016966702) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880275) (lf 1004418177570586674) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691192343) (lf 10939924496) (lf 134148203528228) (lf 3691192343)) (node (lf 1515577) (lf 1080958476085461016) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 8265123247394833252438) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854497302812229816) (lf 1098986074036666436) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319067) (lf 981879287706239020) (lf 909820588183601190) (lf 1319067)) (node (lf 1135011022429847708) (lf 8855256896282189807644) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 6778560549) (lf 1004421473555382284) (lf 6778560549) (lf 6778560549)) (node (lf 2023663) (lf 6789032397843495747592) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 90119) (lf 17249018097) (lf 6936741458422261956616) (lf 90119)) (node (lf 2214797329) (lf 981891933365026870) (lf 1044953867785797670) (lf 2214797329)) (node (lf 1459221260487139394) (lf 9150666010240467468316) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1908841) (lf 1004403881905946644) (lf 1908841) (lf 1908841))) (node (node (lf 92368171745412) (lf 3506491) (lf 7674692288364302270476) (lf 92368171745412)) (node (lf 8633859947400709554314) (lf 1080987068958376032) (lf 7674737348549831868472) (lf 8633859947400709554314)) (node (lf 131405666967751) (lf 117659287601196) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194347) (lf 105015708942374) (lf 16175194347) (lf 16175194347))) (node (node (lf 114908697043081) (lf 3342691) (lf 9002839851673342902292) (lf 114908697043081)) (node (lf 133602945163411) (lf 138548129792016) (lf 7969930299621600002122) (lf 133602945163411)) (node (lf 103367511432038939215052822) (lf 1135009369000935482) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147507) (lf 1004421476508172344) (lf 8121147507) (lf 8121147507))) (node (node (lf 84628054252200188107194376) (lf 107214866432024) (lf 882806686598234148) (lf 84628054252200188107194376)) (node (lf 16644513960) (lf 16912449560) (lf 16644513960) (lf 16644513960)) (node (lf 1827031) (lf 1004400582565707784) (lf 1827031) (lf 1827031)) (node (lf 2072701) (lf 1044946171204460618) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3260681) (lf 7674728314962298044424) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1597524) (lf 9002857878166480322602) (lf 88255274378863047984037892)) (node (lf 963883583311200390) (lf 8264925063722461151272) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117020816129425576) (lf 1004421474092253204) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 24740957921293) (lf 3227975) (lf 8707800028486463782924) (lf 24740957921293)) (node (lf 7315234829) (lf 1008885487810838544) (lf 9003074058645175894072) (lf 7315234829)) (node (lf 1513271052884099088) (lf 8855446056262632734764) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7584161873) (lf 129755190755366) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161191059) (lf 3449251) (lf 7969885233938512265236) (lf 14161191059)) (node (lf 7852154901) (lf 9150593946049359642640) (lf 8707908156658962727000) (lf 7852154901)) (node (lf 66526963769431) (lf 123159664394326) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 972880879981101116) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 878301993364799516) (lf 936856480001851428) (lf 1286173)) (node (lf 9224227824150620029082) (lf 1080987063388209176) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 1062924286098661384) (lf 876647) (lf 876647)) (node (lf 16980598973) (lf 1098992666073096272) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 76968364376076) (lf 10000375941)) (node (lf 3825541157) (lf 981897979403911246) (lf 8707691962986127622194) (lf 3825541157)) (node (lf 8634058124478159274122) (lf 963862685006069800) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 105015708942372) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537279629) (lf 3260753) (lf 1044916484390027284) (lf 10537279629)) (node (lf 131403384971407) (lf 9150341744470226436112) (lf 8707836083671761879100) (lf 131403384971407)) (node (lf 47834460741651) (lf 136351119769646) (lf 47834460741651) (lf 47834460741651)) (node (lf 1990771) (lf 1099000916034355242) (lf 1990771) (lf 1990771))) (node (node (lf 5704458261) (lf 1597475) (lf 9002983966861419020308) (lf 5704458261)) (node (lf 31339772796967) (lf 927833887449874456) (lf 31339772796967) (lf 31339772796967)) (node (lf 16644776150) (lf 8265123242996786741326) (lf 16644776150) (lf 16644776150)) (node (lf 141303956283625) (lf 1004417079266902084) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537312397) (lf 13087604776) (lf 1044949469739221028) (lf 10537312397)) (node (lf 8389107757) (lf 8264916049926136627228) (lf 8389107757) (lf 8389107757)) (node (lf 1990819) (lf 846753702135431180) (lf 1990819) (lf 1990819)) (node (lf 1007711) (lf 1098997069152944216) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1122313) (lf 3309863) (lf 6936741460621285212172) (lf 1122313)) (node (lf 1400875) (lf 138551552344148) (lf 9002983983354093436978) (lf 1400875)) (node (lf 15906513037) (lf 8855220876281263800364) (lf 15906513037) (lf 15906513037)) (node (lf 139104396091621) (lf 122609640030244) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745222795) (lf 3277145) (lf 7231925398996240449556) (lf 11745222795)) (node (lf 7583670313) (lf 8855220860888101011472) (lf 8707809066472044118084) (lf 7583670313)) (node (lf 48933972369477) (lf 8855274924974350483510) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309182643) (lf 1062954527366152242) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 107212048072720) (lf 882798990016725028) (lf 5838921751)) (node (lf 3825655849) (lf 927837185984806936) (lf 3825655849) (lf 3825655849)) (node (lf 16980386011) (lf 9298167937122211463254) (lf 16980386011) (lf 16980386011)) (node (lf 2056315) (lf 936857580520210502) (lf 2056315) (lf 2056315))) (node (node (lf 1826977) (lf 1116987276527599660) (lf 846777889042399270) (lf 1826977)) (node (lf 1564855) (lf 9297996768450533867548) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 1098983321835044876) (lf 16443613413) (lf 16443613413)) (node (lf 1958079) (lf 666607514057605128) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1138821) (lf 3162371) (lf 6936804508817045258248) (lf 1138821)) (node (lf 6509830161) (lf 1135014320695902262) (lf 9002812842170206535722) (lf 6509830161)) (node (lf 11953940565910645915652) (lf 94569274638376) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751488355205487820840) (lf 882786897200971796) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 2885787659) (lf 3440961) (lf 9002857861673805905932) (lf 2885787659)) (node (lf 3020251173) (lf 1135039058432458864) (lf 8707773031077955321912) (lf 3020251173)) (node (lf 8781650092566125297862) (lf 136350985551916) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 107758515421222) (lf 16040943823) (lf 16040943823))) (node (node (lf 7674566190327676371080) (lf 3309929) (lf 7674692292762348781588) (lf 7674566190327676371080)) (node (lf 1089971177395601554) (lf 963849490866536464) (lf 9002956974950468698186) (lf 1089971177395601554)) (node (lf 135804250415303) (lf 119860592590926) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 1098983324787834936) (lf 7986798647) (lf 7986798647))) (node (node (lf 3959644171) (lf 117658683621400) (lf 972878680487821348) (lf 3959644171)) (node (lf 11585104750433446281258) (lf 117653516222488) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 12987084341976450662432) (lf 882780300131205128) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 68727329366077) (lf 1098989367538212938) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1409359877) (lf 3195149) (lf 8560226073697495678984) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 14631067738) (lf 7674755355251759988778) (lf 88859811084653856798556166)) (node (lf 58829979639883) (lf 8264961092519480180776) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742795) (lf 1062954525352886292) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887652997286160605194) (lf 3162443) (lf 9002983962463372509196) (lf 9887652997286160605194)) (node (lf 59927477723149) (lf 6420169578360718196752) (lf 9002893916859104002108) (lf 59927477723149)) (node (lf 14027448465) (lf 9298239971626505338924) (lf 14027448465) (lf 14027448465)) (node (lf 132507192107217) (lf 134155384815654) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161240211) (lf 3219847) (lf 9002920916466635718676) (lf 14161240211)) (node (lf 3825508373) (lf 9298275985030361579536) (lf 3825508373) (lf 3825508373)) (node (lf 53332287332377) (lf 131956025983066) (lf 53332287332377) (lf 53332287332377)) (node (lf 66528305946681) (lf 1062972120223285308) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10478020867438799962132) (lf 927848736091652124) (lf 1062957271447273508) (lf 10478020867438799962132)) (node (lf 499771) (lf 1135039055815114776) (lf 499771) (lf 499771)) (node (lf 1925349) (lf 860268902083624972) (lf 1925349) (lf 1925349)) (node (lf 17249050861) (lf 1004421478253002834) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1105927) (lf 3359007) (lf 846753699786424332) (lf 1105927)) (node (lf 57728185999397) (lf 1080977171206242382) (lf 7969840214434912895026) (lf 57728185999397)) (node (lf 14027415693) (lf 8265105207707556298792) (lf 14027415693) (lf 14027415693)) (node (lf 13429788193594314408036) (lf 122608163455012) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11611119757) (lf 3195219) (lf 846758097832951828) (lf 11611119757)) (node (lf 130854635823246) (lf 94567664025616) (lf 7674737355146901635140) (lf 130854635823246)) (node (lf 102158438020456222141603906) (lf 1080959575597416494) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 1004406082942500914) (lf 7852679219) (lf 7852679219))) (node (node (lf 85771907383428) (lf 734172510832263184) (lf 101158828163108) (lf 85771907383428)) (node (lf 11437512781245968597014) (lf 1008898681950502936) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 50033349713947) (lf 1008923970718318676) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641238713) (lf 972885278027612228) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 270363) (lf 819749701120606252) (lf 1098993765584617508) (lf 270363)) (node (lf 68723570745373) (lf 95667980976156) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852597349) (lf 1004410478438940684) (lf 7852597349) (lf 7852597349)) (node (lf 2105595) (lf 1062977070374420584) (lf 2105595) (lf 2105595)))) (node (node (node (lf 22541666230281) (lf 3309867) (lf 6789203536828359393292) (lf 22541666230281)) (node (lf 90068884478223274941366282) (lf 1008923977362178134) (lf 7674692312553558081592) (lf 90068884478223274941366282)) (node (lf 1941645) (lf 7600878308063751618604) (lf 1941645) (lf 1941645)) (node (lf 139104396091565) (lf 127556167467044) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13892968591) (lf 3490139) (lf 8560090972305744085012) (lf 13892968591)) (node (lf 335889) (lf 8264961079325340647440) (lf 9002983993249698086980) (lf 335889)) (node (lf 46734814781461) (lf 136351656640566) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867093) (lf 860290895269298232) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429642887) (lf 981891930814890000) (lf 1062942977795899428) (lf 14429642887)) (node (lf 466985) (lf 1135002771930857496) (lf 466985) (lf 466985)) (node (lf 2072801) (lf 9150666047623862812768) (lf 2072801) (lf 2072801)) (node (lf 8255332443) (lf 1044943972181205062) (lf 8255332443) (lf 8255332443))) (node (node (lf 1826971) (lf 11678277678) (lf 972878680487821350) (lf 1826971)) (node (lf 1056825) (lf 131951865233436) (lf 1056825) (lf 1056825)) (node (lf 1892455) (lf 81370236092436) (lf 1892455) (lf 1892455)) (node (lf 8658067569) (lf 74769341120520) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1138823) (lf 3227907) (lf 7969822176946659196936) (lf 1138823)) (node (lf 15100813457) (lf 963872585778118714) (lf 8707691958588081111082) (lf 15100813457)) (node (lf 12027736550504854511682) (lf 8855211866882985787432) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789404841) (lf 909808494965243924) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403029131) (lf 3178821) (lf 8560172032700990390284) (lf 10403029131)) (node (lf 24741897609229) (lf 756683904919994384) (lf 8707800052675719594040) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 1008900880974118956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 111063492804646) (lf 16040714415) (lf 16040714415))) (node (node (lf 936836693155217544) (lf 3244397) (lf 9002857866071852417044) (lf 936836693155217544)) (node (lf 3825623077) (lf 1134986279256752144) (lf 8560262142076933308496) (lf 3825623077)) (node (lf 8191327264458147414166) (lf 138552290541646) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 882808887433527356) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550643867) (lf 131954482479128) (lf 882808885621522468) (lf 12550643867)) (node (lf 103916399648923) (lf 136347495596056) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272225) (lf 1004413776705437704) (lf 15101272225) (lf 15101272225)) (node (lf 14020102025499227553852) (lf 972891881539829840) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 6789068428839538032652) (lf 2483134469)) (node (lf 31338833174565) (lf 16107462768) (lf 8707836073776157229098) (lf 31338833174565)) (node (lf 12175256455500754599946) (lf 113260972589096) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040960235) (lf 1098959680724262932) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743115) (lf 3293515) (lf 801722100888141844) (lf 95117487743115)) (node (lf 130304812884109) (lf 9150287701274697891856) (lf 7969903270327254335548) (lf 130304812884109)) (node (lf 16175079633) (lf 8855256906177794457646) (lf 16175079633) (lf 16175079633)) (node (lf 141303419347153) (lf 1004403883382341674) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1677893651) (lf 3441021) (lf 8707800032884510294036) (lf 1677893651)) (node (lf 7852236837) (lf 10469212184) (lf 7852236837) (lf 7852236837)) (node (lf 12691792317210438565912) (lf 136354475212896) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 113643749955258445145505848) (lf 891820491177246788) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 103914386186389) (lf 981874339434151964) (lf 1044943972181000228) (lf 103914386186389)) (node (lf 4094124061) (lf 756690504942682140) (lf 4094124061) (lf 4094124061)) (node (lf 1925351) (lf 76972189581324) (lf 1925351) (lf 1925351)) (node (lf 139104664527037) (lf 1062972121699680338) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764917767) (lf 3178789) (lf 972854491231846412) (lf 4764917767)) (node (lf 7046766601) (lf 119857706909780) (lf 7969876243231931924530) (lf 7046766601)) (node (lf 1941707) (lf 9150666016837537234984) (lf 1941707) (lf 1941707)) (node (lf 13429788191944845590572) (lf 108858027065380) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5301739535) (lf 3490133) (lf 1098959680723795988) (lf 5301739535)) (node (lf 7583686701) (lf 8855211853688846254096) (lf 9002920942854914785348) (lf 7583686701)) (node (lf 133605361377491) (lf 8855446057362144362542) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 1004411580500721714) (lf 16577896691) (lf 16577896691))) (node (node (lf 85771907383428) (lf 878297594512916496) (lf 114354578309156) (lf 85771907383428)) (node (lf 1107989974287311026) (lf 819749693805658136) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14698569931) (lf 1080987063388209236) (lf 14698569931) (lf 14698569931)) (node (lf 141303956054201) (lf 1044957722250641476) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 221199) (lf 11543273516) (lf 1062977062656868388) (lf 221199)) (node (lf 139100905906333) (lf 8855220867485170778140) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693637) (lf 945832893937762316) (lf 7315693637) (lf 7315693637)) (node (lf 2105535) (lf 1099008059235991647) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9740061028098481635332) (lf 3424565) (lf 7305739392490930634764) (lf 9740061028098481635332)) (node (lf 129204361732267) (lf 1135024764781297750) (lf 7305793459875714990136) (lf 129204361732267)) (node (lf 61028331806795) (lf 8855256905078282829868) (lf 61028331806795) (lf 61028331806795)) (node (lf 15906676909) (lf 129749620613156) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140957193) (lf 3408225) (lf 7231952420594004721684) (lf 1140957193)) (node (lf 11216124825265393434640) (lf 9297996761853464100880) (lf 9002920943954426413126) (lf 11216124825265393434640)) (node (lf 64327403610133) (lf 9298122883533751631926) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028083) (lf 1004410481391730744) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 48929945329673) (lf 1134996725959720976) (lf 882803388063301668) (lf 48929945329673)) (node (lf 3825541145) (lf 1080966172666970136) (lf 3825541145) (lf 3825541145)) (node (lf 138553499271324) (lf 127556167467103) (lf 138553499271324) (lf 138553499271324)) (node (lf 16980599003) (lf 1099000917913403462) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564815) (lf 1080971124630487086) (lf 1098981670956531750) (lf 1564815)) (node (lf 581699) (lf 8043708243428550230044) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 122605478920212) (lf 7986798631) (lf 7986798631)) (node (lf 8658034785) (lf 972852292208590856) (lf 8658034785) (lf 8658034785)))))) (node (node (node (node (node (lf 90117) (lf 17249050873) (lf 936823494652772360) (lf 90117)) (node (lf 2214830097) (lf 927848737836482614) (lf 972891874627551270) (lf 2214830097)) (node (lf 1663171) (lf 8855401011470265925660) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 1004400583371014164) (lf 16040911047) (lf 16040911047))) (node (node (lf 756683911430455428) (lf 3359035) (lf 7231970430594467725324) (lf 756683911430455428)) (node (lf 129205167022219) (lf 1135026963804553306) (lf 8707746009480191049784) (lf 129205167022219)) (node (lf 100949364644900102929432590) (lf 9297996777246626889772) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 105014769303590) (lf 7584210991) (lf 7584210991))) (node (node (lf 114908697059469) (lf 3539297) (lf 7969822183543728963604) (lf 114908697059469)) (node (lf 63225878470707) (lf 123154966773776) (lf 8560262136579375169606) (lf 63225878470707)) (node (lf 48934106587207) (lf 136351925076026) (lf 48934106587207) (lf 48934106587207)) (node (lf 136355885498596) (lf 945860937456959544) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 84628054252200188107210772) (lf 107213926793240) (lf 1062947375842476068) (lf 84628054252200188107210772)) (node (lf 136351858475176) (lf 15033171992) (lf 136351858475176) (lf 136351858475176)) (node (lf 778319) (lf 74773166325768) (lf 778319) (lf 778319)) (node (lf 16846250171) (lf 972888583004946506) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335435) (lf 3350935) (lf 7674692286165279014920) (lf 1335435)) (node (lf 1400995) (lf 1135009371618508858) (lf 7674692304856976687146) (lf 1400995)) (node (lf 127008023109831) (lf 95668786282536) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803241) (lf 945837291984273428) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624500363) (lf 3342661) (lf 7674755338759085572108) (lf 13624500363)) (node (lf 7315234853) (lf 9663873040) (lf 8707836081472738623544) (lf 7315234853)) (node (lf 62128917192721) (lf 8855401020266358947884) (lf 62128917192721) (lf 62128917192721)) (node (lf 8657969261) (lf 122610042732582) (lf 8657969261) (lf 8657969261))) (node (node (lf 10134659219) (lf 3482023) (lf 8560172037099036901396) (lf 10134659219)) (node (lf 7852236851) (lf 8855419019271705673744) (lf 8707836095766389784658) (lf 7852236851)) (node (lf 53332287348821) (lf 16643981396) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 1004417078730031164) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111115) (lf 878296495806578716) (lf 1044938474622779428) (lf 14698111115)) (node (lf 138001260109995) (lf 1008926169741606936) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 1004421473286946824) (lf 843877) (lf 843877)) (node (lf 139105067245757) (lf 1062963868517261392) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 9463472261) (lf 3490073) (lf 7969660049559096819724) (lf 9463472261)) (node (lf 7046766631) (lf 113262784577614) (lf 7305739413381651562546) (lf 7046766631)) (node (lf 13893197963) (lf 136350717116456) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 122606955348004) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743109) (lf 3178833) (lf 936830091722522644) (lf 95117487743109)) (node (lf 129754989961356) (lf 7600815242275805528080) (lf 9002947960054632546364) (lf 129754989961356)) (node (lf 1728595) (lf 11677630510) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837136) (lf 1062942977796333610) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1946361877) (lf 3408255) (lf 9002956945263654748180) (lf 1946361877)) (node (lf 11363716799950966112276) (lf 774711497837576216) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 136354476007638) (lf 981897974504915022) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775456473) (lf 1004413780731969604) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805813397) (lf 1135014318951071772) (lf 1044946171204288548) (lf 10805813397)) (node (lf 499741) (lf 6862963500321660567580) (lf 499741) (lf 499741)) (node (lf 1925315) (lf 860285394758287372) (lf 1925315) (lf 1925315)) (node (lf 1056887) (lf 1062968272133914712) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13355835527) (lf 3162407) (lf 846753699786440716) (lf 13355835527)) (node (lf 15570641032) (lf 131954482479188) (lf 9002947954557074407474) (lf 15570641032)) (node (lf 14027366541) (lf 7600842279266732589100) (lf 14027366541) (lf 14027366541)) (node (lf 16980484331) (lf 122609505796132) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731956871) (lf 3490135) (lf 9002776801278559600660) (lf 9731956871)) (node (lf 7583686673) (lf 783705505637187600) (lf 9002947964452679057476) (lf 7583686673)) (node (lf 1089988771729391762) (lf 9298276001523035996206) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880243) (lf 972882534818578482) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838675991) (lf 13087408144) (lf 801734195516096548) (lf 5838675991)) (node (lf 466999) (lf 1116987273641295896) (lf 466999) (lf 466999)) (node (lf 138003407855771) (lf 9150566962934502342742) (lf 138003407855771) (lf 138003407855771)) (node (lf 9187586568371679461560) (lf 1098986069003329604) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1319063) (lf 981891932693938220) (lf 828760191729549350) (lf 1319063)) (node (lf 1135011022429847708) (lf 9297978754052024352796) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15906709733) (lf 1044912086343999500) (lf 15906709733) (lf 15906709733)) (node (lf 2023647) (lf 6936606350433440595976) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 155655) (lf 17249018081) (lf 7453250292487068925960) (lf 155655)) (node (lf 270361) (lf 1008913531129298998) (lf 1098997064119549990) (lf 270361)) (node (lf 1459212463387459588) (lf 9298239962830412316700) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66528037642343) (lf 860290892853379092) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 92368641532038) (lf 3350935) (lf 7969840193544191967244) (lf 92368641532038)) (node (lf 8633913990596238000266) (lf 1135030264486920288) (lf 7748524324844804292664) (lf 8633913990596238000266)) (node (lf 131405532717255) (lf 119858310889516) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194343) (lf 122607894986790) (lf 16175194343) (lf 16175194343))) (node (node (lf 114909770817677) (lf 3178857) (lf 7231970434992514236436) (lf 114909770817677)) (node (lf 133603213598867) (lf 927820693713305616) (lf 8560226109981379395658) (lf 133603213598867)) (node (lf 119311441748167) (lf 8855419042361449857082) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147495) (lf 1044957721445335096) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 1597464) (lf 891813885987192868) (lf 1269787)) (node (lf 1531963) (lf 113255335444504) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 828737104602660872) (lf 1827023) (lf 1827023)) (node (lf 68727732084845) (lf 1044957722653294666) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 7969876220142187741192) (lf 7158066364012550996100)) (node (lf 56628003266567) (lf 14362001443) (lf 7453367404769078444074) (lf 56628003266567)) (node (lf 1035941177349128326) (lf 8855220874082240544808) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621465768) (lf 1044940126843371540) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 80999653353768227677749252) (lf 3260743) (lf 7969939272735994298380) (lf 80999653353768227677749252)) (node (lf 33538124849165) (lf 1080943082922508304) (lf 7674728343549600366652) (lf 33538124849165)) (node (lf 12396716473473078771728) (lf 9150593961442522431532) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8657969233) (lf 129757338239014) (lf 8657969233) (lf 8657969233))) (node (node (lf 12013723795) (lf 3506553) (lf 9002902902068126203924) (lf 12013723795)) (node (lf 4094107685) (lf 9298167898639304491024) (lf 9003056061838852423768) (lf 4094107685)) (node (lf 53332287348761) (lf 131955757547606) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926621122665) (lf 1004421476776607804) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 33537050976269) (lf 837759151358033948) (lf 945863679390810148) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 1117015860944044056) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 1062972116733624328) (lf 942187) (lf 942187)) (node (lf 141304224719085) (lf 1099000918584492112) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221601413) (lf 3440925) (lf 765688905285795852) (lf 13221601413)) (node (lf 2751766537) (lf 981897981551394894) (lf 9002839868166017318962) (lf 2751766537)) (node (lf 14027415749) (lf 1008898681950863400) (lf 14027415749) (lf 14027415749)) (node (lf 1941613) (lf 122607894986788) (lf 1941613) (lf 1941613))) (node (node (lf 11611021453) (lf 3293521) (lf 1062930883167944724) (lf 11611021453)) (node (lf 104465350082702) (lf 6420241635954756255760) (lf 9002983988851651575868) (lf 104465350082702)) (node (lf 63228026200147) (lf 138550143057966) (lf 63228026200147) (lf 63228026200147)) (node (lf 7986913395) (lf 860288695843356722) (lf 7986913395) (lf 7986913395))) (node (node (lf 5704491029) (lf 117658683621443) (lf 8707908119275567382548) (lf 5704491029)) (node (lf 11437233557518980268054) (lf 92364614205464) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 136354476007638) (lf 9298140911126400680014) (lf 136354476007638) (lf 136354476007638)) (node (lf 141303956283609) (lf 945863686705791044) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12684861589) (lf 1080956280485314600) (lf 1062963868517138468) (lf 12684861589)) (node (lf 8389107741) (lf 8855211860285916020764) (lf 8389107741) (lf 8389107741)) (node (lf 8929278100447367282850) (lf 1004406080392364044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 974959) (lf 1098997064119607384) (lf 974959) (lf 974959)))) (node (node (node (lf 13745036271623) (lf 3326247) (lf 7453250294686092181516) (lf 13745036271623)) (node (lf 32438747504683) (lf 981902377450422358) (lf 9003056040948131495986) (lf 32438747504683)) (node (lf 1941701) (lf 9150368781461153497132) (lf 1941701) (lf 1941701)) (node (lf 16175177957) (lf 118760074313764) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892706443) (lf 3342681) (lf 7305712375291212873748) (lf 13892706443)) (node (lf 368657) (lf 9150368766067990708240) (lf 9002956971651933814852) (lf 368657)) (node (lf 64327403610195) (lf 117659958689846) (lf 64327403610195) (lf 64327403610195)) (node (lf 9224480056519836713138) (lf 1062972119552196658) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 963859940119330832) (lf 909820588183601188) (lf 12282159251)) (node (lf 3825655833) (lf 1008901980485435416) (lf 3825655833) (lf 3825655833)) (node (lf 2072795) (lf 9150666042126304673878) (lf 2072795) (lf 2072795)) (node (lf 8389615723) (lf 945864779774967878) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269911) (lf 1116999921515298860) (lf 882806686598234150) (lf 1269911)) (node (lf 1564847) (lf 113260167282716) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 1098955282677751820) (lf 15906676933) (lf 15906676933)) (node (lf 9445859000902036996286) (lf 6789068426640514777096) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 7231952413996934955016) (lf 1204357)) (node (lf 794657) (lf 13087752250) (lf 6936804527508742930474) (lf 794657)) (node (lf 125357547602052) (lf 7600833269868454576168) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282160193960349040680) (lf 1004410478975811604) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5033271307) (lf 3506497) (lf 7674728317161321299980) (lf 5033271307)) (node (lf 4094009387) (lf 1135039060579942512) (lf 9002920936257845018680) (lf 4094009387)) (node (lf 8191291231262545068174) (lf 138550008840236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943791) (lf 122608700391462) (lf 16040943791) (lf 16040943791))) (node (node (lf 936828446616682632) (lf 3342697) (lf 7969840197942238478356) (lf 936828446616682632)) (node (lf 1089973376418857106) (lf 981863889644453904) (lf 9002983996548232970314) (lf 1089973376418857106)) (node (lf 119311441649815) (lf 123159127523406) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 1098979471933562936) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107389979) (lf 117660831105048) (lf 1044936275599491108) (lf 6107389979)) (node (lf 11585104750433446281242) (lf 119852807913496) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 12987084341976450596896) (lf 1004410478170505224) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 14020102025499227619436) (lf 1099000918181838922) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 2483101701) (lf 3244301) (lf 7969939270536971042824) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 14631329882) (lf 8560199070791429079082) (lf 88859811120682653817520134)) (node (lf 50033081278475) (lf 9150404808059149271080) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742763) (lf 1062930883168428052) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887652997285959254020) (lf 3195211) (lf 8707908114877520871436) (lf 9887652997285959254020)) (node (lf 103915460059277) (lf 85771570872336) (lf 7969885255928744820796) (lf 103915460059277)) (node (lf 132506252353743) (lf 9298276000423524368428) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074449) (lf 860285396771553322) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161436819) (lf 3375485) (lf 7748569341049868779540) (lf 14161436819)) (node (lf 7852204069) (lf 756690501989793816) (lf 7852204069) (lf 7852204069)) (node (lf 66526426865689) (lf 136354072559706) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926621024345) (lf 1098983325056270396) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10478020867438799962124) (lf 89620667334684) (lf 1098986069003108388) (lf 10478020867438799962124)) (node (lf 4094124077) (lf 6346436651858344083484) (lf 4094124077) (lf 4094124077)) (node (lf 1990885) (lf 666609717040283660) (lf 1990885) (lf 1990885)) (node (lf 141304224653501) (lf 1044950569250971730) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1006706695) (lf 3408159) (lf 882782497342259212) (lf 1006706695)) (node (lf 57727112224777) (lf 1135020368882270286) (lf 8560136024794692288562) (lf 57727112224777)) (node (lf 1663173) (lf 8855446054063609479208) (lf 1663173) (lf 1663173)) (node (lf 110016824881924623630630956) (lf 107764957872164) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 6346382602072256233604) (lf 3227987) (lf 882786895388786708) (lf 6346382602072256233604)) (node (lf 3154485289) (lf 7600833256674315042832) (lf 7969885260326791331908) (lf 3154485289)) (node (lf 102157552558725185994768402) (lf 1116988373153251374) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986896979) (lf 882810542271004722) (lf 7986896979) (lf 7986896979))) (node (node (lf 85771907383428) (lf 878287698908119056) (lf 103358119854116) (lf 85771907383428)) (node (lf 101717107957911) (lf 1080956277062172696) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626072694811) (lf 1080981565829988436) (lf 67626072694811) (lf 67626072694811)) (node (lf 136905641107641) (lf 1004421477313478724) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 270359) (lf 837764099630121004) (lf 1044953867785797668) (lf 270359)) (node (lf 103916399599773) (lf 783712102706954268) (lf 103916399599773) (lf 103916399599773)) (node (lf 7047258181) (lf 1004411577950584844) (lf 7047258181) (lf 7047258181)) (node (lf 2105591) (lf 1099005865245966440) (lf 2105591) (lf 2105591)))) (node (node (node (lf 79790579942186610048679940) (lf 3326251) (lf 9002812825677532119052) (lf 79790579942186610048679940)) (node (lf 90068884532266470469812234) (lf 1080981565829988387) (lf 7969840217733447778360) (lf 90068884532266470469812234)) (node (lf 1062963874826322060) (lf 819749695819005996) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16175177901) (lf 127550328922148) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187857) (lf 3539291) (lf 8707664924895688933396) (lf 1187857)) (node (lf 925737) (lf 8855256889685120040976) (lf 8707908145663846449220) (lf 925737)) (node (lf 64327135158293) (lf 1008906378532257846) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389599349) (lf 1004406083345154104) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429905047) (lf 1008895936393117712) (lf 1098971775351734308) (lf 14429905047)) (node (lf 466969) (lf 12214255640) (lf 466969) (lf 466969)) (node (lf 1843357) (lf 9298240000213807661152) (lf 1843357) (lf 1843357)) (node (lf 8255135803) (lf 1062958370959122502) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237135) (lf 13087653934) (lf 1044936275599491110) (lf 1237135)) (node (lf 1441222253529727008) (lf 136349911810076) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7047274567) (lf 122605478903828) (lf 7047274567) (lf 7047274567)) (node (lf 8658067553) (lf 828737101985251336) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 8560117987306438590472) (lf 1204359)) (node (lf 123156108116112) (lf 981886984287633466) (lf 9002839863767970807850) (lf 123156108116112)) (node (lf 12027664488512300269574) (lf 9150359772062875484200) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835915945) (lf 1004413777510744084) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476770955) (lf 3195205) (lf 8707745985290935238668) (lf 11476770955)) (node (lf 59926403964965) (lf 774698303697911824) (lf 9002947957855609290808) (lf 59926403964965)) (node (lf 1712209) (lf 1080958476085788716) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 122609103093798) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1204243) (lf 3309933) (lf 7305793440084505690132) (lf 1204243)) (node (lf 3825623061) (lf 8265105194513416765456) (lf 8707836094666878156880) (lf 3825623061)) (node (lf 9076798002144061571222) (lf 14362001492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130743) (lf 1004410481660166204) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698127515) (lf 136352529055768) (lf 891816085010481188) (lf 14698127515)) (node (lf 138001394393267) (lf 138546787287064) (lf 138001394393267) (lf 138001394393267)) (node (lf 17248821409) (lf 936823495659749384) (lf 17248821409) (lf 17248821409)) (node (lf 14020088513050675347516) (lf 972891875097378896) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630618117) (lf 3326229) (lf 6936642381429482881036) (lf 4630618117)) (node (lf 22542605918217) (lf 16107724912) (lf 9002983978956046925866) (lf 22542605918217)) (node (lf 12175328513094792527882) (lf 11274977320) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846266603) (lf 1099000914557960212) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731940491) (lf 3342667) (lf 828743699055018004) (lf 9731940491)) (node (lf 103365704237196) (lf 9297861653864642740240) (lf 8707773033276978577468) (lf 103365704237196)) (node (lf 15101206673) (lf 9297978763947629002798) (lf 15101206673) (lf 15101206673)) (node (lf 141303419314385) (lf 882810541734133802) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 46730922074131) (lf 3506557) (lf 9002947938064399990804) (lf 46730922074131)) (node (lf 7852236821) (lf 927827290380009496) (lf 7852236821) (lf 7852236821)) (node (lf 103972048137830297584173080) (lf 138553498501216) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 113643749955257345633878072) (lf 891820484734795844) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537361557) (lf 1008913529384468508) (lf 1062958370958917668) (lf 10537361557)) (node (lf 8389107771) (lf 8264898035527627112476) (lf 8389107771) (lf 8389107771)) (node (lf 1990887) (lf 122604942032908) (lf 1990887) (lf 1990887)) (node (lf 16980549821) (lf 1098993770618060882) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 4765048839) (lf 3195173) (lf 1044912086343516172) (lf 4765048839)) (node (lf 57728185999369) (lf 119859854393428) (lf 9002893911361545863218) (lf 57728185999369)) (node (lf 1663117) (lf 9298239969427482083368) (lf 1663117) (lf 1663117)) (node (lf 13429788193594314358828) (lf 122608834625572) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5301723147) (lf 3539285) (lf 6567806583544469602324) (lf 5301723147)) (node (lf 385065) (lf 9150359758868735950864) (lf 7748569367438147846212) (lf 385065)) (node (lf 120410953375891) (lf 9150593962542034059310) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 936853737799548978) (lf 16846332147) (lf 16846332147))) (node (node (lf 10470203524) (lf 819744752043212816) (lf 118753161691172) (lf 10470203524)) (node (lf 9076653869361651925142) (lf 11543085080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16846119123) (lf 1117015860944044116) (lf 16846119123) (lf 16846119123)) (node (lf 136904835801273) (lf 1062957277017636932) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 778267) (lf 13087637548) (lf 1099005860212703268) (lf 778267)) (node (lf 103916332482716) (lf 9150368772665060474908) (lf 103916332482716) (lf 103916332482716)) (node (lf 7315693605) (lf 1004418175020449804) (lf 7315693605) (lf 7315693605)) (node (lf 2056439) (lf 1099008066416705644) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9740061028098951421958) (lf 3359031) (lf 7674674273965792755724) (lf 9740061028098951421958)) (node (lf 102815948431499) (lf 1135024766928781398) (lf 7453367412465659838520) (lf 102815948431499)) (node (lf 61028331806791) (lf 9150404810258172526636) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980484269) (lf 129757338239012) (lf 16980484269) (lf 16980484269))) (node (node (lf 44531361882121) (lf 3440993) (lf 7305739396888977145876) (lf 44531361882121)) (node (lf 1466419) (lf 113259361976336) (lf 7969930297422576746566) (lf 1466419)) (node (lf 64327135043605) (lf 9150666024534118629430) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 891817741928415288) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 48932092846101) (lf 1135014318145765392) (lf 891810587452260388) (lf 48932092846101)) (node (lf 8120639529) (lf 13825064984) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 860264503768612872) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 936859779543466058) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826959) (lf 1135014320159031342) (lf 936856480001851430) (lf 1826959)) (node (lf 614467) (lf 1008892084881096732) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 860280997248581652) (lf 6912794663) (lf 6912794663)) (node (lf 1056889) (lf 1044909887320260616) (lf 1056889) (lf 1056889)))))) (node (node (node (node (node (lf 286725) (lf 17249050865) (lf 972852292208607240) (lf 286725)) (node (lf 270365) (lf 100066497560630) (lf 1044949469739221030) (lf 270365)) (node (lf 1728707) (lf 8265123215508996046876) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 860288693830090772) (lf 16577781959) (lf 16577781959))) (node (node (lf 79174032212100) (lf 3391803) (lf 7305757406889440149516) (lf 79174032212100)) (node (lf 6862972516324592599178) (lf 1135026965952036954) (lf 9002893914660080746552) (lf 6862972516324592599178)) (node (lf 100949364644899552838074382) (lf 113261241024556) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960495) (lf 105015306240038) (lf 7449960495) (lf 7449960495))) (node (node (lf 114908697059465) (lf 3162467) (lf 8560117993903508357140) (lf 114908697059465)) (node (lf 102816619585683) (lf 131951059927056) (lf 9002983994349209714758) (lf 102816619585683)) (node (lf 65426780905495) (lf 138550948364346) (lf 65426780905495) (lf 65426780905495)) (node (lf 138554908754148) (lf 1004418177973239864) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 84628054252196339615170568) (lf 100066497314840) (lf 1098976173398310948) (lf 84628054252196339615170568)) (node (lf 16644513974) (lf 16107044888) (lf 16644513974) (lf 16644513974)) (node (lf 1843423) (lf 122604673597448) (lf 1843423) (lf 1843423)) (node (lf 16846119099) (lf 972888576562495562) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597579) (lf 3178761) (lf 8707709954294892953608) (lf 1597579)) (node (lf 1466531) (lf 1135014320964337722) (lf 8560136020396645777450) (lf 1466531)) (node (lf 118211393151111) (lf 7600842277067709333544) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621465828) (lf 1004418175557320724) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 7969930265536739541004) (lf 7453250302387237781643)) (node (lf 4094009357) (lf 963849490866044944) (lf 9002983986652628320312) (lf 4094009357)) (node (lf 1513271053890756686) (lf 9150548925446248644652) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584194641) (lf 127556167467046) (lf 7584194641) (lf 7584194641))) (node (node (lf 10403094675) (lf 3252619) (lf 8707745989688981749780) (lf 10403094675)) (node (lf 3422855189) (lf 9298140877041540218896) (lf 9002984000946279481426) (lf 3422855189)) (node (lf 66526426882133) (lf 16912449620) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577650871) (lf 1004418178241675324) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698373275) (lf 878297595318222876) (lf 1062952873400696868) (lf 14698373275)) (node (lf 7010609527555859234970) (lf 1080983764853276696) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876645) (lf 1044909887320743944) (lf 876645) (lf 876645)) (node (lf 16980599021) (lf 1062972121565462608) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 10000343173) (lf 3522841) (lf 8707529812508821061644) (lf 10000343173)) (node (lf 31338833174537) (lf 963883580894396494) (lf 7674674294856513683506) (lf 31338833174537)) (node (lf 129207314800843) (lf 138549740404776) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 105015306240036) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731940485) (lf 3211601) (lf 945837291111481364) (lf 9731940485)) (node (lf 1433647) (lf 756683907872915472) (lf 7969939299124273365052) (lf 1433647)) (node (lf 50033618231379) (lf 123156980039726) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011731804368) (lf 1098983323848310826) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 46731190542357) (lf 3506559) (lf 8560262109091584475156) (lf 46731190542357)) (node (lf 11363716799950965997588) (lf 783718697226534936) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 15034163414) (lf 1008919572671791182) (lf 15034163414) (lf 15034163414)) (node (lf 136905775456441) (lf 936856487451033668) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103914654638221) (lf 774711505823563816) (lf 1062960569982205988) (lf 103914654638221)) (node (lf 1024061) (lf 94568469331996) (lf 1024061) (lf 1024061)) (node (lf 1925283) (lf 1004400582834143244) (lf 1925283) (lf 1925283)) (node (lf 1056863) (lf 1062968266563772504) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13355901063) (lf 3211559) (lf 1062926485121449996) (lf 13355901063)) (node (lf 127555698237576) (lf 136352529055828) (lf 8560262125584258891826) (lf 127555698237576)) (node (lf 1941713) (lf 783720898799976492) (lf 1941713) (lf 1941713)) (node (lf 139104127639725) (lf 115461539381284) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745239183) (lf 3178841) (lf 6789203541226405904404) (lf 11745239183)) (node (lf 368681) (lf 7895990169053459496976) (lf 7969939303522319876164) (lf 368681)) (node (lf 1089990970752647314) (lf 7896044233139708969014) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315731) (lf 1004421476105519154) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691175955) (lf 927831143100301328) (lf 828755793682972708) (lf 3691175955)) (node (lf 3825655833) (lf 1135001672419213336) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956382669815962) (lf 8855446079352376918102) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302006923448) (lf 1099000917779185732) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319055) (lf 1008900885470511148) (lf 846774590507466790) (lf 1319055)) (node (lf 138551150084252) (lf 102265050841116) (lf 138551150084252) (lf 138551150084252)) (node (lf 16443580645) (lf 1044957718492545036) (lf 16443580645) (lf 16443580645)) (node (lf 2023615) (lf 7969624018563054534664) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248952545) (lf 6789203534629336137736) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 1080963977066709046) (lf 6789203553321033809962) (lf 6509830169)) (node (lf 1459221259480481796) (lf 6420241649148895789096) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642341) (lf 1004406080929234964) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 92368641532036) (lf 3375425) (lf 8560136003903971360780) (lf 92368641532036)) (node (lf 8633913991695749628042) (lf 1117024659922944112) (lf 7969885253729721565240) (lf 8633913991695749628042)) (node (lf 113813078204559) (lf 123156845821996) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194319) (lf 105015977410598) (lf 16175194319) (lf 16175194319))) (node (node (lf 114909770817673) (lf 3211625) (lf 7305757411287486660628) (lf 114909770817673)) (node (lf 837769598262853778) (lf 8855364976076177129488) (lf 8707800062571324244042) (lf 837769598262853778)) (node (lf 135804250415315) (lf 13825114190) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147479) (lf 1062950674377728056) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959660571) (lf 113262784528408) (lf 909828284765110308) (lf 3959660571)) (node (lf 33539064487979) (lf 963883575726948376) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 1004406080123928584) (lf 1843297) (lf 1843297)) (node (lf 70926889558125) (lf 1062960569982378058) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1089541) (lf 3326217) (lf 7969903241739952013320) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 14362632278) (lf 7674728333653995716650) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 9297942731852075089960) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621449384) (lf 1044916484390510612) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 9887580933094851559428) (lf 3293511) (lf 9002956940865608237068) (lf 9887580933094851559428)) (node (lf 59927477723173) (lf 1116971880478343184) (lf 7969876248729490063420) (lf 59927477723173)) (node (lf 15101206735) (lf 9298167914032467279916) (lf 15101206735) (lf 15101206735)) (node (lf 111225898279995991999184976) (lf 134153237332006) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161207443) (lf 3539321) (lf 7674755343157132083220) (lf 14161207443)) (node (lf 4094107669) (lf 9150666003643397701648) (lf 9003074076237361938520) (lf 4094107669)) (node (lf 66526426882073) (lf 136353804124246) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528306077785) (lf 1044957721713770556) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85835946946058649289785356) (lf 878304192388087836) (lf 972885277557686308) (lf 85835946946058649289785356)) (node (lf 9224227823600260169882) (lf 1135030259721961496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 1098953083654496264) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050869) (lf 972892981051457618) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 13221666949) (lf 3490077) (lf 801717702841630732) (lf 13221666949)) (node (lf 7046766629) (lf 1008919577168183374) (lf 7231970451485188653106) (lf 7046766629)) (node (lf 1712331) (lf 1080956277062533160) (lf 1712331) (lf 1712331)) (node (lf 68726792478765) (lf 105015977410596) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95118293049477) (lf 3342673) (lf 1098959680723779604) (lf 95118293049477)) (node (lf 130854635823274) (lf 6715389541134645952528) (lf 8707908141265799938108) (lf 130854635823274)) (node (lf 63228026216531) (lf 981880382318870574) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255348851) (lf 1004403883919212594) (lf 8255348851) (lf 8255348851))) (node (node (lf 5704425477) (lf 119857706909763) (lf 9003056024455457079316) (lf 5704425477)) (node (lf 11437512781245968695334) (lf 963862685005709336) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 16644833497) (lf 9298167932724164952142) (lf 16644833497) (lf 16644833497)) (node (lf 141303956283577) (lf 945863680263340100) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12684861581) (lf 783720904101576748) (lf 1098992666072973348) (lf 12684861581)) (node (lf 4094009373) (lf 9150359765465805717532) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 882810539720867852) (lf 1876069) (lf 1876069)) (node (lf 974943) (lf 1099000919121363032) (lf 974943) (lf 974943)))) (node (node (node (lf 22541129293831) (lf 3162411) (lf 7969759128750899150860) (lf 22541129293831)) (node (lf 58827026571307) (lf 981902379597906006) (lf 9003074055346641010738) (lf 58827026571307)) (node (lf 1613965) (lf 9297942734051098345516) (lf 1613965) (lf 1613965)) (node (lf 132507057823917) (lf 118753631862820) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745222791) (lf 3359067) (lf 7674647256766074994708) (lf 11745222791)) (node (lf 925741) (lf 9297942718657935556624) (lf 8560262135479863541828) (lf 925741)) (node (lf 48933972369429) (lf 123157516910646) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 1098983324385181746) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 963877532305375248) (lf 936842186350477348) (lf 14429642899)) (node (lf 8120639543) (lf 1080959575597105176) (lf 8120639543) (lf 8120639543)) (node (lf 1794205) (lf 9150593986731289870426) (lf 1794205) (lf 1794205)) (node (lf 8389615707) (lf 1004418178912763974) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269903) (lf 1135001675037114412) (lf 909828284765110310) (lf 1269903)) (node (lf 499769) (lf 119857237147676) (lf 499769) (lf 499769)) (node (lf 16443547845) (lf 1099000914021089292) (lf 16443547845) (lf 16443547845)) (node (lf 2105473) (lf 6936642379230459625480) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1335429) (lf 3195139) (lf 7453313342881852227592) (lf 1335429)) (node (lf 10805813393) (lf 927843788759089210) (lf 7231952432688632627242) (lf 10805813393)) (node (lf 1630279) (lf 774711500521963560) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004648) (lf 891794096455729172) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5033385995) (lf 3522881) (lf 7748515293456293724172) (lf 5033385995)) (node (lf 3020251149) (lf 1135043458626453624) (lf 7969930289725995352120) (lf 3020251149)) (node (lf 8781650092566125297806) (lf 9150512896649229615148) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911055) (lf 108858027065382) (lf 16040911055) (lf 16040911055))) (node (node (lf 936836693155233932) (lf 3178861) (lf 8560136008302017871892) (lf 936836693155233932)) (node (lf 8929061901273685835922) (lf 1008885487811330064) (lf 9003074068540780544074) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 131955220676686) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 1099000916973879352) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361555) (lf 119859854393368) (lf 1062950674377408548) (lf 10537361555)) (node (lf 11585104750433446215706) (lf 123151745450008) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 106390194929471083827036192) (lf 891787499385962504) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 114852675792889672658419772) (lf 945870277333106768) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630585349) (lf 3293453) (lf 8707836055084459556872) (lf 4630585349)) (node (lf 1384489) (lf 15033720928) (lf 8707773023381373927466) (lf 1384489)) (node (lf 58829174300683) (lf 102265856147496) (lf 58829174300683) (lf 58829174300683)) (node (lf 8255266891) (lf 1062972117538930708) (lf 8255266891) (lf 8255266891))) (node (node (lf 9887652997286160605188) (lf 3244363) (lf 9003074034455920082956) (lf 9887652997286160605188)) (node (lf 130304812884139) (lf 8264843985735028801552) (lf 8707755018878469062716) (lf 130304812884139)) (node (lf 123709085573265) (lf 100067235512366) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419347177) (lf 1004400584847409194) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7969930269934786052116) (lf 7748434236364146507923)) (node (lf 7852204053) (lf 774704900767711256) (lf 7852204053) (lf 7852204053)) (node (lf 66526963769369) (lf 138553095848026) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950812216) (lf 1098981670956818492) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10478020865789331144716) (lf 107212853379100) (lf 936857579513495588) (lf 10478020865789331144716)) (node (lf 4094124061) (lf 6420223628153316507676) (lf 4094124061) (lf 4094124061)) (node (lf 1876163) (lf 1004384090159480844) (lf 1876163) (lf 1876163)) (node (lf 17249050813) (lf 1044957723190165586) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 891789696731217932) (lf 2617319431)) (node (lf 3825541129) (lf 117658683621460) (lf 9002857882564526833714) (lf 3825541129)) (node (lf 15906463941) (lf 9150593959243499175976) (lf 15906463941) (lf 15906463941)) (node (lf 13429734148749317144620) (lf 107758515421220) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1171471) (lf 3277139) (lf 945837291111497748) (lf 1171471)) (node (lf 385069) (lf 774698306382430224) (lf 9002902928456405270596) (lf 385069)) (node (lf 102158438002440724053245970) (lf 1135002771931168814) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332435) (lf 882803389875388466) (lf 8255332435) (lf 8255332435))) (node (node (lf 10470203538) (lf 774708755769425936) (lf 107756703236132) (lf 10470203538)) (node (lf 135802102669491) (lf 1134999473395925016) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765696389844703002650) (lf 1008926169741606996) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141303956185305) (lf 1044942878508122180) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 778273) (lf 11543085091) (lf 1062968266563715108) (lf 778273)) (node (lf 139100906021037) (lf 8043564128240474112028) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047258149) (lf 909804096918732812) (lf 7047258149) (lf 7047258149)) (node (lf 2105583) (lf 1099005860212703327) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9739988966106397196292) (lf 3211569) (lf 6936804511016068513804) (lf 9739988966106397196292)) (node (lf 102816082665643) (lf 1080981569252753494) (lf 8707709980683172020280) (lf 102816082665643)) (node (lf 1695823) (lf 7896026213243641315372) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 127558314950692) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973581) (lf 3318163) (lf 9002812830075578630164) (lf 1140973581)) (node (lf 7583637521) (lf 9150404794865009737744) (lf 9003056050843736145988) (lf 7583637521)) (node (lf 64327403610181) (lf 1116992771199762486) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121131093) (lf 882810542673657912) (lf 8121131093) (lf 8121131093))) (node (node (lf 963870385950048390) (lf 1080953530431176720) (lf 828760191729549348) (lf 963870385950048390)) (node (lf 991289) (lf 1080963973643681816) (lf 991289) (lf 991289)) (node (lf 16980385949) (lf 9298276037806919712880) (lf 16980385949) (lf 16980385949)) (node (lf 16980599027) (lf 1062972120894373958) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564823) (lf 107214061338670) (lf 1098979471933243430) (lf 1564823)) (node (lf 1597507) (lf 138548935098396) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 105013292875796) (lf 7047274535) (lf 7047274535)) (node (lf 1056893) (lf 846751500763168776) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 8707691939896383438856) (lf 1335431)) (node (lf 303139) (lf 1008908582051905594) (lf 7231970447087142141994) (lf 303139)) (node (lf 12027736546106338197510) (lf 9297933724652820332584) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803301) (lf 936830092729516052) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624254603) (lf 3227973) (lf 9002893890470824935436) (lf 13624254603)) (node (lf 59926403964941) (lf 783705503086870544) (lf 7969939296925250109496) (lf 59926403964941)) (node (lf 62128917192783) (lf 1116987273641623596) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 114355585286182) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 3342701) (lf 7674728321559367811092) (lf 3422724115)) (node (lf 7852204083) (lf 8855401004873196158992) (lf 9002983999846767853648) (lf 7852204083)) (node (lf 9076798002144061472918) (lf 14630469716) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880279) (lf 1004411581171810364) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627475) (lf 138549404860440) (lf 909830483788398628) (lf 12550627475)) (node (lf 103916399583387) (lf 1008923970718318616) (lf 103916399583387) (lf 103916399583387)) (node (lf 141302345441489) (lf 1004417075240370184) (lf 141302345441489) (lf 141302345441489)) (node (lf 14020102025498824900668) (lf 1004421478118785104) (lf 14020102025498824900668) (lf 14020102025498824900668)))) (node (node (node (lf 2483200005) (lf 3375385) (lf 7231790286609372577804) (lf 2483200005)) (node (lf 57727112241189) (lf 16644595832) (lf 9003074050948594499626) (lf 57727112241189)) (node (lf 12175328519691862294538) (lf 117659019165736) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906726091) (lf 12818104356) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049483) (lf 3359055) (lf 846758097832935444) (lf 95118293049483)) (node (lf 129754989961386) (lf 6346436645261274316816) (lf 7969930291925018607676) (lf 129754989961386)) (node (lf 16174948497) (lf 8855274920576303972398) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464107210014928) (lf 882798991828877354) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1946329107) (lf 3539325) (lf 7969939277134040809492) (lf 1946329107)) (node (lf 7852040213) (lf 85767544340504) (lf 7852040213) (lf 7852040213)) (node (lf 12691900403601495457816) (lf 136355548954736) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 136905775554793) (lf 1004411581708681284) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 103914386186381) (lf 1080971123422527516) (lf 1098987168514752548) (lf 103914386186381)) (node (lf 68723570860077) (lf 8855193845887406506012) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892547) (lf 105012756004876) (lf 1892547) (lf 1892547)) (node (lf 16980484285) (lf 1099000918718709842) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 1062926485121433612) (lf 9597689991)) (node (lf 128105521160329) (lf 123158389325908) (lf 9002902918560800620594) (lf 128105521160329)) (node (lf 15906463885) (lf 6715398563727063498796) (lf 15906463885) (lf 15906463885)) (node (lf 139104396091627) (lf 111057050353700) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301723143) (lf 3359063) (lf 6789167512429386874900) (lf 5301723143)) (node (lf 3154452497) (lf 9297933711458680799248) (lf 7969930296323065118788) (lf 3154452497)) (node (lf 133605092909203) (lf 9298167915131978907694) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662547) (lf 936846585403932722) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 837759150552727568) (lf 127550328455204) (lf 1237015)) (node (lf 1107989974287310998) (lf 94563637493784) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14698569883) (lf 1135030259721961556) (lf 14698569883) (lf 14698569883)) (node (lf 9445854497302812360920) (lf 1062957271447494724) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 778263) (lf 94568939421740) (lf 1099008059235991588) (lf 778263)) (node (lf 138551150198956) (lf 9297942725255005323292) (lf 138551150198956) (lf 138551150198956)) (node (lf 7852564549) (lf 972882532268441612) (lf 7852564549) (lf 7852564549)) (node (lf 2056431) (lf 5460866824533992112136) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9740061028098951421956) (lf 3424567) (lf 7969822179145682452492) (lf 9740061028098951421956)) (node (lf 129205167038635) (lf 1008926176385433690) (lf 7674728341350577111096) (lf 129205167038635)) (node (lf 61028197556295) (lf 9297978762848117375020) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167084) (lf 134153237332004) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5435957261) (lf 3473761) (lf 7453313349478921994260) (lf 5435957261)) (node (lf 3959873587) (lf 9664364560) (lf 9002947965552190685254) (lf 3959873587)) (node (lf 12544308436063486623812) (lf 9298239977124063477814) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1135043461982863588) (lf 891813887665029176) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 48932092846089) (lf 89620666875928) (lf 936846584397053988) (lf 48932092846089)) (node (lf 8120639513) (lf 688152) (lf 8120639513) (lf 8120639513)) (node (lf 794719) (lf 1004379691844468744) (lf 794719) (lf 794719)) (node (lf 16846315739) (lf 1004417079669555274) (lf 16846315739) (lf 16846315739))) (node (node (lf 8191210140627507527822) (lf 837769597188259894) (lf 945863679390810150) (lf 8191210140627507527822)) (node (lf 680003) (lf 1080949679992766492) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 1004396185324437524) (lf 16040927463) (lf 16040927463)) (node (lf 8657969249) (lf 1062924286098178056) (lf 8657969249) (lf 8657969249)))))) (node (node (node (node (node (lf 548869) (lf 17249050849) (lf 1044909887320277000) (lf 548869)) (node (lf 6509830173) (lf 107214598209590) (lf 1098993765584617510) (lf 6509830173)) (node (lf 1613893) (lf 8855446047466539712540) (lf 1613893) (lf 1613893)) (node (lf 1108016365787996358) (lf 828743701672427540) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 756683911430455428) (lf 3440955) (lf 7453331359479384997900) (lf 756683911430455428)) (node (lf 8633913991695816810658) (lf 1080987066810892384) (lf 7453376419664914595896) (lf 8633913991695816810658)) (node (lf 114912858300615) (lf 11543412780) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449731119) (lf 122607492284454) (lf 7449731119) (lf 7449731119))) (node (node (lf 88520417976457) (lf 3309923) (lf 8707691946493453205524) (lf 88520417976457)) (node (lf 133603213631667) (lf 136349106503696) (lf 9003074066341757288518) (lf 133603213631667)) (node (lf 103367511432038939215151126) (lf 1008908577555513402) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138555110105316) (lf 972882535221231672) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 84628054252200188107210760) (lf 107214597963800) (lf 846777889042399268) (lf 84628054252200188107210760)) (node (lf 136351858475176) (lf 16643981336) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827035) (lf 122604673613832) (lf 1827035) (lf 1827035)) (node (lf 9298289549712696230074) (lf 1004421477716131914) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1335443) (lf 3211529) (lf 9002857859474782650376) (lf 1335443)) (node (lf 3020234789) (lf 13826023502) (lf 8707709972986590625834) (lf 3020234789)) (node (lf 1035945575865442498) (lf 783718699776720936) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1080992019110461608) (lf 972882532805312532) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1155085) (lf 3211591) (lf 8560226075896518934540) (lf 1155085)) (node (lf 7315365933) (lf 981863889643962384) (lf 8707908139066776682552) (lf 7315365933)) (node (lf 1513262256791076880) (lf 8855419034664868462636) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8657969257) (lf 127558314950694) (lf 8657969257) (lf 8657969257))) (node (node (lf 12013707411) (lf 3424633) (lf 9002893894868871446548) (lf 12013707411)) (node (lf 7852154917) (lf 8855446040869469945872) (lf 9003056058540317540434) (lf 7852154917)) (node (lf 48934106603545) (lf 119861129461846) (lf 48934106603545) (lf 48934106603545)) (node (lf 9150697582724241866934) (lf 972882535489667132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8043618171440365453450) (lf 819744752848519196) (lf 1098981670956531748) (lf 8043618171440365453450)) (node (lf 9224227824150620029098) (lf 1135026961187029016) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942181) (lf 1044957718224109576) (lf 942181) (lf 942181)) (node (lf 139105067180221) (lf 1098992671106433104) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 9002677717688710758412) (lf 13221568645)) (node (lf 57727112241161) (lf 963883583041880142) (lf 7969822200036403380274) (lf 57727112241161)) (node (lf 129206509461643) (lf 8265069178910537269288) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250155) (lf 122607492284452) (lf 16846250155) (lf 16846250155))) (node (node (lf 95118293082253) (lf 3244369) (lf 972858889278357524) (lf 95118293082253)) (node (lf 3154468903) (lf 8855193839290336739344) (lf 8560262131081817030716) (lf 3154468903)) (node (lf 63227757764691) (lf 131953073193006) (lf 63227757764691) (lf 63227757764691)) (node (lf 1153054011597586640) (lf 1098971775352168490) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 46730922074117) (lf 3539327) (lf 8707836061681529323540) (lf 46730922074117)) (node (lf 1499191) (lf 11274616856) (lf 1499191) (lf 1499191)) (node (lf 136354476007638) (lf 1080977167783460942) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775325369) (lf 936856481008582724) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 103914386137229) (lf 783718705078321192) (lf 972891874627551268) (lf 103914386137229)) (node (lf 4094009373) (lf 774704903452196892) (lf 4094009373) (lf 4094009373)) (node (lf 1990851) (lf 1004403881369075724) (lf 1990851) (lf 1990851)) (node (lf 1007735) (lf 1062972122102333528) (lf 1007735) (lf 1007735)))) (node (node (node (lf 891795199122014343) (lf 3227943) (lf 6789167508031340363788) (lf 891795199122014343)) (node (lf 127555698237576) (lf 138549404860500) (lf 8707836078174203740210) (lf 127555698237576)) (node (lf 1712269) (lf 8264925065921484406828) (lf 1712269) (lf 1712269)) (node (lf 15906726061) (lf 115455096930340) (lf 15906726061) (lf 15906726061))) (node (node (lf 13892722831) (lf 3211609) (lf 6936777493816350752788) (lf 13892722831)) (node (lf 3020234769) (lf 8264925050528321617936) (lf 8560235113882099269700) (lf 3020234769)) (node (lf 8929206034056095482002) (lf 8043618185729653817398) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 1044940128856637490) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691175943) (lf 89619862028304) (lf 846770192460890148) (lf 3691175943)) (node (lf 8120639543) (lf 11677319192) (lf 8120639543) (lf 8120639543)) (node (lf 1843419) (lf 9150593984532266614870) (lf 1843419) (lf 1843419)) (node (lf 9445854496202495295672) (lf 909835982755938374) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1564833) (lf 1080958479508570156) (lf 1098976173398310950) (lf 1564833)) (node (lf 1564859) (lf 8855274910680699322396) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 1062926485121916940) (lf 15638241477) (lf 15638241477)) (node (lf 1958111) (lf 8707493781512778776584) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1106053) (lf 1157563659344281824) (lf 9002812823478508863496) (lf 1106053)) (node (lf 270353) (lf 1135007172595253302) (lf 6936777505910978658346) (lf 270353)) (node (lf 11953940565910645915652) (lf 6715389554328785485864) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044900) (lf 882810540257738772) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1138699) (lf 3408193) (lf 8707709956493916209164) (lf 1138699)) (node (lf 1417261) (lf 1117024662070427760) (lf 7969903268128231079992) (lf 1417261)) (node (lf 131405532684431) (lf 131952938975276) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194287) (lf 122608163455014) (lf 16175194287) (lf 16175194287))) (node (node (lf 720655664502898824) (lf 3228009) (lf 7453331363877431509012) (lf 720655664502898824)) (node (lf 1089973376620322978) (lf 9298086833846011674640) (lf 9002947967751213940810) (lf 1089973376620322978)) (node (lf 119311441748119) (lf 117661569302606) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 1062972119954849848) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107144219) (lf 13086916632) (lf 936849882931986468) (lf 6107144219)) (node (lf 11584825526706189451290) (lf 1135020364117164056) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12987084341976450662480) (lf 882810539452432392) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 70926889492541) (lf 1062972121162809418) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 872488965) (lf 3178765) (lf 7969930263337716285448) (lf 872488965)) (node (lf 88859811120685952419553314) (lf 14362894422) (lf 7969876238833885413418) (lf 88859811120685952419553314)) (node (lf 8486466157489704943750) (lf 100066832859176) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 1044957719029415956) (lf 1925227) (lf 1925227))) (node (node (lf 9887652990688889487364) (lf 3342663) (lf 8707836057283482812428) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 1134986279256260624) (lf 8707746011679214305340) (lf 59926403915789)) (node (lf 16174948559) (lf 9150666019036560490540) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107241) (lf 134148203995174) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013756563) (lf 3187075) (lf 7969903248337021779988) (lf 12013756563)) (node (lf 7852236857) (lf 9298239956233342550032) (lf 7852236857) (lf 7852236857)) (node (lf 66526963769429) (lf 123159932829786) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306077753) (lf 1062954528037240892) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10477894764999764770828) (lf 13087506460) (lf 1044942872669356068) (lf 10477894764999764770828)) (node (lf 1548349) (lf 1117024657037197336) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 1099000913752653832) (lf 1892581) (lf 1892581)) (node (lf 141304224719037) (lf 972892974609006674) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 882786900221427845) (lf 3522845) (lf 828739301008506892) (lf 882786900221427845)) (node (lf 31338833158153) (lf 1008919579315667022) (lf 7674692309255023198258) (lf 31338833158153)) (node (lf 15906513099) (lf 1134999473396285480) (lf 15906513099) (lf 15906513099)) (node (lf 68727060930661) (lf 103360468844580) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11610988677) (lf 3162451) (lf 828743699055034388) (lf 11610988677)) (node (lf 1071961176664260750) (lf 6862963493724590800912) (lf 9003074060844199149628) (lf 1071961176664260750)) (node (lf 63228026183699) (lf 1008901980485746734) (lf 63228026183699) (lf 63228026183699)) (node (lf 7852679251) (lf 860290894866645042) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980732527781374738436) (lf 89619861536784) (lf 9003074038853966594068) (lf 83418980732527781374738436)) (node (lf 11437512781245968695318) (lf 981877083783626776) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 67626072694859) (lf 9298239990318203011150) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905641238745) (lf 1004418178778546244) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6936696433977169445004) (lf 878297596391964716) (lf 972892974139195428) (lf 6936696433977169445004)) (node (lf 8389107741) (lf 9297933718055750565916) (lf 8389107741) (lf 8389107741)) (node (lf 7315726437) (lf 882782499154460684) (lf 7315726437) (lf 7315726437)) (node (lf 14093889000144529899614) (lf 1062977062656868447) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 13745036271621) (lf 3195179) (lf 8707628891700623392780) (lf 13745036271621)) (node (lf 90068884532267570048622626) (lf 1008923975214694486) (lf 7231970454783723536440) (lf 90068884532267570048622626)) (node (lf 15906414733) (lf 100067101294636) (lf 15906414733) (lf 15906414733)) (node (lf 16980517101) (lf 122610042732580) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892706439) (lf 3391835) (lf 7969795161945964691476) (lf 13892706439)) (node (lf 7583670289) (lf 100065222246416) (lf 8707836088069808390212) (lf 7583670289)) (node (lf 64327135158341) (lf 131953610063926) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329415253) (lf 1099000916571226162) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282159239) (lf 981874338628845584) (lf 972870983906312228) (lf 12282159239)) (node (lf 66524279136281) (lf 1116988373152940056) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980336797) (lf 9298239996915272777818) (lf 16980336797) (lf 16980336797)) (node (lf 8389615675) (lf 972886377539240006) (lf 8389615675) (lf 8389615675))) (node (node (lf 1564827) (lf 1135014320024813612) (lf 936849882931986470) (lf 1564827)) (node (lf 466977) (lf 123155772080156) (lf 466977) (lf 466977)) (node (lf 1099008067021611204) (lf 105013292859412) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658067577) (lf 9002677715489687502856) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 7674674271766769500168) (lf 1597573)) (node (lf 15100813469) (lf 102265520816186) (lf 7969822195638356869162) (lf 15100813469)) (node (lf 47834057990151) (lf 8264916056523206393896) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803303) (lf 1004411578487455764) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5033517067) (lf 3547567) (lf 7969876222341210996748) (lf 5033517067)) (node (lf 7315234859) (lf 702640708586242064) (lf 8560226100085774745656) (lf 7315234859)) (node (lf 8781650092566125265038) (lf 963864884029325356) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911023) (lf 122608834625574) (lf 16040911023) (lf 16040911023))) (node (node (lf 936836693155233928) (lf 3195245) (lf 8707709960891962720276) (lf 936836693155233928)) (node (lf 4094107699) (lf 1080943082922999824) (lf 9002956978249003581520) (lf 4094107699)) (node (lf 9076798002144061571270) (lf 136353267253326) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 882810542942093372) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361547) (lf 131952334995480) (lf 1098979471933243428) (lf 10537361547)) (node (lf 103916399648939) (lf 131948912214040) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272273) (lf 909801897895477256) (lf 15101272273) (lf 15101272273)) (node (lf 14020102025499227619388) (lf 1004418179583852624) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1409392645) (lf 3326221) (lf 666609713080860684) (lf 1409392645)) (node (lf 2751782949) (lf 15033983072) (lf 7969930282029413957674) (lf 2751782949)) (node (lf 12175328519692063694914) (lf 8043618178033072422952) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7181262891) (lf 1098983322371915796) (lf 7181262891) (lf 7181262891))) (node (node (lf 86321394720907) (lf 3260747) (lf 765693303332306964) (lf 86321394720907)) (node (lf 130303739125901) (lf 8855139796094808195088) (lf 9002902924058358759484) (lf 130303739125901)) (node (lf 132505178595473) (lf 8264961095818015064110) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057856721) (lf 860288695306485802) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 3416479) (lf 8560226080294565445652) (lf 1220629)) (node (lf 4093943829) (lf 783712100156669976) (lf 4093943829) (lf 4093943829)) (node (lf 12691900407449987498068) (lf 131956428636256) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113643491687329514818043960) (lf 1099000917242314812) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10478020867438799912972) (lf 963859940924637212) (lf 972886377069330468) (lf 10478020867438799912972)) (node (lf 8389107771) (lf 92369446043676) (lf 8389107771) (lf 8389107771)) (node (lf 1876131) (lf 105012755988492) (lf 1876131) (lf 1876131)) (node (lf 16980549869) (lf 1062964968028889170) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4764803079) (lf 3490079) (lf 936825693676011532) (lf 4764803079)) (node (lf 7046897705) (lf 117660831105108) (lf 7674728338052042227762) (lf 7046897705)) (node (lf 13624713357) (lf 9298167911833444024360) (lf 13624713357) (lf 13624713357)) (node (lf 13429788193594314407980) (lf 122608700391460) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 3154255887) (lf 3293523) (lf 972858889278373908) (lf 3154255887)) (node (lf 3154485265) (lf 8264916043329066860560) (lf 7969903274725300846660) (lf 3154485265)) (node (lf 102158438020456222074355730) (lf 8855401021365870575662) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 1004410480989077554) (lf 7718199347) (lf 7718199347))) (node (node (lf 10000416900) (lf 774698305241579536) (lf 111055640772644) (lf 10000416900)) (node (lf 855785096552530070) (lf 783720896249823256) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 12765696389844702937114) (lf 1080983764853276756) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141303956185273) (lf 1044942872669577284) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 221207) (lf 11544059948) (lf 1098997064119549988) (lf 221207)) (node (lf 139100906021021) (lf 8264925057125391384604) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852630117) (lf 936825694683004940) (lf 7852630117) (lf 7852630117)) (node (lf 2105567) (lf 1099005867393450088) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9740061023700435124228) (lf 3244337) (lf 7231952416195958210572) (lf 9740061023700435124228)) (node (lf 96218878664843) (lf 1080981571400237142) (lf 9002857885863061717048) (lf 96218878664843)) (node (lf 44535523139655) (lf 8264961094718503436332) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127590573) (lf 129755190755364) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1140973577) (lf 3375457) (lf 6936804515414115024916) (lf 1140973577)) (node (lf 925713) (lf 102264245534736) (lf 9003074065242245660740) (lf 925713)) (node (lf 48933972254741) (lf 8855401025763917086774) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566549) (lf 882806688410271800) (lf 8389566549) (lf 8389566549))) (node (node (lf 31337759285257) (lf 1080971122617221136) (lf 846774590507466788) (lf 31337759285257)) (node (lf 8120639513) (lf 1116992771199516696) (lf 8120639513) (lf 8120639513)) (node (lf 2072733) (lf 105013293342740) (lf 2072733) (lf 2072733)) (node (lf 16980599019) (lf 1098987168514957382) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826967) (lf 1008913530592428078) (lf 1062952873400696870) (lf 1826967)) (node (lf 565315) (lf 7896134290838605381660) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 81370236108820) (lf 7986798663) (lf 7986798663)) (node (lf 8658034801) (lf 936823494652755976) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 9002839845076273135624) (lf 1597575)) (node (lf 319523) (lf 1008913531397734458) (lf 7305757423382114566186) (lf 319523)) (node (lf 12027736550504384708614) (lf 6715398561528040243240) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789388457) (lf 1004417076045676564) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476787339) (lf 3260741) (lf 7969885229540465754124) (lf 11476787339)) (node (lf 4094009381) (lf 819734300642705424) (lf 9002956965054864048184) (lf 4094009381)) (node (lf 53331750412305) (lf 1135001672419541036) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 122609505796134) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570207763) (lf 3285391) (lf 7748515297854340235284) (lf 5570207763)) (node (lf 4094058533) (lf 9298122862643030704144) (lf 8707908152260916215888) (lf 4094058533)) (node (lf 9076798001593970114710) (lf 15033172052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 1004413780195098684) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111123) (lf 138551552344088) (lf 936852081955274788) (lf 14698111123)) (node (lf 138001394393259) (lf 1080981565829988376) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709622460577) (lf 945830694914506760) (lf 123709622460577) (lf 123709622460577)) (node (lf 139105067245805) (lf 1044949469739343952) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630683653) (lf 3408153) (lf 7674512144379207122956) (lf 4630683653)) (node (lf 3825541159) (lf 16913031292) (lf 6936804531906789441586) (lf 3825541159)) (node (lf 14698537163) (lf 123156577386536) (lf 14698537163) (lf 14698537163)) (node (lf 15906726059) (lf 14965588004) (lf 15906726059) (lf 15906726059))) (node (node (lf 11610988683) (lf 3457359) (lf 882786895388770324) (lf 11610988683)) (node (lf 129753983303820) (lf 6420223621556246741008) (lf 8560226102284798001212) (lf 129753983303820)) (node (lf 132506252353681) (lf 9297996778346138517550) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153054011731837160) (lf 936842187357421610) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 46731190509587) (lf 3359103) (lf 8560235087493820203028) (lf 46731190509587)) (node (lf 11363464596172407341076) (lf 1008892084880637976) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 12691900407449987498008) (lf 138554572243056) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 136905775554777) (lf 909834889686761540) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537361549) (lf 1116982328255512604) (lf 936859778536783908) (lf 10537361549)) (node (lf 68723570860061) (lf 6420241642551826022428) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 122604942049292) (lf 1892515) (lf 1892515)) (node (lf 9445872513900345131196) (lf 1044953873624399960) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10134560903) (lf 3309861) (lf 1098955282677268492) (lf 10134560903)) (node (lf 12349415560) (lf 131948912214051) (lf 9002920932959310135346) (lf 12349415560)) (node (lf 1712325) (lf 6862972516317008347180) (lf 1712325) (lf 1712325)) (node (lf 16175177963) (lf 122609103093796) (lf 16175177963) (lf 16175177963))) (node (node (lf 5301985295) (lf 3408215) (lf 6936741465019331723284) (lf 5301985295)) (node (lf 385041) (lf 6715398548333900709904) (lf 8560226106682844512324) (lf 385041)) (node (lf 1089990970954113218) (lf 9150666020136072118318) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662515) (lf 1004417078058942514) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910023) (lf 878304191582781456) (lf 129749620146212) (lf 1677910023)) (node (lf 1107989974220161174) (lf 1008900880973791256) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16846119115) (lf 1135039055815114836) (lf 16846119115) (lf 16846119115)) (node (lf 9445854497302812360888) (lf 1062972120760156228) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10551960966120767406094) (lf 107213927120940) (lf 846770192460890150) (lf 10551960966120767406094)) (node (lf 138551150198940) (lf 7896026204447548293148) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564517) (lf 972854491702034444) (lf 7852564517) (lf 7852564517)) (node (lf 2056415) (lf 630578717038575624) (lf 2056415) (lf 2056415)))) (node (node (node (lf 92918464454791) (lf 3506487) (lf 8707691942095406694412) (lf 92918464454791)) (node (lf 102816082649227) (lf 1080983768276009050) (lf 7748515317645549535288) (lf 102816082649227)) (node (lf 100949364644900102929465414) (lf 102266124582956) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 134148203995172) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 3490145) (lf 7674674278363839266836) (lf 5435957257)) (node (lf 3959840787) (lf 117657408552976) (lf 7969939304621831503942) (lf 3959840787)) (node (lf 12544182333624451366932) (lf 123157785346106) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1135043461982863588) (lf 909832140437930040) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 84626873552489231146975240) (lf 107212852920344) (lf 972875381952888868) (lf 84626873552489231146975240)) (node (lf 136901614297257) (lf 14362001432) (lf 136901614297257) (lf 136901614297257)) (node (lf 778331) (lf 666607518017028104) (lf 778331) (lf 778331)) (node (lf 16846315707) (lf 945866978798223434) (lf 16846315707) (lf 16846315707))) (node (node (lf 1318945) (lf 13087719478) (lf 1098986069003108390) (lf 1318945)) (node (lf 1614019) (lf 1134992876326518812) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 860285395295158292) (lf 16577798375) (lf 16577798375)) (node (lf 1056881) (lf 1098953083654012936) (lf 1056881) (lf 1056881)))))))
set_option maxRecDepth 524288 in
private def p37497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f36024936f00554f2e3b9819307254f261f38783278f1a243f553c58b0e0f9c3c287eaa7871ba40998310a73316b49cc8658a77b17ec02d841ea76308ec9d6c9f9275301dc413c85b103f24c4413481b8d1e1b0a114c2292542179c94085e50bc64a8c9d4907d23224a9419e8339064e440c93992470ecf049c9de4229845240648c88253275a17343b385eb25460a8c4fc885d103620cc40f928f102e024c05780fb27051d9e11490192322094c9d892a50b6e16cc9408767067a0ce4193910324e6491c0938313072e485c9ca907d277b01249d9c1c702a11d9e114901925024eb440f928f07f617349d947638ece1f4c3b153ad8066464240fc81f07ee4eb240fc81f275b114c940539d90c6217240fd39d1142207c42f8407045240649d892a50c1216dc2d991910bde094c22e833d06720c9c83e910324e6491c9ca812706260e5c90b53ab835205429d1c8dd128220f29cec5cd08194e4612989f8902700bc07d80ae8557229444c422990264a8c2f5928123224ef411493b1254a17349c888a1103e217c155907d0136485c9cdc24d052227e2155c5cd27624a9411485eb25024e44450881f10be46449de80210b6e16cc9cd9217049a27e4155832724e64e8c923539b9142207c42f91910bd64a049d593949027204c8c8486d8b6a16bc21548138c9608a49d886090bde21b44095399922a24bc482486d8c624e62409c6090c964ec42f7822927364a3c04e907d00724e74436881310b24eb29cec229251e028c90b86330c12192c9d885ef27360874047827307164e729e0c6a10ca9205e236907c845346449d892a50452205a9dfc2af26db1a7c9a9c6310ca9205e2db85b5067a0c9c8819247008a049c01542298452205c93985b70b623c1c7849191007241f49a9921705664eec1455353845246448f8823d277a4a8c10f8061251a17cc02882c726a64db29dec5eb232201049404817a7624a9419c91908453205c1149190a777017c02e800f038a4ee61ce81fca76f103432c8919913a218e4928918838b071408380d2845347c410f801b27624a942e685b70b6608f41148339064e49cc9238313072e0a4490b4817a3220144030928d10b2204c43191f1043e17cc11e8231102e24361639216902f018494685f323e22164409886300a2087c11e8231058a16dc2d88289102e19e49514817a3e208f42e6885b102e2434030928d0be64ed63508612a76317342f6919125020fdc02093b12767217c40f88a108194ec68c885ed250201042e693b1275d4e869d0886ca76346442f482a325454ebe12689f8a75b179c95085cd13f24eae11e91f0a7534644157864b00724a9410e85cd0b6e16cc1fb84070bde4ea419e924722060ce4093831324e60e2c1cb9217012218cc139886d1026226448a84110dee19629d4c5e523224e9e19392a4a74b1c940b9835aa7470e5c18948b191624e864978898a73f03e480c539d8b66008c01085ed254a46441938313248d4e662f592a323224e6c2f392a10b9a16bc04783fb08be4a5434f93990caa4d5c21d539b85360abc90b809b20f94e66012801908ea11dc215928ca72f00640088084a72b00ec11082990bc208a29c9c10901094e461fb938d22060084008840d007641f49c7c1c902a54e362ee803f09f610429c5c6b50d5e1faa9c4c6e70f0a0c4a9c3c72502e6146a9c2c20703be1644428894111ed20e648f8838a707117c94a5381916224bc417537f8e7a1d243f5537d82c61c349bdc1870e724de6421890112554dde25793758d1a1b0a7f3c1e503c60b443f0835c82b71a3c168415582b6004c0aa4fdf9fbe0a8c1508fe69fbf3f7c1548ffc811b026c069408b811a003c04545a18b0a168232dc7430eaa1faa32bc65b0b4a195a363d36f02a11b0636087d50d8d4dce3188658a6e3172c34d86db0fd54dbe092812303f94db614b9364892b1a6424a42cf87d60b3a99cc22526714d7e003800326bd21ae2c584949047208c43548ad91ea22b29aad35510d94dae49788b0914b204c4525369800a00042fa8230a6cf24bc43648a7914e22ca9b2c005000618cc13848d58f22196240ec81d11a94d8e00380010be610729b0c8171219229e40b88a6a6bf18c421d535d916a2494469535b917221c29acc65926af22c49aac92f12294d4e9a7823090cb24c443253518bca179c8d942cb87d60b2a45cc81f11714d3e432893110dd4d364978862a6970ffc20953498bea18529a3c12902b14d160b6817100554d0e0b7816b00554d0636185e30d894cfe09383108e0f01fc040802a8e031c1c2d9870098670dd41b1837118652dde1ba836306e62dda837c2a305420a44837533da3aa0aa482c533ba3ba0aa482f4ba18a6214bc2918ba0a54f1aa435292a6a673049c36f831093f30874114497793f225dc99c4d6d9ada4cec18b832b22f94cee9278319233d25de4bb91a7063249524fcd33b065e0c5c195918492ef0c74199917692b325644fc82df12ed4ce699c933ba6760c8c19c9174a677465c18f924aa673461c91f832724ed4cde35286a925994cd61b98375133535b6922918f063e49c24acc2e105ee2562575c2e105ee2baa6b1cd630a5e14946b04d639ada148c6b1533380920562998c3f709ee102a7eed3311fba00bc01990369fbb4cc47f480391fb94cc60188037007a3f7a997c21307e5) (ReplayFast.packedGroup 6 0x50ee40e889ea85f1db42aa541d923e2422a07c7992813247c47c48739142215242bc87310ad4fde48288f6a7c3017402f81fca7bf077c48353c78d1a125a9ddc7f30b214ede339881aa7631a3c166539b82661ba41895385801e4df600d8158a663247c3ce4fe787d24f7a6b1c57d2709251e00c93ba928b0fdc9db494387d250724a0d4431ac524fe1f5940e926f00cc9d849358a5a4df2498d11f287524be3fc93f6925315fca234925806a50223bbc777278d248e1f5942e88230fdc208490187ee4f8208cc637023123d60f38fe6838b010c0e248f18baa4e6a137c22104dd09c611082708b2715f42c9441987f2106220fc3f9083d08ce10f8232845f087c1174231843e08c2116c21f045910ee1fd843a881b0fdc2064897807e4cc2204c3f7081113561fe84d488370fe420d441d87f21072210c3f9084113461fe84d089af0ff426b44d387fa134a2abc57f0aad12062c18480912b225c44a4881912e2202422c8971089077e48081de91b3240446c484d92022132460c9011181222e48088f090872404421400d91160032430c88b10c120de4458836905b222c41648cb91ea232a41ac8f51069235e47a88d69243248c49048bf924622fa43cc92910f1238649488e0923f24dc49a48ef926e23ba442c937110924164a089049043250441048ed928223b246ec94111b922f64a088bc91072504441487b928221ea474c91f11d1231e49288c6916b249445a4877924a21da419c9251065239e49888e6918b24c44624875926221d22d6c92f0b5920464978810919f24bc46747cf928e1f3a484c9430f9d241e4a287ce920b24fc3e745ad920a16b242bc9090b59215648385ac83bf215c0ef485190aa077a410c85103bd0036410800c903320640064815902a0032408c81100192126103857d0b2623e449b8849031a06c449a876f0f2e23dc4a0888306520e4a2aac57f0aa9141e2c085068a13160428444858b06121223fc58308fd120e2c1848288730fec21c443d87f610f221bc3fb086d16462be85908b1f15f42c7513d842644f2a22c3e72889104e1ff8412a86f088ca1b542b87ce50aaa1ac4052869500631b9400a7cb1ba49f2538d87ee4e32436c06110d94e261129388a77b0fe49de415b87d6056aa2cc5e726950b361f582cc8933162c24c428584460a12144c22305110a1e11182868893100c224533f844a4cfa249c58b092512462c58490892f162c24b435987d20d621aec3e906b90d7e1f4835e89bf101426f43ad87ce0eb21d3c3e7074d0e961f383a48517088c145430d844a0c32188c2250621139e20284e689c31014270442d880210b228fc5890a3d14762c4851c8a37162428d435787d20d5a1adc3e906b50c561128314861f08941874313844a0c4a146c223051910be200842e8857100421544278802109a214c4010851139620284e48a2f162428b45198b1214622b2c5870ac950c62029430a82f088ca0b53878b124e1a9e1c22527854e961f493a4a8af179437f545581924fd2a29c18328a323ec420c9291081214e42981dea84f16ec37f48e39202238a43ec92910f94b9634786bea3ff06640e750d3a1a647fa8fec0ed01d200aa207c3f7081d44f62be88010b21447e89e84eb09f213d488f513da27a13cc2779120a27b44f427d92e4a1ab43545a3836b185d43561bc942689c7101427150d3a1a6435427d91fca1a713cc27790d2a89f0fac072815aa5cf13ec27992e6a89b03840fe544b8bc618a2427c897109d5126a248abd05da2b1aa24c2eb05ee3062a23c1930ee613142aa54458ef60e9a2cac57d0b29104e0238412a88714cc29785251739510634586890b9550fe47d89279252249aa1ec57d040e1642a1dd12725e213b497544e38dd2138a903c8050ce21efa8ffd0d9240e13c48ff54399c763ef42788f6489c704cc2715437880619242e543a987ce0ea2439c88b10e5358e5d08d63098a359aa1ac12909c950ce2c485850a8d50c62c3858909bd50be13a83a6a85b101409484e2a8571dec1d453c7900a4f1aa14c40509c5509e1b48b72a84b17cc02b94238c2a01e4a10c911105723d4415541f808a0222a0ec35d02de0222a0dc4010c0210aa96ad2d525b211dc97143ab87ce0eaaa0cc3e70ef60eaaa0bc64901460a2aa0ac7ef0de61e5aa09c215018e0452168c3eb05a150462e98614a81f0b34a06c6970d26172a29ec5030a79102e1fb840a84e708840488272a7430a749d0540b8a5a14ac69c54098ba6103aa03ccc905be2c1a7f0c0fd01fe3f82a02c3e70db61b7c1d6540380761042a00c221012e09ca208c5d908214e862ec863307ee0884048803b04e64e8420848a191ea22829ffc5e90f721bfa9fec7bb0e0120ee445883aa7f716e42dd8786a7f3052c0d853f78a5e16429fac0e502294fce3fa83f2a7e30fdc2ec840c91ab175c46a53ef8eea200c3f553ed8802162c2c4842ea7ab08649ea53eb8e8a1d5c3f54119812e09c2089c11903ca044a9f4c0e702214bde9f485df0bb64bda9f4d1b10bae46ca9f3d3e725c2177499053e78bae176497153e58266139a9f1c81f11354f8601a840ca7bf00ac9a1830906b54f7626d8d42a7b716249a2802b032a07f29ecc8f927af24dc42447758eee1dd42e553d581ca045a9e9c6410d3512562c580f109294f460728112a79f224c47fc90111fd)) (q (ReplayFast.packedGroup 6 0x3a141928319063e0c9c6fa8e891d1a3ab475495e50ea23a942ea8155038e36f401c89f91d063a66419885c9d070f9c1f581a9038e36f4059808f0122024c7418e990c920a32af2d5cd1d0a0c64af28e889d53573474283271d5a0c7c74683251bea0f9c14783db07ba071c3dc8ea8abd30134a5a55e787d21d4c1c255e587d20e12af1c5e50e05578642f88a10819577e02295ceabbb072499955db8f6e1c02aecc6dd0f6e1c12aebc09b05090c0e18185acabab216c9b0885d10c6175415186a10caa16a430855d38be65042a16c50b2859574636b812109a9573e0948156ab9b0f9c1f4830f2a5a1b7c6fa833d1d593aa675482af1b79572e026934aab9317b420955c78f720f72ae2c5e70825570e36e9434ab8338f4ae08e8507d20c641c08e88ab830f9c1f4830f2a5a1b7c6fa8ead067a38f29e3c4b7278d56fe1e293f2ab7b1dbc482553383ca07b4a9955bb876e05a438982fd06c60d3c9f9887b11191f3e44a87ceab7356e4add8d1309422c0aaddc4a3093a2beaadccb051a2a127c69b55b7808256d620494a713f156ce2dd842b2b5d56c611182ccab5f137428f55ad9012188c35f46e38dce1b8aad5c70f05fa0d9c1a655a98ede1e62ad3d0ff25360cf48c755a5840606caad1c219097e20342d055a183d61592240c0df0901567e3e987e10d7d567602a803500f24f8c20555278fe6549aacdc0e101c600aaa5dc76f072550661ea941884d70f4413594baab3321f444355978bc2103aa45c3bf2915406e80d82590496464a80dd01b049a3fcaacac13100554f3604d82232799345e68b8d3cab2712745f85591840e063ca34d4690b2155ee1b7957a86a30dbc0b0870f06a1563e15482a320b5563615482a3209d562e83f82a1232956268ec82a12165561e29685331aa155d65c1940b1a514cf6aba8b86a15f4cf415182a1215d56160b9851ea9570834a55540f8eda503aac1c20d030d5606294852b170d55fe3868734aafb05840b18c74aaf70584ab84131826204b40fe5579808e0222abbc5311a4555d62978b7caae7004400c8088aae31fe410685352955342e3b7876d1a1555be30f86c0aadb082c1e287f506e60fcaab5c3e7033207f2ab4c1990755559e3e8877f0f064d042e554f585121a44a7a4d17893a345aab2c0c90225558e34c80f1092d51ce0759472aa4305a4a90556183824dbaaafc885111d557604d955aa9ff53fc206555b8c7e0a22aacc289013e026c08a5557960e127c68b555587b219ec06882c2aaa70664a1555518dbe1c0a316c18f27f118ae31585af0c59538e0cc94e290a303b416840f78086034a07ac18d040603dc0d680f501f22144420817e81ef212c4238841104203dc0bf554f8bd21bfaaa6c0550465548e34c9522aa970b2caa4c1f306bd551e323828aaa8b06c4aa1c1d702fd55060a18201036154fe3b68798aa7b0114042553b82d60d5aa9cc2cb04fe4d0aa9bd3e1010954d618291fc917f22fc47e553381a2073aa98c2fd279554be17e8392aa530834a94552d824e0c32a95c1730a3954a629895278b2250243cb4881869e22043e7540f8fe6503aa92d1fd05a1548e07882d0aa431c4c1a7537d808a4df4042551f81da0212a8ec1690e264f7aa87c7d30faa543aa8dd489036554664268888a91706343b7948b0365545e4208850aa2b174c2065513a9121e5aa88c0a7057d543616682cb0fc25432a87c2d12a1b07cc1ae550b84ea5176078945caa13024c01d9507881a54160579503906e228aa80c465058553fe30a94fda6c2226a9f4c0c927d153561f394d4a9f701149f0802aa9f34b2c88984fb255953de0f68116a9eb192443554f38ce21b0aa6dc2070a620514a6d943ca9e3049c0ab419784f6065aa77c8ef11f153b60d994eb909a224aa74d4a7081d4ede40693b6a9cf2014338881aa9cb1f74a494197860a00aa0cac195032e1c1aa71c2752831030605b80c127b552e60c694b8a9c306540cb802aa9730efca5c54df81960b0aa6ec59529b751440c454d9906e2472a6bc71d0fd512063438480a9ab1dfc1d486e38dc61faaa69c61529a34d8442d54cf9126533647f8594a97f0664a5f54cb807602caa64c0610109531e323828ca98b1b6438154c38fe6164aa60c2750fa21f541d581ed292552fe13a9493297b1f741d554bb831a52e63b78394a96f18fc14354b58bda4d2aa59c7992963247c44754af86ba07cc0ad54ad9182241aa55c59528a2061aa54c2cb05a21a4c14554a790c2228aa52c4b91035528e1f99463030d52869a1835ca93f037c241549d8f0a1592a4dc66d0b95030e06180b900555246a48851ea93319cc360548f8972203410c8567291d525e3bf819d06160eb2a4ac0e5292709d41675491a7860eb2476c8ed108d523e9bb867301961b0c3608113022a1a2430f80e1082652362248472a9171e64a44c84f1279521e0c98773072952161828356a9070a3415f548181ca504a9bbc68d01ce4ddc08a845d10d5503ea078592a8ff058c0c3547d90820622a3dc681090151e627992daa8ef1db42ab5475a73a1962a39c443014951c60648114a8df05140d8546d8fc21472a35c0e5059d51a69ec81b2a8bf0394a2f5467a79e164aa32c5e50c51518e42188928aab063c3b684c50aa951862b384dea8bf1a3c167545d8d320b3aa2dc5e70c0218a2a23c4bb0b41) (q (ReplayFast.packedGroup 6 0x59c636e9430acdf04a4270566d880a4f92b32d6652cd709346dd56698f7a599e0e58578accb598c2e9840d11364d849a485850b121ca42a55663808236eab30c06108514d262e993491b7d597e2e9824d2b6d564e3f9879ca9d318c42ec94e8a87f15f4378892f287e1cd25f5d59317d5596e4048764acb353f430953b584b24ed2b2bc05b0461220607e80ae8d0b08c411986850e1e2202005c4d50016107ab27c5cf2c9e5956a6889f8ac57024c05755e78a9a561440487eaab8f066c2b255858a9a1c642a25359872e0c4a776c0931dd93cce2f9805708393bb6318843a84e718cc14e82729dd317d4aa64ee79c6227e2767c7252b093b2e049863126b210ea759c3e9046a0e0271bc23713f138c6432885a9c570f9c0e58e7c9c171564a1a4dff8082565a6e1c7fb07e637bc39a4db187ce571a1c1cdb71bd20e0c76983251c1d0e0e7058db71bd20e0c6e183251b6137ee3a993fc87070e0c6fd8dff09f63b3c7764dfb864a0c9c7678e36870738141c18dfb1c0a0c947594e05856657021c1ce05070637fc19e8eec9c0b0e0c19383251c6d0e0e2f0804107ce38146ff840f114621841c1828f05360f743dc8e309c0b3b2c19283e71e663ba21c1c5e1008236f41f489f9063208d411e8e0507061d447154ecb85360c942f080411b7a0fa420788a310c227e41988235047a3b2c1c187511dcd3b3e1f381cd1cfb1eec1ef4e0b9b6e37a473e8ecf064a382aaecd603120d50463db93938bd21c1273ecdb71bd239f29c7d5c11d753f4e6f48fbb863e3b4a7d6c17900f139f618f83371bfd39c631986589c8b17a4aec4e418ea61c026f7c895125936de6f48e451c8236dc6f783211c9936de6f48db71fa639047248e451ca639341918e7d2bce39ac7d68e531b7a0fa41c08385046a1ca43a8962b1ce217d4a088911114210227d6c04909d23eb2732c043272539066f48e531b6e0f9c7dd8e451fa639246db8e6507ce595c6f78e4101a20f7a720c03f1b6e595472088a1271d595e0e38154acab0ca473e4e4192360f9c14782b9056639dc72085d90c6603441ef87890cb14e3e3dc84111ced39969c78e6507ce07341ef87bb1cfa13ec6f795ed82524cca9c7c4e909de39acaf38e7c9fa736dcaf6938f07ce3f4aaf6d5ed1c894e3e722938f2bdb0c5c726538f9c8a1eec18e8e7c9f5b3994094938e9e671ee415c83dc9c43208c4514de99bd238846db83e707d20fac186952d061e00842e086df051a39047998fad1fa707341ef4fad9cfa394c6f783e70f123eec14782b91cee18ccb30891b0cb13cce73e8def06763932762d34d046138866f48e210bba394a710cde907ce0fa47448e7c9bd30bec6f485e10bbe584a6f4d6552cb2596c7108de92cb65964b2a8e21067a36c2710ce211d8a0cf4b2e8fd29d8b3b1419e80412bda36f47d6840f11462184b2e82371e6556d631986549e670f9c4fc8337051e3ccc7ddc1cd07b53eb627b84f11f5a1d3c7dd4ec5abda3b1427884fb2cba3eea762cec5067a0f9c1f483312cbd53a620789190ca93b161f4833d07065974020823529d227e414782912b823b12710c3e707d20c3caf68e212cba38dc27785c12cae37ec0208dbd046e0a44ada4de9acba37a2b30c8a12719597e7448f10ac67178cb19565d87ce0fa4744565bacb23734707965b2cba3aec15983371e2d59766de8237007a596c14789f910b24d9c10f82c70232116c79f565b9b7a0facae08ebb05220b1c630565987ce0fa4a96565787ce0facb084f0389de3c0ab2ac3e707d254b4b2a95ed07ce0fa4b2c8e212cae13bc7448e36acaf01041f383e907d60c3418780210b820a34b2b8dfaacb3595402095ed07ce0fa41f5833d061a0c3c01085c10dbe0a347628fbb09e2595ea7488f0acab0bec1f383e92a5a584cb29c33d1c1d594615789f8a73b4e7432a564f8be6593634f8612ac9717ccb2356499b9a0a6475d56478d52184aae6d5cd13f14d8e12589f8a6bf03e405748a788ee4d7c45393629af735ec01a802f1b9935ee6c7803b1af5591635082a90ca9590e2f98612ac8320bc9b5843a961b1b1408a86a901fa2c32b1fc8a7087558f61f483eb16ae0dac62e563b87ce0facb1a56398e9e1892b1bc09101263aecb048f3eac6b0b0c15d863f05195786af089f8ac671adc3125631915a2152b17c25b006a228c44d882d26c201e41b79410ac5b20b403c562bac5617542e98e52ac573d542f08e70ac530b7c60656278396054ab12d3610c21588e0b1957f26f34de40c156218bd21edc37e561f8ab2137ab0ec05700f1586e2e086fe815702440555619854627e2b0bc3271da5585642d93612ba5584e1f383e91ec23a24769561181360a32b07c091015d58369b08612ac172284480560987ce0faca66c64901460a3243fd4cd10fd581e40e88aaac0b209c4fc56038b06037c0ef560186da2a7aaffc8d710bd10662f98418abfb1a7c32a55fb8a1657e6030842cabef025c31b843cabeb024c05955f38b2e15129c9c061272557c623681ceabdf1b7437e55ed87ce0fa4af5c1330dd20c52af2c5970a99575e02694588ca7218c32955cd9d3202baae0c3e707d6575a756c36b18f53aa61f383eb296d38f625e81149b7b36f471e4ea5838e0f6a746c5cf27813a2636f830e9d0b02440594e83839205526fac02102ad36f6ae082352b9a) (ReplayFast.packedGroup 6 0x39ec65180dd14e6297c0b28f9299470a947408b0d1ca1297e52f8a7388d6395a52fc09301ba174c0b284651f561034342c0fd2a0905962e981650d09196605680dd0fce1f5c32586bf0cb259bc72f8a730d42297a539c6310b9e16142c582a92782246c41a962b01e603f42608f9694bf192c05385890b0e3a041548b0d0586326c65184c5194d196605682a91cbe03742e7966f0cb2297c325966f08be367252fc63101260fec3f387d70c961afc06e85cf0b1210347a796670d9e1a849e0891526d616b421e8a5f098a29ca32cc631012616142c388a3113a20dc32c4fb59f6a226a7ebc91526d63bb26cec0dd0b9e1f9c3eb8e630d7a4db47eb8d9d122a4dac7768477295b2e8c72d4f7d8b0a161c42f885d106a196643180b30cb206a43c485789b330374b378f8110be22847be8d99008a52b4a5a8f42a95b0ff4a0184e91f0f19447c34f7d90b64d8442f88a10b56173c129964d1efa117c4808f42a72317d402a824704612c8e58b8b23098a2c727ebc0930b9e4db4a6c88129b3b173c2c285891b3236846ce80930c621a7c9b6891512364dac41a8eed087a58ac24f8d59098a35927acc5d527212cf62ea89f8961b072c2c2858716791cae31f828a8d0b16142c387b70af206a405980931cbd183e36f941082cb540c20640ad9c3602b40b28e1f08ee387c05380dd0fce07ec3eb81e90b162c320b2c1651c2600ec06e85d3081a227443184651c6a18c4b22416588be0592267c915122e22949b0841f0a52183a0b2c0dd0fce1f5c2c58e1f08ee11ac71a86bd0d3e3452056ce1b01ba385c0b280ad1c26133c2358e34899f37e45d18d8100aa091c0178fd71c4a087c04983fb2cea173c31884cf1216593422f8e1e899f204426785ac815b386c0b28e171bf2087c04983fb01ba59d42e9803b081a22840568e350c62215436494311c4a132c39540ad8076174c20688a3106e16142c38f590af206a423280ad0d0a387a7acc5d30076103444d93612cea37e4a5686150e521edc71d872d286638a2395ce1b01ba00ec3508f5929d11a1607d868482cb385cb3b8e1301ba0594342cba31b01059601d85d31bf2087c04983fb2cea15ec12380550e56103471d8899113659c49a6936b10224d847128233087a059409086150c2658bc31a87f70d0959de5d18d81014e03743f381fb0fae07a42c3845f08d6387c0888e350d7a03ec34f8b22a95b08f46f9472b8ba20154123802f0126103444c88a311364d349b5882d26c208cc118843d087201dc30a86130e1e037c341863501f61caca568482aceb17d46fc566b80264d2a2d5c5f51d35002e2d585a90015599e2fa8e92ab0f17ac9a553ed8b12346a7e8c6511ea53f0631f867c9f6b4d843074f59855e37ca796c6df1e17049c1894e75a6723baa717c29d1d0a540c2084da79a5212746954b9b8a6a561a06ecfd11c5e3d642f68b9b1fa238bc7ac85ed01ba39d47e081790826369a73ace2f1eb23f4406e85850b1257242a38da70ea605dc7854e2f9fa216142c393ed2cee38bc73a8f2d0f76599a73ace751fa259c47da93ed09d23f042c285890a8e1d4c1958f0aacc7016c2fd841ca7db03742c285890a8a346c68f852b1f813f5e2c4858709c250c400d85bb27d93f467eb968d1c5e3f5c0aa81cb2d1d3e860e581549f17514c2c84de5916210425d6c06127d92e9e3a99432974716242c596609737572c7174b939abe0b8466a4b8f8b0e162c5c5c0a30c92112259ec7bb0af12cee36f83129283345c69c40dd81ba3f04328c5850b12151206ec6512cea1f8c29087d712821d94b358b3d0ca22cec06e4b3d8b0a161c5d1852317252cee1b086ed0b0a1314b318b948ca314843eb87e32d2a1d7471789412cde3ed206ecb3d0fce1f5c2c58ba71c5e03742bb865109361af45c58b8f02962cea5c7c585170612745c24b8b8b0a162c5ca8b8b093a2e5a328cba71c5e2cf47e88fa1089a119c22f8f8b1bca3d6431880370bb259dc20788a3113a20dc43193730ca20bbcb4140dd974e38bc59e8b9b01ba59dc7d0845f1eb103762c28bad0b162e3c3f387d70936127435e8bb081b7036c06e8810974f59ac2c3966f1f6a5a5c5d384c517352506b3585850b12161c2a38fc112825a4a59ecb3d2d225a5e2bb8154967b2cf471756959fae59ac3eb85850fc63f043ae84f92d272e642948b94967b11ac2388f591bca5a442bb87bd2cee3cb40d58b3cad2311947d0847103f616140f4858b171e2eb424f8115155d5a3e79683391ce95a3619e8e74ad1716242c3966cad130e5c1ed568786be0e12b42c04d02ad5a0e154962aad0319bc35f567f8a7259f6473889aacf712f4362567789f613c47eb9675ace23ed2b39c4112a0658aab35c58916fd599607984c0acc7084c400876d078a56fc9a4d4b10f2d370601780f90542581403e48f19bca174cb328de12ce64d24b3596772cc6103c45188611b7627e4147889b26c237942f48dbf11e20a7c2fa8dc11b96184c31f87b92ce959e61638230acef13a4b378ddaacd759ac6f25349acca37846f28ded09ea1cb42e9966b269224444509663081d59ce6da96731bda0cf46dd56739b6a3794b328de109ee59cc394803f0ba6103c44d93612cd64d22b3ac69d0cf959ce6da96731b964ffc36f8dc5064a36eab39cdb5066e36eab37c5890b0e59bab32d6651bc9)))) (q (q (ReplayFast.packedGroup 6 0x26464c889930b952a5e102820f04162a5a6dfc7292ae91dc629487709acf15f42c08d6697432e845d58ba10a4e359a6a3c6910b95300e3ee886a97ef0364250868109052e3e04d828a969f200c3ae4b49843212fc08a4a2d842a4fa2515c4ed09f213dc7b296711e9d23c65fb849d1805236625e86c28fbf081c0d847718ff255fa399c33d0652391a369c5032ba113f677283251cdd133668d852b1a3d131e36f86fe82830abcb2740db81b6391c19b8ed081b70c941908e5080b3351c6ac849f162d002e304800b1d4601640028b231b7e38fc02480db1d620c9c19c8e871d1e049c9d940db83ee1f8c5d38f8f1d1501660058ea300b23ac471f8331174e3a2a02cc33d1c7d002e12d860900163a4c02c8141098e361c0bc8b7c80b316242c58005164636fcb3784571d423a6c2818d0f08ee118c74f400b84b63e1c30485d309fa01640028b231b7e38fc10e800b2cde3a82005c3f90b12140c2748a2d145e103c44c88a5119e002c20f85ad00a21b3c36b8eb10fbe3a1a02cc4fd0ba6096c1fc8f870b0a16242bd858b0282103c44c88a3113e2294467883b11d223c42668ea10a0613542698a2b1a1e34a420f86d30ee2036c02c88d9029e14f4399818f040e077c410890711ee11ec2c944cd8b12161c20293e52ce21332478c5890b0e047c08e8ea12cda3a1a46cc25b0b12182468d85210fae16143f1850328163a84b38875c89fb010471f44cd9d0e0ca475844c7808e050429087d70fc61824a5a875d1a463ac43968ea2886b09d4a0c4141828210d42639671066e0cc42668f4f1df213b45d38f52899b59c427b84f11f623c946fd8f04898f10d40a084c7067a3d92263c435028204dc2c4858709f650e420293e5064a3bba21ac141086a395c27d8e80886b10d4b388e68886b050427884ed1fa105060a085b30bda50c421a8e8109e639a221ac25b028216cca1885ed0bd611b4229845f086a13cc75841418826050221ac5d51bb63e047cb8fb908ee3f5c9df414184b616242c3846d099a05046d084ed0ca2368a0a0c1371fba114c20381411cd213b43288e6e8283015c1fc8f87043a175412981492c3a5094412882d0e5222944898f33083e184c292870d0fee0cf419b833102821cd4408892b11b213f426385ad086a3e4c9fe8f1e899b59ac2704431915a217a12dce3f04b63ac474b8d871f0e18242188eab064e0cf44788e86886300cc2ea93b50546244c4308f5884b718242188e971b0e094c12d8db50c121f9c3eb86bf04c63aac3508c4c88630cc47458ba71d2e361c1298fa51d420ff42ea821d1f0e16142c485870b161824751817904c637045a78b4916a22d346df8529099a185448585ad0c5e10c45c74fa58b12161c304840527ca3a1cb37832516452e3e5c78e9a84b717543048b232cde3a8412d8eb109d61944751425b8c122c8cb378ea1000a36fc0248e971b0e3e1ca5a8e9309d236d47518eab174e3a2c233825b1d3d3e76007934a9d2f2e8c74b4f878be617d42f88f869f1f0c641ae93391d0d3e1e74b85890b16109a7bed34d10493db611e82531b0d23c659181271e922c8c00288f12d0a37427a4c1272bb93cb604d828894e711c40028a728fbf01243ef81f1024e3cb4015809b27660eaa72fce5f06320cac7684e5f9de60c7c7664db5964617a40028db508e2572c6e84db5800a11c44784d9d91e23742591c00501ba36d4b3a8df30baa2c8c71a846f1c260104206889b26c211a470f8d998baa0934b234ca3808210325c7c5870b1602742244b239be600146da80dd164611b47094b238baa010420688a310c20934b0c425b84b62404a7e964c94e723c42358dd0926f03440aa48a786e622060c18007a8c60fca002c005171e001c4408455126e229c72149378076395a453c44f1cc6115406e8e572a2a228c41b80fd052a583a440c881000e001406e8b8f1c8618cc14e85cf08a6395c01d840d113a218c22695fd1cc522060038e7a8d0b00840ac45ab80aa24da21ec8a3106e583a056c66f07c9001e01c80dd0baa00142c3858b0542132c42f88351142001c31e844f08aa1124206808f11023d22003c0dd0996217443182a10baa00145c780071bfa38d431993c0800f1f9c3eb86bf01ba59bc22984cb10be228401c85d5089a10340038f4e800b037405680050baa00e421e82a10996217c41a88a10b563e3c04980af01fa3e9422f840d1ebd18460d480b28b5703742ea80390542132c42d9361049a1a8434285ab1b323e4c308872d1f0d1a1631880931ef919662c285872cd110f6235803901ba1754b3784cb10be2284651840d087a3d3a267c12702a1132e01c85d505424eba0b2d4d313f100160568165007629cc002443d88ca001e05381fb03d23d2408a86a90cb1001606e87e70fae1afc328802f007659bc73d80051f023d3c6d08ba308be3db44538f96800b029c0fd81e9000a133c22f81150d0a3e72002c5cf0076001c00180050b123d0cb3386310d420aa49e0891526d616b421e84cd0996354a267c5cf005e00042c285891cbe361431886a105522e8c9e08e5b0be6140c2678d648d0b1a7c32cc0fd0b12161c59141658cb239ec05685850b0e059415296691ca10596056846b02ca395c06e85d12cde39a472f84ef0126119420786851cc5329e23b966299471f5c3f38a5f88ca1b120b2c0ad0cb2) (ReplayFast.packedGroup 6 0x454c2fc823504ba3fd402a82eb0c9b00d48aa45f985da17e41728c5a8bf30bb48a9821f0552179c8cc83f71c9e173433f864d0f1a1e2c1729623177a08141f98893111a213448281b70d9617e4439938c8f9f0184a0d47118bce46641b09673046a09743109153191e324c352919f0d463fd402a80351c9e16c42d7867f0f165a4c1708ad508ce11342589051233a1a6cb1580e5105e043c9a681ff045a08c41f987110f9d2b5656d86f115a95a4e07c846720a159ceb398cb12d070bcc60e56738bce0d843c6967318320bc416d8ad918d20394b41849b097632a4997821328cd5a0e8cc968302260454034821504322d845e58ca929b6326ab41c5cd014e116c064919d179618c4102865507e6246c44988a1109a4e340db56738bce4664b34c6a5233e0bdc37b8467089a41448ce803b2ce5599e17b82f31579455603b8c59a7c6240256ec2150192043a490c72f234a2b744909195065e477256ec5e523b124868d283c123ba1f743ea87bf2d261cbc8d287dd0faa1efc49091dd23b209742d987e90fce0b8417b8add18b20b245689667078a0f0c19d8323179e432c8aa9182accf1f743ea87bf190531662d885af0d360a245658c6d01ce026c1e5810f042a2efa56ecadd2ad231645df83cb18d92b7656e944918da0edc62f544981ca0b2a56ecadd076e2b3a8aac199042a4cfc1a981fc98b30eac0f682ca924346941e087dd0faa1efc8d29663234a23f617983c518391ab647e89210d591cbe2d8860922aa5a8cb3482a7052e1cbc2f6919922ae461c8b3809b04ae0a24162915304c2512417596672d06467c0848ff48e5f5a8c8aa9669054e1a8430487d50fc21d7c8d391870e5e095c1308c58ad570dd41b98baeacd31a8430496ab2d62461cb59826700d259a2b59d6b11832090c8a856b186e62d82b57cad92d5b0b7c63456ab8d421f5430487dd0fc21efc3af8cb1195e5a9cb54c3ed0f22465ab53c6f306ea49dab52c2ed18b15a8e8aa91a507da4652b50c3c51925320e1e283b119055a7e0728215022d5a760f081ed021d5a0e01a8f7d80aa4e447be8076a38b08540e751558b6217348aa86a9238a08d4b41969922ae0a9c14b916701360a24162915326d25a6e2369198ad331aa46475683846a1aa42d885cd234a5a0c149915722e2026c14482c522be4da4b4bc46d23615a56030842aa6d317d49b4569399361bdc65856838d525a3c8d251c5a2aa1aa43ee87d5238a599c1538c1904860964b4185ed0f7e32c43c89160ad070a9c35483610c125a4ab33c6a90b621734b339157052e459c04d9153051217d412182c52d0646649b4c613121624449a688a126d21032b41c46d22ad599e3548c192c5f090c8a951c58d5246948e2915722be090cb1183cd1779471660c824322bd4556b17966722aa5a0c8e286a12d1d5a4e2f79669acc61bec2bb85712cd15a4601d9659acb21032b47d6630aee0f0c5e551c588ce08d430485cd20ba113422f91c52362024c01d915f04c617d443691bb00b6103444c88a311364d3441b93611d3e5944057568d89621a6a244c4891f015a0e8d296778d42323ab3ac5f50c2545568aa966788ce455e8ab82a7054a41728abd05105524692436c48910d945563ee87d508ce599c60882432092457cb3a87890f7e17b4226915522ae00ec3188944aceb1a842e68cb10f2245842f6844d22aa455c3188e8d12362284aea5669993632bc5e58ca90ff259a2b35c215021d599e8d291530d42090c60c562fac5e467cb3382a72395599e1b086090fba1f548e586a12cce1efc37d85770ae2326c6578263179632a43fc80692cd3536c5b05667a3961a848cf9663878a32c2b28c2e30c25593e3c88cb0ac9b0284144562fac5e591e8e582a7233d58beb22962f183159161219158ac5f1a848e5562381925122745c0331d1553fe2e994feac3314b4b1155fda81a0b42a6ec20d29b9559e3ee95669fcf171c7f349458bb225129dfc5db277d050601c8140abab00ec20653c18fde4f029dac5cf276956de12695d4ab1f1784adb5589ab1e5622a94c7f32a514dde25e937690930eec42455cb89ea50fa7cbc5fd1f2d2e86a218ba0ab6700e4b2855af8076103a9b9c5d926e54db62e7936caaef14d4abb54bf87a652fa497c57d125d328e2f08ca2a9fb0a74a7e557582de0d72516c4b114593d660198f589dd3091c774555d8e3a56baa71c3d529c5530e10394c2a8070fdca01492587ee249208cc22102314cbe400932ea78f0adcaae4ea781ce4f1a005c00b1d4d54ae0f081ed0229488e14f82912445545616a82db1389540e80d824904ae3feaa7ec0910c6609c2a5ac4f7081d50fe2ee840e928f026c159805d128e50e6a548284a863110c0758492a84b01140ab53e98e4a54aa9f2c5fd0bfe1faa40cc21d103220cc0a580b2a78314bca1f53af8e1e0d3a45fc593117e120a875c7e10fba1baca204fd780ca10a27e8c01b02da56ca7d2c64108913e5e31c85e30b953e3e12e808a9f03180c2154f3380c607f278fcd3b1a4a14c45c44ea39d463aae07f80fd1fc93a8e81780f921493a8610a80e303f93a7e2fa82309d373a6c192833d24c53a6e89d832721d93a5e74b8327064a44aa74bd0eb067a4972749ce9324d60cf48784e93864e0c948a64e8b847658140394e878dc60c4a6e0c58b01ce07f24c9c20b0305)) (q (ReplayFast.packedGroup 6 0x5c2614b9164ae0f06743835705839a0f92a9acb770b6a16c4a9a950c928f16d42d887e90fce46548cb829722ca2e3c4a38397279a5c0e8ba8329217521ce12b8872ae034d3474f56ff8ff6528ab00d6ff06ee5802b7fcaf506ca2ab2b76d58d232933ee67d96df86ee0d9c5ba4cfb99f60d945d756d1a39a0cd486156a5a2f6097cb79558985da5b42953c2ed05aa0dd466f5299a54e4a6435092969fe3095411f8ff0a6a30b94b52505dadbe41728bdd35122f61a9c12e96fcaa6b54d45c753cfa79e04528bdc6a726a25bcc8bd90492b125b9c03f82350b9a5bb4b7f54a38416528ab7fc5f52da6184c16a869912163e049a690552df3016c74f56f7865242da8bdc5f926a25b9c08489210202041cb79808100d21a9cb6983610b6a1fa43f387d52a7251240fe809b02ba4d148bd85a1237b2e1469596e10a5634da8bdcdfb08da17ba860d1bd21820ca48bd56e1875e2e141058187108222449f9932f1a7e15c469b41bd813206f2a07d40f236154de9cb8043037a4e5c3f487e700860714a9b540f8552414a8ddc20d281d415682a82a9237541268af82a920915b565a98c4d0a62314a563cac705ca5b829a8c6a726a25b4e17696d2a6a317e435396e72df24d44b7e862106c2126c1d782ed2daa5bc625d8d36adab5b54b5f5351adfa18842d887e126a2044a174cd3d170a34dc29a96f685b35bc416c82e918455bf617696eeadf734ac69b852b17095be613196f2adab5b545c256f7a38634dab7ac1a507595bce35382e52dda3102b78c2e505aa30aa7fdcff104863feab77c2e518815bb617686a6add73fe4120915aadd32e14b6bd6d71a795b9e35396e705da2c12b73c2eb0d4d5b968ea829722dd5b8e8e986a123a941768b8829520b95b861778ac0ad1f03a4b4756df85520a5c82556cf85da5b3ab6ec3f31bde1ce2b6dc0550c995b6637a81490a66452267bc16302c233dab6bc5350a663562b49c70f278154e60f69693059554d6a9a81f32a7154d63f487e70fc207f4a9a835eadab14d469e533daaee4cf2b69c2d5198d56464009590ad9b0834b6656d185d60b5457456cd8a6a1c3c0b087f92d995b3e1758b04958f0bac1728ac6ad9b165447d96cb908221f449396ca9efb00c47be56cba75e060c1948734a2731a849705137a27244da6dfcdbf1ab5452e98c86a1263544e635486a5229544de89c86a1226d5b2610a80c910655b1e0a486f506895b1629a8ca8ad87474c121915aad6f1d4c2f756b380be0d7ab58c39706bd51f63fc820d0a6a1652353cc8f0bf21a9cb5883af0b661f84b54862128fa5acc63d950d06ba0d641cb816b062551f6a3e8b5a98f70dd41b18c7aad635b0cb5856b3ad6e0ddcb5956c386e62d6ab60c397171d5ae629a852d194132965b18cab0a5632920dec1bd01a54d3e9a78230ac9f21a445693bca373050c5e2492192421a94b5c4921a3b21aa48e546a78d4e17e4b5d96a904ba18843f082e118c2593c49046a78bf25aec1b083af2d825aa435391d922ba1a948e4810920b61a948e4886d237217ec02d86a3046a01a42e687d50fc22d6c170820b04620fcc4348891115a228442093bd02c624d40c38c910a4257543ae85ed235d1a9e2fc96c12d520d841d785cd0d421aa48af91cb10da46ec02d85f50d4e08d40348b5b05c2082c74f83f310d24d3444888ad121621049de86150a5a51fab60c2632d515afe1099160ad7b1a6447e56bb85ee2b42b5cc6a123915ade1708b56ad6b0df4648547d8bce179411a919523121a948c7825f10da45448c585fb00b65ad4162947d046208a443488ad192214b49de56b58b6216bc34d84b10e5d51f62908069232a1a8c8cb82c5046221a4450820b07e622449c6947cad670b8463556b1a32a1a848c956a985e6304220fc899114a107aa84c2190b6216bc9ea9508ad470864a235693873a0284a5456638416598ab47c09b05955a2610a82191791514ea298594ad0705240c1567385c20bcc60656698306075c0d656638a6a4582b27c5b10fc2119c9a848339066588e0f9810eaa13045c9e7c0e70d354d460729449022e2e3c1cb81e32d0d470e89e93cf265d458640094cf265d455602b864c9fff165c2604e4f85ee2b6a64fcc9f0de6327256ac02101a52486a2480e5021e0e140f182152d120d7a47ec2e118c11cbe17082f715951c4606483e489cf04c427345f98e5e24842fc8711054e468c8c382ed11fa1884b5548fd854e454c11f8c408e231f5439789210bf21f7438888fd07da464c2f287bf2c9e465a47ec7d50fba468c2f287bf196223f460c86212d4e32ba47ec371230d1c463ea85f90fba1c4447e85e50f7e324c2f296a891fb1c442fc83ed232521ce11f915c8e231f542fc87dd2346461c2f287bf10e65a0c310871090e7179c8cc85e52cd2469a388c375196517e62fc85e523460a9c38885e52d1e468a433c8352c551c4638885f8906716c42d787e92d3a043c6e080e50d351e3641988668e2317948d182a70bca1a948e485ed235e173417b8467089a416ca8491c28d971d4c2a645f98bf20a9c64787dd0faa1efc2fc86cb0f221c423c5c70f0e711c4615387dd0faa02d63df8c92816302d400180b08d971b2c8ed825d1ffe458402a9351046a173417b864c8d970a9cb3182a711f917e63ee87d50f7e0d842e691a3234e179c8cc871122ae) (q (ReplayFast.packedGroup 6 0x2d41758d6b2e225bbcb7680b50b6216bc34d93cf2b115c462f185e90fc21f543ae85210ebe0d841bf80691a6e33bc40083c102c2528a6b5d6ed05d60b5406080b51ad6331cb6b96efadde2c1285ac5331a4135aeb7682eb01822c1405a971101ca5a24b8886992dda030463480690fc21534b8e90b51ae2345c6b5880102c65aaca5550b58fc231a406096ed2e221a642a6971d01ca01a43fd837d289234ac85a816329460a7c1529058ae3b16bcb4a80810b6e16d428e815d268a34f403487fb06fa528c14f82a52d1e4162b88d6ed05aa030466356f1842a3702b76c0c1191d4e8e9d18186ad530f2c8e140c185da0304b5446ad893a083435640c1adda030405a85b10b5e4f3c34d96ef81ca5a22b70c16d09c95a26238964ea79f086407384b508e20452060c2ed018141261b0826081835aec05a971708ca02d42f485e318d201a43ff807f0fd21f543f090490ebe1d741b0852111fa0394a2493cf16be001cb448bc9022a03042a253cf8ffe4f3aa84c161295541266488c69016a412433a8c8d040a2d6c64985352d6a0f2c8b0504991fa3234072808100d216dc2da8b5b178a55ec10a8c6f022a5a3c8244c69aa1231a4b779509191d40c68188259049a3fdab39c077102b207c40a5031a392092c818550998d25bf4b54546787825afaa31c80128ce4cba4c9d46313254f363868508a37b08341a850c98ffa1652860ce9321913a5e74b90c0818316dc2da80c0a1670f0c5e04c69816a178c131487f87865afa1a8c3510a6a21fa60ccc1905b259cc16d8c68a1435b4c832c8fd191d089e5ab82e116c102d611380b51aa70bb45c24ad985da0b545b645f9aa7207f2174c52b1aa5089e2db92892e22039434c82c515b20d84b8e85f9016a0a84151829f044e08d42e685af05d20974b4a9449216a419485090b2a16b020403485b70b6a16c43f487dd0fce1f54084810701362e3c383819d03fa05749a2812b07525b848de85210b410ba6131862106c20ba424d8d3d2cc65bc2174c62106c254241744ad98b6e4a242fc80b505420a4415182272e2209842f28ad920fe0ccc85a4ad984be51242f2807f01ca16dc2da85b10fd21f743f381072d1e2e3c9e68707033a07f40958ad8ae3b0bb405a5711ada602d256ccad907515c3e06293428d5b1ff43568594ad9314c429a8c9caa2f165447d88f710fa22f4241970f19294deea8b8182816b02d464749358fea528a003c20b02860f0c0038184917f04bc0fe40b5816a16dc94482270bf222fc17087ff18c21a64a248c85126a323424e93ce926b51249bd86990b5e5a543f08c91070a2d6c105836100d224d4644852d02c6528c19c83372c314f3e2d786992d2a2d6c1b080690fc24f3c648837f18de0584a5595378a62321a9e7cb5b06c201a4ab8957b02c631bc49a8c88a6f712ec9bd5331a662223a9bdc2190faa16849e7846d2a6d3b9e387816126f524d62db85b51d9e05cc1af8133273609fc38348bf8b6e089c45f862104c122fe2db822704c216dc9448227016a01a411a85f90b9a16bc3f086090bce2d6c64896b504160b843ff893518c2322434c97132d2a32146378833191a12ec77386a52e2120ce24e957a816b323c2db928901e6089c11a85f9016a126cb8e83612d9220cc0ff821504322d6c5e28c8d05c21ffc6308699117e536c64348bf8b9a321433f803313f2217c415807700a6015c45f571d8b6e097c113571b8786470ab8cc2e118cd02d62db9289044e5424b8b80b504bd5c5e64696bd893a5af464257158bf61082b7cc1a5033a1392b64c2272512119c05ac2630c421794a8483610fba1f546468c912d922f145ad9663075e0f2c05a56c1ab125b02850d0a12c875be49a6890b2c855c4e0b9835cae235784941570f86a231c2762cec510b15c36a1296f380360212b76d6cf2d752b4e17b8ad2abc30104af046538ca621729b2c6330caa245448e936710c24d944fc5289ad9e5b02773d27d251201047735289a3de4a24b2bc5fb2cad5b9e18883a8ad835aec64756b985ee2b32652d6b919495ade8a2832524c95a96102968d87964fcab33c8ef111d306616c96731831593e10c84bb0229560601c95452c1d02c601c80b12a8b3a644fc55378eb65adaa9ac18f2a3654fa113d17b0bf2089c9ecd17b05da310299dc14302fd48f62b88cb0a2f73044870c2f3191d41562b883e483a31d6c31541b5836a07440db50498fce4d0cab594a883131cec4958843030b06240e98184958f080ca618ac711f623e407c884127ae55125d5c1d703612b6656c833d064a48f4b60926c95b3453c8708327171e0e5c8794ac7a9864f640db4947958e599c60c82f115b121263f9884890db10ac07682ca8d4f000420645f9ade65a948bd86a70b6216bc2fc96e700fe251cb4686a72d4a17e48bd96f32dce01fc4a384bb0d4e45ecb5296f30bf25b9c03f82612092251c436905500b608d42fd82c5046221a445685e526761884b768bab2779251e82482610bca4cec31085e72dda417411a85b10b5e4f3c10c8bab128e0b1434c842b20aa502e2fd805b2c9e08c25d5c5010a9642bc398940b2b022eaa9e7c5b10b5e4a9e9fa93ce928f0a2405184728bf35bccb52917b0d4e17e402195370202041cb8685e50c42251c95395392a695c36b79917b04c15c2e677836b170954de2fc95372d49) (ReplayFast.packedGroup 6 0x564c47d85350ff2273c4e68c5d288246f44ab940a9d27014c56b8e932d92014c47e96ad0d1a318c24f80b52cc65ccc1d7917aae67014cb3182df2ad30ec462f517b8d121f740cc95690752088c144830722f53a4e02988fd2d5a1a3429a87f907863a4ab64c2df177d59ce034817ea2f70094a204e939d26127c64249eb93d62d8cb648caa93d75ce44f58c9889031fbc103917a812b22f406f949f0902208402b80952ce55c5e2e1869a91fb014c47e5701831a0ee49fc56cd841a14c40a48f8aa8a351442c856bd83d60eb2b5dc21501ce03242588114ad73050c9d456a3841a4f02b0cc2e118b955fe31c867caa6f08941ac54478c863cb28bdc3cf22f54ea6100859111f623e442093d717572eac0c1517b8de64506b998590921324cc3cb45558b0215543b688ef121144962b98154a19317f43124f7d85c22efa756c03327523d62727c2e118c9351e34a8d46994b1fbc37887349307224443c834280a7014c3478c8e910305cc4408ece80a7014c3ea89830a425a8cb5d4c95a28213a4892498396b6014cb5d82190faa260ca234993992631bc0b089929307014c4c18541191215c40b18c9313270dcc4c94c75a28e1a848a24983816a45ec02996bb18ea0864b9b80e50faa12ecb2785a127aa02ec4c18c7198e2152263ac68f0d2e02d48bd80532d76189410c973701ca1f5425d96892c9e15cc2d093d5017603142a48c710052268c4ef8153028a44da638c6990fc250347e88706971f32445ad8533190d1b3610586cc95a71bccb0c4957924e5cec376957e91bb052437a937891031ba41af487f86c621fa419c26302e65a541af97511d9d1e2e36e87608e730dfcb89405380a63232366c14307862202283c71302c21f743f0883d108221ec46e8891069e141cab682fb098632b437c86ea88ff0d7ca248307171d014e5ad953700a505c628d851702e210aa029c05308fe0dccb8b820d0ffa31bc0b094530292321a306c4050802145a23fd17b0d261a5c05a87e106fe0d64b89822513b65af464483730b960c1c63f852b07625afa029c7fd0d325d4c31a847f194a014c354849d192a31c43c5892b11fe44f2029c47f194a5d4cabe8635041a1ff4a29860d08fe329410690c911f6249cba9957d0ffa18d4a55917b046a1a64162867f0d9a03cc02988252d7e4d3439c91bd27221e2a39cc20d2e8a31d2366c6352d9a5ae223fd75308fe45ec3478697016a31bcb5e8625192255ec03482648c6b0df4756460d8292327223fc5012ea608343fe917b046a1a64162867f06c211fc0798c6f2d7a32440b091bd2af61c3c29a959328a6015447d8031124e01dc39c97011049182e7be878a88ff08343fe857d1c9e2b4cb5c870f106614d424e8161219246f4a2988fb11ee087ca0580550062249c45e890517ee11fc03b878b0e6a1b3431a8957104a183430585acaea708343fe86930d2e02d43f089db13ae5ad4b5e8c912cc6172cba9974519115d4e0b9835f060e0ec463f5751844a101437485caae9f0c3437555178a563222029cca5041a55f4a559453006201dc029805700aa545aba6cc8d093a32124f5d7392d922d724f4c9e913d6172aba5c04301115cee38981690fba1f84470887d2e755d2619d91d6ae8f0ca48bf5745ab2623ec493853502c655fc19d9452a2f71a3c8bd5743a54209348c857418dba1d720c4c14903115cde1119448ad875cdcb6141898dea0622b9fd1b916ba052c59a573da68a1472b9bc24d2e6d5cee283952109860bec37557398a6614bc5af5737846e482239dc6dd0e051cde39d87c30e6d540ea818255203531ae16a973495b72b6c16f8c6aaddb318416f8ad095af5bb456b573585d62b8264fc6f5193d5cce47d88f9124e247c39a87c728295cc61d791c2adc31474b708516ae5f027c1444c6d897a1b02616cc6d05aa0b946164c6d98da0b6c60e56e582922ee291cd2392dc95cae66196d919915c763cb9645a91206c2442c1632945214e442885295970b541728c28816b5914b8e80b515965cac05a572d8ede0e42b95c68f2e455ca61e4837d27e5560e493891f2b05598e1be9662ab071bccac1572785ca0b545a2572590fa0d3ab91c2e505aa308a91cc291054648e24c9cc870292264cab64acb8c3e2b2ab90c3c523855c7e16d8c66a00f093411b9006a6631fbcab683c50de64cc2b8ed71d016a187cb228acaae3b02d434797119822481616d8c60a2bb45749025645ae2212f405a5205a39208dc902515d849a5912837c2590482092c8ae42e78c3e0b9a82ed06f20b954a610693c10de21f1ca945711ae2202d4568868f05aa2b820dac14503695c4605a868f05d65c42631c2df18c55c4616f8c60addf0b7c5ab56ed85be319a9bcd3790e6958a61cb8286ab2714d43fc8594959719ac36042e78cd60b7625c86c085af0b5c16e82e505b62b2a16ec2d7157a0b5455f42d785ae0b9c16e42d7ac520b5c61142dd85ba3182ac4c1690a0d5376b4794a8a183050c0a48bfc9efb3df4a294e93841a165447c93d70286514ca6e81d701f206b26b5ce93218235ac8ed4e9b9d364734861832922f9560e3ca87c70e6951c648f9592a3034604827829120cd4606150829522c935ae194833d2301210e0b087f72af6560c354884312561e2a060c21528e102d605a80c118d35bf464740b581822e14b7680c118d2))))) (q (q (q (ReplayFast.packedGroup 6 0x53ac0d654ed840a0f0ca7696b897cf0f0c1d88be6aaef16f4b8b554baa960b845eec3c3078a2f72aa5c3c3078a302aa94d6bf1ae153de6b882e119b54ee61708cc48bf30f0c4d742c98fd21f9c16485f886a31fa43f383512e5e4ee2a0ec06308554d46321828897230bf4a9042d385a633124dec5291721057e02989bd02be0b545b3448189022ce29a4c1e129ed488e69186f71a8145060148027292e510285ad5771a714116345868d02265a543f094411fa2273cacd81e302293a4e0b9975106bd3336911919f052645b2645c53518b52f560f683ac937b014c16a89bc90970dbc42549bd937a057c6458cc697a705143f98531275126f60af8cc9137a057c5e9857717a12f4e4de857102be3314029853506fa0f1c8e149bd82be26f46644a9383c63a4a4dec9bd02be014c54985730ace2f745e98bd50fde082c1e497290de21db49a44a9382be33345498cca999b057c6624a9382be014c1be83c92a52330a4ded04502be014c85a91412b4614842b38a9319aa1fec1be89bc952708043f783d120923334b94818f1126223c426891f152606ca8a0ccdd199f333c824c37d209142d60af8ccb00a608043fc85350b22240c44a9728a08b057c82248fd91fa20f2822c05305aa4112824c53321654116b9a8052a00714cc57e4ca189b243aa638c14304021fbc3798bc298b714cc68f4aab8a6a083437987f922812a4e154953e933314d424043518c860a1a0afc053016a1a3c1a8815f19162ea417582e515562d4c347899918e1057e0af8571194126f61e3860b828a2a6a0afc68f00a602d4650860b137a057c6389350937b02d434780531916328430582e506fa42d462d868f0ae631c44de8a6321662a4a62dc37d18b631348598573177931c610c973701ca1f5425d964f01764f5463885a091bb058c386853306ee2372650cc8b06a21a3c69b484b8fde212a5bdc2a305424112425c2010a6605143788bc290671db4a0e435186a21a3c6458b8488ff12745bd435186a21a3c6458d3c86a3014c64583510d1e212c677435199420d44645860b0a6a02d434790c900a609841b097370d1e1a4c34b86990fc228eca0683c108fe20cc0348d2b02c65bfa1a8c0b50d1e43246509049194208d424d8c8b0c1603cc34782c520060d4467750039942163434786990c1614d405a90c90d261a5c02987e104c620cc084854b08ca42ba650c68f2dfa014a645c2ed00a5182e34796cf00a50d46106959311f6249c29a87f902c20d44305957a98c30a5c8b34993ab1a562a4abc7dd0faa11c43df447f81ca045c08981e308fd212e1b78535041a1fe428383c111224cba283c1610e1e5b2a0afc2ed151d025611182252a95014e05a815f12ae400c31180532e2209845ad80950a42568c64640958c460d841bf971b012a321c28395a30ea6082c4c98c6f191215d42b4973b178a322c42589d5878618b2283d57d18ee328410581490a0e060a04ac68b0d1a32343ea87e10a825d040b84053816a014c0af895720065c445ad86890d1a1a2c4ea858d0c461f843ea87650a8a3184643852106e60252630c7e12aea4e940b98f812ea2147a4eacc8713aa27662988b5a93ab2d6c1b0837f190e0256311809509361b04b90866f1925025640080f3046a1a3433f820d190a31844ec89d518de058404a571b8d161a24b77571180a65bb2b77c9db13ae172ab66d1c7046e480a801c0532e21051e3f996cc8277400c1259158812b14c42be859528a652ac47b813b028e0252b64c5fd0c4d5b1e00e842aad7308141e183f2aab3317416f8acca913084424f8594a47b092c80251b9840a0f2c9f98def1949057e5ad815f192123f60c7882082bf057c2b988fc993f16ec2e0869a9757050c1e18a9b84022a6a47ec15f0ae223f254dcbab07e523f60af88fd0d161a2402980b50fba0dd41f2815523721c0464f91192212320c1c29559078a2a6a47ec8fd17960df464d8533247a42ce0a2820b07964fcc5d5c891112621044268baa9f17063c3b681b129125052756cf810a3d2f0e0b0870f26f1057e5ad815f192118d60f1851a82bf18d40af8bc30aee2f225e1c37d0ff6082c1e183f3112621344f58c990d9a075c9fc415f8c6a15dc0af495791fa323a0afc95706ea2f0c3fc8535041a014c8dc815f216605847c54bc386ea14d447e8053016a5ae47568bc3075e1a243ee955915ae0f0c4d14ead8a6a470a56bc7dd0fc25104111822515ad2f0e1e183b11785057e8dc8535041a03ccb31932f09362244449884110f2249c4268183030a075c0af80690226029c0d68bbf178e0b6c37a96c71d5a1cdab5cd71b179518d631a8c8cac9b1bfc4bb5559860e32c61d3964d075118d665886350a6a0e143808c9f2ab145ee0d08288996323f4658895700a602d48bd55598a9a4a928bdc7dd0d125ae410a8c9f0e020dd4345853522f60ebc1ee81992d7a2a6cb318307093655641d656bdaa52321a8bdd17b1906153496556b9993e1c0429a8155237215348a44cb19962326c1be83c52a515ab63f996b8a37b07cc08b4e9383e60452631c7dd0fc20c1c56bd6bd06bd2a6e4f689ef0b95273e2a6851c939b12f4089495795a2014c56d89cd15ae083416b823511fa02d433f96ad0d1a318c06c849f2b2623dc45e8483139e18d416f8956939f0dd40298e93139b5bbc54d4957841a) (ReplayFast.packedGroup 6 0x2e842a5828f1a2e2a3c81ac04b269538c65d0854b06e64a526b8d0a5263640bc8e392fb240600bc2ed85fb13f238c4aa64d1797422c1c5598aff1606058c3fc83770d992ebe66282df16052a3e81a80ff2ec1273e1ef8c63070912065d0815f090219ec547448189020ebc5d093b9139e470a240c481175e2e842a5914b04662c14678c2df198d2ebe5d087dd0faa5dc43df8a8fa772273caa591c28903057c54797170cf6099c1b08480951f273c547849b174212043dd9766951f119ca80815e939f5e7cb55484395260d7a119c84302be523cb94884302be1f8411984bd01965264549825d06b908ce5bb8a8f2e5201fc421868d1f0203cc11a815f051e2e1c33984bd0196526454982c30c120974baa89cf075e2e84951907d232247c494680390bb602c402d85fb13f221649a682330e1e0814b6e4a8f9086057c3398b77175e5ca4421815f051e032c54783ff191631b403f868d1f0208d4359825d15265d549944a8f82be5ca44218baf019631b43fd974501021acc30f8a8f208a33aa5d7d7291086057c5bb80cb175e100c1ff8c09897a11ca5d7c0cb19e234e40b0880118da2a3eba2808100d21acc30f82c3208a0ebc5d094a2951b4d144e7447f88fe2e0a421c843170a5d04421d57110862ebcb94808100fe1f543f093cf1f0255dcbc79689097607ccacd97750a920d7c0998ece908755c4b94884302be3024b5580c72dae2ebc0348a8d0ff62a3cbc493b8951f2a34063864b010201fc3f0944d06be0aec1ec83d327365aec7c08c9f2d4e147c37f8f0b0a965b649988d5e951b031c10a96d7010201fc03487e9151a35c4547819510025e24a268dc10576345c1d79528aae32ebcb8b94f7870a0982604cbaf02be19ecb9488432d5630243fd96d700d2552cac64c0990865ca46048d712dae01a440096ab000d210e5d7815f0cf65e64a7b979f2e365e549dc87f702be031c5d7864b2e52020403f806910865e24bb297932ae2039c1d794130936598aa7bd4f72f3f0ddcb8d5799975e5ca4040807f00d2057c1b094f7042a031c1c2971b2f2a5e641ec82bb289a07ac0b597a0a89b088c10a87e90fc20d7ca268199032e3704abb5799a7721fdc06382150c961fa4bc49571075e598c24d86a9093a54ac0c48dc11a1955c606382150fba0aecab8944caf130574549849b295555c611181990752065c9988a3ea9ef5ca4034971b2f2a1fdc003973899a71fa43f3812b117d2ebe6698b85175e15ccb94815f2f122ebc10a94f72d765e62a7bd72919a65e24b55806902ba2a4c24d95711a79334e0af9789175e0854ba297292f3e0d8499a819529ee2a4cbc984b519a65d02bd0c157039d334e549849b16ee05cc0348ba106ee334aa7bc7e91b825e62669d4f70ffa08342ca88fb108205740c0814919a55e7e5d785732e825e7cb94815f2f122ebc10a97992e525e24b8d806902ba2a4c24d9570af3f5aec5d7579981020afc161979928995e7613d80a4975f5e742b88baea89b1fa43f3975b2f2e5132bced789175e5e6cb94815f01020b0cbcc83deae0f0684b835799aaee5d143f082bf04f60e5cbcc9792af37086407384b502295e661c2934306bd5c463ff83f2975f5ca40348baf2e225aacbcc96e9170a1fecac6d1c32b195e660af9789075e0b0ab88d7412e220ddc5d7558d800e5632bcbc0a12eb55c465d7979502be5e249dc9731058555c6ab893b8975f5ca403494f7175e5c44b8d96ab2dae20040035795a77214d4ba05793ad960982bc8c225025e1c1abc7c5bf0b8a1a6abc6c7fb07e55e2e931831f2399493e8cf924f064e4b0a1a5c16106955e26065815eaf0f055409a52bfa5821a8495f578585c23372bc1d34d1dd1460e865832923055e0636f8310aeff039c24950f3864e43cabbec5e10b555b763fd96dcaef7081459b406781c6019abbcc7dd05660ea4bad52658be64ed263ad6e318ea0c9493253ad80664eb2bafc5d922a940d67fc90352ebe40aa994d19125465d7c940514ba2961aa43529328ad6f5adc8e9576996ee08a2240d7392a961202933c5330a5a346a292cb7d16fe14945c35265a4ca1a84933575b8c860a32240cba12ea65d6c24081432ed15dde1899686aeeb08642d05773a7d22e82bb8c5e521915dbe2f390c8aedb0854063810eaed70084189575397425d4abb4c7fd27515d8e3018426ac47078cb114bafaec62ebab53c5af2d4d5d9e3ee87d50f7e0ebcb5f93b8aeb734fcbad8b84aecb0b8465a4cd385c2334abb1c2e116dd5d061708b66ae53057c0659729022612c4ba05761a38e4c6c96e975f8bb65782b9ec7e102e25d44b43825e99d7058c0b08ceaa9db1834b9e499baeba26544bf899b031e53b2baec9af2eb22a54badc7f517555d663fd8baaaeaf0ec41e183c517d15d564e7854aa37b078c8de49cf8fc2273aa76c7fb29d948062fa920089032e1c2408b88aea72e0c69c8bef1a521fec6dfc1630d992e865d0933d1b7d5d1611182beae835b2c13153b9a77234dab9dc7fb0ffe34f2b9ccbf105c22f42b9acd2105c2330ab99c0cb022506de1e196b929d606dab94c15f01962732b90ccc905c234f2b8dc2e119915c5e2f190c8ae232f6c1708c08ab1b563460356cb8fd21f743f387d527ca4324b53c5b10d3556361708bd6ab170f0c5fa557d8bb21932abdc3c52d4d06b610283c32d72)) (q (ReplayFast.packedGroup 6 0x2acc336c2df17a102f60af80bd05850d0e83d80f9202d085e55c8343042e0b7c8248cc286872ae410b837d05be1fec5ee96b91122224c420884d19aa14cc00380f9156d085e55c8cdf017a08cc3368217157603340af904912d20d0c4bcc6732e890d0e10093f3112221e482487ef0d161a242e586f302862f6c1a18f8b05f62c443808ca116250b9e11182ba842f085c1738cde8cdb08cc55d80cd1572080466f868b0d1225e44bd87fb2f1a050c5ed889111262c7c43c884d0cda172c3808cbb16320d0c4ea82fb19422c92336ccdf017a057c3f0861f0cda53dc16182bf02e65ac41ef4ab9a2964ca255ad39705192a361bb8998842f337c3468233156a085c5b5823319be1a3455a821719b632dc16f8ccf17ad085e1198cdf0d1a2ad410b8a8d165a0dd416f954b166e2da4449849f11fe530a546c23319be1a3455a82170a6a0b7c5468481893e330210bc21316de120410b87f3079e050c1b981b701fa2b1a55acab916522aa45958ab520922c5255cc0cd04262a8c55d880107e6224c47f8ab9196a2c2255ccab91662555ca614cb785be337265ac7ef0a6a16425edc52d1b7d2bce1198aa2925724ac5794b2d85be2dc205ec15f19be02f42339498964f0f3c7c541b7828606da58bd32d0b2e4c8257cc33722752bc617b8af095eb0b7c6704af185be3342574cb1705c22b8a546c37515192ac610882df22c256fc1d88cbe951b084416f8bdd22c1273e87b923f064a461a496c213299e084c8b095bf07622be233bc6770b9524ae17b948e8d9b334c015448185be2f6a10bc2df19c502f649587e1090202f4aba861f0d9a1f84a9b815f2a52085a495ccf10d9b12043f080bd2aea08cc596861f0fc254dc0af8963042f5104a9b80bf019e3f9a0dfc13309c903361b98375155902f611980bd019a0b7c8a5944d16cd03365839003154502f605e8571019a02f466f86af16ee182454687dd0faa083c16f8cb7075e1efc3768737125623fc89e8cc4819b02f466f8609046615c45bb815f01a21a3449683af15d102f65bb80bd2296057c0688609196902f63ea815f0466337c359868d139e1b3434486af090217f430487e70fc24f3c55880cd017a085c4cd81cd037e152415e82232c225de49a293c30a3e5074ab54ab195762a5c5938d708d9b2ddc5568af5166205843fa86cd01a22ae24e7cb770c12057c4e78a8d05be03445784a8d99be1a343598b77090208cc66d9557151a4a524e7ccdf0d1a2ddc304823302be273c0688ab0939f03444e74b1d99e22c72a26c533198535c6b008d71153d2c9e105837d20062c245778b2715654f3e00f8cd704bd481e2f095e09a2f016cb8a4cd780860212546c54b0bfa1a3412f939700865a54042801f003a2a32579d44d15e532ee37986f5163112060af80d1090132d616f8bdd196932deb6e91c30e1e32da578cbd119ae1c3c65b96a919752ba64e791c315e22ba455a4abb878a0f0c55d492d8d1a057c4e787dd0ff62ac490386ed0e6e24ac49688ff112a44f4b5c8ab495632ac45848ab3040a5aa4b6e870f15e12ac61e28b08939f2ae457a8b292aae21fa240cab102be4f3c2408d170566273a65ac20f05be5b743878cb4939f1a34344861f0bfa1f84a80840108560074a208571139d345e2408ab10d12187c357815f1a2e0af2aa5c2df041e5e3459b83cb16e1345e2fe87e11a2e1004a8044818a921202a94c2df13e554061c281731d9e5d44b43548f85be32e2a26c2e115bd2ac60af80d1090233c45584ab78402050cb344ab18a420d84053823315d6411455882e12eb22ada9e7c54d0903057c068848095db2bb41708b2e9337085c2d0448193361204998c2df16cd12062408cdf0c3e1acc4cd87d50b42078c3f082df070a5a1c11289f328820c2436f93332e55266e1198aa30faa120466f86b30b42078c0f0868908b6187c35783610bfa029c119815f0fba1f849949003070a5a1c11297510aca4cc415e899b0ae20f7a4cdcc6307aa266ca20533186c2345c2b8975ca65308cc5834cdf965a0b7c66f8b2c9d574e6c9c34cdf85ee331a66bc2051d552ba6102870f1d552ac65748ab10ffe050c36681d703592cb61198b1c964f1c3c1e596dc963b2cb4582448189022b963579716951f2a3c58e8ae495cf335c5734a8f85be2c9a240c481151e4cf45c14cd785ee337a593c2f719ad2b9e5738b26963b0b8458e4b6b85be2daa8a5c2df1991336e16f8cda96df0b7c5b74cf185ee33c266fc2df19b12cb61708ae095d72cb457582df19bd2cb65758b2ca16b581403c4a8f89020974119815f051e08d4822861f0d662a3c0af80cf2695411655182f717093aae1e196dc951f2a3c5514ae785c22b9a62dd33d18b642d2240c4811d5617f412e861f0d121a341c281732e793aae240823302be086c05f80cf0fc218342fe87e90fce5b2c31285b7268a53b428d8425091e56526b8c70f2db9120612e84809a2f0e143ea87e90fce1f749f287e10446190c04d975b0b960c1cbbc81eb2d0d12062408d170ce6057a68bcd7104ce3aac1d784811ae21b0424d823306c2345a755c15f1d560b0a68bcba11a2e5d4c10491609d5712046b88e3188ce1b026b8c4810d1a5d8c119815f0d6641146b88ba10a96345c7558e309ae308d41478ba10a96345c1c28eab068e35c2822c4810c3e08cc11a815f0d66) (q (ReplayFast.packedGroup 6 0x4ef47bb453f8b0215f4394875b1f9605e429f5797af2e189c3008f76aeab0bbc7b180472f3e230c45297552f423f5412e8088af435e7c46188a52eaa232c48882ef1ec6011c2358fd90d3e173cbd08613046a0222bd0c5f51d5d10662c1858108315e7e2c1857d094e03ccbbc8f8f1fa95e662658deaaf2f16049de8eaeaf2b024c21c5793a8765e262bf8581023e134abb2c2ef1ec65d94aeb8fd4aecf1a7c252576585de3d8cbb28f912ece230cbbcc5830afa1aa425257678b0615fc9b58437087218c40498fd908de37aabb2c2ef08a63d8abb0c12900555d762c1857d1a255d6602b841aabc3160c2be95e0aeab160c2c0805100c2106c7bb55e199460bd6b7b84a685df39fc2f085830afa328cb89889b118a129c17782f52bc15c4e2c1857d2e2538de2f08e3690af088442b54638426518aba9c6f90df6351aa4dc3e90e361faa330c66129355d3634794c2ae7b187430b85caae5302d49a050e9ae520cf419390e8ae571c8428e5547873e551ab94d0bf065245e2b8ac68f02b65c54166571b8b7216c43144a958dc60c3a532ca6514d21bd454a4a658dee1bcc53246e18dca1b843f557178e3a1fac372851eae2b03a4145571399465bdc2524139827201cab87c601283a056a496c2fd12595bde463889cadbb12e436256d78db61b643f556c78ea24ff21e8c20307a202a40d956b58eda1e4a1c8d55f07213c26404881a9e0f3c2478381fcad63178c31256ab8ce21b02b53c7170e2a172a33bc6712b5919963328676a70358ac9c08eecad43203436253cd82c614b49e656698ffa08442518594a09b40dc194904ca2c75bdc8b156458df22d3ab08cdbd1cd608f47df407d8e32147203dc07d000201ea003c373000d5166025945895e316e42e084e5003610aa574caf115d1581631e8448abdb18143f555cba7ca1892ac9c25f0c55488e1e295929a4b488c37a86f31a4956ce16886992ec556567fd89c8aa4b56c4a9251f3846e09248f94e999d323a12ac9c3b11a0956362dd8702ab031b7426f55778b761892ab8c6010c49452e8a592f4aabb16fcb63555787825a824ebc9d713b600aaaa9c5bb283955362d785b90cf9018e216806310d508ce448888d10fa220c119834eaa971f743e886beaa331f743e886c2aa03187430b8774a9ef186430f8774a99f202c2d054c38c4652d640486c4a94f1804313549f84964cf25dec63105463a325dacbb505c22ef2a47c5fd2c714a7e200929e99b330d41da8bb698533364614544d9a760f2c5f75443806252d2a15c5d92ba936fe2f08dbea7a70724af64cb58c9632d239cc71b0e7122063928880a79f1a1ca4f4fd18e3a3f429d7c0352b954cf62ed95b2a6631c94b89532982da5572993c3d72aa5206601e8818a64300fca74494392860d740218a9299c31abc670529f8c06172a21ec03b087a1032933c1090d81476e009801b011129de53b8a81098a298a749ce93270d476600a801d011147460308f80a2f712d4bba4cdb9262447c27b84e922850ba61748d58998f336c17982db198d4586301848b2d2942562799094a2974c9c278914c9a47452c69190cca29713bc27d90c499a30b6c1798cd0986f063c0c68c36972f039408742e985d22e5c899c523173d0ba629882e8a0f74a8412c901899b30b6c1798cd890af18dc42b8118a0df310c1be8b4696a72d4c5a2c2e11689405e2938c50a00f5d34647447f88fe2e12801c22305793fee83790071ff5313661382e118993f9e27491d09f1717748ed4e8ba1f2442427791009bdf529c6514dbf8bb2174c8ec4d718baa176c2f092f29a5b34b427d84f1253d34b694284f324fd348e27891d099e346ac85f84f32365339e26281452265309616a8c2499c73484686849d1a3d33862fe8cdf8bc6189a614cc5305c230a266ec0551d15336e61182e11881335680c9191047647c2669cd290a4e2e0a294cc43187e14a461e4ccf988630ec2978c3e82ef431c0bb9190997f122c9e946cd844a1b3265dc2af28e906fe37481be996f17845964cb58bb24bda650cca1078e0ed463f4ca1978a0ecc5f24bc386de2f0a292c52524ce348c2938d2c99175ad45ad4c5b8bc25b6a5eec5d516592f5e1b58cb897574cf462d8b82973714745d04b6f831e06346734181841606025b5c47102212da621f8492937b2e6ca2189bd17292cfe950921720fa4a048c885d316592cde05d970e965b0a64ac04b29a88a45eca1540b984ee02e415f4b258426082c1028b3e963f032c2394ac78ede06345634af584ea0f5415e4af38fba067466983ac958f59143cc4ab78196593a558c6f30dea0b7c66a49d58bd2131a496c3b927965464316466d8fd21f9c321828d2f2e027c0fe4481a75e08ce0eb8392842f0bdc57a40cd8de214bca9340bd842e15cc0af8cdf0ce6085c2bb80cd2662033416f8cc5019a0b7c66f868d090208cc06680bd125908ce8a580cd84662a8c1198b07160608cc0668cdf0a6a19b424d86c10c122c2439bc6f30e6e55b2336c233019a02f4336492d8412564c48188950a6a0df4558466d8ff614d449640bd842e057c1e980bc842f085c4ea9331158e0ddc4ea866d156e2b1e8a589d4957315349f442178ae2085a55bcc8b2eb1275610b857104662a8c11980cd160e322c3fd8bab1565085e10b933113a91cde6f7873693ab2bcc10bc2170466) (ReplayFast.packedGroup 6 0x230e2018fae916715fc5184781880617b49a580151f5d145622c84d99eba3f1427b84e91c6650d47db42ef89360bbcb7b42f5adae1b7436c81f50a350bbe177843f05e9111634f8f5685df000424d84450dba1f8430686910d2a0bbc2e542f5800217b42f284d908723d0417a8f56887310e47bb8f891cba1a7cb894439a6d6226445988c50872328c73944d9800217942f48f8d11863f3a222c7e12cfa146c2458c0285df15f42b38a34800352742b38000833f067c01540018b0615f4689949d0f020004177857b0afa126c9ca84051a52136451a8d1f1a8e568428a84230efa172c222849510d633140fc80e70fd62c0cbaa82e31a6d5d562bd857d0eee202469d86f11a7156866a38491092e11140f9972b0b9534a62c0857d1a514e562c0857d2b42527417793950dee3542601c1eb03e6300c2b255a1a93a1e0424d967d2eaa1f843ee848b2b42146abaac49b293a5d540f996f6aeab126c3c0967d293a146c3ed848d2def10fc435448d83da12342b2567d8a32145c0f987e1092d18d6a6787190c6952cea5983f2abc353ac1f955df8d1a54043f5549d9d8615c4177857f1a3a15fc37b8d349f5f11042e547818f0215fc2be8faf1a5d51d624884930fc207cc28f543b8ef215927d7c7811f5e15f42b58d3aa72b16042be856b1ad13ebe7d786f705dd4d66300851e9f670694a4e4faf8f023af62be8d1e8f03159c04e82ef0a8215c42bf85671d791df63be87810b953c6607384969e2715fc2be85411a5d14fe2ee853e9d8715fc2be8d2e9d7b347469a86f11a65399e07394129c73005401381528d0b00443424e0b8bfe1c742e54d9f900a1b0a17ac69f05e935e602394c88007160c2bf8002918f12947c248c3918e39e2252c03b010622c420642f58b0615f47bb84a5118a22ca000c00111860bd2466c7190eb9230e2f585e709361b04354857f0afa34dc2b38d3085eb000417785e71ce60bd4253c57f0afa15b42b98d2e85eb0cf40aa8e2c8003000417a84a708b23d02253ce550bc6231c7ab42f58002160c2be8f5d094e233446182f491ab0ab446a48cda6d63ddc22d8f40894f00047ae82ef1b9e3954253833d1c21129e72a85b301fa00e415785830afa129c46688372c1e0ce475e83271e323b5409393589a4f1bdc76548c98c6651d2463c5830afe15f435484a51186232c9b58911086e16a46cc44398b0615f4bb3409d8afe1604693400180020bbc2d985cd013a10e401d8d790a7e103444c88a526d610640418e671cb2397473685590a16137a21cc2ef0b9a10e42778fcb103a227c2044439813a36e423888c6800722a445288b5113210e4001840c918f0bbc000809d1b7216cc2e685830b0215f446384191af2232427d938d11362314252869f1f6e3f147b9850b09be159c6a84d798b0215f427a872d081259f429b48c98b6617342c1857d1192102444d88c51af1231e2e685830afe15f445488a5118e22d444c84a5081a1a7c00184392bbd23262d985830afa23246bcc4a50d3e3edc7198fc5285a3dca464c5b30b9a160c2bf88c3118a4dac44d840d000610e47058d7908b63dfca168f66813b000435497128107160c2bf979480030bbc2d980010106178c04e889926d623246d48d831eee01042088d971b3e1564a1a833d1afd232644d88c50b0615f44644e0b88b6386204ec5cd120236a46c1804127e1020e6d285cd006a14fc7d985b3013a50d471684fb010502762c1857f0ab23e24480889926d63ddc21c8fcf012611c46f1400180020bba041c57f1a39000604185b30b9a160c2c0800100a2018471c8409113222949b588cf08363ddc7e58f6b1ece382c04e4e398002018402880830b06160427d84ef1d862264452841b1cb238e47b54ec399464fc46f88e6700764f4c6dc4001800254f404e4d7989ea3ebc7058f84813b020c2c1857d013a37c49c6889b118a0bd635284a4813b020c3529712810700042e682f5008214fc651889911464dac43088a51af2178c7db8f1301060cf471940838b6e16d42c1857f008a04a4015808f08723e3404e80a31bce3b0c9ca823501053c4e2c1858100a2018420d8f729af30bd46518899114a160c2c0833d1c5a35e4028806108363dc26bcc5cd008214fc7d98ca311324dac2db85b50b66160c2bf8045025250d40158559011e10e47c4453f89de50ea17acf131ce50006079800100a201842c185810afa578425388c3114a106c72c400181e616cc2c185810afa35e427a84fb09de0bd4af084a711862314452889b27e2000420d8e591be2399ca168e6c85eb03cc2e685830afa14fc17a840c9af303cc2e68d78a877103ca1d8fcaabbf379c22d8f8c9f9715fc2c086cf09a114fe020853f1e27178c73c4d798b0615f425396f7081114fe01f803b005a16dc2da857b1af2378c716810702024dbc05d802a882315fc2c084ef0d9e14fc2084e39867a577c70a453fa8761342177c2ef1e265d9471c83311cfd0bbe1778f630b0615fc29f88c326d63f2c6f584532f2a3e427e5c46f1fb23ddc22b8f909eef160c2bf8631086d14fe29f97791fa914febb28e392eaa36b401885830afa14fc11a8eaf01fe01542538077105a233229fd7551b5a160c2be853f1152231c464c0ff094d14fe1778f630bce5d546d697651c72160c2c0857d2f2e1a7425288c911d214fc3148eaf0c02)))) (q (q (ReplayFast.packedGroup 6 0x37343188303051e219417188671ca521be01b81ab0165219e2ed939d267921961a48dcd07d60f9ca668f3f06060a3c1178f5b1ca61cbe99e861180720db6433885e8693394c70283491e2d0c0e1178f5b06060aa414b938f1b990c0e1818ef5045e1fa43ec861106da219446c872e90cb0c0cb1e8ef48e5f0c0c77a83e905c231e41b58b6086db1fa41f5872f06da56b4b57436d87d20fac56d836d2ab118463f487d907d6306446c82d6860708bc1f383eb0c22505cae0830310de306460482d68607219417083e707d6184414385c107d20a1401083151da608bc7ad95c11b9a0aa4a0b8f3f07f618bc6de821f0fd21f647aa86bf0bea3a342e78c7919020c0c48a486f87ce08bc7ad86112b82373443282df07d60a1c2e083e9050a008418a8ed3055207e40f3825d021e2b3c17e8acc90cb0fac1178f5b0c2257046e682a907d231741f382870b820a1401083151da60bf462f4611845e3d6c1f383e907d63aec477829718be3174308952d10c918461f483eb18ba0f9c62f8e0f0c22219617e8ed28c230f9c1f483eb2bd659747a58f6109e63192117c3e707d608bc3088ea91d7623bc14995688c23394c11783e707d6184475d863f051a00847dd83e707d20c32308ce53075e09a415d8349814e3f4a117cdbd1e2e242475d88ef045e363c02a824114620a3c15c8dcd1af61d2c729422f9e2e24244778ebb1b7a0fa41f58611045e394c11b8291181a317412e8ef506d62d5a117c90911de3aec6de87e903f20a3c15c8dcd1ca623f4b1b8039046e3cfc480811900b621bc9b38f3910ca21643e7860113f221ac2d185df2c6608bc7b096130ea20d2477a46119e2e3d54518828f0572373472980390996217c41a867b1b9a58dc1f3861107bd28c678b8e531b623d84b2983e707d254b4b0b4909856a3aa247ed609014e394cb2480392c6e36f40fc81e707d623bc11b890100b63ce43e788fd090e3bd47a2811504ba03f455f49019d7636f447782370c5923f6b0488ef07d20fac3e784871e8a23f448080fd15be0dac54e490188ba373247ec7cf03f2079c48084871212097472981151dea23f422e8f5a92131f3c30087d903ce24242f193770c4d24263e784870fd21f647ad86c30f9e121c7a296091ca636f41f588ef0d4a08dc615490183f21f3c3f484b110d523f615188fd01e611d43f481f910d63cfc0848dcd00724e0247ec64b0fb20fa41f584872c123d149ba88ef0d4a2f5c5b648ef9b7a0b1c75d48ed8e9e519246fd36f2849230e461914725de13c499148c3992a13dc27692e89167082c1078aa890f7140c9de48078b12162c04e47cdaa0a24023c9c7f506ea4fcc4489583111d1e0698284ef25fd1d2e048862d8c5a16942d18635a69e09c2316c9f90af621642d4936704e115ee76289f889030d9c17e876f0fde1bcc484887b1106120228ac2072a4d136631688ed1251123638c8516891723bc46f418391fa060a21cd4410d8902763008426800300042c1857f1a22159c04e41a38ad635220cfc1a3033d07763a7854c835f546c3cb409daeba0006000849b03ba17a42f286c1091610fc26c81dd091a126c04e857d1a6e00042f485ed09161bb43e481db03aa1f143d68d1f087234ec2b684731f8a1e4c7ae8bef014e24ec27b884d035d077604e81dd00021eb438244d9813a00043a587ad0e0112362b3848b8afe15f4697809d101a15fc698809d100e122c39481dd00021bf42f485e50d4a1aa47e7448b9d860274405857f1a65077604e81dd100e202c3808000888b1e5ca58978c83bb3b0c00086dd013a1f543e8849b087e1244246886a813b077404e8ebc83bb02742bf85671a39027604e857103b9108e1b691b8813b000404e87290e01077604e872900021c042bf857d0b0207742b58d6085eb0f7c21f8fb2813b02740ee85810afa2e742c0809d0afa07740008d6705ea30042bf856d1ac10bd60a281a90b0215f45378a710afe35843e4857b03b607543e282f51ad21de4ba9815506e635dc70387410fd506de1b981b685eb1bb4211409d8ace0272177c6012bf1027604e81dd8afe126c17781e505ea077476185a10a8234ca0eec2f50afe15f469782ef03ca126c2d085210e520bd40ee4439800217942f6869f08723d5a17ac2f5087e0bbc2b5856703f215ec00096d7088a2eac37e854d0bda17a42f28f5108723f12222c2f50ad600043e481db03aa1f142be8719278a159c376856d08890bd617781f300021bb43e481db03aa1f142be87e1091e147417a8541170615b42b58bef1a76108e1e7842285eb1f8417781f3091e14742b3854c85df0bd424d96f705ea1f7417784d90a2a142c2458fb32b8e000437687c903b607543e2857d0ad6111669d8b8317de111467f451589362da226cc56705e911161df8423aa2651ba0eec57f03b90bd617785210afe3c4c2118d3303bb2e041bb857f1a66000437687cd03aa07743e282f488470bbc789854c85eb4de40a2857317d90bbe000857f0afa126c17782f50fc2108c36e851b03c6168469744238fc2183434880012dc2122c21185ed2696005494f44238d1a00042bf88b31a8e17a42f284d90872111469842f585de00042bf857b0afa126c435849705ea108c3c085150c9622cc46185e50d7a34bc4cd8571093615fc5c08bed1a6234d40a2869f209238b469994350c69) (q (ReplayFast.packedGroup 6 0x1f3cb8d944b1f8618a425b93410fda1f4c40688052e96039c08a8215011255cc28394f520ba14d41c489428a6b30cc90289988a0f039c08a81ff15260b0c15f82ff075e0e5c1af8c330a0e0b6c66291c3199214d45b345079866333c1f991c3112231545a88507186136c66d88cc69f7f12c4b4a4e8b8c0a1c64afc4e6b8c8e0e7c14648739cd621cc7454dbd80c255e26d8c4bd174601842008fbf198e20247e186c50d861d0c3ad874f0c021f3cafc80e71bba36c431e974b23b25cf408a81e7042a579c6de86e32ace0f7c4bb4fbf998e018420088091f861b1436186010f9e57e40738ddd0c7a3efa7e1c68d23a13efe404974b23b22a4c08a973d1d7a079c3728c9494df43a453749cb8432533a4e3c9cb05c2271a7ddd68d079651c44474faf8c7218ec3f54f899f1230627ccd72716853e2e5658c169f13251c7c1c15f1bd13a4e3928e929ec34524863832721dd3d6e33c86670b953d56860814b16812ff65fe8d592d52357a05bd4e1042a07f408a80b726852ece31c863f28d526665a18c171766306c4cc8c1c9ea316c4b0d4f4b983e04cc9c34f45ab6a4d5408c499b9016266a79fd1ad239e13c48634d658a6235920b6c16d1d7936fe3f087d50ec9111e07584469ae335c46df91b10b9e46ba79cc6f90df6172a793c85b0b52583278bcf170d5244e278bd2df0d4a4bca789c21902293c1eb628b609deb53e477a910b09ea446277ac4f709f24ac2771d337257d3b4e0b6851a9d8b3b148a384f5229d3b1627b84fb265928c651890ab09de42c2760d3612ce909c614b82709d3f3664a6884ca84e30b1c3198e9f001209c275ec7190a353aee404843895c70b6c1788ae29d670b440ad80b52afd38ae31f8e2a9d4b0ad4aad4d698b8235a2486c90d23e13a662e993689d1739ac8a88243232539ae12691f29ca71a3c05e4e3d8fa61f843624e2b8e560a1c04f82d0888f111c4354e2780760244057882f106e4d9c45182710b4a1032707d1c70d52474a12bc2570492474a703d1c7049a4c62702c52d02c64e8c9e64de981ca0b426eec0e70d1a12dc4354dcd8cde1b0a6dec8032bbd36c6405854122f5363e337880525c901c66088ad100e22d6a537ca6f236535ee2ac81be9aef09f43c183ac9ad309e449f4d6787760bf4a9895992a4135860be961c9a93534c2654d35a8421852694c61d2d4d32e62dd85b30c492426243842a91931b742ac84e48b5b0c9c19c833d21cd0c061808325066e4952180d119063e43d20d9c18d077e06ca17fc0110086520a14ed31904ba4a52115c2ff1f8639ac14e8f27060237747028ec1045608bc6de84631f320a6c2ed8237058e1a949b2430185fe3f0c73582af00720c046de83e707d608dc99e885910be4d9c41a85ad1d825334afa8f8286030a7479383e703520f7c3dd83008b5b0b1ca7e429d8b5a0a7471383212cba3b8a2d6c29d1c4e0cec7e442ff845611ac117429d9cd60f9c1f4952d063e3b8a115c22b1f86101c14e85ad1bba0bfc1c145ad84563f0c14e89091d820c043dc8e6b008236f41f3829907be06a474c8e36853b39ac14e8ee3063e3c9a180ccb91f910bfe1f382b91d490a761f383e92cba3f2419e952d1c4d08ae1f383e919723f241158e891dc508ae1158e6a84e71564ae1422b8456029c20383831a523b0414d80410bb207d41f381f903ce07bc18f83191e4e3c1c0e383df1d661e2446489f8845734a476086330bb20fdc6de8ddd00760a74048827303523a14115882e84e734a47608ddd1cd60c7c7938091053a00ec31985d907ee36f469a822ba6ce09cca7e821f06020bfc2d6822b102134d61f389151ce21e241ef4d299a523c9c18f8e6a9a5332e47e48e051bba34a471385d9007607d40fc81e703de34d418d8f069a6b1eec1f396c71f7e0f74380828f0e5239acb0895b713f134ce10995269a5332e47158fc8997b17042724cb99cd60f9c1f4833d064e389ca968ee2992b1624a6b4c818b7616cc3144c6581ca317e10a80c91c793176406867309721b0a615c80d097e11c43614c2181ca2ada1c7c18d071d307e0b9872506bd300e9b7815698034c9c1d4877f0e092f5e57282d097030114bb0459387120d722abc59329de155a1c9c7c707252d5e22c849495bf16bc2dd870489030eec2404acf8ab6137a566cd2d1d152afe31186c09553186c31085ca953b16fc2db86248253183428d81fd0252566a537d0e924b60c948934a358ba63e2a518c4e909ea42b2480d281253a13c488147818f024b4a47ed2b3257a11dc95c48ef8b7216c431248d984460b3a45fc3eb101a1a3c3f548658c4620241bf876486930fa40b588bf0e360d6a181d4e1039d09bea2086be845f36f447e88d91b1e090402a88651bd23b4c1178f5b06923aec31988ef06060a3c72985db006627e442c9367269a09bc17e822c91fb21946f48ed3069223bc1178f5b07ce1fa43ec83e907d63d5435f86a1197a0bf465c48d991fa0d2447783e707d6240412e88d91841240672988651bd23b4c18c8ef491b30d244328de91da623bc1f483eb05fa307a432c349060608bca8843499ca60d246e6886501f2363c47e88d907d60f9ca668f3f045e3d6c3188303051e36f499e886710b21a849a6936b1eaa595c7768f3908ea1f3a432c86511fb36f411b8e5291b30b6c1f583e7299a3cfc1178f5b0692) (ReplayFast.packedGroup 6 0x4dac451840d0b4a024c21d84770d5a471a059c86f01664eac8634221844245bc1c683f52342100c8e083ff235a171c2da82b723aa1764318840d128a22743c4879110c6475c32a86ff2dc61d441f6919087eb46841ff91ad0052005c01d803f20b2431c1fa80d102a10fd61ff91ad007e431c01d9059078607244d1438d945200a41ff8017080a589c79f4221880246dc20291cf080647041ff91ad0b8e00a41fa8221012e18dc204887128020e2c189917f071a46843a5840b1e7e00a400b962688170484205889926d6233c408843b082e57423a5c3ff235a00a400b803b007e41649d990c68813100c8e08637012e10048db840507fe46b401488a1117210ec23b91c70d5a1034204803b1e7e577482c46ad8bb211948ea45f99142328a2a8c0390e95132601985db273a27e2039c073080a0ffc26485c7005216d400b85510aee28a43818159126115460398a3d0992171c2da83ff147e1bfc37992f080e70ffc26491ad205a01cc940837f259d01ce1ff84c9235a00a400b83ed255a01cc84b93b307fe1324198912080e70ffc264902b006640b411a840125a6015c20192d7054203e404980af1062207c1b98072899340b411a84c90aa2276c90391a10bf2100481682350992154490391b713b6258c06586ac8aa3100420182eb05da0b544b18a3b13e6377425e80e5144e23f462f83c7135d13268168235080213242a885e1240e34cc1758fe522aa427a2a8c4011ff246dc82c805701f255f497991d48993132437783af205a08d420184051292276c90380cb01a23fe48e091cf12c626bc2a890329293029c17582ed12c628ec06495a3135e564451b44c9899225244d74d338542481a4a4c3af07fe10140e585770ae628a451f8a37223e1dbc69944c9871606a42648ff9205a08d4903828f260913260c681a907160ebc816823512920fd42008403080a40cc4b19305051e032c95f92072c4647048e791b70a32024c02b84c9145d4c16014801f004a170c00b89d705160f8417692390cde28ea95fc28f0196481c82c5033840a40b411a92bf08060bac17b80ff01f2276c9038a3b0ce647048ea91c7097218c44a28a370fe651a2816d23d139117e6a9485f9078a0ec451f94e314251ab6200840512c6588c28c8a2f022625241fa84030962289c20b86ad20663f9426480932059132601d80af105e20dc40888a30992102a356c963022612f451d84b1144e1a0425d8a37046a55f432685d30d5a262a97fd36728014bce20091b7080647042328471238e416423b80fb144e5dfc4b152e9a4aa28a2967c3ff0b8e00a44ff831124b20c9c19282fd25e244849678a1290cb1c6c43252cf8b8e00a42da80170e0a4c9c0ac52bf806a01047fc523dadd608dc91e52b38bc227e294fc2ab081d316662c8078a53b1f6c3e887609c43595c7108ca2a4ab0ffc202911f25e248168a484f1264947fe3af91f38fb61efa8e9ca111d9e29ea8dcc403080a50ea66dc52119b546c62578401080644e24d4c4b12efd265606582ba8b5b26b44e1848113510f361e693f8860316b418049898a5652aa45ec029003e009400b89d6908f26547d989888ddf100c2028a131f6628ca327ca0b1d9e29c2306c7190c1917de0a586f72e3906ce1df818d0ede1fc434084a101b2160c0d9948b035e211c3278883117a241437794b928f62fdc2fb8856a35f1c642a0860ca3270efcad444998d32100420180f1093145ee20084030d1a126289cc68d092143be20084030cfe1a0424c8a429f331004202816102c6281e5038ecf14ad3e2e19c917e9f031b042cb8b4e84df16bc2dd861704dd381638d83589b630bc45684c69a536473419592c298ab557cb524c518ce64b92623d5232cc130cea9187ce98634f641798c6887231dbc1c84c23a22e469419e92ce9827304c19c83009827304c86683232171304e190833b23093036a918f8105a12cfe3d887a50fd52b2e25888f788b221aa169c2d300c2548c7c082d101ca022a3f6d62f23450b4e169808a8b2b1b84272450785be308a20ac3d323fd0b4e16984150ce6331a17fd6a9176d0b4e1698db1082a141c17f8cc7096e1b0217fc0612e96022415f9573058639ac2c68ba308563e042dc860505fe0f9c1ea87eb18da203a20ac2d30b1a0184ab9974b0a0e36c420a815f21de333c7c48f99041a2b2c36086bf093612dc3f6842b0b2a16e447b8289117a417460693cf18252b2e5658db11f1211646ee4acbaae6556c6d890ef05a6018404480472e96141cb30858d199e03cc1c493311866153459f44398c0a1c94afc42d380c24764ba585071b6210046188c47159610ac2d785bb08720b4c6464acbaf362b2cb8f4c4798620184ba58c472f363e2a623cc311f16018421585bb0b5e36c48ec8507080210e621c8f88986301848ec91db2ae65d2c2838db100d21054200913921de3144b30842b071216bc2dd93311862331c21cc4bf101a10e2618cc3318aa2d446678c4718621fec105858301be1a1c3878161030e528c41e83af10422414b1a818b0ed25b9a628d79b185231545a88ccf096e0df41058e672d5638145dd8c5718a20f2c1c496ff266205846185139984643be2838db121d30e2443950e783425e72855c49d18713f4e96e931d09f644d27e4c4bf2d41250e0738ab68a6b039c25b81148a0f36c4030862b0c02))) (q (ReplayFast.packedGroup 6 0x11dc28a458f89e200a400b840102a644aa2a7ca3d147e1fbc20084790b8e16d437e8405260211ec23b83bd0936035c20185090dde289c4d78a2f09221c3433f855488f3126451e43bd94ca15cc23d849b0b8e16d437e8a3d0c1a1004201840508f24c9498084770a8e1404a3a83bc88f315b42b9848b08f6171c2da86fd147a13c423c8591098a163a23cc57309360ffc200840308ee44ac0e481cb08e64adc3258479150a29f424e8a810ce60f244f1447988f2153c51f80010c1a1fbcb5a893b126623fc482913d0c9d122e245856d14ca171c2da86fd07fe1014975848b0806126c20092d50b22131451e85730b1f163c8d883bd94a622e452783bd1319163e513849b0802100c202894528ea25b42c78a708b23126c2008403080a292c2b98945236251d453e89710b1f128c53b448b8b8e16d437e8a3d07fe1014245849925d5122e1ff85c70b6a1bf424584030936100496a80d7147a14561e885098802100c202850128ea22e452989b110962632245c47b0936171c2da86fd01ae28f401480170802100c20286f109e628947d98a85098a29eca3a8a5302a629b223dc5c70b6a1bf41ff840308f6299496c447b891615b424585730b8e16d437e840314ca122c202931109e244c40e4840125f21834989849b07fe11cc3258001093628f42008403080a151c76794750a121fbc28a864f14fa11ec5274515947a1fbc28a898714120834b5a9409125d145651e87ef0002035c38783bd131a211c23dc47b10665ad21dec70f077914263068a8b133e28443fc820d1785122e51e848b09331bc451f448b8b8e16d437e8029002e100c202931109e2054c89843d1945e131437743bb8ff2163a135c60d08064c3c2cb931283a74b8c2cb92f081af074c2b98a3d01ae26d42e385b5205a1bf41c5860d0052005c200840502b249542d68ecf0a91074e135876f01ae28f40e989bb136a1bc41dd8514877b0dbcb5141d3945215b451e826b0e6a09ac51e81d30902282a1cacfe5091624a20e9ca3d04d61fbc3b7860d080210147678949077a281c52e8a5b14ae064c1e88a4303a6222444989070d0e27d41db932f072a0d84134950c83a723fc471888b0b22163ca3b81d308ee14221e8c60d093225148d889f512d2298cb34868327ed0ef620084051d9e252451e826b0fde1dbc2e385b5205a1bf420186f1077a29c43278a7d1252131444593112602241c23e8791149e46c454443bd84d628f420084051d9e1dbc3a583bd07a11d2e306854301651cd61dd876f07a3084c066426ba05a28fa06bd02d147e1cd44c78735140e0efc51e87ef0ede06341008f9904d60f444fa874b148622744a280d712d122763068401080610146b18a5d095a159ca3a8491129219fc9ef474b8b0622721e8cf99040228f4306849914860df48e189350b06297444981df18421d2a135c735140e28f43f7876f071600942e1828b13be09ac4fa8499148624d41758583111a25a448280e521de517c531426b9f3208040c6826b11122134b0183d1148625144b44735877e28f437887ef0ede1e5c49d884d1272249c0c6860d2a824cd44c88734a13f12b4513502d8ae240b2305c7fb06fa182a503ca3d08021014503506d8fc2147a819c3ff0806032c604502d946e28a42bb89af147a18341038a0311f24f5cb804fe5898a5622503c70d0e1e281a536c47714d934ce89d84ef223929b61ff8401225613bc88d4a69841a514a523d1b1147528c672986be94071fe4a1e49f7810a01ca4f7c215018e2e5a4d4d0b721b60c9c87149a3878a0dd4997486f8806101448295bd0eda21ba4c8c5c70b6a170c2de8401080a1c3438789911d9e261a4bfc2d513e5193e20084050e1a1c3c32749498b0215fc53649458802100c4d4493586fa5a92423c403080a211a47ec80d097e1b0a45cc401080a280c7678a468ee31fe43068401080a1cd43b8870f23a5227634395d8910f183491c80b28a2b183428a9527041a25fa438d725110d21be53e8fb3143d1e463408683149e12644fb460d8c1a262c2938a288c1b28bc3068a288e9703644b4460d8a4218344c5853314791ab61e5954129d655b226bc291054241b221dc1f10fd5105e51890968817092411f915a881306641d243f58b0215fc26b438d86720cdc8a440b3871a02cc20485770b8e16d438283af00e601a4014801702ae4954534898f07ea3e641b089348813171c01485b5002e0564204870525d110261c687bb002e00a40ac85c724aa277c4da898f07aa050c1898f6087eb171c01483ff08060fd4199831924d24c4c978831319460e2c1cb889925fe48ea1fac5c700520ffc201840925020c4c651838b072e22649b383f488134e9c92343f5a51e500490b438d81660ffc1c692ad1946227443183f508121014962840325720ffc95685c7005216d400b81590e0a444c3c484f126e6277c33d92c88813171c2da85770e090fd6014801725960cf40ab9112871b02cc1c68339063e0cdc1fa8ca3113a218c20483370672171c01485b5002e05643829148881300a400b84030f1205648a4912f0f6e4dcc8a343f587fe005c92c84cf22410e360598339066e171c01485b5002e15dc3828157229102ce1c691a101660f14110c3c313de15dc4d140b3871a0fd48d08401236e100c8e083ff235a00a400b822120b2024c059882f106e) (q (ReplayFast.packedGroup 6 0xe561ca89a1076a274a1cac3b3078e26aa0efcc1f0a9106ce4f383b31441064e078869911b100762b9801c81a7159c224401d93e25cdcad8952304464ec416580d503ca1f8404a822503da1f741d681f30faa19fc2e48027003a008c00a85ad0a4215c42b384e50b6a15542de84d9014e034c238828f057a0ebc0c98a5514f228644a589b7036629d20c9c9f12b62088c9d882cb0fc2025411281ed0fba0eb433f8193143614144d54193851e160c4f895b104464ec416580d50fc2025433f819313822a445078a83040606340ef871302d21dcc35193de8327160c4f895b10fc2025411182cb01aa19fc9d8876f072a296453089b3140a064c3f882032a390e564f895b10fc2025411193b1072a25344dc8a7f0367080c0d9439592520e540c988f3134e213cad245bd92b625744b78967072a25aa2aaca011482291450a8395149113662de84d9134e26ac4dc83951365136626c8a1b0a0b27f450b8a2114461c4c3f8855489b316dc2e282230b86192c33e82bb075e077c5068a7f072a29820efc20303be299c26c8a8283bf063410185830ede1fc48c9893b126623040ef89050a0a2fda2e1c22320ba5d144f089d113ba0e5638983948b7b295453c8a19136e29d4535876d077e1fc40c682030bed16d63f08eac8b5b168423385c90b6e17142df822308ca4174ba296ee8b2331848d2458fa0a20a548b3456f85220a84834454f8446145615e82bb0c96029ca9a4499957e394a245c0d105cd11ee33d82bc8727088c4ca434f87260d3a23cd1f9234e08ec8134029834a00a204cc01701ce0fa40b9872506be3704bc88099022910163ce87c10f35100e00a801d0109100618283ac877b0ea41d282c18c8e3cb2110c2ab0819062e2fa85d5047a185206fc7e10faa1d7206bc7170c0d02ce88f893119b64812043c047010d01ce00b877f0f065cf2014c22504461e141d64025878a0f0c5ff401f98962ee4b548c4e802f005c176801e802f18340598025002e159c2a24017804a1834059847901ae00a400b840500e628bc5198a2902ae262c0a484c522021d4c8a186f70ae228fa039c0250c1a15140594025804a183400f847901ae100420184051d9e46bca3a89ff1452289c51b898b02c21ff424e8072804b18340598597004a28da039c14914d1009645e80250936007c34e84790c1a5afc4ac82f7078a0f0c1d8897b12a6538c4af40258936007c23c860d2d7e0b841d783c507860ec4110802513f6270c51280e5297d0096065867b0aee0b044d282751359007e4c5807313fe0584306820b003e0ef451f401f8416291c513858300e627fc0b08a3b003e27cc06f85c700520c440c589af264e00941d88a12877b0f143fa88a7029228a206fc0d501be45ec513418b88f218340a1937b0316063c8dc8a32804b01cc4ff85c700520c44993856f142628cc0c988532a61007e06b83bd147611e43068029003e009400b974d093611ec4eb9467093111ee51d80d708f60ef21e8c80925c90ef600f80170112272424583bd0b7a16d41e843bd92c6513c1de448b85e227221dec2db13e501ce06b83bd06fe005c00f808901ae0ef41bf860d00e61d6caca43bd9476122c1de89c905e2258a1dec48b01ae0eec00b801f01120ef2284c2b32a8d122e06b871b091628eca57897e893312e451b448b9476007c00b89db0916021425e80d70c465262245c0d70c46099a23ec6732b5911ee404862318a111e61b9898a87ff12ecb9943d18c4e3fea1e6c21528a90ef625e91bc87771c6c1ae41838afe060a135c03518b1035e1e883bd04d60ffc4d780d7147619bc23c40d784d6035c4ed867b15ea0b844f940d78c1a28f41dd8a3701ae1bbc50188f927ae081c514818f079911e61dd80250b8612f481984790d1e1534144888688f3367c13543ff81ae284a1e8c57704d50ef61dd860d003e005c2a689f6877715c41354183828a060a135ca3f147a18342e385b50dfa0ef451486f1077609ac58b802907fe005c202846508f10eee1358a29147a1bc43f783bb07a2160c1de85c70b6a1bf406b84010806101450f864f1f6629f4b5a8499126621bc23e930f08ca4c52135c48b04d61db406b86ee84d7171c2da86fd077a28a451e86f10a1209ac1e8851508fa1fbc2c18401080a1e5c49989050e1e11ec76789fe88f7183400f80170a9211ec03984bb0109145630683ff080210143c0859725f914265148a3d0de21fbc1dd80d70c1a100c2028a1f0c9e3ecc53e876d0f2e24e449383751949122e1dd8a370b8e16d437e8a29147a1bc424585c70b6a1bf41de8a2900520ffc00b84050b2e4b8c98b84f102ae44ea24cd2fd08ca4c1a1ddc60d147a0ef424c83bb120622544d1449994ca0ef451e860d077623ec493877106ee267a1e8ca29147a12641e88a37077a035c51e860d0ff228fc28483bb11f2247cb5a86ee8a13035c377860d147a0ef41dd88f9123e1fe41e885c70b6a1bf43b687970a9a122e30680b3055a475a1e8d09f145228f41e885730a110f4651483bd0b8e16d437e80d7147a101451f83d10de24c5a23dca29077a035c51e8029002e100c202847b0de2289453d899f1f6615cc542815319ce270a23dca29077a171c2da86fd00520ffc00b840508f34b8c98b84f11a6615cc0a943bd9452126c2e385b50dfa035c51e847b09160ef423c854f0b1e) (ReplayFast.packedGroup 6 0x38324efc331066e3bca4eece4b1be60cb4728442f8b12162c21749db863a0c64740442f8c0210ba4ebc50310f6581cae849d38546092c26449d186e20dcc5a349c9808a05424dac9b51e6e0c7c77749c79c2e0c9476c49c38ea227062c28589174126fe121861493773ee443d8f749373368c6c3887b1b4126de31f87b9056a19f24dac32706723b424d8c5870b121cccb3689a31c491b4636786d1136239a24d9c75b0a9526c6b458e46932326446a249af9eda091c6c249ad809a05624d5cde1054239ba4c0c20b1301269e3ad8388934b058c53449a39f7a0cf473447338e6638ec6f983271c051cce3998eef064a3a0212dc05500ae096a2e8c5d10baa3a0239bc3770e6d268640294f28e271c4cac4499fa3060cf4879499d8cbe19ac2e549958cc619d44984991893e12846ac429d853a40ba4c7c20b0ff63b9a4c6c5fd0bce3e74215498b84c2022a4c4c5e50ea2131a4bfc01d044a25fc163915123ea0c9c8f14987867a43924c2c363130926060b188a692ff0894111920d22ca0c9c90d497d831e5502442c52d110925ee131875104bd25d63a895e292e70f7c014496192c20b7c00e4499897219cc24c8c5c92e31794382496f8bc619f24b6c0651e6525ae0518649051125a68d3832922ed03be077802a819b08440664967ae460bac0728ac08aaf063ca1796672d49021e0308086840f063c103855692cb0a8c903436d854203e4019836d293d258eb18841c92bf46b47fc803523aa53a48e0495d92b21afa4adc45b1f6525663f087d50ebd1dde2e587770c4925560188fac92a7180caf64017802e3aea05bc017016d254600b8f38929f005c7ad4665802e1992137c01704dd253600b8d289297005c6b44949802e2e024a2c01715511df600b877c927f005c705419f802e067a181c017060524ee00b9524926b005ca7b4933802e5402498c0172d4d24be00b94a09253005cb9e4661802e1982366c0170d99249e00b8b36832f005c0cb4907802e5c1a0cac0170329240e00b979091f3005c6a348f3802e2b5a471c01721d5236600b8f96917f005cacd48bd802e57f245cc017281922ce00b94fa8187005c061489d802e5102445c017127d222600b93ee910f005c9ed4775802e1dd2437c01726e1214e00b93429097005c9a24707802e1c1a015c0170055172e00b85ca880b0f2cb5294b10809211e2989682869f2244446887d11060d3a052d52b014920ce826905e8f3b058c40089888f370a84151909a88771bdc3cb41b3836611ca0f7c1ef08750626299818880cf01fc0334245848a271a3c8c0e715951e061d78c128ee7010471b47718bca523a1cac7fb07290b26164835088030674200474b80824aca372c6e5159d1cd62f08a348427084c45947178b0a22fa348c7152c89142604d8508888f1a4422346f180023872377c0011e8d1a8e0008d9a8d0f00047cf468380023a7233fc0011db9193e0008f008c1b000475f45c7800239822e2c0011bad16d60008fa28b5b00047bd454f80023e52282c0011f5113660008f68891700047cd4403802e0b1400e91fc874f0efc563418986ee06221cac37d17b506de10581b686a3190c1a8436786ce31c21c9c3cf2d5906ce2b68448805306cc2bb802885cf039c435424585b600720d9c1b30ae200a20d9c1b3005219ec80181b38366091414982910915091600e8225044600a4a2289d313ca014ca8a839505c214144f385c90b6e17142df8981048a27a42e182fd13a109164029663093637320d9c19303660e4c1128223005251141ca920f22ce009c00a832502a20e9a0d9c01d03660b7c4aa40298052064e16a801c80530894111802913da064c26c83cb074a06644d04193848a00a44f684030a9e17242db86ff03260b9a2a7c36106fe27444c08161078a064cab6820b0a0a122c1738891064a1d44420967304c5100e0148245003a0984201862305c2279a201c5c9044a16dcb264029848a00a4201448b803a088c2da4029804e0054014848b13820f0c0a8899d02860e9a173c01d044616b2014c2e701a200a20c9c505003a088c2e3402986c20f1401482050fea153c2828223057a00740c985c7864e16d68b382c722a5064eb52888f123e08143fa864b1f76064c3ca43a7803a088c86f82c721a100a61e285050fea0d8411182bd0c960b9c2da837f134e0e9c17e93f31356223c014891f2a7e26e22dac01d0b9216dc11186ff0b6a26fa1d3c20f0416253c063897c8327089411187690ede0e9c0c98a1c8807100c17345c3844a16f61bf8e048b6b1bcc2d6d1f9058e48a2282c01d044a088c90782c723c9100e12f80cb08050ed60008f20848b0074a8a81b38446400c23882ba8327159c50d4095848a456a00ec9f1003a0254b9b85050326127c2d68974812b00744f881b3044a088cb9b95b127620b2c3f087dd12ea07b404a83ad076a0bb44aa43b592b60ed41b19462876b0ebc24583b4836700744f885b505ee0e2c11185ad0b7a0ebc1db81b308f62a422ded5b10fc20254506946306d6265a2dac9f105ee089411195b127620b2c3ee8bd51441064e0c982232762294200ec01d13e216b4543973705ee25ca2d6c223276114be29793ba8a0b00744f881930b5a14144b945ad803a27c40c984a3094229322aad17d231e0c6c86143b592ba0ed44a84505893a259226cc3b713a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x161c27b89e48b0f05040889671000a07dc6fd8b0d01b60374005815903d2367411e82a12b1d07a611e85d503d2161c6be8de102f2510c9f180788b0f08f41c58dab11863f1c0bc959c87170abc90341e99b2637447a98f5f02f24cf4413807882b3050400580dd047a044400281f71bf659c40ac81e91ba23d3c7a9838b0b5e17a45d68f5f1e7a4cf4218887a8717056408e81e91dae04446e8800502820374005823d0baa3e1c3dd84c70e5235220f4c00503ee37ec0a080dd001608f42ea8f870f762c34b38811d27fa17b45d187290e0a185436f890b1dc23b944e388a510f505660a0800b01ba08f408880db000a07dc6fd967102b23ec427889ab2b1d056620381410016037411e85d51f0e044406d803d000a1eecb388a2b081e563c44c88a31136229443093610316184c394869d02b2275426385af175a26ec1578ddb10f6374a0acc1410016037411e8111000a04746e2933d05323bac75a85e9136d050600296c703ed044600287bb0b0a161c0e6857881b700143dd8b0d03ee047459189891c05001608e838b02b207a406d833716460014a12812702aa07246e240db81b604440ac800b01ba07a411e81f707162e9c10f8f2513be3cac79884ed0282278478d414188da2e8c22f8dcb1e3a050479140db82b204443db8a7301b613f636f939283e3131c39489be83d307dc088838b174e39bc08e8e470dbe056427e821f1cd2002ca08865909da04dc72887e70fae16142c481e903e2162c23695f1295a117c6dd85031cc61af40d588f11aa119667348ba71cde13b42c4858b2cc239a472d8e7b1cae21ec2ec803f253d0e2e08881f7023a0e2c6c68d851b120cdc36f8d81024e57746be897500090e2e0ac838b022207dc08e86590d9200145918ba71dca3d246f046c9822207dc19b8ba71e55196608881f7174e39ba1c5c15901ba04440058247023a0e2c72384fd0dbe04dca0881fb0b9e39ea1c5c15901ba044400582471f0e04742ea81fb026e1b246da838b0c2a242c489934d10c23ba47ac8347055a39d21c5c5850b1226f20fdc0dd04b63e1c2c28589164625544de8d3482b305640fb89c30221056608885e503ee1d4408e9551174e3b92088c11d071604447408eef1e6e0cdc71d812703f63f3414f95dd1bda50946d78659105205640d487651eca11ac22f8fdb1f56176c07d80b0905301347b2876589d2563a32cc11104963a020fdc11d1dde38ec09381f72bba50cc6f6875b000904460fb85850b121964414811113663caa088c659023a3b44728833d1c1a049ca12838b09d6196441481fb0b1207a46c687651e36201c236845f1e3a372c79181110a0603ec58847658cb236341c58829275e22644528e8f10f61d9203cc03300aa08ec03c4829823a3b44728833d1c1a049c00295dd1b95196608e83390676391c6f981270cb20014aee8dba8cb30e2c19c86591cae13bc19d8df3107226b444c88a5105238fa4d6c5dd023a391c9d78d85008a133c0e495af1b7520a619c8839071620a4007842f10f6396a41cc1f70b0a16244d98e6e90530ce419d8df3023a53c4723465986720cec6f9811d1c8e049cb42438b843e39a47de83391e49087e26196712cde26c20fbc21f10523c540fb8ef30672392a0fbc21f10523c5408e8ecd1c960cf47048127039607dc4d68ef883ef087c32c8f0f03ee3ae44148f151c960cf470481cb0b0e162408e8ecd2cda3c1427788391b8e0afc9d0838b07b520e610f8e4b023a3b344148f15067a3d247044659843e20a478a8e4b067a196470441f7843e20a478a8e4b067a382408e8ecd072e1f8c0fb835d2a5920a610f811d1d9a07dc3f186df10520374005835d26720c3c4ee8e4b0f760e5c11e8eb913b617b42f48ef91e1e0a6c9034829843e047476688290bca1b7c38287bb13b920a610f811d1d9a07dc3f1835d2671047610f811d06460c8418f8e811c9613f43a8943309fa1d442c28589174239ba27ecb23000a3a0c6dd411d85f626d406d89b5064a087c72589b5064a047409b82fb0b0a161c4f180dd0e6637ecb3887bb001613f473484ed13ae52b46c289af006201540bc8955105220e40a781a90af127962788fb093c704dc17d89e2936b0bec10f89b51f42382459189e3ad8e1cca4f0c2a32b1d26d64ef89b51ca1277e10f8ef30b0a16245d38f2b0d921d445d04765900e3c72364ce0d000a3a0c6e5421f8d92087c71f46c98d92087c1998eb08d930d843f181f706ba087c4ef8df9066238fa10fc361043e277436487bb0eca0cc418c8b231c0617944edc6df0e091d9610f8df30d920d844ee87bb0fc607dc1ae89db0636391c36f87d70fc61c044b8876493b70d844ee86c90f7659c42c2858727fa1d3c2bc8b2303520734198831b1b7639a472380370dbe1c149c9830f0bda39ec1cb8e571c8613c471746c98d923a0419a8df28d930cc41998e3a843f0d843f181f706ba087c3eb85850b0e59bc4ef89db13c21d7c40395d713c60ccc1958fbd1dde3de47b28f3707fa049ca9685fb0bc2072c32c8311072e15e47ed86c91d921e24319829b2731278e4ef89db2cde39a47408e471cae0cbc093952d09de3944aee838b072e19646dd8e43274239ea4f0d43306c21f8c0fb835d13be1f5c3b083610fc607dc1ae8b7693bf0d8499c8b0d1cbe391c18b8e5093bb27744ef8e090656) (ReplayFast.packedGroup 6 0x1abc4f649fd851e088415189f30542423caad80190022098404449fba10e421423b908893ef0cd48d34221844227cc8b3972313c227dc8a982c72da6188c40acb6706fa3322110d72304be31ac4f982910ade0a8c91389f702123334b6991df08de487402085e1102a487c22e92210442329a4fbc2612e45205640a87ce93eb018466b49f387da27824f8c62304c127b601486190bc61ad41fc85ca93d312f4b69428381360a147968029008601fc48383bd05062dda4f3c3492e1527864f0829f05260a9c1529165232a4f1c82749e5824e00aa4f1c3e906ba07cc0b791bd1526010c05b423f93c2092411f915293c3461c14882a30542484c93a93c720e906be0c7876d035d26de59d830f02d626da141c305050600aa4d9c9b315a1277e4e1835c93bb212c28f49db83ce07e408a49d78c3226724e3c3bb21a920a602f8829010926f64b0885306ba26f44e1c7d30fc21b0a4e0c0a1120526fe0958174937b26dc02f808493771b7c4a289d493730cc419a91cc936f0eec1ae85ff0c490e7615f839d058526ce4d98c84936b0a3caad91809367127c64649b188da40e24d1c2a1134526b615089ac934726b42d289a2935f176c2ef914e935b03f44d5c0392a8a25a24d1c0fd012659044b44989866644ea4c2c84b0a3125d61b9898492db04ac0f44969807258aa4b1c8e90a6d255638c817092a70abc318886680171a2400548f1a32208dc8f848dfa38e4c741939260919b463c11b91ee918714ac5a348b3847e09248ac48ad95c20b6c56048ab867a4442444c4330621158e322844883df158c0f7407387ce01cc0fb487b9ec20cf4192926890df21bc198831921d921be87f8325248921561928331248d20ee89a91c7064a498241cc1152a5604d445f482981962a4a413c02f26bd208e25b9374902b11746ee48079012188c97247eb86fe54323f3c30112d242f23f1cc41158230fc78c90aa8faf14c40a4837310020f0c9d442cf84fe0684a5e82ce8eef0e5c9cd47338a3a01f4a6246fd8bea3a7a371c04503f9125634684af10d61254b9746e1814207a236ac20506e64cea0bbc1770daa05f40bc90ba8dab3fcc0bd8fe882ef05dc7fc46d18dfa1b3c36c86db0d661aec0fb46cfaaee1bf2002c00512d91b2600289528d8f00143bb46bd800a2a5232dc0051f5d165600285948cb3001459f40b7800a02da328c00518051856002865a8253001409445d1800a237a1a4c0050691162e00297168b1300147434587800a572a2c2c0050dc114f600296d68a470014a4d4503800a3a82273c00527c9135600295e688670014371442f800a558220fc0052ad504c6002813087fb001445943f9800a53521e5c00527c109b600293ea84b700144444247800a4dfa118c0052715087e00293c8840f001443741fd800a1b1a0fdc00526dd07de00287ea83d300140fe4159800a1b84273414f829e0564625852b189105662989016829f2d2c5a6852316a105064988760823f00144b6842a823b1a944e941119016150446640dd807200dc85d40db8796518a03ac5bb0b66189a018ccd30a4614c45bf400b8cbe1b0a002c65100160474088800503d201d402880db1d02396c6c28e3f1be600c40bc880701ba3e1c2e882470e5a508a06dc1e9000a036c403800b023d01d60f48005001601d406d842f023f385c19e8f7881b7044400587d70b0a16243f1875d174101d62c4858b0852396a002c00b000a01d47d089b080eb00147d080750222087c08e8141023e140c0a7845f01b6056423b841b00ae26e20acc159067a114c70d41598016114c7c9414f80163d9419e8e1281b7036c70f411f8a0616242748d1a80eb00147d088ab11d22074457882d107604442818141043a0fe408e800b0b0a16242c5873302b238ec6d7811f09da05e4018814f00ae003426a84d3173a2e3403a853d08661b5424f87f9040d0566002833d0bbe1b3c6c08df900ae00cc4578861104622b410e83f90bf608ec42a823113f218bc162826d051e58a46fe41418222087c00580051d021b44734850309d60504455881d09aa047c7d08df28283044410f8e6910f638fa088c11103d238a208ec005023a05040ac8ee51c52049c0f8c1cb139105660ac81410016162c0f489b11c7637cc59183fd0d9e13ac10e85df0f9e385c6fc805b0bf607c47098041083e565a0f8c58b16461f3c70b846b08be114c71a8e1f1c3618c423b896283d33e840024159800a3e840a08e290016162c4d88b230a061f3c70b4141843e002c2c589a3022205043e781590a063de419e8e5a82b3002c10f89a309da4fb206dc00b01b505063eb800b0fc61d744e0811180163f3419e8e6e81b73eac19e8e62801700140fb96711bf61eec06d8111028205644c480dd00163e1c7348e6f1cae13c401f85d3081e2264451889b114a20b49b0887b1cb607a45d685af03e107a64d78d8504b625520acc11d0222391a0a0c0db000a1eec0fb8dfb2ce204743f387d70b0a16249fe85ed0ea21c1422f846b01ba1b7c35e8edf1dd63b84772869f09da0ba2088c11102b2050400580dd047a175400287bb161a07dc6fd811d0bda1c1436f8ee503f63622088c1590282002c06e811101b600f410e8005161a07dc6fd967103d211646ce85871b263d3c7a98f4302f2096c1fe811f0126205403c458781b600140fb8dfb2ce2)) (q (ReplayFast.packedGroup 6 0x16463a3875903ed163e998854a85ab0b5440a44a985d658021dec9310ebd0b9602a82a781fe55f2152d69d23890a7e84480fd01f2408a149c2930cf90a5e1768cfa8507200c3df4221acae582c434404b8506119c02540f785ca2812025c28309520ef404d8221051e16440259523053e03dc2b995b9052e056a14fc22100960a0c25483bd01360a3c072944f29ba0b4408b96fc8097164414184a9077a026c0258221051e548c15396cf0d1e056c36095190d86259cb8788052ade186414f82a50b1e3fd22c8c4a90096591a153c221050612a4014828f01ca513c9a493d52d3e537416887d50fba02d445c83a90dbe1efc2548283014e012c2b091a5233e1a9469b8b8517e220040db429f854e3ff48e580ff053d163e50180ff15f515861e483c717e912a62388282854b192422482a50ac21924a0b82a52ea20ea21dec04b13e6164203dc179112e4f8c03d42a581361924a0b895b08910a0e025915708ca0a0c110944f0096455c15282830442039408a811305a23384176825d11ea0f04b859186854b012c15283c120a10a961528221289e0a0a152c04b105a0a948cf8283022603cc8ab89e10d520a9402585d300765754b7e889b046a4d8446289ff2c9612a42f8919b08ea5a5214fc3c916110a0e1e082830442012c8ab858f0c7e0a3c944868f02b627b4b8a42838096454c8d185f50fda41448ab828f053e0a0c1de429fa0a2454c3f691a30bea279a141c03b1411012e1108029051e0a7c14882a305420a0c84792271216281c07291f705a208dc05a804b1171045e3ee80290086041c03f89070d9a0ea2025c0e505a21f7404d943914164abc02584632b8a4d2408b83a9042a1b7c2678c22941747dca9180f3058a178450596db2049281e48582a3053e0a0c150908f04420b14147952323ee08dc5038463255e0104505902525121a3c0ad970f256a595ca05896710d21404ad6882b114201e4acb85270a924b22503d5232582283495795c508ae409495d80ff25122becb878a06941b47dc11b9523058a1784505902500aa193607f864c94171f3c71092b4940f11dc95a490b85460a7c1418221058a0a3c966824d2a4647dc50380e505a2057c3948a0b269a242c0c54a0ba722595c81291d1256928264ff869d2511281e151829f05060a848478e312d9d27ee0ba81e893db07b44f6896785ca259a4dfc2eb15f922ae93b833d21ed0a0e2388221137e1a3c141863f05420a7c014828f289e5c540ad952320c609fc0f682371156178c35a86b713da0fe42e585ff0c024f14b0289fb05d62b0a502c2eb158128061768d2093d3153477a49bf88e20884b6780e5050618fc150829f00520a3c45585e30cfa0b440af88b90df242442bb8155067a40ea455c22105420a7c162908d049a418c232846b2112420c3548e988bf30c2c2e542d991564b0a14bc0ed19ad0a4e498825a850b1eac29e428384424ec411094492d9d0886b6985f905060884147828522ae0a5c14982a722e239dca238f2d0c8e09b463596970b7216c4314825d1ffa457c02a82350b8212f47fe89bf23950a5e141828522ae17e4110828f1c9a469414b9167288e3cb42dc85b10c8e09b4314823504ba454c7fa805518d603ccabe969a850b11c4b6985f905060a3c2c7955b050a004400c82d905ad26fe07f864d0bba578c8ee45f98bf227a463545f9937e17e24f9c293054e45c24dfc34913e631ac4df80c9140126fe4f993c718d60424666828308de26fc8d191670d525c8c11a9153058e3a62501d19d08ee466a4f9cc6b050620b44f989e9022527ce4f48283051e163c4f9955b013e045410a8a01878e0b545e849f3851e0a0c2c7955b13e611848cc9573046a454c2fa96d320a200ec34e89ff8ba659624f9c283051e163c828955b2ae608d48a985f50506279e8cf86a90ade278623591988b1f163c14982a5209526fe8cc829322d120b68d182a520b515be2e9969085070884147829f05220a8c150828318d615bc9138f2f211e511c79685b90b62191c136862923ee08d412e829f0546409402a80330542423c0798077105a228c651846d255d15be63580f305060a4414f82210ade4f1c237921d2e460974804823f23bd15be14f828f0ade556c008801905b20a14b6942d981120b6435b8112850b1abcaad863f1c5602844f64283850a119c1414285853e0a84141828521190d261319722850b0a7c15182a1211e5b4c34e84612106093483185f50baa0a14309428385060d249e385f98d825b4a1a4c28305460a4414f9227199a4894237921d23be17d46cc82858bf22442141c29f0542423484490630bea0a7c15182a1211e366448888a1194611ac841423f8496316a110c349051e08844b589f3050a4674635823f13c200a44df93c7288e3cb404d8107021204048d282e70b72467cb4a86a5233611dc61282830e0e56b44f349bf851e088414291572ab618fc008801901420a1c4ff89be93fb327c46c49bf84c20884147828522ae55ccaad43bd88c24662142c2850693097cb914285854631ac147822112d627cc11f89e1005227f4ae093c7288e3cb404d81070212040495d82e70b72191c14292c12d2a4ad423b8c2500fe09841418707120e18541a48131077a07a40b689be93fb0a84151822113e60a3c847955b0c7e004400c80a1050e27f44ffc0892da6) (q (ReplayFast.packedGroup 6 0x1ee056819302ea012c14782ed0692186c03d83d70102417435c810d020a12c4b4a81f50fd20f6c321878504fe1a6a0fac719083e0b441f381f507c250e4143851f0ad6008465e46b98c42104c30d89db08e6107c051943722c24ca438343d7869205d426b807b86921c640ba861b05da02b40c9804b051e01ec040905d07ae12c4b4a94ed0f365b4a1ebc175152601f43e795232da501ee1a481750c42186c1768193046a03cc025828f0226588c0f384b100fa506c8578fdf07ae4e144c682a900f61a4a14bc0ad02ea0974998829713250bb6056819302ea029c06280bb10960bb412e807f020e040438393310522188438c934b0d62147c60696d28d6325241c18130852302b40ba828f02be23bc6f48f2d052e0a42176c2ed069205d426bc75b04bd107e31087430c36096c30a83e10efe1e0c4a242ed8692119c4e580bb015a064c062884b06923af49e98a0105da242c6a943d78e32096c1f24349851e057c16ac0ad1bd25b4a10fc6012e5507161f381f7043e28aa056c1c501920a3c02580ad038a032425e82a1851e05d4311815f0096291c36142958efe0eb20e2c9cd02ea0714147862302be37a482e896b2b8a30220e2c28f02ea188c0af8de904ba07145a480e105aa26d20e2c1750d6e276c147862302be37a412e861f038a064c0ba804b051e292c31f8231127e0b545d0854b0541071616a918082eb05d41eb9722837b010c0de9397038905d6526828f00960d2451e829502ea057c26b4295947a0a3c0ba815f052a0d464029680852b28f4636804b146628f420f95a302ea0f5c025821506a21ae408a80e11d4a2eac14a45358fca07d45cd822a89af042436288050e21107e0ba8a3d06a220342a64351947a0a3c0ba815f2cf505d61a48a3d00960a3c40484d702ea499c08486c514a6037a0bac28f09ae28f40ba86910cde4174ad68223016a22720bac3d7147a0d2403f84d7051e012c43283e5042a14d420f905d2b5a088c3f080b50d16037c1a89351113a008436e817102e9107e51e804b07ae0d2403f84d7051e0f9410a83dd07ce21944048a5b1496556c01080e1022a107c3588a0302e9135e51e8c6d147a19bc13087470ea60dfc51e8809069201fc1eb804b051e0f741f2821509ae032452d44d7843e0f9c1118a4b05120e5cb9781f70042107c05a84d694b7064c025828f07ca08541ee8a3d10120d240408a5b0d8a5ca408a9141117d296e25e8a3c94b30dcc56c4a578976272a52ac65b0cf9294e3dc87109497191c5254a519752050c6034785920e212c0f442a38f0a5bd2148c2a324320a448ca42a385465c22527c5e91ea219f2526c3d718d5135e0ba850f11c5006600c84d694970e7c1434a498b0a50a2512c44310d50d261eb834892bb33fc5128cec83f320244ae41e783ce07e40874a47900a0f92002c005085928f61eb96d2941b1f6c1cd835e88471c3c21145098f5228321ebc3d70a1228f4a2f80f6948b1c8c0fb4a43ae06465a513c005085114a629482ff988a0bfc61f43d78a1228f41eb8a270d812906b5f8c3e941746545059106947f200c2914a3d8a125bf251dcecf0a8928ce14783e48e57142cbb143d7946619bc025828f0a12251c0728a3b07ae032439595732cd528ee147804b07b60e5c519866f0a12251c33a87b90f6618fc162801d147624c43af838106be249c5138a9294770a3c3378f88946f152c43d4a358d1e0b1400e83eb101224c40fb4a338a12012c14783e51466319407b4a3393ce251a517c5212ee5289e07b84bd2df91f1e2988a268a1314243e393b0937f02cc4df463b8c7628ae3bf85ca8f8f14246c787c69453325439085ca90f73d8443d974723ad1f1e025828f07ba0e5c284868f02b609840f987c714be4b92145c5c10515289e2938b1a8f8f1f4c4049686842356142ca80b2819b084406687c7278128962408d3894472acc5848aa3151a2c1a510cba10a9642ba50fc80d2db928764a889589437525c1d687830b952866585849d1629285e2ac8b8a942b15ac5c54a1389e213ec8564a11826250a2507d03d208e13bc8204a0d8f6a07da046c1cd01192826364842a93c3012c1d796bf05d91c8e391871f0b95270632281f692db1be41f241c5838a0f2c66b490b8a6205248a382a3218d1426b67850904c11e6e13f83da8d9b27044b646938f36503a284c9e10a12098c485944900fe0394162801d07d6012c147837f2a7237a43f087dd016a1a5c34988b90d9a08540f48a09004209fc0ba83dd061a25445a7850f0dd52826162801d01ca0fac38381fb14120aa2366c2c5003a0a3c6f480b511721a4c34b87dd0fc2548ca24804b07ca0f6c4a88b4f04fe259c2cc86cc8a135124131810912160f342844a0b864a4922504cd5302922802284c1070096142404d86cd87d60394162801d0e0e04c403f808100960a3c6f483e50fc202d434b869311721b344a886ea940f3b1497742a996f640dc15490ca940b1d043a681f694071c640fb49ff9bd2547c16849f388ca533a4f6ce2b0599278614789e12511279e23283cc93c30394025828f0f7a3aca4b3c2c5003a09fc3838fd10a890bb61768d3692170a3c7c142a1a3220a8483e44d7804205d214ac4d720b20a548b748c58a6605240c248978f7a0f92416c0f920b110be21781c1037227ea40ac2ed2df51fb68608f5516f9) (ReplayFast.packedGroup 6 0x57142a68999a502481c8c8498d897a0a5c1308e3d124e0a5c071804b138a2d0c60e8c1b04160df40298fc9182e26644f18c0f2d263052493c92713192626086810503d1249e31189268fd3240c3f447b3945207da39bc93304d9163e404826e852f1ecc4938623070a1cdc12e84bd0c3e18648de858f005224d44c487e10d5e22741af86df052d26261f4880505021b0a2c7c113100a187ca27956507b619bc00586c31e5a163a39bc7b3124e188c432860900962d6c648873719251ece25e86c10cde26241b0804b10ca26742b987b2933b2194360864b00962d6c648899d195a082c3c9499d809632445ad820d10ca1b04325804b19261e4e1e28792815700ec05549278096038c60848cd90863fcc120915091670fa435a865f133a1c8c219835e908708dc12582492001164e8c4823723d5107e1cd830e878f22cc46640e392da12f411a83c7022630ac071884310ca107c91e43c7897a210c071823523b20f1c4e189bf124e164a4dfc843078e270c11a89cd01c50f1e4df80e3046a210c8ec971b0bc61c8cab989d900860f1a4ecc0e3046a4764421971b0e46273654985928f4f470c3d349bf846a43a4421c4bd1085102e20588f09087202411a80e3131a210c4dcc04b136b014c36148438d6e1ae4404871b07d2196c35786b723b224a421996b32e96210a4c6c4bd13132024362896d8096014a453c5710a99038e25e804b01c620140298dcc8f0b012c4f540e381c6012c1b487852b4614843d94785846a513c071804b06d2259c16d8c2d177e5aa463340e3897a229c1d78215046a317c06481ed01c61e1408948a78ae6012c1b4896723862d7c63b8cad1932082c0b087f50292229a1b4c37906d22d624b3c04b1217321c4ec8c8c92070f0c5e248f38a7a578a41cc839193921ae1e283c3179d219602585212b4627aa41ccb63179a42cc659481596b6545c646439396b6324c64683931789093e5a1836b181d08e6127823920091fa6b5f8c8c8f67324c5ad8bc52166321a3d3ccad16be32ac64c904917911386151914109c11e6e27180b28f170fa4429802b03d204bc1af4785a83e073a3c1ca9310711c9e5a38c45185e30fc61d814782c2051a00bc8091c7a005c2f4875e8e230f2c4fd46ff8b165cac2e546cd807e40da35cc47102251a4e49880728cd30f9c0f44637805225443df458f98c623ca26bd5d50be63ed2254cab90a9510be2d79426812f18dc04b84772c7e329a1e3c8530b250aa61e382a8883f0e242c743c9983e2e821d9c5ff0e4d0aa61d983c917d10a5e40287be850f0f241d98d04850319743348775148906f63118c6c82fb041c1434175ada226e44c440f7865245d2025c04b0379019e0b881f310d5012e03380f7052e4ec40ba862302fa012c14b86af0bc6019c4b0828f050205d4033817d052e0aa4357825f10a254f2154c2a908d605f2140c3e1050227b2154c06701ee0a5c9d881750c320a5c1f5817d0bc6019c4b0804b051e18fc2e582a902ea019c4b0817d052e18642f1863f0b961ad41f586af0b0a14f44df41d383a651e488e42a98c461abc35a82a10ae60aa464a854887c307cc16843d78c3a202430b874504b601cc1ee434994462c0a185d54902b505f60be806701ed0bb62b3948c85d70fac16882cd0c2a03a4aa342d588e6159c5c54281870a0a041cb81cd8e460d7a0dec0672d9d05f6147817d00ce4a220bec297039a0b540ba817d052e548c311861904ba06f44c9815b283a019c8578a2f09510b560ba82a18c4615320dec04b051e019c1f581bc82fb0a5c0be81cd901a52920bec1750c4615340e6829702ea1864311817d215e056ca918ba1283a4fa41c2417d839a42bc16a817d1fbd073602581cd08ce0a8216ac06705d62a8a0bec17d13250aa630f86190fb624d40e283e0852f019c63540b587965d2a033c29701ca019c147817505a2513c05a96c8852f019cb9142918ff21fbc6b94287820207ec383427f8bba178465a91dc832717943d1858682bf1794062c53d0dfd02b6232811280f7178cb58954d0f661e9c2c3406780ce0a3c056827f02ea178c0258bb30f7a19f2033c0ad032605d403d8067018a18840af825d00fe5b4c1f580e51bd2593cae287e10faa22e434985451326012c14790af0ec21be436f83e51c0a10bc154817b09ee2df20afc0c502ea135c03380ad00f6044c25d8815215d0316033807b015a05d4147815f11de41746f4972f2c9e2882033c19302ea012c14780c90176019c12e810702021c1c06282910c4209fc1f58de9289204c436687e10fba22e44b686ea84ff02b4b6940c581761c1c080810707d2249ca9d890303d1019e033817509ae019c03d804b051e032482a854a80cf01ec0568067093612ec40a825f06c22782033c07b02ea0d2405696d301ca56cc31080bb019203140c9804b051e272c8de806700560b543f087dd07b622e4185825f0ea21bac9a3881510f507d66f481e78fc21f543b0407b815a064c0ba807b042a0324b5d81e703ea097414b81950f9e417499886210e3215043a7827f07d603946f488b903d21f7499489670a1e5d3a13fca59132507d603d80c9015a085408780e52da5079e03d80c92d7602b40c9817503ce097414b87cf0c421c6428b96d31bd222e43ea878a83cf01ec06496bb042a05d4b11969d03ce0d2410f811f00f9)))) (q (q (ReplayFast.packedGroup 6 0x9d433289cc93fb012c12b89d113310ff602283fd099d24be7228ebc832f065cbb596348c23022c07982d32efe29e4ae289fd0c22269cae2838912820dd4497461180964c648e390a52612184426549fd93fa29e64d3808b05a65dfc315804b14f25b0c6208c39187e383c24e8a81a40e4b7253ccccf145e29e253fc04b071228ac12b899894fb124c248956303ca07cc33649df93be0d7a53dc9bf062527f6ae289fd199e29e61c3887294ef26fc59d4a4f8f6e293a37fd46d0dfd298e0208a6294eb01f440a4a73add20bcc6674a4587d22912332c6910cc929c66268c290a622d14b6a4847908e0bcc5da4369a85202ca127c369049d294e2dc85b10c4d0ba629382e893c3470c4f082f314a62ff2532c96d14c9149e0a782f30a4e44cc5d445278a4e3592536c1f71bd239aa535d2ed228a13ec99542e985d229a6179814e94cf33446264a659832214404446cd80761b32531c039007a40f2530cd2105e630ea3ced64f0f39297e03084888fa31f6c3e8875c8f3b2d6c646879d1911285e50b84728b37166c0f44a4d8a12203a493cbb518522934400892694bb17ac20943fd842a0ff252dc5d5016129665f58bee848b26d41224a53980e2ea48598d72949b334400f4a47929e1f7406b4a3d844604ccaf5827b005528ce06b894e8cfb16cc33e425784ae5d0a515c37120dd211e5da82db17b11fee3fd8846925f36f44398ccf25424a342f9892e94531c8c2fc4927a9b6249c5aa49fd9b7a28ba4d3c053011526964d28337063e43c24d2d253064a4452190d179217e0c848cc411982324d6cafb488583c6073a039c80900e514ae29589a4908f0df4442443b879e10ea2a8c20d108d0a6614c8550860700a4181486b84ba269a2b0c56110d50236159808c918b0ddc46249d792f2275a4a5c6af13f9222e2d8894a8fef012c74646e7936a22f220fc9b511150be602582f8859f1b9c20f42918fee0a42074c0e9059d288e0b59484944312e49db477380961dca4bcc97912c126d6b9b8960830708040c147cd806a1f322fbc3cf0bed2636acf8f8091fb066460048f180a64a9a305c5d91e8914ce299860a90cf0abc433485787f6215a0cbc225032d22b619b8339221120e62639581026909f60ce827c9047208c87c84ed24fd208e27484f7220112fe11b90d7067a482a0decae3037912f6478899882eb05d4ad34393a5864aac27d9110837b2b1416f8c26816b0bc44564053816a12fc029949900a619cc0de883886cf30bc6218c45176e0d9c5a341bd80a657140658053016a12fc406882311fa2d240708b1f0ace3e9205ac4bd037a0e4c1f4898d03d6078c8de80b5152526364da81bd0e3626341af4a0b86b654dc4294a0385860e741ef49fba342422c9638e9f2579029601588bf0149263625e898c93bf0afc4df828c931b014c11281bd136a20244c686c30d82187444e83070d123c241c980cb02260afcab9828c936b014c06584bd136926fe15f8397058526d64da898d037a2a4c4ef49b587260e22497d295254241f474f919091c71ba4b7c939a8727014c339839318d91fbe01c95cc888b1fbc2224393936a014c33983928bf354dc4974297a51a406402b82968727014c06581bd072631b225bc37506e62e62205c373170d06f602980cb03790a5e95190190bf246420dec839052e06f44c6854d00a6102c15f97450c3212dcb4a95c5097a06f42058235137e012c4e18a930dda2ddc4cc44b7810201fc30f86191bba3a9c25b9437014610b44e1870709ba2712461c5850a351e5e8c8958f25011bb62908b9a837b06f4205469386c60dcc5b9440b80a6032c20545f98bb64eb2205c8390dda513c029840b0ce2571434982bf07aa17e2376c05313f6102a349c671058509f6014827d0755164e09781e88817102c0658052881720e4029840b131a0b0a294d62b29b24d4a205d0d5052e5714029898d057e0a5ca2789bf097a30244e18a93299a0f4c2c98a030f9e2e2c2ac854d0a3e14a45d0840a8b27014c4c682bf052e513c60494cd072e0f4c32480a3097a2a4c4e197451012187434988231f863e942ac851f11c61bb43a789bf0096164c61f8c3d118626622c9c9bf00961a742c9840b075e2c947d08f1f14161fd41f985d9111e247c3cb876b0caa246c450942b1946413a501c2d31d4d1d7e404875e9403038414649fb897a5aaa4f6d44d13d9276610583c513b127b64ec8d3a93c70c347e8830e93c3315c5a88c4b21662eea4ecc7f5296526fe4df8380931f34ec5f78c5513b1241e483898e93b32fbca5c8cfe92bb257469d45f9a99a3022137c62304dd09f613e85f907512736bab91c2938b212c28d41bd931a06f24dfc297136b097441c499d81021c1c42581310a3d09be402826f0d7e1a244a880de909335045f988491a05263e050828c92f3014c0658978907312f441c498d8ce6014a14bc4bd052d16560988594924f5aa459948659cd60afa41cd73300a50a5ea4c805281c724d40fb4053897a014c402804b136a19bc029c04b01c6249c43282970ae62634ad18549097a4cc463d88390c1226744df898f00d2044c0298c2a937f31f45e0904918e526765b28b59166a108c5ae40e3924e012c64580e2872712f4549835d06ae1f4c3f085ff138608949a088b281c7249c432898d00960e4c43284bd052e038c02580c90226) (q (ReplayFast.packedGroup 6 0x7c04584bb01160b4c00f849b134e07d4290854523b61534122886b0e9e01d40b9831105fe30a41c3970b06e60bcc5a943878f025afa17fc9a7003e07d4122807523b6022c2a2886b0a9a1d3c1f58de912da33841c389d105fd0e1e28784e5131215b42b58a0282e705cc9d24245934e331c0fa854d011609143a9854526624764a2482e904f221cc6f48697143a274439342e992da37a2122c9a7048a331a0b9c3e902e60f1c767424583ea15340458245070225646f4424587d607d400f854501160b4c0b98ecf1312238c60f41f5803e022c08289a703ea091403a85e523b21902122c245070e1ca404582d3134e0e046df82e90c22095c6f48a6702922d4a174c3811b7e269c4398de914e109160fa8387134e1c6c12282e914a61d2403a87510bca476c4b896c9148a0d643bd8b3a85d3269c1c382d327d20ba439486110b2a299c0a496c316a51656045838703ea0b4c39489a727d20ba43088245003e04143328a8923b619a42ca86fb117919a60a486df0dba5adc79f824d168d16560a493930b2a2e12332c9a714c1165653b8c7483eb16544d38387011607d4663459585a6269c9f4859500ea476ca1480b314c116564d3808b070e0b4c9f480df0b2a0ba443d45958f3637a45334387934e18ac33483870cca28ac539859504521cec4804665934e18ac53986648cd3269c31582d327d22e841c48a2b0b2a440c8c8885509c62402332c38914561654952928109f6440a320c8bd198d18f68b191728c2344848219129228a149c8634595a54246441fe92808a4f132c126961482cb17540b244d7857e2a1c16143fd8096597a0f7c1ef0b290f1e4718988825f5e0436f812f025619a4187401f8cca007a02fc04b00bd0bfe5668a6081132a048e3401f93a2007a02fc249240d007e04489a705fe007c045886b0c56276ca958a930e9e29940ba401f809602241e383890116272c549805f07020fa417f87450eae034c16993e90ea20ff44d380890a4e55cc22481b30ad6135c17496cd003d149e16995630886277c60c44d78a4e05547e943fd809602241fe83c7a4fa463c1e3920687fb017c31e82ff0bc6269c122862b12620e040458a9307d255cc8ed8ce113c209b4308960485ff022417f8ab907121ca46b882d301120ff48d491c920ae248426b91b485ff0b4c0448ab907121ca417f875307fa46a48e49057236a1cd401d840d11364d848ae95d287fb0b4c04483fd25be4b4484985d5049a17cc6a443fd8096457490342ff81120b4c55c83810712012c4d38069198e4fa404580e50f3a272c33d941305d2381c17f40898cca017c4d380690c821484044808b2ae6294c1698a79089215b42b3847f14b20ff400382f3100234da044c6410a4202244d380690116276ca958a9305a61f5cbcd8dc12ac60854614884710e62a6c5a947d785a6022c320852100be269c0349573198e0394789811508fe0ff410a82f314b234dc3eb8d208c83269c541864093c3178c67094a71e3127064a885788c83022c4d386411456272c3f1c37308fd190604586412ae60b4c549808900be269c3f189cb00fa27045298449036615ac1748a508fc7269c31587e30a4a29fa4e0c2e913f91f8e16985191f121aae50b82be8c83116402f44bf993e14f2069c6411381022602f89a700d20e241c083e901a6022cab9808905a60ff429093e905d10ff607987e314f211fc7d2856d14b2001c355880118a5034e1c483810e36017c4d389e101164764ab991db14a654ac54983fd05a6034c78c956312da33844ef40d390d60e0416993e90712022c4e595730ea21d5c23f80d305e615b417490c1097e431a266c4cd16f9278602f838907020fa4045957301120b4c02589a700d227843a993e9198e2a0c174900708fe52041798a591a6e2a6e400800693c30e041c4808b134e55cc549805f07d2022416989e115061d6438d80d30a8a156428f4a8385a629e6ab18cc693c30e2404589a701be29e2332c45300bd18469c4835e81a7158c7d285228113272cbcd808901a50ff61f483fc81131904322859080bf269c02f808b2b8a2a0c239405f93a2199416986110a42269c23980470112022c8ed934b00be017449385b31e26504c16183af2b0a15144f0851f0ad61392332c46b0cc9249e4b68851183119961698611134e022c54d8ab9134e022c332861107121d4c3ac87470702269c169808b13b654ac5498a65153614840348a8d22ba15147678e9b037e4e6c2b693c5124e25b4562c2752891105610a841495375dfc0258521198e03947898115200e085433d8a5185fe0bcc5284a65a3b629940454a5194b20f0c8e18a511ae62ea43fa8a9a9573012c93e9297231e2aa61269206952b0c8c19c917c952306141069450951b19ec545c96d0cb1062e0c58a858baa5952532d41f0a0627221fec3fd06bd1a56b3095f90d2a0b9a308c08b0c22269c332cf1301ca331a308ca850116184433295c514ca2a241618a8b0f761d8c06f8a3f07012a264d3896d1bd23062532ca85011629944d382bf05862a246634a0187a62802532c665008e269c5324a8b8f461f42544d481150f09d41ef4a8588d61996332847283eb0e040fa46658cca022c4d38a8399c229e66f48cc68ccb11cc16991d901162a4c308807d134e331c17480e51bd25124b61811512da1a5c4e88c3f042a) (ReplayFast.packedGroup 6 0x162654a978a8647162432383231f15191e934831f23ad16269659251064e4682283c7db0fc21f943d944e18a0e357216cc4e105b1141e6798d511a0e359c6aa44e18f3a473419d90c2899b141c32a43f9a2964b9c89f84ef22450d9e3be856485bb0dd41b18cf485af283c509909521390a9e81080f921050a7e3ba87be837b0a7c07e80ff1fc5068602596ec813f027c370414f80262b52038c2a7034219ac0298961029e01c4406865f077a19bc0de84fd1c0906f60a781bd04ca4352153c14f04ca28ac0de4297a73e41f20dec1a10ce606f40a7807109720fe20dec4710343053c16e8070829f097c0a781bd052e1abc02989610cbe25340d04297945606f60a786b7037a0d0c02986730e2d06f6238814f854e188c4e8814e8343188c86a83e91c0a0eec0b581a0829f01c425c8071054e188c78482d706ce01c415386230c2e053c4768f0905ae203436185710ae6150430e8155052e0acc0de8acd09c613841ef41bd80a606f214bc84300e215c42b9829685af014c16b42e585ca238a1b3c80d26ea0b5415f42a784be01c4421814f0a924cc40a785210ae615c41b34173809631ea038c1730ce601c4132814f054e0efc86a42a780e209940a782a7077f4cc42a242a780e20994153880920361afc1df8726849f1514504851e82e701c4132804b054e014c0b981f30776093c80d8c10877f014c4b086890d1628721d1c3a30c8d0bae5e283bf18fd01c615380530c4601c41dd81f302b602d20d0c80900a62584039858880e30a9c3118053117a0a9c311805303421334357867300e20bac16b44cd854e188c02984cd0d1e02d2266c2a70c4643540d083af10121334361849b119a29020d0c2a70c46202402989610cc21abc35e93b10c7e068449446bd8c46014c33982d68cc30a9c31186611012014c4b0814f0e86230c35980730d7a25da461c62300a63c2405a46618c2e188c404805312c21d3c0a789a70d5e14f433048bd87d602d2435c63113a5102e1ba840a8c1740ac07c9096854f097c51582a70c16099480d804b0ce63042305c2a70ce60a9c35b860b0686014c38bc04b15a1182e23882a687f3406c13280530686012c55e41a18ce6014c3058e2b07f207b40d0815b2ab5182e9d882d6854f0a9c24d860b075e1334466825f1481182e38b82c30c151c5e23382a6852f1f6414b42a7899a1534153460b84be233443545079232103204bd18b22ca463c8a880972319133612f84cd0a4219cc03844cd8a42097c0a7c14f2b3e552c02984cd0e2e02d2266c4cd029e567cb2d86c10936141c97288051456269c83d8a41075e53041db450780a602d2266c14f0d8212e40a7959f2cb6540c667449f862a57ac769414f829e014c4d38a21016b02d4266437b843e172c49f88c286f3161426f42e586f20dec55642a7812a40648f88055054d0a5e93891e9202249bc1729274829f127c14b8809029e4a740f38506829f127c14b861d00a625840a7889d0dbe381486a414f852e053c115861d00a625842c7825a8a0f148c86a414f893e210c0a7933121a9127e14b880900a625844d388bd0456406495185072322127c359846320fa0afc1b689570c924a3a24fd2a3252a4dd424f4507a3e2015412092a300a625842c78809051e4a0415386b30a0e1d844a6888b0c15141e115861d1012014c4b0869d0a7a141c49442a7a5024a8c1539294917b210c45e460b80a647c412084cc8a0f08ac39e896301a6485c486860b251d13362838ac0852f28ac4d3828f1086333c1149019254647c48c88629006601542ed85f10c0215ec4d3828f05be0a5a24fd1f12032269c1479191012a176c24f85aa806300c4266406380c60272329c65313f1269e4dc89a900e2269c4b68a1e934f01c44068053134e1adc2d081e502e5269e4d389b98096540c60849a7934e26a603889a90976251a4d4c0710c56272c4a349a780e212e4038880d1371261656082f71881191e323878692cf11945b54239847249124b1c22304b5127e61c849f187d255e404861d0c2e253412d8760800b180400241ef83de07a2442c0d308e5210e46688431fe10d0e7f0834289f3221487c84f92509249e27385ca812b025466a435da662109c7eb860506b9238e54c837d159122f65a38c3f0a6230ea455c72306b1226e67c8bdf074e3392442c4f509ee4422396c6430c8e091a1b8c89f0e5a258a19cc33924e108e694d8327231d025611c809484b71d2439e825b0a7a25c2038c04b1822012c4b3888500a601c41b89018910b012c87048738db61e844b8486b809630422f3c5e7294d025604a8ff890ab0394b9747e79156461a31ec1f50625124647c84908ac726a431e8325067a48422afc4730abe158a33ec5c10cf90ede62283b718691f661e2958a8c831904216455797de34bc2ab8d3a8faf0f0c52c479d86722be216cc2d9233d12866918cf085b70b6c3ce8b2b094235323cec49d09462c3a3c0d2e30e770c9c92b44eba36646b427591aa8d931e043f34669934a468a332ca1508e519069fd86c88c2307ac442401f8116014c00f974b0196249a149c65b14aa255c14945958e361e2a2c9c19d14350f1e3f287d90eb90e1e098898485ff0fa40fa953a85b72cbc6b9849f1a9d09165a982f305b62db20fac12b0b2505ce4a3815b05ad007e00f804523b6055a00fc01f08be))) (q (ReplayFast.packedGroup 6 0x45843ee867b01962adca9585650af10266012867b028e02640278753037e144c2f4954f098e17240e64099828e013c012806101320a9c4a186e0854f013c012801f01323a2c0a38de9010219ec034864b019611944ed85910f225a542dd82a70ed2032c29083610ada4fec20a83d3026e53c42c4847f030a276442088fb227a2822153c75902aa0a9c9e28578854f0dfc1ef87e48133013c012801f028e37a4040867b037e144428982a70132557455b88bf01c2032c1c2835f060a58d42b983de8133086400f84b501320e12153c54d004908363c091a8837f152c4a19660828f013c012801f046a018433d8361010a011423281bf0ea60dfc153854107262b9c5749045041a051c4954393851e0804606952304ea0ad4a9995b92eae0e4c46142a781e22c720dfc04f004a018404280130a9214442898b1d0402548c13a96950b765dda094c3e706190096012804f025211e452f87e1003e0204414851b1c8a009431c804f0c0619e423c8e9301be0e12094c025009e474434c8b1c814b09dc5324025809e10b433d801f0102009423288290e0224bc22c8694804b10b4027801f08ca0d8433d8235010206fc1bf80cb2a5620a4333867913960f1c3258129004a3af49e18791014a10542b6887b1e3e3a6c23f8d6b13b21aa468540a5aaba3af44e580610196020422c857909b6029415a86c8804b032ca9580f30d2a0a9cb3095f9087e08542dd85f109be02cc0188025051e2ff44fd82b50e6a563c70741bf885a013c00f8465010219ec06588292a56276c0df82191e265e6c1c282a701c255747a58706837f032c4ed801f010220a40408385101e10e41af81f70c824e1c2ad81be8c83089403086952cc210fc37a83050c8104a60aa95cf284a085401382a702521f4c4d24735a35a425c39a922e8ebb1a149a389c48deb00ac0758a24885b013c33d801f046a10b437a8b1d0e9a0fac29e93928deb3a2c3ae880b163a080415a8a66885b119402780610cf61bd4aa7842f0db21b74215842d0a3607cc47b46f5809e01840428045070a21b437a8ae890db311c10082751d56307a37ad0452db22baa0cbc2bb032e1b222e8c385099e0d7a23cc6032bf1073e2e881ce8853010c66b801b14c90f8607289b5010201fca24838504ee1e2a153cdc1144d085e163857a841b085c5764201a8ba0802078d5b301da03c42144201940616bc436404f841a0ffc4c2804f0eb6080415a82a6840308344c2804f0eb619ec2f1828f0c4a286c2178d2508f1013e1068573041a0ffc33d820d130a080415c82b5054e202c333804f19c20f7c1c08523141a078c4f9404f854e25844a283df292e2c745328fa1009d0a9e57282cd1639080610689850cf608043a88a1b143a2332100c9850cf6178c31285bb2a9e2c744c285e30c4a19ec315823515ca0a3c1b082cd07c20adc13a821f2eae11e437a82a704010c1e1ef83070709220688e833d25c50836238820c905b2a945578a9f1542359c5534399848208dc7fb43078c760e6418383ac8fe3533453e46ff8a8e22041c2420d930a08343ad854c8deb1bdc37a89e0841b02b410645578496481a106ca130cf62614106875114a10836056820c869300741708a38841b26a415a89850bc60a3c10687570cce2c744b0823507d651741658a032b7213040f986ff006220b43f8420d851e261433d89a9056a199c538880f0bc60e141a483d3070a203c4b0855727360d4c4d28ae715d641145748a8f1002083446e45578396155a1a4c9610bc60f7c1a4839b060e23645224349846a307c5d0882d069129c62f190c9059926a605689850cf60aec11a89a90ea22c74533c28f04ea548c91184c12b721c9c95e88c309ea4aaa4d4c9a9130a19ec528c5e30d9d26a658e95230cf61304adc8a508f571e7c3d585868fe3480c8e3902f2efa4b72100caa31566050c5518b0516122c1c5598aff04021fc4569482d8c16481c4168ff8854f0a9c4d44a6588060b2a153c2a701f2481c7fa4a519a4a2eac98e4a419a7e0b846654a21952e5e324f0cd7505ee2cc24c2c9e107fe261250fc6dd0dbe5e1a4c2c2631ff6261250ec1551de9286e2b987d8942f033c0154a15a18e563c8904a13930a0bc41798b0493fb0adc05649e193fa0adc0568b1d04c611945ab89e0923324649c24a0f85ee33ba4fec47113f92826bc28d7293fb02b44fe4a03a8ba107caa982ca93fb2c74a2e826313c127564ea81cd9ea207341c249ed83da07940e7483b806256e441d479d8f3a27b44fe8d5905ee2c524fed1bb16f927b658982f71aad155e574904515ce14c443d4553964a518c69d855717de34bc5c189ed0aa61ab21ccc1eb07320d7a4f0c985098256e481849df81261f3223cc4790e4d1fce69f8d3b093a346239ac735165903be14887f30ffa35d2075c0eb01dd26e61d88be493534144ac79082934b141c28d4957a39e13bc8eb45898b12493a48cc1c3037607a2486c0111be9238e2fa857a8cd7349433548cd9a420bdc57e48c3a556563c8cf48bd90a60d7a3f2c30f0d911cd639a85df0baa4bd23cecd5f05ee2c62393d1a7240e4ac2370c54108511af61e283b11a111a2e3e987db0fc21eca335d1d7240e4bc21bcc4df193e0de2330c9a50cc219aa190ca630d9a0c82330c325249a19848f2466ba1a242f48858661847a481a323c03b20ad) (q (ReplayFast.packedGroup 6 0x18de025896d193637a472745938166164a275c05316c232a4b318cae87331054a4143978faa1f743df41d3872e074a190c32112ae13aa09dc3990275184641189008c0f176c65d933c86430c8427545f181c221922e8c3c3137116fe0258c868b371dec1414593ad7e347a2c7cf7d1795159680387e88ac7125c1e18bc68aab393c64d4423990e31bc6488bc50846324a2a9c99f24da4774192914e84ff09fc97b45279e063c42289c74f0c550e862d7958c851702841d0828b0c790f06153851e85d70f0448142a985520bac649451190de1552283c0c32c4513f65ba8713173d03ae0f9813501d5131e6548caf16c231e478387f92a1112d64f591c28953012c56d44a386464cfc0e641298252222224bd6bf1931070694a907d23224a3c0e092a4887f1184012442d8ce6009213ec02104fa0a320abc4e92189048e0ab95cf0245094e7f6911504a642f2140c3e9050110a61bb8aaa84e3090c138441f804e164a143c287190503be2c680ee882b031c20a44018b7e163a1fcc9b511150f8611289e4873725840298996872725840298a3884231f4c108438d92f222ca1aac0270d610d2636f89b6816f0fa405b4281900a0a0200bc0170d81064e3d78192867708944dd41178202045a19cc5e50da10cb6401863680b301641968a18865f077c99f8976865b128c4c841238246147a190c4f51fcd0c1e31f8b29296d0c0e4b682cd2d810b6638f835885af21443f085f883bf0b5c0ef82d913ee42f216cc32f065a433216bc7e7115a465c19d90ba854f1f4c2834295852a31a41978333233d0a566348339231d077e198832b066644620e9c1f5061907360e6838d2e92431a0e6c497222507062ef89ac832f065c01b803d20ad065e8618039207d0496235802481af525c1ef404f870a4e1c5d04025809e0094055c25d003d0096027801f06920094092867b0156031c06b96bb0cce0ad4a2481c10e9a11944ed84bf2725035e10a80c7009e01fc04085e900520c0ca12860f024600840e68465272658ec3a696bb079a12fa012c125015619ec0cb82b9056a0f7c012952b280a4e4a012c67b0156065c1ef8667024a013c15a9449057200940868105089e12c4873834907be0f9c2f481d30e0e1d343a08af301ae081a0cbc1250196065a0e0c5e9009e0e144ea954f07d21c8c0f181f315260f8455b84b1101e12fa0cbc0ab0cf608d4012828f0fb20704394815509fa065a0e0c67b015617a4014812513aa119454941258cf602ac09284650bd208d4012828f0c960d840e082b507a61c043a9837f0e822c744cd9523083e0b2cadc86dd03e6022428f856d0735070609280d1009e10e409284650156009433d87010ea60dfc4cd9781284a18444f6845900fa124c41d4125809e049415b8429163904960278961015617a433d843903820ad41ef81d306fe5e040928b1c83a717a49ff842f0db20c1a0e0c04f087219ec3ec937d015608d4012828f0e021ca41bf9781032f19a4330832123320a9c8cd4125883e0b2c0f682948157013c25a808108ca074c012867b051e065c15c82b5024a0704a0981a901e608d41a488bf03be1ca41bf82d70155077e1c2973503be04cc76785490165077e1c28c1f03be149443d41c18cf6065c1ef8125056a0ae402784b5010211940e9802505b21ca41bf81c105af4f0c520973507f212841c982d70dee220429392fc83830d24a9581c085b30d241ef8a932a56276c1c28a0d08020eb445f83551e26203c05e81f683bf077c1c24125824a072c0cb4125896a11940cb82b92a560ad40278081004a19ec1ef8151099e0eb4a4b8027024a1f745198384832f00a402784b5010211940e98025032e031ca09819501c222fc4f69635024e0ea43ed87dd0efe10fa0cbc029009e12d403f808108ca074c33d82d907d20dfc05e81550d920d4c21684a9032e0c2421988bf0b36203a16cc02900fe0554364842d02aa1b249e182d907265cd225ac1d3163912a601482bb0c7e241a055c5631ad63a5c53795d31222244c41a88610e9602ac419448f8e3253b20e0c3ad052a291a0dcc1c103720f2a21fc607129d074e232804f087e0ad4a2482cb00ba54f40f982cd0fc200940e983d3091e0dfc21c830d2a463a6c2b995b8891f0e141af84a90a3a1e6c46641d388ca013c21f82b528920b2c02e953d03da0b343ee82b9075e548c11a867b051e192c1b083df075a123c1bf80df2786148422c8fb3096a074c46644b5ab72154a247c43f056a0b3433d83df0d2e26d41c28c63129d10fe027843f00860adc5329449087110fe02780250cf60a3c15d827508ca123ca40843f06fe10e418694250d9110fe11a9223087d12a62b984a8891f09a41b0848f010237a454980e51e261f84bab898f096a037c2908361139912d611a85d10dda15344f48a15092f4b2c19e91a0891f4df4247837f092d123e11a848e892f10e418686c8891f5d5c21fc727087e1bcc23ccb0705ee34f221fcb0905ee34fa21cc0132de507be287850d03dd10b605381070202030c1c181f4878f2dc41708bb087375bec17b882d0f8e1af43ce41d389420e4c90381d287270b5c25090d30dfa0fe2153c5f329fd085e1aa839b03ed06fe0758496824b27241ef8125024628341d64147a2160cf4958409980b6085a012c04f0132297c01291d1028e399c24786032bf6) (ReplayFast.packedGroup 6 0x322c1144183812e014c25896cb03061f3c29a86250bfe142400f825d012e042425895c508ca1f3c29a818313d6014c11a80f3101e161c525818599164a8c8c8928120fa485c2ec8b2c8307025c23295c50212014c00f825d046a01a4079804b13d60ba464592a323221e5c940927320fa060c1cc82270f1e1764a6d80b083074a8c8c8928120fa17643038b2d0c62485c4b5928e812f12ec04b409b8bf618d204bc01f04ba0204034809b05825e6c78989db2b8a038404b89cb10161d0c0c1888505d9060e029880b13b6272c2a0979b28923c4c30d86210e86159c1bc85730ae21d3c2908a9307760354a9582190c96196c4b788f1057618541d7876905aa04dc2678153083e060c0c287ff2e820dac105889b041616040b18181107a20fc410891f16de0cbc5f1418580a60fc41f7818506d633a45f083a719f906160298b7917620e9c5a04183a892014c16e8183127224f442088e1112a06141e384fd173e13145d243c7ae220b84bbd418380a6060c4208185065e0f1a0c1c89103065c44170832f04162dc20c1c053065e2ec46058d6f19ee060a16ec05317260b7449c832f8fea1e6216ec841030a2df216ac3bb026a22fc4ba897e826b009c09a84331289025e1608f1301c25e6c3e795c50136007c12e807f010208d40298a9d00560b540298a9d197223bc78980e115265e6c2b882ed0bc625bcb588a29051e17fc16e851f09b604cc13e960516ee29bc903809685bb3c4c0708a292f360bb42b88a932a56518422c85671072152405982dd07b10b561608053013623bcae282d506033e8415d42d59e260384bcd80530ae225bc17642c18176007c16087070052032c2b897048583012c065809b0582272c3a78573003e040403f8219014e11b41aa85712892014c2aa8155070612840fa970506010b0600f810100fe0864053846d06aa032c2b8825d05fe026ca24805318f615cc13e855502aa2b3213ec5e50d9d026e10c801f0446026c13e8101004201fc02982c107d637a460681f502621f843ea87dd0c862674bba87710dd625142a442c184fa007c111809b0042032c0298f2d26a2570416088ef0c2a272a13ec01f0446026c040825d05aa276c10c93f52f36008411185e32ab63a9431f894b145258d413e85ff0cb20cba13ec63f00423a94aad82230c7609f2197c5bb0c3610bc19743d9a9da14940e042d5af36571416a409b810222fc383809b1e250c8604589a68593180448442a58c461492149c03913f10a0e01990b4842f0ad43de863f092a3f020fec89911464dac41b8eed2c5611d4b3241998e9e0ce2094c63924024c0a081cb6705be2a8a075c1ed01d503be03d86b908ca01ee077837f00f6014c08181fd033208545168b9704c61d6c3ab94df0096295c48584a30646327c093812883fb01ec0e5819982aa01ea077c0ef0226040e03d80c902a903be232826300a623bc65c84b10976126c03d8137046a0d84079819905d2040cb4e962303fa06a4b3585032e5e575c2a68bab2836417413f856d0aee50d428c821719322d7464b80ef0a55085e19080b1082d07f603d82630206014c477819905d21a14144905d0976126c10b410380920324081419980a623bc06594df057e06640aa8a012cd506664f781548217369c68741038206042c0fe41478096323a03dc26300f6051c30d86210eb61d143ab8a570332044c152828308ca126c0148361053e012c2b0845f1dea242c2b1428380a610fc16141998052014c06582930192032c014829f0ac211b40cc4147828e09ee23880ac828f01ec0a38113054a012c25d849b29be085e4f583610fd1066677a8636828f01ec0a3854d175607320a3d4df009615c4064856108da03ccb9f814680f709ec131836100f6186c310875b0e8a1d5c0cc874512da14220ccc3af00a60f941ee8a55042a03242b9856d145a06645cb81132c46047c22f849b059201f482e8379102a02cc24b407b84f6098c029807b04f60ebc1b08053042e044c24d84bb050617c425a90af09d625b46f483990ffa15dc1ec44b5914e0a0e10b811309762eac10b8113097609ec1d7836100a6153485787a7096a08545cb8398842f0a0c10b85f18ae22eaa1ecc0530c6e089c2c7814527520e6602597191951085e14180c904f6229c3da838507b625b410b887a850703241f2827b84c6032c0299733087e12c424d969d07fe0ebc1b082830c360dfc3a2875704f60e641ec856b28c62c945f785f119da33fc4968d2e8be3014c6aa8cf31a0e35645ca818f02c20bf41a7971084f70afc02989bf04f609d46bb869b14d90e6615f962307be0854b3589ef0cda17c4136428380a65ccc21f826301960ffc1b088ef070a0a0c1cc83d50c821484027939b0791190606583ff00a623bc141839907aa32e415f8661051a008453d86408cc3032c1ff96232e66126c02982bf075e37a43f0976f06be1ddc2a6859287330f7c4df83c90c810a0eb3589ef01c20e6211fc029169e1f444ca8282828f051c7f690bd047e4342127c7470eb2093a0a3c1472331180e8e18c8c8593292c16481f686a7180c65f42118fc20842145c353051607a2320cc1f146d035e15980d68b1f012c2c7463780a618da31ec50f14210e8e21983a303ed089e0258053044d18d6163805b0c6918e62f985fb241105a66758b7f02d22dca2aac04b0aa9))))) (q (q (q (ReplayFast.packedGroup 6 0x88c04d8e492322258c396896d128a081c01886dd04ee039a04dc2230e9e08d404d8efb251a49e4396958f128a13a436e928a8137088c3a4873d0e9e188430d823500a6481c11791eb2502258c396896d128a081c36f86dd058a09dc920927f2cae00ac43481fb11ae18443694099815e02649039214813302642d285e120ee47ac93c8091013502be8279151231245941638e26811f008c3e7801f04ba035c084823501e602bc07b808f0202413c8a8918b2312459401d81348203040404c87ef20cd03de079801f046a042407b810d020a04fc08080991d6e419c0fd80b10e0e06a471c4099965a41dc8309079008217ec04c413f821a041400f8e4922a245940fd82c7003a1c1a07bc0f7209e45448c5916501ba04d6b0785fb00b61e34b3c40f781ee0404596813e8203177c2f0928481ef486c19e90dc815f025c011801f04ba028406b810d020a01fc040823501e6088c0808135015e1654015817d030a060c72491972176074c07b4183844605f43a5958f10be2b3441a8182830b08bc0e98a6e830704c41aa960912d23bfa0bec1fb129208bc72485272b1d02be084808f0042028c0f8827f00a603cc0be8a6313f2217c41a88a1015e41dc840938d207105f68ca904f232e46248c690bb01ba07f49c6413fa1020cf481c4135803e0974040811783be53c44bb410188ca008a06bc10908ca264a05dc0530fc5008e050801f04ba02ec54983bb00461f3c310809701ae1d3c3998693003e08d401880e1a322054c94040d780d2007c12e80970142008c05d8a9307760204029869301ae11fc671814901c2082c6768d3702c21ffc0bf8841112255b4b5c8d3b0aee2962070c05308fe052440085311521035e0ba94f1047102ee011801f0142188402980a7019202ec0aa838301ae172401489b52f1e091c3d1870481af007c05380a1019202ec0aa83830e92008c310861b04b6035c37c895111b21cb407082bd12d9035e05383830202007c03f808100a61c1425f968f0056035c08b80cb2951035e06b83e481770324011801f012e09740838101003e08d40298135027e11fc52c80cb01760dcc0a183db12fe0f9c383817d03ea29bc0b6d0bb02a7012c903413f826a041c08080a702ea1d9c3718db71f4e0c9c76d4135817600a400f8053052a11fc52c83730786077c778817c81cf1c644ee40e181961eec1f240238046032c22d896d05cd008e073801f0142188430d809704ba54ac54989db022a085401180e1026a079c01388f901ce045410a89db2a56151499484dd22c20d9c3f08473151a15e209ac01f014254ac54989db01ce045410a8023004e3c64177813f0b8213740b6875502aa04d209fc2e708822512070c0270c421cf43a480e105ce14f4069894481c3009c50f88f88047007c040807f004600ac1c982e10039008e0738115042a2a4ca95801f0142188403f808104ba008c2239431088651cc37a893105de11cc070874f02a6085c0ef40e18faa1d84722851a8143007c03f808100a632e454e80a12b8a060c01080bb01c21bd422188d908e503860c180e1014202ec08a8215003e0204010808f2b8a025c12e823501e61f3c5d5854d02a60614147829125ba471c852920325f644d41fb85e12b1e02c402d813f10310616025854d1756045410a823500a60a4417491350aaa089c0a2858e8307571404b854d0312060c00f825d046a087c11582e9215e014c47780f305120612115c22b00a623bcb588ae512de17fc32c421f8312060c0298a9d003e020403f802b11de0974080810705fe0b54144847105fe48e463d84bc8313025c5d54183812e2eac05080cb13b6007c0408053153a01fc015809704ba060c5118189043e537c1ea839f101e2ddc2c3854d0451087e0c18053153a007c040807f0056062413a80a10196276c414828f012e097411a96b115ca3a9433d821f0bfe180478c854b2b8a203c9e283a31ada0a46029847f12820df44cc4189803e097451180a1019654ac0408829012e08d4304806900a60afca0c96b115ca087c3008f190a962ddcae281890539060e05080cb13b6014c477809703060a4414682bf2d622b9433d93fb0bfe203c0fb421f80a65ac42a6821e8523028402988ef2a460394ae2844917ae11ca0c1c01f0102028441480cb00a62a7403f802b11de060c26d8291057e0a340728de9181a41b2148ca9d11de178cb58893f26b1060e06580a100a623bc04b801f04ba08d4304806901e6152c1778183051a0afc572867b1e3257140c492dd238e429465b923683130a3c029847f12820a440c483770f2d060e06580a100a632e400f825d01ca1b9c9fa822911ea2dda050c01f021211940c182bf29be12c43e7810d020a014c54e8cb911de025c03f808104ba0b045d0854b0a6a0b7401080a10e220cbc0e58684865f29ec45585e510f50b762a5853517420afc0298a9d197200ac17f83b305aa5b2c5268a6c85ab014c65c97690dcd0b0600f84b10f9e04340828053153a025c03f8081058200ac2a68535070d0b0600f825d266212c4ae284650212060c15f94df0f9e025c02982772d96153429a8bab00a60a3c54e88ef046a0b04284827d0cd50b06bb482a68307025c00f825d0306012c2a593310a42126c034805318f6131c4b68de90732089c3fe95092c31060e174804b012e007c12e89eb0306) (ReplayFast.packedGroup 6 0x58c01180690096401c191889110821b52191c1a900a6126cb5287f30cf64a643eb8307a65e34da154c05301960a8602590068503126c02983cd08fe01a40858031041651fc42088912b7e15dc520426584ca47242e991a884cb17542f092de849b262c13241e3849a078c866424da19a092c126828083c7012c150845f219a11ac4d782a503c63fbc89d90d900aa03fc13542a5854a11b482342a5a19a4534152823d21b10a9622f913b054a44c48a690cd0baa26b2152c455229e4534866824d229a117c89d869f219a175499e8f2710cd0a86903912685033fbc0f1914c846308d400f41e3a19a007cae2912704ba017c884407d8a8201f20e2c80d146107060e08155000a188c2b9854c838319bc33980050a42188c0e08573038a1abc4eb86b50ae619cc44b84330a7a1b220e2c3e90096108a0e0c2a1000906ce36581550aea39020bec023030505ce2f4817d0f55055e0ab8f3e82bf03440d9407b80f60e2209fc0ef04cd03de0cf84e480cf050cb7240198032027a031d4e512450016339847100c603dc002825d0c461adc02985250551018e07b83550d6e1ad435785e300a625844eb865f08b2161438e8066800b19cc00280f70c4608d41aa86b70d6a1abc09f85a108e2078c031845913ae14f42c582a502e60702031c13f0d6e1ad42d081e301ee18641aa86af0bc6014c4b0865f08b20dec031413f88b203dc1aa86b70d6a1abc2f1805312c2275c32f8585027e1a2c033c0670a2d04fe35786b506aa03dc4eb853d0866116430c86230d6e014c0319139009627ac4d988de800b19cc02989610d5e03dc30c82810c460d5435a815f0d6e178c4eb865f071a10cc38f8e9303d6078c0e280050b420f74517832281ef19cc029808b08e203dc02989610cbe24a435b830706aa08c43ed86b50d5e04fc9e283652dc214921b2cea306c90aa67518716827f014c32f86b70cde1e1c2b682a881ef1adc4d383550cbe08c433786af00a632043bf8471244604fc07b42a985520f8c07bc04b01ed08c635a85e300a6258411884e7129a18a21b2d23d15810d561f58053065f19cc0d040678c02018c033837a860f014c339813503410b1e2f6903482a7054c8b5428580ae09ae025824b2759054e8f0828504d6054c91542958c020a462f29638850b0a14805823b006601540798077103e216c14a829124550a56019805501e608ec03b881f10b61dca148c46320d64cf42309234850b402c11d803300aa03cc03b881f10b6044c025877313f248ac2ed846f246909ae1428023246617d4135923100463a7c9194285804648cc0298461021248d482e82bf2ced09ae236906a807b461413580410072496c839803d08de49b201ec26b230a00f493585d523ce17d411e829524c61a7c309890f10c6461401c90730082496c01e926b052a498c025936d050909ae8f3803d24d617d48c2823d052a498c11bc04b150a366201ed1e7046e403c02a918504760a54931803d24b61784326403dabae00f211bc2c72b8a496a09cc439037d00f68c290f5007a403c0118f8f060d00f609c90f523ce461411d8055007a08dc92d403da3ce01548c2823b21ea0a54931845324be11b4235907324da03ec157803c846f17840a4826a8273479c8c2804b046e04e4ac7925a82730a4487a8139004635e209cd1e7230a08dc025829524c6403c07f805508a6497c01e907308de49b4318811c807b0fec01e821d012625a441788311022207c09c4291a30a43d401e829524c6479c92e805b009608dcac7925b065e176c93695c5201e03fc03b8825114a329c148432fa30a0a54931925d0096479c11b958f24b6016c17195c5201d0c1e198924a85c7012c07f93ac85bb17d43b9885b26c221649a685e1046e012c9c896510b550a5614a846524d90b560229346852b113422f925b05aa49ac233918523ce1dcc42e88630096178492f935310be20d442c936b269a08dc839829506da3bb4171900f08ea595c3e7925c85ab479c8c28237058e496c2308463089649b4839925f0d42254a163d1e7230a054e11b815285830adc1004295a0e60a548c2429f8096155a14ec83510250a564b4925e8523115492f428b8046022a143c5d909990a1622b925e8507012cb4c425ba67a219c42d85a92c4908e64a38465003e1ae2117c5e50e9e081ca2b422b81264dcca6c94ca844f00a4401861b0c420a7a10fc6f91289085e3e991f2840f1eb43d0853d124d07f602a823b050507c6045807083a724ccaa541cd8bb6194a0dece8529b239c20c4c28b060d0616022970c8307098400f4157830613dc0ab4183a35613b485f417d900a17943cf865d0d5e0a1449340c58bca07dc49a80c4827f014c4b083d6826b548cb87410189664dd207bc1bd15a1035e0b083650aa102be03f808106c20e140578155121a0f847d083cd0ae615dcaad84090792012c1438602815f014c527847108d6008c057821927ea4282057c0531756153431b8fd314d6012c35481cd2e6232a2050c053004a537a04dc01f0225025e011979b02225982047ca630d99008eae2808f003e008c05080970b86041403f8081021a16541b98053170a0b845b3804b289209dc5ad4099856a3f0204bc693011f008c258801f04ba028430d86210046035c08681050212025c03f8081046a014c07987cf011e1d3c39e87490132)) (q (ReplayFast.packedGroup 6 0x3ec9d6824b2179021e12191110c12021c129828d222e1a7c1544243851a445c3508609010e094c85e828d222e0adc88786310486219c81d42b780be112c88542a9a17a017c885828d222e114c236910f12a640ea043d0bd00be442c154828d222e0a7c888869f08a611b4887903b0c624efc4338915046a4dac04382cf1dd90a7e02f845f2215090e02f84632215017e868828d222e176402f911504861a8485e87731d82216a138d367269a09c202fc29f1fda02ac02f429f853e42f2154c2a9019602b4154c2a92216012c85e82b7222a008c2ab8fec856f42f402582a91552442a154c0530096323c1549111051a445c35091150046118c7f6903b0896443c1b690bc8553014c146911700961a94647428d856e119488882df00a611c4154828c85bf11c481d8465222203f402582b715a10b3e23b910c856f11ac885842d00bf017c87b42a98046044a150d3f50169017e02f90bc851b0a0c88a428984ea0b2a140c76d111e247ca0a406384ea0e940f6806284f709d415d426f8ea25dc2127c14b166508fe56f8fbe84730fac05a41f180a607c20ffc6dd2859066e0f6819b02b106de029867315a106c624e947c83430d8c17e833e8313012c6d88c10830f0dfc16785908303104c2d795fa82d317649a94101901a04020b1c37f003d023e203808e8033014c00c4145804626f2027c521009d04fe2f28348822f38e43ae410b8bca258a081d04f240e41da060c0cb015902d605a80530216290408180c12e42082cab6889311fe045c9dc852f2e69045e05a80530206042c520956d11222104060972100964194b9a88c500d20ffa085c0b500a60304b9081030aee5ce41e185332e69030605a80530182042c2b893b8822b082c1e183732bc24fe2085c0c1016a014c2bb9739016a014c08188010b1a082c02983c306e6050c0db816328c6029c44888930936210442681130fbe01a4aa140c18182042c05a80532772040c08a8373022d048e0ca969c822f5aec02991c328c614c467141158182042c05a805327722904081811505c22f4408b8bd31985045e05a805306e6040a08ac0b500a6030408593b91482040c5f8837300a62f4c69040ad80a602b4161410b816a014c1e28a40815b02b415d40c1816a014c02590650182008c1ff40c18182042c05a875314ad042e05a8053198e03045208103078a0dfc1b087f504c6044403481692946148452b410396ce0b845c240c1816a014c1308cc6816f1b140e086c2816b068405a8b1d021602d458e80b71ca6501c060811516120f142148102822b03040d08b1d1342555424d8115156503060d08b1d05be030466589a12aaa126c5e881158786598c08140b7822a02dc0814115834202d458e8961022a2c2433889f104de555455f837f0a422acc24d887f15dd045658e80b5078a045455f849b28c60dcc0814115865e2c72066c36315dd030616f8375078a033466140b7834202d458e847d041e0dcc16f8961163a02d40d080b7199656fc44988ff0fea1a3466080c1021712645d740c1a91214c466140b78c4619c44f8867704de552c36084010d121d4c24d832d131a0ebca318cc4815f01349a340198c7e006410c80af015a21544b340af815e007c04082b5021619e42098025022d02be00c863f10aa5a2200cc27b02fa02b405b8fc104f6008c00c810b0f7a08fc00f8465015d02de31f80ad10aa19d423280b701820f9205bc0ad003211942d9827b0046042c05b801f015e18fc1bf80df0fa237a47158123196102de01180b681af03bc1c040b78ec6102c3c28228803302dc00c80e50cf625b416840b7816e00641f5810b0c7e035c15b846527a1035e4b7813f047102de01180b7028a25b205bcde90033006405684650c7e0a24010867d278e035c0858113013602dc057837f02aa225c18886c8816f02b406b810b02aa225c0ef40ad8216035c15a846b004a05540ef4019803219ec3de80ad00460454086801f004602dc0c141158c7e5cbc1f48189030502b69e380ac803319ec00c40bb854e24c42a540198c7e3aa414480bb003208642a240bb9d522a2c3d8863f04461f8439080ba81af279c9e380ad01ae18fc00880452ab6105414640d7ab0e119401193c7042a18fc08a80d72e5d042e2f487b71f82042c011814588d6035a091c28900420c42085c5e913fa1edc7e040d7804a060a05dc6750eea1eca05bc37f015d028602982a1014205f2051c0e50dcd0286029847f003e02ec10580a10e320d8405180b7010201fc065849b1526008cae484132b0e16bc15f82c32d2a0ebc28f8123147a35ac354816319c634dc67788911082035a05dc0b70709028e00f807f0196126c54989db014202ec085817d085a0afc58f80a30abe093c2a6413380460982085c51b0a32181421540bb803e032c24d802304c210b435540b7803e01fc02980cb09362a4c0508725016e10ac1ae85af06fe153420980bb0a3502de02980cb09362a4c0508725003e0d7c112808100fe11fc03493e91d9e14842618133117e045405b81ff14b202ec203958705860ebc671814509fe236c42788450362075c0c040bb8d56009499840a181760aa4029847f04160a0408588411122012c8038163075e0b0c23580a082c75c44183410b80a611fc105810b02c601a401881868503014c191828114b10c8e029847f0216) (q (ReplayFast.packedGroup 6 0x68c05482ad011a119c2268de71b9e37543188f7726d6226448a938d1b6602a46dc80a9055a379c04688d51f4237220d1c0a9011a17140d181c30a9e085437784fb27a61bc210ac0a908da17120e1c4ef0385068e05485c50346070e23686ee8347023415685b50bae02a42e285c70082103c44c936b1eee02be22d85ac815302a404682ad0b6a070c2a785c7015e1bbc0d182150b59068e2eb858303460c22057c453015e16b211ec5591a3908561938214815f160c77688bb106e070c2a78039055e0cf4afa80af0de1070e0e186ef047a0b5622985ac847b160c77688b7103a3f2c0d185c6838700ec20840a9815204ce2c1857d1a3e12b468640af835202ba054c0a9047a0234099845f038611347a041c38b0639540d1c5d7055e349a099c5d709ea113446340a9811a08f42eb845f07d202a42c1844d1e82012c76540a987d2023411e85d70b0600ec20884fb0152113409983e68153165c0d181c30aee160c2bf857d089a12c42b58f7f164230140548eca8387165c2be8d3a8377160c2c08d1682670fa42cb81a32be6142c287813305aa01140e181bb07b20d540424133847a113404685d70b06012c7658d971ece04cc72e41a38b0615fc2be81a31a990fa637b808c87cf37c470c82af1d9508f6156823d08be3d7211ec2ad011a177401d83e71f8a13d41848f8d047a0fa47b9423d855a023411e8fcf09ea16042be943f1132227c45288e904de14dc6d4873101563c321f4c583090e34321f3c03b011a1774156857f0afa129429f8f8d1f6e165c2ac8d2e850b0a149f8423d89ea08f21f1c8a9116a113c0418f40855b11ac15683e3011a1774252847105350f8e22c84650b5908f62c0857d04790e960bd88e90a750dc645188610996171a184c083116256ba156c4650ddd0aae1248292853711942e2428b810611642d642858556106211ec371287d08566bd867e811b39fc0468fd90a0a11847b18469089e37ac7c885e1094905a67bb935702d1023673f82151bd608f47b1808d071608ec757426f8b061604bac42158a0a09bc42c936b1eee0852137c08d0066176c129c04b26c508f611e8deb08c6141211ec08d0a0a112c1b68f90839f0b1405a408d9b5a02347ea823d1ec6073c11a828a847b117c282408d8a0a023422f8f62811b37bc046979880b717cc2c18581047a016c4fc843108410236282808d08c63d8a046c505011a08562288f90811b010c2828109011a160c2bf8631086e22ec43082310e95023614d82ad1d8e023479a41cf80821764282838b1bd611447c88153881a22c47bb4133809601042c185810496015c4fc843108350246048809302a5040e02b82e2818f040c06380f9026646248c5975f232904ce903928324f2048e2ed8284818f404c9038ff2804b009416140b79ca602da052c0a500a60bcc690409b8196026a052cc3b014a16fa05cc0ef04bd0296661801d014a0ebc05c8ac50ba102e6072821513de031c09181ce814b02e4661801d061202946f4805304c604cc1bf826f01ad02960728ab701ca0b2c6f480a50196094a052d523014202943838de90d2e5a54040815501ca0b2c13a87e107f2151439c89e3074a039c08684db13823a6a129c02301be094c05643099986039416582751bd21f84052801d042a27bc0638123282607a404083e30936212c2bb813306c2518c184856d09c10c266108cc28173330c0298309017204ca184c01d198604cc6f487e1014a0e1434b9523184212dc5d5854d06120f9c131808101425a54a7696bf172a2fec6ad83951aa10f9e2f283dc861337a43f080a501ca014c37390c904c60204383830911790f8e03f80810f150f76029802301de18aa1e5c805079505ce3dc802902e50f6e52183db03c60c9401e43db864e261a11cc3d504ea11ea0cdc2390335035e11c80d6830f08e40c343d984725bc203dc23900f505ce11c8172837308e40dc409f8472027a103c239040d08be11c822e818b08e406240ef847203ba0ccc23903310f5e11c863c874708e41d141ef847207ba0e7c239039d0f3611c8918879708e447943c984722922085c239021507d611c81f4878f08e452a43b384722a32069c23901a50e9e11c8736874b08e44ce439984721c421c9c2390a11064e11c8192842308e4108438d847228121c3c2390b210e0e11c86e2867308e419c41598472056208fc239023d0dee11c86c686f308e432d4377847219421b5c2390b090d9e11c853c86cb08e4273435d84721352098c23902610d5611c83ca84db08e413643498472221a123c239048d07ee11c81fa83ef08e40fb41e9847207a2197c33303c50cb689284c086470044010893a814b004405242bd8baa238a0cac3d304ea0af205cc239136a0394bb694810102065421f8385131202e4429431187a6018a183c37d2f1904ce099825e860b09d49d842ff8df61be405142df81ca26d4a8682ff04ee1c1c12f42cf99ae0aea15bc52129450aa6a8682770bf1029601080a482eb05d47448510853f012c66a899881c719c4acf82390ce2201407186be8027004c1828a0a851b1a3cbad42538f760f9413a8e7c848708d400f8ffa810f08e42f187490e7a186c32d895114a9017e02f910b08da021c88a805f221640ec12195c51fd9090e85e828d222e527c42f8835051a445c14f9111217a0abc40980090bb6) (ReplayFast.packedGroup 6 0x5ee041812d023604cc6d28601011a1794036807909ee1d44314804b043904ce036807909ee05e40ed412d823601b403c84f7026605e41fe8d828237046c09685c6826701b403c84f7007e16042be967f0345046e08d806d00f213dc09683fd0d0d04b60068e650105046e00680430046532404140a9810601b403c84f7007e171c73c82c901523972041c00301063654036807909ee39640ed817b1dfa02ac1fe8f708107000c036807909ee00fc00685810afa05e429c88e9113e103c2ec84711ee501e6001800d010600340d586ef00f239946c840798356395404680791eae01b40bc811b0ea20cc477b411b8c0202342f286ef045658cc314869d0d761acc7ae823507360d9c02585cb0c5e132203cc1ab1caa01e40258f5880f306ac036817910be20ac03c8e9080db0034036813300da023408d95e90dde003402495cf099e3d3476a812d0375046e0e4800c81073cec23184d880db01b408d80828297119c26c411ba7a60032036c003001a089470a823b13ea089471184e90006385404685810afa070c08d8e2d00da179430085370e5218a46f8823500961d9208dc2251afe388c274808d0afe16044928899269a233c269829b02363804bc08347029508ee1128e2309d2000c70a86f1001a02342c0857d00a604240e1806d0a6e1ca41158e2d07fa37c2115c5e52ae10896741800c843b08d4ac741db8b0215f4b3f8dfe80db15fc2c088e511d2233c44f806d09a107562348fc48007003423381d50356003437785b5000602ba0eac471001906f6019823b13f1000e2c185810bb23ddc001936b0836226435341bb801a11a422882ad1eb906ae04685ed206a00320ccc6ef02a7119c006414b9dd237da099ce1108c61bc2090c00d1e9219fa041c0830019034e00684670d45020e23386f080db169c207400d81a60032013c4f12f1100360368567001a01b401385830afe12b46a1400d801a01b401385830afe12b42b98bf8801b01b4013808d0f92160c2bf81db03aa1f1400687bb095a17dc6a5400d804e01b42cb8121001a054c0998e1901064dac2328899285638ca099c00d02a606ac27b8f2880db15fc2be8d2f094e01b42be8d1f0ad61f240ed81d50f8a15f42fb8d3a82430dec0908ec2825b4d7414d4121804e12b425d84b90659034e2268027801a04842da85d9004e1bc40a9803b011a4fc425288990b5a233c069867f053604b2069c153001a04842da85d9094a16b4099808d004e1bc411293390dbe052c38d86870e92034c3a4897110e60d944a8414b824216d40a9800d00760dc49f8413382a6003409085b5011a4ff41da82b1026619fc36f85c72bc62aa43434133811a4ff41da831f0b8d04b6139854e82430234aed85810266153c2bf81bb011a009c307867f0242134c46888e7025a0ed42be8729029614dc2454133804e04b4014808d0f6e17a437886dd2b860664af7855b02661a1a0ddc027025a0ed4046860f0cfe0034274848b2bb6052e0468753062e193a096cfa10de1009e00681bb0b6a17640a5854f02a615fc013848b09ee0c2411e85ac804f06ec2da80270d0e04b426c808d0296153c00686dd080e142cb0f8472825b054c006803b0509009e046814b0a9e054c00681bb0b6a176436e803b0bca009c27b848b0e9e57bc3c487a10f5a1eec1b28029076a172c0d582b1037a08ac30686490b59009e04685e50296153c0a9800d037616d42ec86dd0b0615fc18485ad1192587c013812d27ba110447c82a70b9608bc300851c837702340a5854f0dba00340a985810afa066434384592c4216b4394874f0ea2020c245864f116e13dc1d24199801a174c0a98459094a16b20a5c153001a13c4bc488d3103a22d444f9403051616d2099c8d9048d016e2f286bb048e0d94314400d801a160c2bf805b095a159c688405b894e15f4099805b1c2204f65f7814b1a3d04ce22f800d80b6054c00686ee80db15fc2be8bef0ace2fb2006c6f1006e02342c1845308d616b42da83fb0126020c45d883710c257242e386a3043a0abc99e95f5270204f4036800c80b7023402d95e90ddd016e0a9808d2bd204cc02d8e548267160c2bf857d1a22159c689405b83760a3c046805b2bd2121c7a0819900721f242c181db03aa1f142ed8f771d9604cc45d88370bee57d20ddc5830afa012c64684ad190906662328f5c80b7023402d95e91e75016e02d86ef03761a1c0cc841883775714351826f033322a445a808305a9016e0cc805b037622bc43082ab07c63d720ddc1bb1d210aae0cc83271b2202ac77b8e550bb6012c15543278332527c72a405b83323d5c20c88a9116a020c7a0805b089e3d7202dcf570b9e395401c82af00b63a420ccd5e90119054e04681531b660664af48dce833336e4193819902a636cc04684e91bb2570c1bdc56d02a90a6e36b812107e906662e28ddf00960a6c6f3808d06f606646f186a102d211346ea432780820c9a1bdc5c50afe15f42cb856b1a5d068e2e9840e82a717140a9845f1b9d054e0d185c5011a13c401f84f71bb2377c36e859702a6378c2f281990e9e1e843d687bb0a860d94014850d06f5054e2e285d308ca11346f381531ba9068e0d18dcf007e0c9e2e2844d1baa11940548de68347117c2e2408d8346117c04642ad9eee3d0210ac4511f09070e01a803f1afd02a66f28f76811b)))) (q (q (ReplayFast.packedGroup 6 0x12c2378455207243f40498827106221d408fc1cf05f1046e025855721f1045e148800b11d903d60c480531861035e23292e480db1d0403686f90df622e2062c24b04aa42ea004c0fb0bb60a4c9d6885f00120a7200bc0c506c209841b080c500a6258400f8a2b1012005cacf81f90d7e43541ac86df113a17b4038401786c228ac06290d508ca1c6c3af805312c2005c36f82d881a7119c15f40c580162742048c46f2501022e20e847708aa4a3a044c04b01f2337201dc00b04c5009e23380890046014c01383dd2b25009e0119623004e1d6c01d83bb0d2500ee04580270eb6022422f802301e6012c01d9285203e42042ec844d13be4a4a01dc96d004e1d6c01d80b5004627bc0aa9039067a413a01dc08b004e1d6c22f803b089a008c809927b06da462201dc04b011603cc01d80912c5620dc451891d28061bdc9b940918076022c2eb804b01e6541c4b684b1004e1d6c044845f0bfa008c029844d01224054321869b23da0b144f782410442055494390fd0e5634b4052408b88ca009c3ad808908be008c0799283255241fc2ee808b01261134948408b8096407483f87cd2505009e02980230112079c0778a5300ea17f466f962308be1f84258869b01ae009c1af808b1e9629ec4b6408b858a1e6c05240278112008c2fe805301de294c258869b01ae12ec0728add00ea337c1b096230fc24e14244835f1e16012c4df80270ac9022601180530fba1f54045897b2ee100d6a6383a30615002e06986231756022406281c1101a040401a80110972002c176403581a600d409081c10c4612e42b989c3022e1492069c623024200d40e08089018a014c07a825d046a05542bb814b026a034a07ac18504bd02be15f80af05850316aeb80348113022449b8034811300d402981c9011102fe21c8d79037d02be1ef8275016900d631180f51ca6187c30c81210382014c4b08235006a1aec062893503ee117c0628bab015e12bc02984670ad602fc108801b087210ac06940c58d762eac025805312c21a7419c8467018a117c13f80b306d6172c3178a070caa2474430811b0e96431c27d91d68237425c99e91ac818b117c05fc04b0d3a11340a78151015646b408d9280806b00d405bd523016900d631180f500a602dc10988051756186409080bf084e031401a95c51d462bfc57e8b0315462c1c584870d06fa4f0201ac619017e109c31180f51756012c09081c10d3a08d401a81c10c46270c07a8bab0096048405584bd016a52bc5bb40c58c4603d45d5804b0c3e04840e080530d3a08d481a8035272e02ac021814516ee12f205fc6230382270c07a8bab1ca6012c30f86190242014c4b0823502e203140a9903502d2172c0bb89b301a202fc067821b29da2bc42ae811e82ef4b748e38fd32b1d054e4e181711756054c0b4c6e910f5054e025805312c21a742e5862f02a626cc15f82790169054e98d91c710ce42920a8d58f2382475499090c6829f012c4af958f25ae4bbc435902a82971c04025813309522b4455892f121624cb41c591d68267072c161412d873a069a062c61f0c46014c4b080c5100a57ba090c6230a9a0484311880d016d048e022953d03720542090c6230972153208dc331065d03d640684b9016d02260a79332806b034c01a920720564bbc96989d30bb6015c31882e301124b5a01acff9235a47548db8035050e015c318957d238203fc044c4510111034e85780d320b23fe48d691d5236e03e4baf40d3a40e40ac977860b02464b4a064c74f01920e8447640c983ba15c43118700815f0f2c38040a98e9e1dc44778cb9045d02363dd80ac811717941b28626803b0b1400e88b880030004ade4083800203d203cc001120901b63d787a303ed016e21c8312807f074c29140278a4229d44f5400d81925aec0508112800717941b385ca80030034000800328b20662001c03f004e122c00681d5011a00042f280030c0200fc013848b00da016c3138235001a012c2288f851eee22ec430874b1cd9016e000808d0e9200fc013848b0d3a014c31186b312c2016c1b389290c8a012c0b48f8480db000c000803f004e122c300808d0bca0034312869d009605a410a402782a60004001808d0bca18043a7862511da070434e800d0b6a012c0b480ae8007000c013400180060004013c15309b100060a98687004e00fc24581ab0dde171c03c864f00020234036854f0a1607fc271851080db01b43788319024101e603c81ab033101e6013803f02a6122c2e3868700f21bc4036854f0a16138c192867e80f3054c01f848b03660232013c0790106046c069803f011a009c04580a90916153c3a9850b0a91022e013800d008600fc001808d09b23dbc72c8f6b02121d4c1188041011602142a685491d2a014402e859f0b3a07bc02580bd058a0af2013c003001a052c01f808d0152122c2e381b30de21a0c01395ff0ee5046e001800d0236362c3278e651df9046e0a985c7044a0cc437840a99cca0032041c003001a3dc43438e651b4901e6001800d011a01e4ae486ef1cca3cea03cc00d011a0b1c6c8406d89e25e4c492403f825a04cc739808d02ee1d4404186010bca04cc08d806d00f213dc01f85810afa171c6c1963302f218a40548539046a0144b1688ea82ef04cc08d806d00f213dc09b852102ee2df2099c06d0266046c0bd83311b15) (q (ReplayFast.packedGroup 6 0x4200ac0c507a100460088047009202ba008c04700920afc161805900820054008880507aa00ec146803e80770164022803b07120212026c04d010b023c02c404d809a10b40234041810a0104005805980b20552020c0410109025e18c9256810b0e04042808f808a01340384085942602d4072808500320b2a042c38121aa0394022804d0092003c4218c0d018d016602c8047008a284c02ec9ef016901660238045009a012402c802504bd016602480590266011a02cc047056a011c0248300808f03d4023800b251203d4023800b05d24282023c0f500830114131403985d202d201bc4f9000900b601680410072424a016c647235100367ee808f006e0034ae28182801b0034047845f006d0036006805901fe023c01b8fdd2b8a00b40cb95c90826037c2d785b700ba011c4e582e70142110c74589c52bf1017606f8091299e079416880b4808f258405f400d811e00dc7ee8a5d00b200b404780371fba00349cb89611af2039c04284390a8a15cc2b885670b32043c0968354801b023c01b845f032e3f740478037003e1d1c3ac875300b203fc0b1802d082629742d785b10b6e01740068571043215cc08788f10f06061c161400d9fba023c01b84130b6629740cb80f30a42024400684750af2025c3df804729be1dec6504097832e3f740478037012e25b41c94097875e1e24ae28361051e0f541878d6b0aa61aa432b891b1196470c255405d8ad615b42b3810f01220bd416140599fba007c7ee8059011e00dc20985b303021d4c07f95c5005a025c21c80852852139402e811108be065c5b495b8812f3f74047803700b2104c2db85b3005a01fc04b810d020a04c41eb80f703d1025e7ee8059011e00dc20985b10b5e060407f8197012e23c410c809108a65dfa04bc3870142150437240599fba03fc0478037005a040cae4805900c2021404b845f032e024422982e6821f15841f2804680b3023c01b8fdd2b8a040cae487d1021e1c6402c410f811e00dc7ee95c5020657243e8811700b307dc22f880b021e3f7404780370206572407f95c5005a065c05089610272016416d814d0235045e087810301fe3f7401687d30792045c0cb811d1e32272c048411d9fba040c3e984390791046e37b82a4822f10e40b1810d020a007c03f8131073205640d2819b12e6067a050cf190141043e7ee808f006e5714ae48b4f0e321a442b584de8207023c01b8fdd2b8a572406f40ff811e00dc7ee95c5082617ac22f86c0806f298c8298037217d00c65d5848f006103ee02980f500962b446498c9116b6082407d80e10c962e3c3c940fb80962d6c00b8c910096323464995572d7903ae0fd8e830e0e043a070c00b038903260c6952e812b176c12d4091814256e2045c49109261b7436f80ea808f011cae2958708be11b477186c100960b0c64740778192144a02bc05f139e0cc418d9176805f1d3cac940098f6e1ec400486630f7a00a433a83bd0ae215345d5800480131ef43d887a506ca178c06b8029132a0eca002c00901ea001411a80e08013002400292808013002412b9191051e481a002c005203208a42094009800a406400495c52501002602584070979001603b800508c64a5422b846f251e4a8c318811d232100160029191001217842359280801301a400282970096464483e802f04a6217c41a919112d2116494740058096464483e8057254201a49518077000a08d422f8009252901de034829e80af47c42fa804b00ae4a8c2e793b5122621840de919080af464403480550baa09ac16e8091052d00169c19019000a179c9468057232200cc04a80ff020601dc2d185db104a4a8c452808a800b205c00292a3203203ec08b928e81f7112c94a8053203203ec04a8ac0822f0db48c840c79326031a085c5b90b62035a07ec8f505bd03760b5850681af18a4005862481a7558c3f840c58eb600d2039c0c50016007c01a8a2b053e031403986bb006a002c0698a2b252a007ca2d9563251a035c22b928e81af406407f800b00a611dc04a8ac281a70314005801f134e0a3c03986bb000a00d40298ea305ca406483e92a3252a02540049190818b01cc4068035175501ce005801f000a206c22f8070806b031406b800b0702031400580f501ae031430b861d00a62584347826d0efa1d1403983a71012034c13b803481a7031400280d31e11035e062861d0c2e002c3478053059a042c94e8a3504f20c82062c68f296a202406b4093812643fc062845f21f1024e06290f91362031487c849b01ba024c7f580c52b8a43e2049d0bb0126441403480c521f2092c07e85df0bb6078c883845521fa268c23b90fb0c02045c12f80050bcd03f6125804b018a43e44d690fd08aa00248834093818a43e424d860901250316062910702363fac85d823112c9031602580fd1fd60314090411b880e046c85d41358c02045a07ec01f046a03f40b690f88243481c85d40fd88c2571406ec0931fd608c488290ff0d52037409086c1026a115c07e9038826b441c2e790ff0d52012c87e936d122e4d84b3a90ce81fb03f45824121a20a43fc354804b08de40e407e81b71609037688280f301ba441c2378019207243745ee90ba81bb014c87f8283019640e435490bb01ba08dc2d488668127441487f86a900d203fc04986c105065ccc5824093a20a43fc07f82590d52) (ReplayFast.packedGroup 6 0x4d4007842523524b8c106802d008700441f0400f800602d403b820104ea09dc01980250c025c3c215807503a2006c007831524fa025c8d44033816a0b1400180250c0201dc11a800b186640a4021927d00b201048d492e327ce47eca91802100aa21649a688cf045a0d1c03f850108560804a0e801b00ca09d4019875b0a1632e496d831524ae5744279809480670094021927d016a000c30080772a465074100842b00ca47ec619902900aa0b1411a805900824f9c8d48021009600cc2bd85a910ba218c97192e125ba026c0448060813705e404ac3cd223901fe05a80250006548c04e4061a1260acc46a92aa80870d840018025016a30cc12f402d867a4472012c0772932000c03b802d004a3c5c02c927d04020ad4058402580c200b4021805900ee000c100827504ee09e401295230cca057c1ef404380ee00b400192df00c2424c10080f1008608d493e933123520fb495582b525c25b7c04a40618006026c4fa807700c20acc95591a9005a4b7c00182c11e2e010c11a92e10b9e012c81480330042216c9b08613046a16a41e281cc80c3000c100802c8087000c1698c4104b240a2016c043255646a40168337223900b603b802d00860b0c95581c9002246a418f84cf24ad010e8d4802d000601dc0218473057e0d4ca6689bf073e495c18c820d24fa0e349fe4043805a4b8403b82b3245a4b7c05091fa805b016493e802d0006026c8d4826700c254f403f402da5be000c02582d3205247ec1218c411e2e016493e91a904ca031a001c0b5005a000c8d482c525a2026c03b80a324fa027c021843914ca0acc19592aa813f49f411a91a92052099c019809f10be20ac6b092dd24fa099c01780b925c5028e11a92d100b24b842ed80ab2052028c01040ab80b24b4405592df1e2e590c8fd40b9866646a2016d1a9003e40a4019802d24fa092400192d101724b842ed802110be216c41593611ac2499496e92df005e0ccc97140b9a4fa01dc15c80b187da4aaa016c01f2052016497092d12352176c010885b26c2499496f809b071203145094003a352424c001802d046a092c00f9028805b016497082c525a2028c99e4003800646a493e82492126026c016902901f22b02016c01f000746a493e802d25a2098412482c50096000c4fc80a390b24d34b2b91fa8007176c2ef80028137026c051802304c202c40518107005a012c8d4809b046a008c96f8b3d10ba21dc07980591e2e047a058c2a1019601da04dc09b00ed028eb998076813f008419985db00074b8c00192e080ff0cc488e407781ea08d44b6804b23f601fc8d48077058a548c16881e503e603b404f8059008209749f3902900aa00cc2bd85fb28364b4204fd1a924fa0cc488e8011013e025a03bc0f500fe01dc00596c080ef008c03b80b880ff03d403f92e1011b0164130407f8c964b7c36080c88077212469c400d801a00ea018c34f2ad900ae05180b4801b117c01c80b5003e003400c80230bde12ec111807f0102041408682c504f209dc051802b01d607d409880310dd602ec0674031820a1f74168400d811a1c04006801f00461d4c130400d803e00ec0698081020a04341bb8109001a008c046845f08ca35c4111872900fe08d407984bb009602d416282e909ae029413b81a90ada0d2401895810252055c0b2920701624262069c23f011b043408281090aee0e0c04687bb00965cfc175805e81a32fc417b8ab2815309d4151409f824e0f8404f8a6480ef097c020c75102165b1c01485e501ae17f4020842e805f01dc005802f12c202a2017c0d100a6008c01740d180a60a543a785e50e021c0c2b886fe819f02cc052409982aa1fb4049404d831a0dcc10283c302c20bf41a783f30f821f0c438804c811710e41314059811619cc045866f08ca0164045c08b024a4a22045c0190075021e401822723fd02161ea8922800702142f2800b010e09f439e87490e9e0de419d8003011625844a286db01a211940058099019e037c00580b52a4656e428840d1810a097a067c5730b420f7c0f083ac8117002c043827d004625ea001c00b0bca021c13e873d0e920f1c1bc861b0052000c0458023004e5cca045c1110016021c13e87490e7a0de4042833b01161304adc8d6c8117002c043827d0e921cf41bc80850bca0cec04588fd02aa043a045c08500161794043827d0e7a1d241e3802906f20cec08b811b01160aec23280d2811711a4068845d019e0554045411b85de097a08bc029128a1b7436d87490c36000c3a785e5091a25544d284250d3207ac12f83a9156a0b3a088c00b010e09f43a4873d06f2021419d8573224a043e3ec8056810f002c0b9867b0f7200a4043408580161d440b9808482070afc18140ff86e61bdc0a4956d112221e41a2888f123e224c42687f5080a06d421d876b10cd03de182922281cf0044a7840df8872048a064c6a1028d031e12880331eb207f40c5885906de5e0a05fc053048a050c423406780ce093a01fc54b0009002600487be807b0f6c01e8333007d02be3d08578814318cc3fb82711229023e4e38a2a810b1d4413e405981ea25b4a6180fa809b0ee40644049879e25f2007c00f05ad011e0078a64804300cc12940138042004a022c20b060d01062f28206807f0c7419a90b8807b078c01e831b07b500eea2480b48023013402380490266))) (q (ReplayFast.packedGroup 6 0x284c05a8031024e100c49d87e1006e54b401694bf0786034201bc37f055100c650985bd160a02d49448035005a008409b820f142608d4162804b19de0d8c17e803103ae06340c88bf10aee34fc82295bf11222234420887910fa220c0bf833f06965cb4035806f0c5900d61d783b100c63402018ccef06c62c14509802d004200d401490451a7e0584018403599de0d8c582923f006a2fc40e380df20e203e48064035960a00b46778363001d00ce17e818d07860d8c5098235016a0b1423c973b0e1e5e340d68891111a0d3c43e888302ce0d3414c838e80370bdc67d8cef2e7602d44b093c307865ae4016889100420c3c186887d172216ec2e085b3003604aca918d2b08560f02016d28905ee02d4178802d01a200cc69881a5086a34fc82280ff119900ce01680d1031e0bdc944803307aa34fc3569044806700b406882f7016a4a2413a820f12c203a401983ab04f606740238a16806709d43bd8d3f0fea1452016c0b525120f4ca5f831101d203b40219532800301641b0804b160a2b4405a8a1306fe1ffc0008479208a2bdc57a819516122aec0688a210de600b40a1898280572c242bb8ab280032c141b0804b016a1ffc17083b11426548c1bf8afb08f2411434080451122224c446888f10f223fc4608883123e06c4581802d005607640c68ab30aee2c24379876f2e5a00041a087950e161c242ed86a510ae51ea016c20b05f6307c57f852d0e1a26041948dc280574f2ca5d8b010ad22c22014c57700b2002c94480b515ea0d84013c00f01a10096a05802382321212009c00b0aee034494480b500260d8402c837f15ea003e822801d0042003c0b08a0e80430bdc680401d95de013457b401384be002c94480b50026007411c880312c20984310821f0f9e050401e857127363ffc0488a3b02e90076005857701a24a2405a896100b20dfc21c8af504ba411418685d10286017c0368d6b0aa61a84680804d19dd004e2bb800b251202d423c802106c2016457a825d0ba2004c134801c804315dc0059289016a098465c867b15ea17440108193027e015a010c67b15ea016c01e401d816a4a2433d8af50aee034400e8b051a02080cbc6888d1106521c2b58d30803b4a2433d857701a215c426091370033050c8224013816a002c944867b02060b2c0768cd704c5002e05a800b0d1e004c1a880b5001603ec0468806802719cc05a868f0646002c4b080e307a21b04070959f2a961afc24d80132a1e056c428830b06c203dc166804304d209d49cd804f003254cc22f93fd06ba164a00cc0330076598c4c74013816a1a3c005896101c60f44070959f2a961b0424d8b77016a0e1401a80190026257200cd49304ea07b40f982012921004e5bb922328c5003e0a183b9010500365778b0715ee12045844003819600140898005001a000c2358023000a0034001800f01e60a3c00990a923964c7c2ea89ab0059004e0118005001a000c00780f3051e114c00990a723921cbc9854013800a00340018453004a065c01180f3051e173c0099057237e24842944013800a00340018453004a065c007828f167a21744318013177a428a009c28f000a003400780250006173c229805301e626ac52d912d03521a843f6400d801a08c40068005003e02040658023080e0a3c009817d00b22c7c8b089ff0169004e002840704ca03cc9039057239246d421e85f322da15bc00c8920801b032c0898005800a003402e8038800b02d423280390026135c00280b48027032c01c400580260bfc0098005071201040068262800b00e4aaa8021000a28ac02981550132298404982f300cd001601080392aaa004c37d86f902aa001400e8027017e024a013c0050fc2008401c800d21aa54dc02a808e800b00e4aaa8013004212ec02980270e361cfc38c90d5000a29a404c4027807255540098803097607dc3bc80ae8043003412f4013806e0d84232802100262ddc04390d4802711940108217006e0d8425d801310060efc3b0401388ca008410b8029006e15dc0aa83610072117c25d800d096e01541ad802700264e6a013c54d0165008601b802100722ddc1b08a2b01fa12dc2bb815508be12ec013871f0e4a151c1b4879b2a75009e05e839280431ea401b83610976009c51f839321aa561438a87630c4200aa009d5750026008201bc03f093600dc1d79462806f00e42bb8037007e119424d8053072e0554028809901260bcca3180bf292a3362028c039001a11942bb8037007e126c029807b00a2518c66c82f317cd00de01c800d01de555401f846508be126c029809902aa0b84a3180a5075e00dc04395e4807f12ec2bb803f001a03bc25d805300c22ea41798b5080c312ec2bb84650072003403d805101de15ac029806105e634da030cc4118962eec61b87ff022901560b780dc80a30f542cd403f82aa04f40494035974200fa013c02712b100ce5c48b3901b62e0a016c453261900967d080032bd2039c2c440218052030c056400f80064574ae2813a8007000c01982d3205202d416280250c0201dc10080f104ea003c01685cd0b66179497191a90496008442c934d006a18ac38c80b7085647ec028822d068e127c39d4035800600cc1699029004a180405a800f005a46a412585e325ba5c3c01a8101199d00b6313803501ad003e05a80770006080413b80f1004a) (q (ReplayFast.packedGroup 5 0x1245804013960a2bec3408201058a54841a58aff28160b2c06a81f3090601f4adc400d800e00445828001142608d405a82c500962bdc1d8800d28ba1fac57d8aef019a1a0417e971100262244449888d10fa23044418b912a6241140b0834b069e502c0ec80228023082c822400d800e09a400680112089004e17e83b1000e2c140079711161222342bb8883071e0342008caef15ee082c00e800f0055003605a928904f2001c57b83b1160a1ffc0008a1312c20dfc38d83bb2a1e0d64822824d02ba097c1b98621027e01a415b8140800f00049448a13016a258410782f70062001c01083b1001a09a413c80112a460dfc38d83bb2a1e0d64822824d02ba004c12f83730c4204fc69f806902821fd415b401199de0d8c00780271a7d003e17e836307620e44adf400d800e00841d882f7041e00045098235016a0b14025945d0fd6345467780d906c60bf40078bf10aee34fc3b795bf2b762244449888d046621f446088830f9654c4b969045004a0d2a003c2f700024a2450980b504ea00b43f583ed0019000694480b50002001c13a802d05960b341d781ed2979001e23c83750002083c17b80071a7e1bcc01083b10ede1112003c0010042004417b847906ea5cec2bb80d1208a06340a18395035a34ac07c8c1f000e4e6c29093868023000417b820f08f20dd45098235016a0b14677801100420ec417e84812f1a34fc448888d0aee00a443e888301a256ac5c8838f0036502c13482012485004600082f708f20dd49448a13016a00b4006c009078a34fa000c47906ea5cec9448a13016a0004006800916120f1400883110152034458082812d71004623c80b514264a241ba8001001a002458486f3078a5cec9e1801100b206544df80d1014e08140d7895b1601004623c8001016a284c9448375001a00245848011012600ccabd83d300320342019c27d01165e02004c029086a0f543bd81e103da018ca60812f0011003623c800106ea0034013c577004d00065099289016a0004a86933104be09d457f806915ee0ec43fd90448023004409b9289016a2ddc01a803705ee1da43ee8aef1276049c01c84790e1e0bdcb9d9289016a5ae4448888d10f201e4019868115ee542c57d4037802204dc94480b5006a0bdc01b81272a5a100c144403795de2ddc94480b5006e00e655985770622003201bd73b08f24a2405a82052d72224443c803315ee02a40428b01164e2c22019c3c3040a00cc0d0403596ee11e409b9289016a2c14677820f006e00d4016978d0042224417e848110f234fc19f85770066034201bcb0500224a2405a801b024e54b45f88403297d00c60088b052512) (ReplayFast.packedGroup 3 0x2000c05a80c105d1000e00080b505d2039400295230596000c1598f128007000c002805301225cca000c001001602d4003838900b20052003c001001600341218ac1041e03d405a93b104d209d400483b7186a001c0ad81f3002e4fcc44688832e5a0bec1ab800f185d003605a800100e6002c07a93b1005e007c038884308be575c4e88ac106860acc0ef4009816a000400580f529ce117c0f840078002002c62282f11611000682280070022284c9448001016a003413a87eb019a002458495bf11262304426889110fa2bbca85823500260bec18880a901a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37497 : (runProg 6 (evenMask 217) (s37497,get4 s37497 0) p37497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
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
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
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
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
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
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h36 h76 h82 h83 h88 h90 h96 h100 h102 h106 h110
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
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
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37497 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 (R u32 Z3274 32) 63),(R Z6767 u83 83),(R u1 Z3 1)⟩,⟨(R u15 Z759 15),Z4438,(R Z7365 u83 83),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5179,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z6119,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z179,Z3579,Z6981,Z179⟩,⟨Z1064,Z4700,Z7647,Z1064⟩,⟨Z2001,Z5360,Z2001,Z2001⟩,⟨(R u63 Z2814 63),(R Z6232 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z380,Z3763,Z7112,Z380⟩,⟨(R u26 Z1242 26),(R (R Z4863 u36 36) u100 100),Z7786,(R u26 Z1242 26)⟩,⟨Z2189,(R (R Z5669 u36 36) u100 100),Z2189,Z2189⟩,⟨(R (R Z3014 u90 90) u106 106),Z6467,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z587,(R Z4058 u76 76),(R Z7224 u82 82),Z587⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z5016 u36 36) u76 76) u100 100),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5960,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3164 127),Z6608,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3327,Z6829,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4502,Z7436,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1791,Z5210,Z1791,Z1791⟩,⟨Z2688,Z6146,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z237 65),Z3639,Z7007,(R u65 Z237 65)⟩,⟨(R u24 Z1088 24),(R Z4739 u76 76),Z7679,(R u24 Z1088 24)⟩,⟨Z2040,Z5404,Z2040,Z2040⟩,⟨(R u24 Z2872 24),(R Z6272 u83 83),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3829,Z7132,(R u1 Z426 1)⟩,⟨(R u26 Z1294 26),Z4894,Z7832,(R u26 Z1294 26)⟩,⟨Z2242,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2242,Z2242⟩,⟨(R u127 Z3061 127),Z6507,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4126,(R Z7243 u82 82),(R u79 Z658 79)⟩,⟨Z1490,(R Z5045 u76 76),Z1490,Z1490⟩,⟨Z2505,Z6008,Z2505,Z2505⟩,⟨(R u110 Z3209 110),Z6644,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3434,Z6895,(R u1 Z45 1)⟩,⟨(R u24 Z976 24),(R Z4622 u106 106),Z7568,(R u24 Z976 24)⟩,⟨(R u102 Z1900 102),(R (R Z5274 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2738 113),(R Z6174 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z284,Z3686,(R Z7044 u82 82),Z284⟩,⟨(R Z1126 u88 88),(R (R Z4774 u36 36) u100 100),Z7716,(R Z1126 u88 88)⟩,⟨(R Z2081 u100 100),(R (R Z5465 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2908 u88 88),Z6330,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u26 Z469 26),Z3881,Z7161,(R u26 Z469 26)⟩,⟨(R u26 Z1310 26),(R Z4918 u76 76),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2274,(R (R Z5788 u36 36) u100 100),Z2274,Z2274⟩,⟨Z3101,Z6539,Z3101,Z3101⟩⟩,⟨⟨Z709,Z4186,(R Z7267 u82 82),Z709⟩,⟨(R u32 (R u26 Z1511 26) 32),Z5075,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u113 Z2534 113),Z6044,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3232 63),Z6680,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,(R Z6920 u83 83),(R u65 Z118 65)⟩,⟨(R (R (R Z1018 u82 82) u83 83) u88 88),(R Z4662 u106 106),Z7613,(R (R (R Z1018 u82 82) u83 83) u88 88)⟩,⟨(R u102 Z1962 102),(R (R Z5317 u36 36) u100 100),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2783,(R Z6207 u82 82),Z2783,Z2783⟩⟩,⟨⟨(R u79 Z328 79),Z3719,Z7080,(R u79 Z328 79)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R (R Z4803 u36 36) u100 100),Z7752,(R u32 (R u24 Z1191 24) 32)⟩,⟨(R Z2131 u106 106),Z5507,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2952 113),Z6428,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4010 u36 36) u100 100),(R (R Z7187 u82 82) u83 83),(R u15 Z518 15)⟩,⟨Z1394,(R Z4949 u76 76),Z1394,Z1394⟩,⟨Z2339,Z5853,Z2339,Z2339⟩,⟨Z3120,Z6566,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z742 79),Z4294,(R Z7299 u83 83),(R u79 Z742 79)⟩,⟨(R Z1550 u96 96),Z5124,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2551 49),Z6084,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3257 127),Z6719,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3295 127),Z6782,(R u1 Z8 1)⟩,⟨(R u15 Z763 15),Z4452,(R Z7389 u83 83),(R u15 Z763 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5190,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2647,Z6124,Z2647,Z2647⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3595,Z6985,(R (R Z191 u76 76) u100 100)⟩,⟨Z1072,Z4712,Z7653,Z1072⟩,⟨Z2009,(R (R Z5376 u36 36) u100 100),Z2009,Z2009⟩,⟨(R u127 Z2834 127),(R Z6246 u83 83),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z392,Z3774,Z7117,Z392⟩,⟨Z1277,(R (R Z4867 u36 36) u100 100),Z7798,Z1277⟩,⟨Z2214,(R Z5692 u106 106),Z2214,Z2214⟩,⟨(R u63 Z3019 63),Z6476,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z591,(R Z4076 u76 76),(R Z7228 u82 82),Z591⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z5020 u36 36) u76 76) u100 100),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5980,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3177,Z6619,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3355,Z6841,(R u65 Z32 65)⟩,⟨Z887,(R (R (R Z4564 u36 36) u100 100) u106 106),Z7443,Z887⟩,⟨(R Z1813 u100 100),Z5218,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2697 u100 100),Z6152,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z261,Z3645,Z7020,Z261⟩,⟨(R u24 Z1092 24),(R Z4747 u76 76),Z7687,(R u24 Z1092 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5412,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u24 Z2878 24),(R Z6286 u83 83),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z441 65),Z3861,Z7140,(R u65 Z441 65)⟩,⟨(R u26 Z1298 26),Z4899,Z7846,(R u26 Z1298 26)⟩,⟨Z2248,(R (R Z5775 u36 36) u100 100),Z2248,Z2248⟩,⟨Z3071,Z6515,Z3071,Z3071⟩⟩,⟨⟨Z671,Z4140,(R Z7250 u82 82),Z671⟩,⟨Z1496,(R Z5051 u76 76),Z1496,Z1496⟩,⟨(R u49 Z2514 49),Z6023,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u110 Z3213 110),Z6651,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,(R (R Z6901 u82 82) u83 83),(R u65 Z66 65)⟩,⟨(R u24 Z981 24),Z4630,Z7576,(R u24 Z981 24)⟩,⟨Z1923,(R Z5292 u106 106),Z1923,Z1923⟩,⟨(R u113 Z2745 113),(R Z6186 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3692,(R Z7050 u82 82),(R u102 Z288 102)⟩,⟨Z1171,Z4782,Z7725,Z1171⟩,⟨Z2087,(R (R Z5471 u36 36) u100 100),Z2087,Z2087⟩,⟨Z2912,Z6348,Z2912,Z2912⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z3934 u36 36) u100 100),Z7166,(R u26 Z475 26)⟩,⟨Z1343,(R Z4929 u76 76),Z1343,Z1343⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z5828,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3108,Z6544,Z3108,Z3108⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4216 u36 36) u100 100),(R Z7275 u82 82),(R u110 Z715 110)⟩,⟨(R u32 Z1515 32),Z5084,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2538 113),Z6059,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3239 63),Z6686,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z141,Z3505,Z6935,Z141⟩,⟨Z1023,(R Z4672 u106 106),Z7626,Z1023⟩,⟨(R u102 Z1966 102),Z5324,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2790,(R Z6212 u82 82),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z340 79),Z3729,Z7097,(R u79 Z340 79)⟩,⟨(R u24 Z1195 24),Z4810,Z7757,(R u24 Z1195 24)⟩,⟨Z2138,Z5595,Z2138,Z2138⟩,⟨(R u113 Z2958 113),Z6442,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4024 u106 106),(R Z7192 u82 82),(R u15 Z531 15)⟩,⟨(R u32 Z1399 32),(R Z4958 u76 76),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u110 Z2377 110),Z5859,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3124,Z6575,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z746 79),Z4306,(R Z7332 u83 83),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5137,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),Z6098,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3261 127),(R Z6731 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3317,Z6818,(R u65 Z20 65)⟩,⟨(R u15 Z767 15),Z4468,Z7422,(R u15 Z767 15)⟩,⟨(R Z1737 u38 38),(R (R Z5198 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2669,Z6131,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z200 1),Z3616,Z6991,(R u1 Z200 1)⟩,⟨(R u24 Z1077 24),Z4726,Z7665,(R u24 Z1077 24)⟩,⟨Z2024,(R (R Z5380 u36 36) u100 100),Z2024,Z2024⟩,⟨(R u127 Z2846 127),(R Z6255 u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z401,Z3799,Z7121,Z401⟩,⟨(R Z1285 u90 90),(R Z4883 u106 106),Z7807,(R Z1285 u90 90)⟩,⟨Z2223,(R (R Z5763 u36 36) u100 100),Z2223,Z2223⟩,⟨(R u63 Z3036 63),Z6490,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4098 u76 76),(R Z7233 u82 82),(R u15 Z632 15)⟩,⟨(R Z1469 u31 31),(R (R Z5036 u76 76) u106 106),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2477 u46 46),Z5991,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3195,Z6627,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3373,Z6866,(R u1 Z37 1)⟩,⟨Z940,(R (R Z4570 u36 36) u100 100),Z7461,Z940⟩,⟨Z1885,Z5243,Z1885,Z1885⟩,⟨(R u49 Z2706 49),Z6162,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3661,Z7030,(R Z271 u38 38)⟩,⟨Z1096,Z4753,Z7696,Z1096⟩,⟨(R u102 Z2060 102),Z5416,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2888,(R Z6292 u83 83),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z450 65),Z3868,Z7151,(R u65 Z450 65)⟩,⟨(R u26 Z1302 26),Z4903,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2255,(R (R Z5780 u36 36) u100 100),Z2255,Z2255⟩,⟨Z3087,Z6528,Z3087,Z3087⟩⟩,⟨⟨(R Z694 u46 46),Z4160,(R Z7255 u82 82),(R Z694 u46 46)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z5055 u76 76),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u113 Z2526 113),Z6030,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u110 Z3217 110),Z6656,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩⟩,⟨⟨⟨Z88,Z3460,(R Z6906 u82 82),Z88⟩,⟨Z985,Z4638,Z7583,Z985⟩,⟨(R u102 Z1954 102),Z5299,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2774 u38 38),(R Z6192 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z293 102),Z3699,(R Z7057 u83 83),(R u102 Z293 102)⟩,⟨(R (R Z1180 u83 83) u88 88),(R (R Z4789 u36 36) u100 100),Z7734,(R (R Z1180 u83 83) u88 88)⟩,⟨Z2104,(R Z5491 u106 106),Z2104,Z2104⟩,⟨(R u49 Z2921 49),Z6408,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3978,(R (R Z7176 u82 82) u83 83),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1366 u31 31),(R Z4933 u76 76),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2313,(R Z5839 u106 106),Z2313,Z2313⟩,⟨Z3112,Z6551,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z726 15),Z4262,(R Z7282 u82 82),(R u15 Z726 15)⟩,⟨Z1520,(R (R Z5092 u36 36) u100 100),Z1520,Z1520⟩,⟨(R u49 Z2543 49),Z6064,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3248 127),Z6704,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z158,Z3524,Z6959,Z158⟩,⟨Z1046,Z4680,Z7636,Z1046⟩,⟨(R u110 (R u102 Z1970 102) 110),Z5344,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨Z2794,(R Z6222 u82 82),Z2794,Z2794⟩⟩,⟨⟨(R u79 Z346 79),Z3739,Z7104,(R u79 Z346 79)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z4834,Z7762,(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2145,(R (R Z5615 u36 36) u100 100),Z2145,Z2145⟩,⟨Z2977,Z6450,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z556 79),Z4032,(R Z7200 u82 82),(R u79 Z556 79)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R Z4965 u76 76),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u110 (R u102 Z2388 102) 110),Z5869,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u63 Z3136 63),Z6591,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4330 u36 36) u100 100),(R Z7338 u83 83),(R u79 Z750 79)⟩,⟨(R u32 (R u24 Z1624 24) 32),(R (R Z5154 u36 36) u100 100),(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨Z2594,(R Z6103 u82 82),Z2594,Z2594⟩,⟨(R u63 Z3266 63),(R (R Z6748 u82 82) u83 83),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3321,Z6824,(R u65 Z24 65)⟩,⟨(R u79 Z793 79),Z4490,Z7432,(R u79 Z793 79)⟩,⟨(R Z1786 u36 36),Z5205,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2680,Z6139,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z225 65),Z3632,Z6998,(R u65 Z225 65)⟩,⟨Z1082,(R Z4734 u76 76),Z7671,Z1082⟩,⟨Z2029,(R Z5399 u106 106),Z2029,Z2029⟩,⟨(R u127 Z2852 127),(R Z6262 u83 83),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z405 u88 88),Z3813,Z7127,(R Z405 u88 88)⟩,⟨(R u26 Z1290 26),(R Z4888 u106 106),Z7824,(R u26 Z1290 26)⟩,⟨Z2237,(R (R Z5767 u36 36) u100 100),Z2237,Z2237⟩,⟨(R u127 Z3050 127),Z6495,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4112 u76 76),(R Z7238 u82 82),(R u79 Z647 79)⟩,⟨Z1479,(R (R Z5040 u76 76) u106 106),Z1479,Z1479⟩,⟨(R u110 Z2493 110),Z6000,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R Z3201 u46 46),Z6634,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,Z6889,(R u1 Z41 1)⟩,⟨Z972,(R (R Z4578 u36 36) u100 100),Z7481,Z972⟩,⟨(R Z1893 u38 38),(R (R Z5269 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2727 113),Z6167,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z276,Z3668,(R Z7040 u82 82),Z276⟩,⟨Z1122,Z4766,Z7707,Z1122⟩,⟨(R u102 Z2070 102),Z5440,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2899,Z6304,Z2899,Z2899⟩⟩,⟨⟨(R u26 Z462 26),Z3876,Z7156,(R u26 Z462 26)⟩,⟨(R u26 Z1306 26),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2264 u36 36),(R (R Z5784 u36 36) u100 100),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3096,Z6534,Z3096,Z3096⟩⟩,⟨⟨Z703,Z4170,(R Z7262 u82 82),Z703⟩,⟨(R u26 Z1506 26),(R Z5066 u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2530 113),(R Z6035 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3221,Z6668,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3488,(R Z6912 u82 82),(R u1 Z103 1)⟩,⟨(R u24 Z989 24),(R Z4654 u106 106),Z7592,(R u24 Z989 24)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z5310,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R Z2778 u38 38),(R Z6199 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3713,(R Z7067 u83 83),(R u15 Z309 15)⟩,⟨(R u24 Z1186 24),Z4796,Z7747,(R u24 Z1186 24)⟩,⟨Z2121,Z5503,Z2121,Z2121⟩,⟨(R u113 Z2940 113),Z6416,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3992,(R (R Z7181 u82 82) u83 83),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1389 u83 83),(R Z4939 u76 76),(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨(R u110 Z2326 110),(R Z5847 u106 106),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3116,Z6560,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4275 u36 36) u100 100),(R Z7290 u82 82),(R u15 Z732 15)⟩,⟨Z1546,Z5099,Z1546,Z1546⟩,⟨(R u49 Z2547 49),Z6079,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3252 127),Z6711,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3566,Z6973,(R Z165 u36 36)⟩,⟨Z1053,Z4690,Z7643,Z1053⟩,⟨Z1980,Z5349,Z1980,Z1980⟩,⟨(R u102 Z2798 102),(R Z6227 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u24 Z365 24),Z3759,Z7108,(R u24 Z365 24)⟩,⟨(R u24 Z1205 24),Z4848,Z7775,(R u24 Z1205 24)⟩,⟨Z2152,Z5642,Z2152,Z2152⟩,⟨Z2992,Z6456,Z2992,Z2992⟩⟩,⟨⟨Z580,Z4046,(R Z7217 u82 82),Z580⟩,⟨(R u32 Z1411 32),(R Z4999 u76 76),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u110 (R Z2397 u106 106) 110),Z5943,(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨(R u127 Z3153 127),Z6600,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4360,(R Z7352 u83 83),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5167,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2609 49),(R Z6108 u83 83),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3270 63),(R Z6759 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3291 127),(R Z6772 u83 83),(R u1 Z4 1)⟩,⟨(R u15 Z760 15),Z4440,(R Z7378 u83 83),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5180,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),Z6120,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3589,Z6982,(R Z188 u76 76)⟩,⟨Z1069,Z4706,Z7650,Z1069⟩,⟨Z2002,Z5362,Z2002,Z2002⟩,⟨(R u63 Z2815 63),(R Z6234 u83 83),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z383,Z3764,Z7113,Z383⟩,⟨Z1248,(R (R Z4864 u36 36) u100 100),Z7788,Z1248⟩,⟨Z2191,(R (R Z5670 u36 36) u100 100),Z2191,Z2191⟩,⟨(R (R Z3015 u90 90) u106 106),Z6470,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z588,(R Z4060 u76 76),(R Z7225 u82 82),Z588⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R (R Z5017 u36 36) u76 76) u100 100),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5963 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3165 127),Z6610,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3328,Z6832,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4510,Z7437,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,(R (R Z5212 u36 36) u100 100),Z1808,Z1808⟩,⟨Z2691,Z6147,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z239 65),Z3641,Z7009,(R u65 Z239 65)⟩,⟨(R u24 Z1089 24),(R (R (R Z4741 u36 36) u76 76) u100 100),Z7680,(R u24 Z1089 24)⟩,⟨Z2050,Z5405,Z2050,Z2050⟩,⟨(R u24 Z2874 24),(R Z6276 u83 83),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,Z7134,(R u65 Z434 65)⟩,⟨(R u26 Z1295 26),Z4895,Z7835,(R u26 Z1295 26)⟩,⟨Z2243,(R (R (R Z5772 u36 36) u100 100) u106 106),Z2243,Z2243⟩,⟨(R u127 Z3062 127),Z6508,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4128,(R Z7245 u82 82),(R u79 Z659 79)⟩,⟨Z1491,(R Z5047 u76 76),Z1491,Z1491⟩,⟨(R u49 Z2509 49),Z6012,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3210,Z6647,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3437,Z6896,(R u65 Z62 65)⟩,⟨(R u24 Z977 24),(R Z4624 u106 106),Z7569,(R u24 Z977 24)⟩,⟨(R u102 Z1901 102),(R (R Z5275 u36 36) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2739 113),(R Z6176 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z285,Z3689,(R Z7046 u82 82),Z285⟩,⟨(R (R Z1128 u82 82) u88 88),Z4776,Z7717,(R (R Z1128 u82 82) u88 88)⟩,⟨Z2083,(R (R (R Z5466 u36 36) u100 100) u106 106),Z2083,Z2083⟩,⟨(R Z2909 u88 88),Z6343,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u26 Z471 26),Z3882,Z7162,(R u26 Z471 26)⟩,⟨(R u26 Z1311 26),(R Z4921 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5818 u106 106),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3105,Z6540,Z3105,Z3105⟩⟩,⟨⟨(R u110 Z710 110),Z4188,(R Z7269 u82 82),(R u110 Z710 110)⟩,⟨(R u32 (R u26 Z1512 26) 32),Z5076,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u113 Z2535 113),Z6050,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3233 63),Z6682,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,(R Z6921 u83 83),(R u65 Z127 65)⟩,⟨(R (R (R Z1019 u82 82) u83 83) u88 88),(R Z4664 u106 106),Z7617,(R (R (R Z1019 u82 82) u83 83) u88 88)⟩,⟨(R u102 Z1963 102),Z5319,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 Z2787 102),(R Z6208 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3722,Z7081,(R u79 Z331 79)⟩,⟨(R u24 Z1192 24),(R Z4806 u106 106),Z7753,(R u24 Z1192 24)⟩,⟨(R Z2133 u106 106),Z5508,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2953 113),Z6430,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4012 u36 36) u100 100),(R Z7189 u82 82),(R u15 Z519 15)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z4950 u76 76),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2340,Z5855,Z2340,Z2340⟩,⟨Z3121,Z6567,Z3121,Z3121⟩⟩,⟨⟨(R u79 Z743 79),Z4296,(R Z7320 u83 83),(R u79 Z743 79)⟩,⟨(R Z1551 u90 90),Z5126,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2568 113),Z6091,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3258 127),Z6720,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3296 127),Z6785,(R u1 Z9 1)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4456,(R Z7391 u83 83),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5191,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2652,Z6126,Z2652,Z2652⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3613,Z6987,(R (R Z192 u76 76) u100 100)⟩,⟨Z1074,Z4720,Z7654,Z1074⟩,⟨Z2015,(R (R Z5377 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u127 Z2837 127),(R Z6248 u83 83),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z394,Z3793,Z7118,Z394⟩,⟨Z1280,(R Z4876 u106 106),Z7800,Z1280⟩,⟨Z2217,Z5699,Z2217,Z2217⟩,⟨(R u63 Z3023 63),Z6484,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z618,(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7229 u82 82),Z618⟩,⟨Z1447,(R (R Z5029 u76 76) u106 106),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5983,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3182,Z6620,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,Z6843,(R u65 Z34 65)⟩,⟨Z936,(R (R Z4565 u36 36) u100 100),Z7445,Z936⟩,⟨(R Z1814 u100 100),Z5219,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2698 u100 100),Z6158,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z268,Z3647,Z7022,Z268⟩,⟨Z1093,(R Z4748 u76 76),Z7690,Z1093⟩,⟨(R Z2054 u38 38),Z5413,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u24 Z2879 24),(R Z6288 u83 83),(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3863,Z7144,(R u65 Z446 65)⟩,⟨(R u26 Z1299 26),Z4900,Z7847,(R u26 Z1299 26)⟩,⟨Z2249,(R (R Z5776 u36 36) u100 100),Z2249,Z2249⟩,⟨Z3082,Z6516,Z3082,Z3082⟩⟩,⟨⟨Z688,Z4142,(R Z7251 u82 82),Z688⟩,⟨Z1497,(R Z5052 u76 76),Z1497,Z1497⟩,⟨(R u49 Z2518 49),Z6024,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3214,Z6652,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3454,(R Z6902 u82 82),(R u65 Z68 65)⟩,⟨(R u24 Z982 24),Z4632,Z7577,(R u24 Z982 24)⟩,⟨(R u102 Z1951 102),(R Z5294 u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2753,(R Z6188 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u102 Z289 102),Z3694,(R Z7051 u82 82),(R u102 Z289 102)⟩,⟨(R (R Z1176 u83 83) u88 88),Z4784,Z7726,(R (R Z1176 u83 83) u88 88)⟩,⟨Z2089,(R (R Z5472 u36 36) u100 100),Z2089,Z2089⟩,⟨(R u49 Z2914 49),Z6402,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u26 Z478 26),Z3951,Z7170,(R u26 Z478 26)⟩,⟨(R Z1362 u31 31),(R (R Z4930 u76 76) u106 106),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5831,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3109,Z6546,Z3109,Z3109⟩⟩,⟨⟨(R u110 Z716 110),Z4242,(R Z7276 u82 82),(R u110 Z716 110)⟩,⟨(R u32 Z1516 32),Z5085,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2540 113),Z6060,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3241 63),Z6687,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z146,Z3506,Z6938,Z146⟩,⟨Z1025,Z4674,Z7631,Z1025⟩,⟨(R u110 (R u102 Z1967 102) 110),Z5325,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u102 Z2791 102),(R Z6214 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3732,Z7098,(R u79 Z341 79)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z4811,Z7758,(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2139,(R (R Z5611 u36 36) u100 100),Z2139,Z2139⟩,⟨Z2961,Z6444,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z550 79),Z4026,(R Z7194 u82 82),(R u79 Z550 79)⟩,⟨(R u32 Z1400 32),(R Z4962 u76 76),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u110 (R u102 Z2382 102) 110),Z5860,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u63 Z3126 63),Z6579,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4308,(R Z7333 u83 83),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5149 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),Z6099,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3263 127),Z6736,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3318,Z6819,(R u65 Z21 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R (R Z4476 u36 36) u100 100),Z7423,(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5200,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2670 u36 36),Z6132,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3618,Z6994,(R u1 Z201 1)⟩,⟨(R u24 Z1078 24),Z4728,Z7666,(R u24 Z1078 24)⟩,⟨Z2025,(R (R Z5381 u36 36) u100 100),Z2025,Z2025⟩,⟨(R u127 Z2847 127),(R Z6256 u83 83),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z402 u88 88),Z3800,Z7123,(R Z402 u88 88)⟩,⟨(R Z1286 u90 90),(R Z4884 u106 106),Z7811,(R Z1286 u90 90)⟩,⟨Z2224,(R (R Z5764 u36 36) u100 100),Z2224,Z2224⟩,⟨(R u63 Z3037 63),Z6491,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4100 u76 76),(R Z7235 u82 82),(R u15 Z634 15)⟩,⟨(R Z1470 u31 31),(R (R Z5037 u76 76) u106 106),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2478 u46 46),Z5992,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R Z3198 u46 46),Z6628,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3375,Z6869,(R u1 Z38 1)⟩,⟨Z941,(R (R Z4572 u36 36) u100 100),Z7465,Z941⟩,⟨Z1886,Z5245,Z1886,Z1886⟩,⟨(R u49 Z2707 49),Z6163,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3663,Z7034,(R Z272 u38 38)⟩,⟨Z1110,(R (R Z4758 u36 36) u100 100),Z7700,Z1110⟩,⟨Z2064,Z5417,Z2064,Z2064⟩,⟨Z2891,Z6298,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z452 65),Z3873,Z7152,(R u65 Z452 65)⟩,⟨(R u26 Z1303 26),(R Z4904 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2258,(R (R Z5781 u36 36) u100 100),Z2258,Z2258⟩,⟨Z3088,Z6530,Z3088,Z3088⟩⟩,⟨⟨(R Z695 u46 46),(R Z4162 u106 106),(R Z7256 u82 82),(R Z695 u46 46)⟩,⟨(R u32 Z1502 32),Z5057,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2527 113),Z6031,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3218,Z6663,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3462,(R Z6907 u82 82),(R u1 Z89 1)⟩,⟨Z986,Z4648,Z7585,Z986⟩,⟨(R u110 (R u102 Z1955 102) 110),Z5307,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨Z2775,(R Z6194 u82 82),Z2775,Z2775⟩⟩,⟨⟨Z294,Z3701,(R Z7058 u83 83),Z294⟩,⟨(R u24 Z1183 24),Z4791,Z7736,(R u24 Z1183 24)⟩,⟨Z2105,(R Z5492 u106 106),Z2105,Z2105⟩,⟨(R u49 Z2926 49),Z6410,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3980,(R (R Z7177 u82 82) u83 83),(R (R Z507 u76 76) u106 106)⟩,⟨Z1370,(R Z4934 u76 76),Z1370,Z1370⟩,⟨Z2314,(R Z5840 u106 106),Z2314,Z2314⟩,⟨Z3113,Z6552,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z727 15),Z4266,(R Z7284 u82 82),(R u15 Z727 15)⟩,⟨Z1534,(R Z5095 u106 106),Z1534,Z1534⟩,⟨(R u49 Z2544 49),Z6068,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3249 127),Z6706,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z162,Z3525,Z6970,Z162⟩,⟨Z1048,Z4681,Z7638,Z1048⟩,⟨(R u102 Z1973 102),(R Z5345 u106 106),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u102 Z2795 102),(R Z6223 u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z353,Z3741,Z7105,Z353⟩,⟨(R u32 (R u24 Z1200 24) 32),Z4835,Z7766,(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2146,(R Z5634 u106 106),Z2146,Z2146⟩,⟨(R u26 Z2978 26),Z6452,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z557 79),Z4034,(R Z7201 u82 82),(R u79 Z557 79)⟩,⟨(R u32 (R u26 Z1406 26) 32),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u110 (R u102 Z2389 102) 110),Z5870,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u63 Z3140 63),Z6595,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4332 u36 36) u100 100),(R Z7340 u83 83),(R u79 Z751 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5155 u36 36) u100 100),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2597 49),(R Z6104 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3267 63),(R Z6752 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3322,Z6826,(R u65 Z25 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z4494,Z7433,(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1787 u36 36),Z5206,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2682,Z6140,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z226 65),Z3633,Z6999,(R u65 Z226 65)⟩,⟨Z1083,(R Z4735 u76 76),Z7672,Z1083⟩,⟨Z2030,(R Z5400 u106 106),Z2030,Z2030⟩,⟨Z2855,(R Z6264 u83 83),Z2855,Z2855⟩⟩,⟨⟨Z406,Z3816,Z7128,Z406⟩,⟨(R u26 Z1291 26),Z4890,Z7825,(R u26 Z1291 26)⟩,⟨Z2238,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2238,Z2238⟩,⟨(R u127 Z3051 127),Z6496,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4116 u76 76),(R Z7239 u82 82),(R u79 Z648 79)⟩,⟨Z1480,(R (R Z5041 u76 76) u106 106),Z1480,Z1480⟩,⟨(R u110 Z2496 110),Z6003,(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨(R Z3202 u46 46),Z6635,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3420,Z6890,(R u1 Z42 1)⟩,⟨Z973,(R (R Z4580 u36 36) u100 100),Z7482,Z973⟩,⟨(R Z1894 u38 38),(R (R (R Z5270 u36 36) u100 100) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2731 113),Z6168,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3670,(R Z7041 u82 82),(R u102 Z277 102)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4767,Z7710,(R (R Z1123 u82 82) u88 88)⟩,⟨(R u102 Z2071 102),Z5442,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2902,Z6310,Z2902,Z2902⟩⟩,⟨⟨Z463,Z3878,Z7157,Z463⟩,⟨(R u26 Z1307 26),(R Z4913 u76 76),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2265,(R (R Z5785 u36 36) u100 100),Z2265,Z2265⟩,⟨Z3097,Z6535,Z3097,Z3097⟩⟩,⟨⟨(R u110 Z704 110),Z4176,(R Z7263 u82 82),(R u110 Z704 110)⟩,⟨(R u26 Z1507 26),Z5069,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2531 113),(R Z6036 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u110 Z3222 110),Z6670,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3489,(R Z6914 u82 82),(R u1 Z104 1)⟩,⟨Z990,(R Z4656 u106 106),Z7596,Z990⟩,⟨(R u110 (R u102 Z1959 102) 110),Z5311,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R Z2779 u38 38),(R Z6200 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3715,Z7069,(R u15 Z315 15)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z4797,Z7748,(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2122,Z5504,Z2122,Z2122⟩,⟨(R u113 Z2943 113),Z6422,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z3998,(R (R Z7183 u82 82) u83 83),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1390,(R (R (R Z4942 u36 36) u76 76) u100 100),Z1390,Z1390⟩,⟨(R u110 Z2327 110),(R Z5848 u106 106),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3117,Z6562,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4276 u36 36) u100 100),(R Z7291 u82 82),(R u15 Z734 15)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5100,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2548 49),Z6080,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3253 127),Z6712,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3572,Z6975,(R Z166 u36 36)⟩,⟨Z1057,Z4692,Z7644,Z1057⟩,⟨Z1983,Z5350,Z1983,Z1983⟩,⟨(R u102 Z2799 102),(R Z6228 u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z366,Z3760,Z7109,Z366⟩,⟨Z1235,(R (R Z4860 u36 36) u100 100),Z7777,Z1235⟩,⟨Z2156,Z5650,Z2156,Z2156⟩,⟨Z3002,Z6458,Z3002,Z3002⟩⟩,⟨⟨Z581,Z4048,(R Z7218 u82 82),Z581⟩,⟨(R u32 Z1412 32),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2401,Z5954,Z2401,Z2401⟩,⟨(R u127 Z3154 127),Z6603,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4368,(R Z7355 u83 83),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5174 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z6110,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6761 u82 82),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3292 127),(R Z6774 u83 83),(R u1 Z6 1)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4442 u106 106),(R Z7380 u83 83),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5183,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6122,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3591,Z6983,(R (R Z189 u76 76) u100 100)⟩,⟨Z1070,Z4708,Z7651,Z1070⟩,⟨Z2003,(R (R Z5374 u36 36) u100 100),Z2003,Z2003⟩,⟨(R u63 Z2821 63),(R Z6242 u83 83),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z386,Z3765,Z7115,Z386⟩,⟨Z1273,(R (R Z4865 u36 36) u100 100),Z7790,Z1273⟩,⟨Z2209,(R (R Z5671 u36 36) u100 100),Z2209,Z2209⟩,⟨(R (R Z3016 u90 90) u106 106),Z6472,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z589,(R Z4070 u76 76),(R Z7226 u82 82),Z589⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z5018 u36 36) u76 76) u100 100),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5964 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3166 127),Z6611,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3351,Z6837,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4512,Z7441,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1809,Z5214,Z1809,Z1809⟩,⟨(R Z2694 u100 100),Z6148,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z244,Z3642,Z7017,Z244⟩,⟨(R u24 Z1090 24),(R Z4745 u76 76),Z7681,(R u24 Z1090 24)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5406,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u24 Z2875 24),(R Z6282 u83 83),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z437 65),Z3854,Z7135,(R u65 Z437 65)⟩,⟨(R u26 Z1296 26),Z4897,Z7836,(R u26 Z1296 26)⟩,⟨Z2245,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2245,Z2245⟩,⟨(R u127 Z3063 127),Z6512,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4132,(R Z7246 u82 82),(R u79 Z660 79)⟩,⟨Z1494,(R Z5048 u76 76),Z1494,Z1494⟩,⟨(R u49 Z2510 49),Z6019,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u110 Z3211 110),Z6648,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3439,Z6899,(R u65 Z63 65)⟩,⟨Z978,Z4626,Z7571,Z978⟩,⟨Z1911,(R (R Z5276 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u113 Z2743 113),(R Z6182 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3690,(R Z7047 u82 82),(R u102 Z286 102)⟩,⟨Z1129,(R Z4777 u106 106),Z7718,Z1129⟩,⟨Z2084,(R (R Z5469 u36 36) u100 100),Z2084,Z2084⟩,⟨(R Z2910 u88 88),Z6346,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z472,Z3885,Z7164,Z472⟩,⟨(R u26 Z1314 26),(R Z4922 u76 76),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z5819 u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3106,Z6542,Z3106,Z3106⟩⟩,⟨⟨Z711,Z4190,(R Z7270 u82 82),Z711⟩,⟨(R u32 (R u26 Z1513 26) 32),(R (R Z5078 u36 36) u100 100),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u113 Z2536 113),Z6052,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3235 63),Z6683,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3500,(R Z6930 u83 83),(R u65 Z129 65)⟩,⟨(R (R Z1021 u83 83) u88 88),(R Z4668 u106 106),Z7624,(R (R Z1021 u83 83) u88 88)⟩,⟨(R u110 (R u102 Z1964 102) 110),(R Z5320 u106 106),(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨Z2788,(R Z6210 u82 82),Z2788,Z2788⟩⟩,⟨⟨(R u79 Z334 79),Z3725,Z7095,(R u79 Z334 79)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z4807,Z7754,(R u32 (R u24 Z1193 24) 32)⟩,⟨(R Z2134 u106 106),Z5592,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2955 113),Z6432,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4018,(R Z7190 u82 82),(R u15 Z524 15)⟩,⟨(R u26 Z1397 26),(R Z4951 u76 76),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2347,Z5857,Z2347,Z2347⟩,⟨Z3122,Z6568,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z744 79),Z4298,(R Z7321 u83 83),(R u79 Z744 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5128 u36 36) u100 100),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2569 113),Z6092,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3259 127),Z6726,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3298 127),Z6806,(R u1 Z18 1)⟩,⟨(R u15 Z765 15),Z4458,Z7411,(R u15 Z765 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5193,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2658,Z6128,Z2658,Z2658⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3614,Z6989,(R (R Z193 u76 76) u100 100)⟩,⟨Z1075,Z4722,Z7655,Z1075⟩,⟨Z2016,(R (R Z5378 u36 36) u100 100),Z2016,Z2016⟩,⟨(R u127 Z2840 127),(R Z6250 u83 83),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z397,Z3794,Z7119,Z397⟩,⟨(R Z1282 u90 90),Z4880,Z7801,(R Z1282 u90 90)⟩,⟨Z2218,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2218,Z2218⟩,⟨(R u63 Z3024 63),Z6487,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4092 u76 76),(R Z7230 u82 82),(R u15 Z621 15)⟩,⟨Z1452,(R Z5030 u76 76),Z1452,Z1452⟩,⟨Z2454,Z5988,Z2454,Z2454⟩,⟨Z3188,Z6623,Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z35,Z3359,Z6858,Z35⟩,⟨Z938,(R (R Z4566 u36 36) u100 100),Z7446,Z938⟩,⟨(R Z1815 u100 100),Z5221,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2699 u100 100),Z6159,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R Z269 u38 38),Z3649,Z7026,(R Z269 u38 38)⟩,⟨Z1094,(R Z4749 u76 76),Z7692,Z1094⟩,⟨(R u102 Z2058 102),Z5414,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2880,(R Z6290 u83 83),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z447 65),Z3864,Z7145,(R u65 Z447 65)⟩,⟨(R u26 Z1300 26),Z4901,Z7848,(R u26 Z1300 26)⟩,⟨Z2252,(R (R Z5777 u36 36) u100 100),Z2252,Z2252⟩,⟨Z3085,Z6524,Z3085,Z3085⟩⟩,⟨⟨Z692,Z4144,(R Z7252 u82 82),Z692⟩,⟨Z1499,(R Z5053 u76 76),Z1499,Z1499⟩,⟨(R u49 Z2524 49),Z6027,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u110 Z3215 110),Z6654,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,(R Z6904 u82 82),(R u65 Z70 65)⟩,⟨(R u24 Z983 24),Z4634,Z7578,(R u24 Z983 24)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R Z5295 u106 106),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z2762,(R Z6190 u82 82),Z2762,Z2762⟩⟩,⟨⟨Z290,Z3696,(R Z7052 u82 82),Z290⟩,⟨(R (R Z1177 u83 83) u88 88),Z4786,Z7730,(R (R Z1177 u83 83) u88 88)⟩,⟨Z2095,(R Z5489 u106 106),Z2095,Z2095⟩,⟨(R u49 Z2917 49),Z6404,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u26 Z479 26),Z3955,Z7171,(R u26 Z479 26)⟩,⟨(R Z1363 u31 31),(R Z4931 u76 76),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z5834,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3110,Z6547,Z3110,Z3110⟩⟩,⟨⟨(R u110 Z717 110),Z4254,(R Z7277 u82 82),(R u110 Z717 110)⟩,⟨(R u26 Z1517 26),Z5086,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2541,Z6062,Z2541,Z2541⟩,⟨(R u63 Z3242 63),Z6688,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z147,Z3517,Z6941,Z147⟩,⟨Z1027,Z4676,Z7632,Z1027⟩,⟨(R u110 (R u102 Z1968 102) 110),Z5326,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨Z2792,(R Z6215 u82 82),Z2792,Z2792⟩⟩,⟨⟨(R u79 Z343 79),Z3733,Z7100,(R u79 Z343 79)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z4812,Z7760,(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2140,(R (R Z5613 u36 36) u100 100),Z2140,Z2140⟩,⟨Z2965,Z6446,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z551 79),Z4028,(R Z7195 u82 82),(R u79 Z551 79)⟩,⟨(R u32 Z1401 32),(R Z4963 u76 76),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u110 (R u102 Z2383 102) 110),Z5864,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u63 Z3127 63),Z6580,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4310,(R Z7335 u83 83),(R u79 Z748 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R (R Z5152 u36 36) u100 100),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2575 113),Z6100,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3264,Z6737,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3319,Z6821,(R u65 Z22 65)⟩,⟨(R u79 Z786 79),Z4482,Z7424,(R u79 Z786 79)⟩,⟨Z1765,(R Z5201 u106 106),Z1765,Z1765⟩,⟨(R Z2671 u36 36),Z6135,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u1 Z212 1),Z3619,Z6995,(R u1 Z212 1)⟩,⟨(R u24 Z1079 24),Z4732,Z7668,(R u24 Z1079 24)⟩,⟨Z2027,Z5395,Z2027,Z2027⟩,⟨(R u127 Z2849 127),(R Z6259 u83 83),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z403 u88 88),Z3810,Z7125,(R Z403 u88 88)⟩,⟨Z1287,(R Z4885 u106 106),Z7817,Z1287⟩,⟨Z2229,(R (R Z5765 u36 36) u100 100),Z2229,Z2229⟩,⟨(R u127 Z3045 127),Z6492,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4104 u76 76),(R Z7236 u82 82),(R u79 Z645 79)⟩,⟨(R Z1471 u31 31),(R (R Z5038 u76 76) u106 106),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2479,Z5995,Z2479,Z2479⟩,⟨Z3199,Z6631,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3378,Z6876,(R u1 Z39 1)⟩,⟨Z970,(R (R Z4574 u36 36) u100 100),Z7466,Z970⟩,⟨Z1887,(R (R Z5248 u36 36) u100 100),Z1887,Z1887⟩,⟨(R u49 Z2717 49),Z6164,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3665,Z7036,(R Z273 u38 38)⟩,⟨Z1111,Z4764,Z7703,Z1111⟩,⟨Z2065,(R (R Z5433 u36 36) u100 100),Z2065,Z2065⟩,⟨Z2896,Z6300,Z2896,Z2896⟩⟩,⟨⟨Z455,Z3874,Z7153,Z455⟩,⟨(R u26 Z1304 26),(R Z4905 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2261,(R (R Z5782 u36 36) u100 100),Z2261,Z2261⟩,⟨Z3094,Z6531,Z3094,Z3094⟩⟩,⟨⟨(R Z696 u46 46),(R Z4164 u106 106),(R Z7258 u82 82),(R Z696 u46 46)⟩,⟨(R u32 Z1503 32),Z5058,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2528 113),Z6032,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u110 Z3219 110),Z6664,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,(R Z6908 u82 82),(R u1 Z91 1)⟩,⟨(R u24 Z987 24),(R Z4650 u106 106),Z7587,(R u24 Z987 24)⟩,⟨(R u102 Z1956 102),Z5308,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2776 u38 38),(R Z6195 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z300,Z3703,(R Z7062 u83 83),Z300⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z4792 u106 106),Z7740,(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2107,(R Z5493 u106 106),Z2107,Z2107⟩,⟨(R u49 Z2929 49),Z6411,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z3986,(R (R Z7178 u82 82) u83 83),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1371,(R Z4936 u76 76),Z1371,Z1371⟩,⟨(R Z2318 u46 46),(R Z5843 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3114,Z6558,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4273 u36 36) u100 100),(R Z7285 u82 82),(R u15 Z730 15)⟩,⟨Z1535,Z5097,Z1535,Z1535⟩,⟨(R u49 Z2545 49),Z6071,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3250 127),Z6707,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3546,Z6971,(R Z163 u36 36)⟩,⟨Z1051,Z4682,Z7641,Z1051⟩,⟨Z1977,Z5346,Z1977,Z1977⟩,⟨(R u102 Z2796 102),(R Z6224 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u24 Z356 24),Z3756,Z7106,(R u24 Z356 24)⟩,⟨(R u24 Z1201 24),Z4836,Z7767,(R u24 Z1201 24)⟩,⟨Z2150,(R Z5636 u106 106),Z2150,Z2150⟩,⟨(R u26 Z2981 26),Z6454,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z562 u76 76),Z4038,(R Z7215 u82 82),(R Z562 u76 76)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z4988 u76 76),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u110 Z2390 110),Z5872,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3151 127),Z6596,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4344 u106 106),(R Z7342 u83 83),(R u79 Z752 79)⟩,⟨Z1659,(R (R Z5156 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2598 49),(R Z6106 u83 83),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6753 u82 82),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3324,Z6827,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4498,Z7434,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1788 u36 36),Z5207,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2684,Z6143,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z227 65),Z3635,Z7000,(R u65 Z227 65)⟩,⟨Z1086,(R Z4736 u76 76),Z7673,Z1086⟩,⟨Z2038,(R Z5401 u106 106),Z2038,Z2038⟩,⟨Z2859,(R Z6267 u83 83),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z3817,Z7130,(R u1 Z414 1)⟩,⟨(R u26 Z1292 26),Z4891,Z7826,(R u26 Z1292 26)⟩,⟨Z2240,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2240,Z2240⟩,⟨(R u127 Z3056 127),Z6500,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4118 u76 76),(R Z7240 u82 82),(R u79 Z656 79)⟩,⟨Z1481,(R Z5043 u76 76),Z1481,Z1481⟩,⟨Z2497,Z6004,Z2497,Z2497⟩,⟨(R Z3203 u46 46),Z6636,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3432,Z6891,(R u1 Z43 1)⟩,⟨Z974,(R (R Z4584 u36 36) u100 100),Z7488,Z974⟩,⟨(R Z1896 u38 38),(R (R Z5271 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2732 113),(R (R Z6170 u82 82) u83 83),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z281,Z3680,(R Z7042 u82 82),Z281⟩,⟨(R (R Z1124 u82 82) u88 88),Z4768,Z7713,(R (R Z1124 u82 82) u88 88)⟩,⟨(R u102 Z2072 102),Z5451,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2906,Z6311,Z2906,Z2906⟩⟩,⟨⟨(R u26 Z465 26),Z3879,Z7158,(R u26 Z465 26)⟩,⟨(R u26 Z1308 26),(R (R Z4914 u76 76) u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2266 u36 36),(R (R Z5786 u36 36) u100 100),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3099,Z6536,Z3099,Z3099⟩⟩,⟨⟨Z705,Z4180,(R Z7264 u82 82),Z705⟩,⟨Z1509,Z5070,Z1509,Z1509⟩,⟨(R u113 Z2532 113),(R Z6038 u83 83),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u110 Z3223 110),Z6672,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,(R Z6915 u82 82),(R u65 Z115 65)⟩,⟨Z1016,(R Z4660 u106 106),Z7604,Z1016⟩,⟨(R u102 Z1960 102),Z5314,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2781,(R Z6203 u82 82),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z318 15),Z3716,Z7070,(R u15 Z318 15)⟩,⟨(R u24 Z1188 24),Z4798,Z7749,(R u24 Z1188 24)⟩,⟨Z2125,Z5505,Z2125,Z2125⟩,⟨(R u113 Z2946 113),Z6423,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z512,Z4002,(R (R Z7185 u82 82) u83 83),Z512⟩,⟨(R Z1392 u83 83),(R (R Z4945 u76 76) u106 106),(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨(R u110 Z2328 110),(R Z5849 u106 106),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3118,Z6563,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z737 15),(R Z4286 u106 106),(R Z7292 u82 82),(R u15 Z737 15)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5101,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2549 49),Z6082,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3254 127),Z6713,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3575,Z6977,(R Z167 u36 36)⟩,⟨Z1058,Z4696,Z7645,Z1058⟩,⟨Z1989,Z5351,Z1989,Z1989⟩,⟨Z2801,(R Z6230 u82 82),Z2801,Z2801⟩⟩,⟨⟨(R u24 Z369 24),Z3761,Z7110,(R u24 Z369 24)⟩,⟨(R u26 Z1236 26),(R (R (R Z4861 u36 36) u100 100) u106 106),Z7781,(R u26 Z1236 26)⟩,⟨(R Z2157 u46 46),Z5651,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3012 u106 106),Z6459,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z585,(R Z4050 u76 76),(R Z7220 u82 82),Z585⟩,⟨(R u32 Z1413 32),(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5956,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3162 127),Z6604,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4422,(R Z7356 u83 83),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5175 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z6112,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3272 63),(R Z6762 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3293 127),(R Z6776 u83 83),(R u1 Z7 1)⟩,⟨(R u15 Z762 15),(R Z4444 u106 106),(R Z7387 u83 83),(R u15 Z762 15)⟩,⟨Z1712,Z5187,Z1712,Z1712⟩,⟨(R Z2645 u83 83),Z6123,(R Z2645 u83 83),(R Z2645 u83 83)⟩⟩,⟨⟨(R Z190 u100 100),Z3593,Z6984,(R Z190 u100 100)⟩,⟨Z1071,Z4710,Z7652,Z1071⟩,⟨Z2004,(R (R (R Z5375 u36 36) u100 100) u106 106),Z2004,Z2004⟩,⟨(R u63 Z2826 63),(R Z6244 u83 83),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z390,Z3773,Z7116,Z390⟩,⟨Z1274,(R (R Z4866 u36 36) u100 100),Z7796,Z1274⟩,⟨Z2212,(R Z5689 u106 106),Z2212,Z2212⟩,⟨(R (R Z3017 u90 90) u106 106),Z6474,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z590,(R Z4072 u76 76),(R Z7227 u82 82),Z590⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5019 u36 36) u76 76) u100 100),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5968 u83 83),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3175,Z6612,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,Z6838,(R u65 Z31 65)⟩,⟨(R u26 Z875 26),(R (R Z4560 u36 36) u100 100),Z7442,(R u26 Z875 26)⟩,⟨(R Z1812 u100 100),(R Z5215 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2696 u100 100),Z6150,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z247,Z3644,Z7019,Z247⟩,⟨(R u24 Z1091 24),(R Z4746 u76 76),Z7685,(R u24 Z1091 24)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5409,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u24 Z2877 24),(R Z6284 u83 83),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u65 Z440 65),Z3860,Z7136,(R u65 Z440 65)⟩,⟨(R u26 Z1297 26),Z4898,Z7841,(R u26 Z1297 26)⟩,⟨Z2246,(R (R Z5774 u36 36) u100 100),Z2246,Z2246⟩,⟨Z3068,Z6514,Z3068,Z3068⟩⟩,⟨⟨Z669,Z4138,(R Z7247 u82 82),Z669⟩,⟨Z1495,(R Z5050 u76 76),Z1495,Z1495⟩,⟨(R u49 Z2511 49),Z6020,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3212,Z6650,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,Z6900,(R u65 Z65 65)⟩,⟨Z980,Z4628,Z7573,Z980⟩,⟨Z1913,Z5288,Z1913,Z1913⟩,⟨(R u113 Z2744 113),(R Z6184 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z287,Z3691,(R Z7048 u82 82),Z287⟩,⟨(R u24 Z1130 24),Z4781,Z7724,(R u24 Z1130 24)⟩,⟨Z2086,(R (R Z5470 u36 36) u100 100),Z2086,Z2086⟩,⟨(R Z2911 u88 88),Z6347,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z474,Z3886,Z7165,Z474⟩,⟨Z1341,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1341,Z1341⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5820 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3107,Z6543,Z3107,Z3107⟩⟩,⟨⟨Z714,Z4194,(R Z7273 u82 82),Z714⟩,⟨(R u32 Z1514 32),(R Z5081 u106 106),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2537 113),Z6056,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3237 63),Z6684,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3501,Z6934,(R Z139 u83 83)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4670 u106 106),Z7625,(R (R Z1022 u82 82) u88 88)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z5323,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R u102 Z2789 102),(R Z6211 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3726,Z7096,(R u79 Z335 79)⟩,⟨(R u24 Z1194 24),Z4809,Z7756,(R u24 Z1194 24)⟩,⟨Z2135,Z5593,Z2135,Z2135⟩,⟨(R u113 Z2956 113),Z6438,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4022 u106 106),(R Z7191 u82 82),(R u15 Z529 15)⟩,⟨(R u26 Z1398 26),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u110 (R u102 Z2376 102) 110),Z5858,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨Z3123,Z6571,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z745 79),Z4302,(R Z7331 u83 83),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5135,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),Z6095,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3260 127),Z6729,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3316 u96 96),Z6817,(R u65 Z19 65)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4466,Z7412,(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1736 u36 36),Z5195,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2668 u36 36),Z6130,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z194,Z3615,Z6990,Z194⟩,⟨Z1076,Z4724,Z7662,Z1076⟩,⟨Z2022,(R (R Z5379 u36 36) u100 100),Z2022,Z2022⟩,⟨(R u127 Z2841 127),(R Z6252 u83 83),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3795,Z7120,(R Z400 u88 88)⟩,⟨(R Z1283 u90 90),Z4882,Z7802,(R Z1283 u90 90)⟩,⟨Z2219,(R (R Z5762 u36 36) u100 100),Z2219,Z2219⟩,⟨(R u63 Z3025 63),Z6488,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4096 u76 76) u106 106),(R Z7231 u82 82),(R u15 Z622 15)⟩,⟨(R Z1468 u31 31),(R Z5035 u76 76),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R Z2475 u46 46),Z5990,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨Z3192,Z6624,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,Z6864,(R u1 Z36 1)⟩,⟨Z939,(R (R Z4568 u36 36) u100 100),Z7448,Z939⟩,⟨Z1817,(R (R Z5237 u36 36) u100 100),Z1817,Z1817⟩,⟨Z2700,Z6160,Z2700,Z2700⟩⟩,⟨⟨(R Z270 u38 38),Z3651,Z7029,(R Z270 u38 38)⟩,⟨Z1095,(R Z4750 u76 76),Z7695,Z1095⟩,⟨(R u102 Z2059 102),Z5415,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2886,(R Z6291 u83 83),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z449 65),Z3866,Z7147,(R u65 Z449 65)⟩,⟨(R u26 Z1301 26),Z4902,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2254,(R (R Z5779 u36 36) u100 100),Z2254,Z2254⟩,⟨Z3086,Z6526,Z3086,Z3086⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4152 u36 36) u100 100),(R Z7254 u82 82),(R Z693 u46 46)⟩,⟨Z1500,(R Z5054 u76 76),Z1500,Z1500⟩,⟨(R u113 Z2525 113),Z6028,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3216,Z6655,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3458,(R Z6905 u82 82),(R Z87 u82 82)⟩,⟨Z984,Z4636,Z7581,Z984⟩,⟨(R u102 Z1953 102),(R Z5297 u106 106),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2764,(R Z6191 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u102 Z292 102),Z3697,(R Z7056 u83 83),(R u102 Z292 102)⟩,⟨(R Z1179 u88 88),Z4787,Z7732,(R Z1179 u88 88)⟩,⟨Z2102,(R Z5490 u106 106),Z2102,Z2102⟩,⟨(R u49 Z2920 49),Z6406,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z481,(R Z3974 u76 76),Z7172,Z481⟩,⟨(R Z1364 u31 31),(R Z4932 u76 76),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2312,Z5836,Z2312,Z2312⟩,⟨Z3111,Z6548,Z3111,Z3111⟩⟩,⟨⟨Z718,Z4256,(R Z7278 u82 82),Z718⟩,⟨(R u26 Z1519 26),Z5087,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2542 49),Z6063,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6703,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨Z152,Z3519,Z6944,Z152⟩,⟨Z1045,Z4678,Z7633,Z1045⟩,⟨(R u102 Z1969 102),(R (R Z5342 u36 36) u100 100),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2793 102),(R Z6216 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3735,Z7102,(R u79 Z344 79)⟩,⟨(R u24 Z1198 24),(R (R Z4828 u36 36) u100 100),Z7761,(R u24 Z1198 24)⟩,⟨Z2144,(R (R Z5614 u36 36) u100 100),Z2144,Z2144⟩,⟨Z2971,Z6448,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z555 79),Z4030,(R Z7197 u82 82),(R u79 Z555 79)⟩,⟨Z1404,(R Z4964 u76 76),Z1404,Z1404⟩,⟨(R u110 Z2384 110),Z5867,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u63 Z3128 63),Z6583,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4312,(R Z7336 u83 83),(R u79 Z749 79)⟩,⟨(R u32 (R u24 Z1623 24) 32),(R (R Z5153 u36 36) u100 100),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R Z2593 u82 82),(R Z6102 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3265 63),Z6747,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3320,Z6822,(R u65 Z23 65)⟩,⟨(R u79 Z788 79),(R Z4486 u106 106),Z7429,(R u79 Z788 79)⟩,⟨Z1783,Z5204,Z1783,Z1783⟩,⟨Z2678,Z6136,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z213 1),Z3620,Z6996,(R u1 Z213 1)⟩,⟨(R u24 Z1080 24),(R Z4733 u76 76),Z7670,(R u24 Z1080 24)⟩,⟨Z2028,(R Z5397 u106 106),Z2028,Z2028⟩,⟨(R u127 Z2850 127),(R Z6260 u83 83),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3811,Z7126,(R Z404 u88 88)⟩,⟨(R u26 Z1289 26),(R Z4886 u106 106),Z7822,(R u26 Z1289 26)⟩,⟨Z2236,(R (R Z5766 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u127 Z3049 127),Z6494,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4110 u76 76),(R Z7237 u82 82),(R u79 Z646 79)⟩,⟨Z1478,(R (R Z5039 u76 76) u106 106),Z1478,Z1478⟩,⟨(R u110 Z2491 110),Z5999,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨(R Z3200 u46 46),Z6632,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3380,(R Z6884 u82 82),(R u1 Z40 1)⟩,⟨(R u24 Z971 24),(R (R Z4576 u36 36) u100 100),Z7469,(R u24 Z971 24)⟩,⟨(R Z1892 u38 38),Z5253,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2719 49),Z6166,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z275,Z3666,(R Z7038 u82 82),Z275⟩,⟨Z1112,Z4765,Z7704,Z1112⟩,⟨Z2066,Z5439,Z2066,Z2066⟩,⟨Z2897,Z6302,Z2897,Z2897⟩⟩,⟨⟨Z459,Z3875,Z7155,Z459⟩,⟨(R u26 Z1305 26),(R Z4906 u76 76),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2263 u36 36),(R (R Z5783 u36 36) u100 100),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3095,Z6532,Z3095,Z3095⟩⟩,⟨⟨(R Z697 u46 46),Z4166,(R Z7260 u82 82),(R Z697 u46 46)⟩,⟨(R u32 Z1504 32),(R (R Z5063 u36 36) u100 100),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2529 113),(R Z6034 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u110 Z3220 110),Z6667,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3465,(R Z6910 u82 82),(R u1 Z92 1)⟩,⟨(R u24 Z988 24),(R Z4652 u106 106),Z7590,(R u24 Z988 24)⟩,⟨(R u102 Z1957 102),Z5309,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2777 u38 38),(R Z6196 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3704,(R Z7063 u83 83),(R u15 Z308 15)⟩,⟨(R u24 Z1185 24),Z4795,Z7743,(R u24 Z1185 24)⟩,⟨Z2109,Z5496,Z2109,Z2109⟩,⟨(R u49 Z2932 49),Z6412,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z3987,(R (R Z7180 u82 82) u83 83),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R Z1388 u83 83),(R Z4937 u76 76),(R Z1388 u83 83),(R Z1388 u83 83)⟩,⟨(R Z2319 u46 46),(R Z5844 u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3115,Z6559,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4274 u36 36) u100 100),(R Z7286 u82 82),(R u15 Z731 15)⟩,⟨Z1536,Z5098,Z1536,Z1536⟩,⟨(R u49 Z2546 49),Z6075,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3251 127),Z6708,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3547,Z6972,(R Z164 u36 36)⟩,⟨Z1052,Z4684,Z7642,Z1052⟩,⟨Z1978,Z5348,Z1978,Z1978⟩,⟨Z2797,(R Z6226 u82 82),Z2797,Z2797⟩⟩,⟨⟨(R u24 Z359 24),Z3758,Z7107,(R u24 Z359 24)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R (R Z4839 u36 36) u100 100),Z7768,(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2151,Z5640,Z2151,Z2151⟩,⟨(R u26 Z2984 26),Z6455,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z579,Z4040,(R Z7216 u82 82),Z579⟩,⟨(R u26 Z1410 26),(R Z4989 u76 76),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u110 (R u102 Z2394 102) 110),Z5883,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u127 Z3152 127),Z6599,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4356,(R Z7351 u83 83),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5166,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2608 49),(R Z6107 u83 83),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 Z3269 63),(R Z6757 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3326,Z6828,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4500,Z7435,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1789 u36 36),Z5209,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2686,Z6144,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z232 65),Z3637,Z7004,(R u65 Z232 65)⟩,⟨(R u24 Z1087 24),(R Z4738 u76 76),Z7677,(R u24 Z1087 24)⟩,⟨Z2039,(R Z5402 u106 106),Z2039,Z2039⟩,⟨Z2871,(R Z6268 u83 83),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z415 1),Z3823,Z7131,(R u1 Z415 1)⟩,⟨(R u26 Z1293 26),Z4893,Z7830,(R u26 Z1293 26)⟩,⟨Z2241,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2241,Z2241⟩,⟨(R u127 Z3057 127),Z6504,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4120 u76 76),(R Z7241 u82 82),(R u79 Z657 79)⟩,⟨Z1482,(R Z5044 u76 76),Z1482,Z1482⟩,⟨Z2498,Z6007,Z2498,Z2498⟩,⟨Z3208,Z6643,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3433,Z6894,(R u1 Z44 1)⟩,⟨(R u24 Z975 24),(R (R Z4588 u36 36) u100 100),Z7567,(R u24 Z975 24)⟩,⟨(R u102 Z1899 102),(R (R Z5273 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2733 113),(R (R Z6172 u82 82) u83 83),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3684,(R Z7043 u82 82),(R u102 Z283 102)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4769,Z7715,(R (R Z1125 u82 82) u88 88)⟩,⟨Z2076,Z5453,Z2076,Z2076⟩,⟨(R Z2907 u88 88),Z6323,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z466,Z3880,Z7160,Z466⟩,⟨(R u26 Z1309 26),(R Z4917 u76 76),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2267 u36 36),(R (R Z5787 u36 36) u100 100),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3100,Z6538,Z3100,Z3100⟩⟩,⟨⟨(R u110 Z706 110),Z4182,(R Z7265 u82 82),(R u110 Z706 110)⟩,⟨Z1510,Z5073,Z1510,Z1510⟩,⟨(R u113 Z2533 113),(R Z6040 u83 83),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3225,Z6678,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3495,(R Z6916 u82 82),(R u65 Z116 65)⟩,⟨(R (R (R Z1017 u82 82) u83 83) u88 88),(R Z4661 u106 106),Z7611,(R (R (R Z1017 u82 82) u83 83) u88 88)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z5315,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R u102 Z2782 102),(R Z6204 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3718,Z7071,(R u15 Z320 15)⟩,⟨(R u32 (R u24 Z1190 24) 32),Z4800,Z7751,(R u32 (R u24 Z1190 24) 32)⟩,⟨(R Z2130 u106 106),Z5506,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2947 113),Z6424,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z517 15),Z4004,(R (R Z7186 u82 82) u83 83),(R u15 Z517 15)⟩,⟨(R Z1393 u83 83),(R Z4948 u76 76),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u110 Z2329 110),(R Z5851 u106 106),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3119,Z6564,Z3119,Z3119⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4288 u106 106),(R Z7296 u83 83),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5121,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2550 49),Z6083,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3255 127),(R Z6714 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z173,Z3578,Z6980,Z173⟩,⟨Z1063,Z4698,Z7646,Z1063⟩,⟨Z1998,(R (R Z5353 u36 36) u100 100),Z1998,Z1998⟩,⟨Z2806,(R Z6231 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u24 Z372 24),Z3762,Z7111,(R u24 Z372 24)⟩,⟨(R u26 Z1241 26),(R (R Z4862 u36 36) u100 100),Z7782,(R u26 Z1241 26)⟩,⟨(R Z2158 u46 46),(R (R Z5668 u36 36) u100 100),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z3013 u90 90),Z6462,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z586,(R Z4052 u76 76),(R Z7222 u82 82),Z586⟩,⟨Z1429,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1429,Z1429⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5959,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3163 127),Z6607,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z758,(R (R Z4432 u36 36) u100 100),(R Z7361 u83 83),Z758⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5177 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z6118,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6763 u82 82),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37497 ok37497)
