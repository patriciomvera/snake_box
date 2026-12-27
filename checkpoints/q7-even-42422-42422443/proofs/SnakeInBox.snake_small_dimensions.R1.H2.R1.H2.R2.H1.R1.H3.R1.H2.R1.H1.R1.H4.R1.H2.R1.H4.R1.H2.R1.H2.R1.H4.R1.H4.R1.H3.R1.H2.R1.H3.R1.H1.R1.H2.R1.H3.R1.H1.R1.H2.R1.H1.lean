import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s35186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 1044957723190165586) (lf 57349)) (node (lf 15100813457) (lf 107215269625920) (lf 8560280133385698639910) (lf 15100813457)) (node (lf 97926681115943859833552900) (lf 131954818023468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 945860934504169484) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 3359067) (lf 846753701128798220) (lf 10403029131)) (node (lf 24741897609229) (lf 783705505637187600) (lf 945863679390810168) (lf 24741897609229)) (node (lf 51132727140421) (lf 981883680853753908) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846250155) (lf 1004413778584485924) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570453523) (lf 89620667007004) (lf 891794094777892884) (lf 5570453523)) (node (lf 64325255864357) (lf 864776898684125212) (lf 107759924805700) (lf 64325255864357)) (node (lf 46734814781461) (lf 981896882375311436) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 972882534281707562) (lf 16577880279) (lf 16577880279))) (node (node (lf 1286173) (lf 109962841055278) (lf 909817289648832548) (lf 1286173)) (node (lf 1548349) (lf 113263120072744) (lf 1548349) (lf 1548349)) (node (lf 138003407855819) (lf 123159664312404) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958111) (lf 1004411581708681284) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597575) (lf 3375425) (lf 122610311397468) (lf 1597575)) (node (lf 88255274414894044227608610) (lf 1117004870861127756) (lf 8117414162626811232298) (lf 88255274414894044227608610)) (node (lf 127008023060679) (lf 136354475212844) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876133) (lf 1004392886789505044) (lf 1876133) (lf 1876133))) (node (node (lf 42334217805837) (lf 3342697) (lf 8117477196528920117260) (lf 42334217805837)) (node (lf 16040452239) (lf 1008919575892967440) (lf 118753162035256) (lf 16040452239)) (node (lf 990904631520952460) (lf 900825490804703286) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194347) (lf 105014367256612) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182981059645083369476) (lf 123158389817372) (lf 882786898610257940) (lf 10182981059645083369476)) (node (lf 1499191) (lf 1080949679992766492) (lf 945864781184254022) (lf 1499191)) (node (lf 65426780905495) (lf 981902379933450326) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445145505848) (lf 1004423675128807474) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506840682645) (lf 107214463991860) (lf 882795692287361060) (lf 121506840682645)) (node (lf 68723839311901) (lf 15033073704) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718556749) (lf 981902374833176662) (lf 68725718556749) (lf 68725718556749)) (node (lf 1157561459784024256) (lf 1044957722250641476) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1351813) (lf 3260743) (lf 7453223273088327909388) (lf 1351813)) (node (lf 56628540137479) (lf 981902379597906006) (lf 1044928579823796266) (lf 56628540137479)) (node (lf 15638012101) (lf 1008926174976098350) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 122605479264276) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3219847) (lf 1044912087149379596) (lf 1171471)) (node (lf 32439284424723) (lf 109961632088092) (lf 882808886426894396) (lf 32439284424723)) (node (lf 62127843434573) (lf 864793391358541882) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974511) (lf 909832139229970470) (lf 1974511) (lf 1974511))) (node (node (lf 1499287) (lf 119857706909736) (lf 1044916485195890708) (lf 1499287)) (node (lf 66524279136309) (lf 5637505064) (lf 115456506216528) (lf 66524279136309)) (node (lf 1777753) (lf 123158993207372) (lf 1777753) (lf 1777753)) (node (lf 16846315707) (lf 122609103093816) (lf 16846315707) (lf 16846315707))) (node (node (lf 778273) (lf 123158390030390) (lf 8560235096289913225252) (lf 778273)) (node (lf 105565801316508) (lf 864786790262095916) (lf 105565801316508) (lf 105565801316508)) (node (lf 1826911) (lf 111063492976714) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 122608835002438) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3342673) (lf 8117333081340843999244) (lf 11208351879)) (node (lf 58827026571307) (lf 702640709391581200) (lf 909824989048946738) (lf 58827026571307)) (node (lf 120410282221707) (lf 918844287226576948) (lf 120410282221707) (lf 120410282221707)) (node (lf 1080992019110461640) (lf 860280998322323492) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1224996691971784716) (lf 734172510832263184) (lf 8560036929110215540756) (lf 1224996691971784716)) (node (lf 8929061901273685835922) (lf 6862999529118679597084) (lf 990895279899902012) (lf 8929061901273685835922)) (node (lf 102158438020456222074355730) (lf 918839882737614912) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867109) (lf 105014501474342) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1946378251) (lf 112163272884268) (lf 8117333094534983532580) (lf 1946378251)) (node (lf 94905178124558541550600218) (lf 109963377033256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885001) (lf 113258019848270) (lf 16711885001) (lf 16711885001)) (node (lf 1056863) (lf 882810542942093372) (lf 1056863) (lf 1056863))) (node (node (lf 1564823) (lf 107214866972730) (lf 972868784883171366) (lf 1564823)) (node (lf 17248559293) (lf 1116992771199516716) (lf 17248559293) (lf 17248559293)) (node (lf 876645) (lf 1004396184787566604) (lf 876645) (lf 876645)) (node (lf 3326245) (lf 122609640030288) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548869) (lf 3359031) (lf 122609640308818) (lf 548869)) (node (lf 319523) (lf 117661167542358) (lf 846770192461004842) (lf 319523)) (node (lf 918844288368394372) (lf 112155823800364) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8929278100447367282850) (lf 972854491702034444) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624270987) (lf 3490139) (lf 8560136003903971360780) (lf 13624270987)) (node (lf 1351112876580225036) (lf 9150395787665754980368) (lf 107759924707384) (lf 1351112876580225036)) (node (lf 12249052440094493458500) (lf 1008923976355463220) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 131957100675276) (lf 945860936114782244) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 14161191059) (lf 819744752848519196) (lf 972858889278521364) (lf 14161191059)) (node (lf 64325524299797) (lf 123158725361692) (lf 945863681672626244) (lf 64325524299797)) (node (lf 51133264076821) (lf 112163608821836) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577650871) (lf 1044928579018416170) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569869) (lf 107214061338670) (lf 990882084149461028) (lf 51131384569869)) (node (lf 68723839311931) (lf 131954818023464) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956933029675210) (lf 123159932780628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067577) (lf 107757508788287) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335443) (lf 3506497) (lf 666609714423037964) (lf 1335443)) (node (lf 98967120789636) (lf 981897981551394894) (lf 882798993238163498) (lf 98967120789636)) (node (lf 8486466157489772093634) (lf 1008905284254859310) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274535) (lf 1004396185324437524) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017453136196747268) (lf 3506545) (lf 990868890010124300) (lf 81000834017453136196747268)) (node (lf 16174817455) (lf 1080943082922999824) (lf 972892974139195448) (lf 16174817455)) (node (lf 61028331806791) (lf 918844287360794678) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943823) (lf 1004396186532397094) (lf 16040943823) (lf 16040943823))) (node (node (lf 12147925139) (lf 107212853706780) (lf 909808496374530068) (lf 12147925139)) (node (lf 65424633258023) (lf 1008926173768138780) (lf 972888576092667978) (lf 65424633258023)) (node (lf 119311441748167) (lf 123159933681754) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754200477928) (lf 105015306780722) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 103914386137229) (lf 1080962877555081268) (lf 882795694703280164) (lf 103914386137229)) (node (lf 68723570745373) (lf 123159664312360) (lf 68723570745373) (lf 68723570745373)) (node (lf 12839492372788973043788) (lf 9150666042126304673878) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3285391) (lf 909835982755938374) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 3244363) (lf 8560027917512914272268) (lf 13221601413)) (node (lf 127005875364007) (lf 117660831416406) (lf 990889780730855474) (lf 127005875364007)) (node (lf 50033081294923) (lf 900819993112264756) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282160193960349040680) (lf 972882532805312532) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9731956875) (lf 3441021) (lf 6936714443421567451156) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 1116978477548240924) (lf 882808888842813500) (lf 92487031319405306755432466)) (node (lf 1513271052884099148) (lf 109963646042170) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 2105585) (lf 122606687223846) (lf 2105585) (lf 2105585))) (node (node (lf 12282159239) (lf 136350381572136) (lf 6936723459416915230756) (lf 12282159239)) (node (lf 35737953542185) (lf 95663149137960) (lf 120954064437328) (lf 35737953542185)) (node (lf 1549304248486510676) (lf 9150548943038434689100) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1130536563082215610) (lf 115455096930360) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 778255) (lf 878307492936286266) (lf 972867687250853924) (lf 778255)) (node (lf 516151) (lf 819754091852234796) (lf 516151) (lf 516151)) (node (lf 1843423) (lf 12818743391) (lf 1843423) (lf 1843423)) (node (lf 3227927) (lf 945866978798223434) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 801717707270930444) (lf 13356032135)) (node (lf 90067113590792198824411146) (lf 79167790317584) (lf 972875383832248370) (lf 90067113590792198824411146)) (node (lf 8634058124478226456770) (lf 1080973873812209716) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1925227) (lf 1004400584444756004) (lf 1925227) (lf 1925227))) (node (node (lf 9731956877) (lf 819744752043212816) (lf 765693308298412052) (lf 9731956877)) (node (lf 31339638579221) (lf 7896017197248293535772) (lf 8117459212916736180292) (lf 31339638579221)) (node (lf 981902380672499858) (lf 1008919579114192960) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727329169461) (lf 122606955462698) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3959644171) (lf 117660831105068) (lf 7231925407792333471780) (lf 3959644171)) (node (lf 103916399583387) (lf 1116992771199516712) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626206978123) (lf 963883578277150798) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105595) (lf 909830485197799484) (lf 2105595) (lf 2105595))) (node (node (lf 8191210140627507527822) (lf 927847087293972544) (lf 8560136018197622521894) (lf 8191210140627507527822)) (node (lf 581699) (lf 1116994970222805036) (lf 581699) (lf 581699)) (node (lf 942147) (lf 122604942196748) (lf 942147) (lf 942147)) (node (lf 3162411) (lf 120952655151184) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3326265) (lf 1044953873624399960) (lf 1106053)) (node (lf 1368227) (lf 131954818703472) (lf 945849385739550762) (lf 1368227)) (node (lf 47834057990151) (lf 123159127375916) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047258149) (lf 1044940126306500620) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 7748515293456293724172) (lf 7453250302387237781643)) (node (lf 11142112669538808283150) (lf 109960827142160) (lf 1044943972181000248) (lf 11142112669538808283150)) (node (lf 13758980293) (lf 1080987067951743028) (lf 13758980293) (lf 13758980293)) (node (lf 15705342156) (lf 972867685841567780) (lf 15705342156) (lf 15705342156))) (node (node (lf 14161240211) (lf 878307490923020316) (lf 846758099175309332) (lf 14161240211)) (node (lf 99517816152213) (lf 918820091528314908) (lf 8560280149878373056580) (lf 99517816152213)) (node (lf 64327672045637) (lf 123159128375374) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440295481) (lf 882810542271004722) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85837127663781805736230924) (lf 1116988376039227438) (lf 7305757420083579682852) (lf 85837127663781805736230924)) (node (lf 33539064438813) (lf 963882476215304232) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956382669815962) (lf 131956428636244) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658034753) (lf 945863680263340100) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 8559955859918876213260) (lf 1409392645)) (node (lf 1026919682161262724) (lf 117660831105108) (lf 1044928579018293290) (lf 1026919682161262724)) (node (lf 8486466157489704943750) (lf 837765193840148526) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 882810540257738772) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479126669) (lf 3277173) (lf 8117513225325939146764) (lf 112710479126669)) (node (lf 16107700398) (lf 9150548910053085855760) (lf 990910671452045368) (lf 16107700398)) (node (lf 131405532717255) (lf 9150503894947532996662) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 122606687027238) (lf 16040714415) (lf 16040714415))) (node (node (lf 12147925125) (lf 107214463729704) (lf 81371645739028) (lf 12147925125)) (node (lf 135801968418983) (lf 95660598984744) (lf 8117513259410799607882) (lf 135801968418983)) (node (lf 135804116164807) (lf 136354475868280) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754200363224) (lf 107764957872184) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 6936696433977169445004) (lf 864791194952532022) (lf 7969903257133114802212) (lf 6936696433977169445004)) (node (lf 106115557187741) (lf 131956428636200) (lf 106115557187741) (lf 106115557187741)) (node (lf 121510733389981) (lf 123159933059162) (lf 121510733389981) (lf 121510733389981)) (node (lf 3178765) (lf 1004418178912763974) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3490125) (lf 6936723446222775697420) (lf 1105927)) (node (lf 1035927981061849222) (lf 119859854671962) (lf 846774594265645106) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 1008908583192444980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803303) (lf 1004423673115541524) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11745222795) (lf 3359103) (lf 7969732111551181389844) (lf 11745222795)) (node (lf 133602945179827) (lf 864776894657429532) (lf 990895278289190972) (lf 133602945179827)) (node (lf 1513271052884082704) (lf 123157785247802) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 7718199347) (lf 972882534013272102) (lf 7718199347) (lf 7718199347))) (node (node (lf 14563860629) (lf 98960543219756) (lf 7969741127546529169444) (lf 14563860629)) (node (lf 11511056563710617616424) (lf 109963242799144) (lf 8560280157574954451026) (lf 11511056563710617616424)) (node (lf 136904298930391) (lf 1117015866581385292) (lf 136904298930391) (lf 136904298930391)) (node (lf 14020102025499227619388) (lf 122610042732600) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1319055) (lf 927843788759089210) (lf 765703199876530214) (lf 1319055)) (node (lf 1564855) (lf 98961684070444) (lf 1564855) (lf 1564855)) (node (lf 141302345474265) (lf 860277698176778252) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522845) (lf 990902975072010314) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1646725) (lf 3424599) (lf 76971183112204) (lf 1646725)) (node (lf 129205167055019) (lf 918813493921382416) (lf 909830483788398648) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 1008918478797242420) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 1004406082002976804) (lf 7181262891) (lf 7181262891))) (node (node (lf 10805715085) (lf 109964250185744) (lf 7305712375291212873748) (lf 10805715085)) (node (lf 64325524299827) (lf 7084387479601361141788) (lf 7969903274725300846660) (lf 64325524299827)) (node (lf 51133264076883) (lf 981890277923520576) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434676543674628493180980) (lf 882798991828877354) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12550643867) (lf 15033983020) (lf 7748434241857140441124) (lf 12550643867)) (node (lf 138001260109995) (lf 123157785034792) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608357357961242) (lf 981897976786665550) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 1004418178241675324) (lf 2105535) (lf 2105535))) (node (node (lf 1319069) (lf 981890282822516800) (lf 8560172046994641551398) (lf 1319069)) (node (lf 1630403) (lf 123158187737132) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 882782499154460684) (lf 1990885) (lf 1990885)) (node (lf 3391789) (lf 7785406544) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 122610042962008) (lf 1597573)) (node (lf 29140078370853) (lf 112163272949836) (lf 93466273447978) (lf 29140078370853)) (node (lf 12027736550504384708614) (lf 8322187308) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908965) (lf 76973599350796) (lf 1908965) (lf 1908965))) (node (node (lf 24740152582149) (lf 3178857) (lf 882782500563746828) (lf 24740152582149)) (node (lf 11745452175) (lf 918813494458548240) (lf 990902974870536248) (lf 11745452175)) (node (lf 13758980237) (lf 1116991671956865076) (lf 13758980237) (lf 13758980237)) (node (lf 7584210991) (lf 1004423674189283364) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801187861) (lf 963877533110681628) (lf 7748515297854340235284) (lf 46732801187861)) (node (lf 103366241173652) (lf 9150512887853136592924) (lf 1044943972181082182) (lf 103366241173652)) (node (lf 1761367) (lf 15034024020) (lf 1761367) (lf 1761367)) (node (lf 66528305946681) (lf 909824987639660594) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 103914386186381) (lf 878301994975412276) (lf 8117414159328276348964) (lf 103914386186381)) (node (lf 35738221977629) (lf 123159127375912) (lf 35738221977629) (lf 35738221977629)) (node (lf 51133398294557) (lf 131949717749844) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018049) (lf 990899676537126980) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 6567779557548658819084) (lf 4630683653)) (node (lf 30239321546759) (lf 15033983060) (lf 8117540263416377835562) (lf 30239321546759)) (node (lf 14564270279) (lf 109962840408110) (lf 14564270279) (lf 14564270279)) (node (lf 16577781959) (lf 909832138022010900) (lf 16577781959) (lf 16577781959))) (node (node (lf 918813498284261508) (lf 3424633) (lf 8560262104693537964044) (lf 918813498284261508)) (node (lf 16107700368) (lf 1117015862554853392) (lf 120954064437304) (lf 16107700368)) (node (lf 999912930287337614) (lf 1008926175512969270) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657395039200723024) (lf 1004410480183771174) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 5838921751) (lf 105564055535656) (lf 945837293393559572) (lf 5838921751)) (node (lf 1107989974220062870) (lf 105557411594280) (lf 990902976481296458) (lf 1107989974220062870)) (node (lf 8191327264458147414166) (lf 1008919579919499340) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615707) (lf 108858027065400) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117414155484147122316) (lf 918841538581725238) (lf 1044925280483409956) (lf 8117414155484147122316)) (node (lf 105565801365684) (lf 136347764326440) (lf 105565801365684) (lf 105565801365684)) (node (lf 123160135155868) (lf 122605479125012) (lf 123160135155868) (lf 123160135155868)) (node (lf 3375377) (lf 1004423676470984774) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1171591) (lf 3211601) (lf 765688906225369100) (lf 1171591)) (node (lf 57728185999399) (lf 15033720956) (lf 7969876243231931924530) (lf 57728185999399)) (node (lf 120410416455883) (lf 864790090139303988) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835899593) (lf 81371645861908) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13892968591) (lf 3539327) (lf 747678905762365460) (lf 13892968591)) (node (lf 6863008549520194945170) (lf 1080949679992438812) (lf 945859283626115132) (lf 6863008549520194945170)) (node (lf 102158438020456222141603906) (lf 109964048367680) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 1004423674323501094) (lf 16846315699) (lf 16846315699))) (node (node (lf 1777813) (lf 105564055535660) (lf 765702100364902436) (lf 1777813)) (node (lf 1531963) (lf 123157382332456) (lf 990910673062690904) (lf 1531963)) (node (lf 16711885015) (lf 981897974504915022) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025498824769596) (lf 127558314950712) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1269903) (lf 981891933633462330) (lf 801732000922091558) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 837769590141796396) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9445746397716005191840) (lf 747674510333100044) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195173) (lf 111063493148746) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2885787659) (lf 3227993) (lf 1044912086343680012) (lf 2885787659)) (node (lf 1053937981793255562) (lf 109960826814480) (lf 1044938474622779448) (lf 1053937981793255562)) (node (lf 44535388921869) (lf 7896134304032744914996) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925291) (lf 891802892548751396) (lf 1925291) (lf 1925291))) (node (node (lf 3422724115) (lf 1080971122617221136) (lf 8560090972305744085012) (lf 3422724115)) (node (lf 33538930286629) (lf 837755300919853084) (lf 945863679390908484) (lf 33538930286629)) (node (lf 51132995625029) (lf 105561438453824) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 909820589593149482) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627467) (lf 878300895061114926) (lf 801730901410463780) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 123158187737128) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733439131) (lf 9150666037728258162766) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056383) (lf 1044938474623066172) (lf 2056383) (lf 2056383))) (node (node (lf 1319057) (lf 1080969474624847936) (lf 91267250389030) (lf 1319057)) (node (lf 11953940565911115702338) (lf 113263120072748) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990887) (lf 909804096918732812) (lf 1990887) (lf 1990887)) (node (lf 3408175) (lf 1004421478253002834) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 90117) (lf 3227955) (lf 115456506216511) (lf 90117)) (node (lf 15101075617) (lf 112163609403468) (lf 1044926380800540710) (lf 15101075617)) (node (lf 125907840344261) (lf 136352864600108) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 945832893937762316) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 3391835) (lf 7748479264659274694668) (lf 11476770955)) (node (lf 33538124898317) (lf 900818891184701456) (lf 972885277557686328) (lf 33538124898317)) (node (lf 44535388872717) (lf 123157382594612) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 105014366961700) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 107212853051420) (lf 909808493555810324) (lf 10134659219)) (node (lf 64325255864341) (lf 918844285615964188) (lf 7969939303522319876164) (lf 64325255864341)) (node (lf 64327135158293) (lf 123158994157644) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 972870984376451114) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537050976269) (lf 109964250431534) (lf 90165322645540) (lf 33537050976269)) (node (lf 35738222026805) (lf 13422460968) (lf 35738222026805) (lf 35738222026805)) (node (lf 120410684874907) (lf 1080981565829988436) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958079) (lf 909834889686761540) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1204363) (lf 3408193) (lf 127556167565416) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 112163273277516) (lf 8560136020396645777450) (lf 88255274378863047984037892)) (node (lf 118210990497927) (lf 15033401388) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 860278798225293332) (lf 15369543845) (lf 15369543845))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 8560199054298754662412) (lf 80999653353768227677749252)) (node (lf 131403384971407) (lf 963849490866536464) (lf 120952453726264) (lf 131403384971407)) (node (lf 1695823) (lf 7527136373262611120182) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 90167738884132) (lf 16175194343) (lf 16175194343))) (node (node (lf 83418980840616371454885892) (lf 1080953531236483100) (lf 891794097865015316) (lf 83418980840616371454885892)) (node (lf 31339772796967) (lf 1116978477548601372) (lf 972886378948526150) (lf 31339772796967)) (node (lf 103367511432038939215151174) (lf 123159665246294) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775456473) (lf 1044932977064927282) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 103914654638221) (lf 963877534721294388) (lf 7748515306650433257508) (lf 103914654638221)) (node (lf 33538661785629) (lf 131948912214056) (lf 33538661785629) (lf 33538661785629)) (node (lf 51132995575837) (lf 1080987070233444438) (lf 51132995575837) (lf 51132995575837)) (node (lf 3162371) (lf 107764958265412) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3293511) (lf 738667310071709708) (lf 1613957)) (node (lf 88859811120685952419553314) (lf 123159664943190) (lf 846774590507515954) (lf 88859811120685952419553314)) (node (lf 15638143177) (lf 1117015864568119342) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642281) (lf 945860935041040404) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3154255887) (lf 3375485) (lf 6125057704176870785044) (lf 3154255887)) (node (lf 63225878470707) (lf 918820090991149084) (lf 7748515319844572790844) (lf 63225878470707)) (node (lf 44535523155985) (lf 918844287629230138) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194345) (lf 1004413778718703654) (lf 16175194345) (lf 16175194345))) (node (node (lf 1761431) (lf 15033720872) (lf 6272640672762163413028) (lf 1761431)) (node (lf 35737953558569) (lf 15032746024) (lf 990910671452045392) (lf 35737953558569)) (node (lf 66526426882133) (lf 1117004865827668044) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846250203) (lf 12818448440) (lf 16846250203) (lf 16846250203))) (node (node (lf 221207) (lf 100066497888310) (lf 945846089486581796) (lf 221207)) (node (lf 1564735) (lf 95663149137964) (lf 1564735) (lf 1564735)) (node (lf 778331) (lf 118760074371160) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 111063492853834) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 801717703244398604) (lf 13355835527)) (node (lf 32438613270539) (lf 900805697044971536) (lf 97864320155698) (lf 32438613270539)) (node (lf 129207314800843) (lf 927851486481334324) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117020816129425608) (lf 765702102982148132) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10035389081661512728588) (lf 89619861667856) (lf 747678909788897300) (lf 10035389081661512728588)) (node (lf 1482805) (lf 7084360458003596869660) (lf 1044938475428446268) (lf 1482805)) (node (lf 133605361377491) (lf 1008918479602548800) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 91267250511910) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3959660571) (lf 113262784528428) (lf 8560054952304818077732) (lf 3959660571)) (node (lf 103916399648939) (lf 918834384642424872) (lf 103916399648939) (lf 103916399648939)) (node (lf 1117015867454570696) (lf 8043744299713359953998) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1007711) (lf 882808887433527356) (lf 1007711) (lf 1007711))) (node (node (lf 1826967) (lf 109964049014848) (lf 990883183661088806) (lf 1826967)) (node (lf 1153027620231151776) (lf 864793387331960876) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 876647) (lf 860285394758287372) (lf 876647) (lf 876647)) (node (lf 3162407) (lf 118760074313808) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 90119) (lf 3424567) (lf 990910678095855704) (lf 90119)) (node (lf 352291) (lf 119860190797914) (lf 882798990016839722) (lf 352291)) (node (lf 1026930679425286276) (lf 963882476215304236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 1004421473555382284) (lf 1876069) (lf 1876069))) (node (node (lf 11476885643) (lf 3539291) (lf 846753703544717324) (lf 11476885643)) (node (lf 1351112876580175884) (lf 864770298930003984) (lf 108857020432440) (lf 1351112876580175884)) (node (lf 12249052440094493458444) (lf 9150548929844295155764) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16108044516) (lf 945846088077295652) (lf 16108044516) (lf 16108044516))) (node (node (lf 12013723795) (lf 837759151358033948) (lf 990873288056438804) (lf 12013723795)) (node (lf 64324987297813) (lf 1080973872201596956) (lf 8117540277710028996676) (lf 64324987297813)) (node (lf 64327403610181) (lf 113263120121934) (lf 64327403610181) (lf 64327403610181)) (node (lf 9150697582724241866934) (lf 1044957720505810986) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736280084) (lf 123156980588590) (lf 1044925280483213348) (lf 85837127663781805736280084)) (node (lf 33539064504365) (lf 136352864600104) (lf 33539064504365) (lf 33539064504365)) (node (lf 8191345281055680184474) (lf 1080983764853276756) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067569) (lf 107758515519556) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597587) (lf 3522881) (lf 7231790286609372577804) (lf 1597587)) (node (lf 125356406513826) (lf 123159128334414) (lf 909820591002435626) (lf 125356406513826)) (node (lf 7896134315035445444742) (lf 9150395804158429397038) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912794663) (lf 1004400583371014164) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 3539313) (lf 1044912086343876620) (lf 86321394720907)) (node (lf 16174669969) (lf 1116971880478834704) (lf 990907372917112888) (lf 16174669969)) (node (lf 61028197556295) (lf 109963377279030) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 860285396503117862) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626131) (lf 10939105320) (lf 945837291111841812) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 1080987066341130268) (lf 990902974870585418) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 1117012567778066522) (lf 135804250415315) (lf 135804250415315)) (node (lf 140754200477912) (lf 97864320278578) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 121506572181645) (lf 1116999922052169780) (lf 891802891542118436) (lf 121506572181645)) (node (lf 95507501207548606221221916) (lf 1117010363385823272) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 12839352759550854397980) (lf 1080981566635507798) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3293443) (lf 1004413780866187334) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3260747) (lf 738667312487628812) (lf 11074183301)) (node (lf 819750800901554310) (lf 123159933378650) (lf 1044932977064607794) (lf 819750800901554310)) (node (lf 58829979639883) (lf 819754093865517108) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196222757368004648) (lf 972858889748545556) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9731956871) (lf 3473789) (lf 7231862348601457147924) (lf 9731956871)) (node (lf 92487031319406406267060242) (lf 85770228793372) (lf 7453376421863937851452) (lf 92487031319406406267060242)) (node (lf 1513254010252525584) (lf 1008919578711539770) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1990771) (lf 945860936248999974) (lf 1990771) (lf 1990771))) (node (node (lf 14429642887) (lf 10939760680) (lf 7231871364596804927524) (lf 14429642887)) (node (lf 66524816023605) (lf 1116988373152940072) (lf 127551134302288) (lf 66524816023605)) (node (lf 189124053770326) (lf 963882478765523020) (lf 189124053770326) (lf 189124053770326)) (node (lf 70926889558077) (lf 122609640030264) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 86441664369572614215221262) (lf 109964250529850) (lf 8560280132286187012132) (lf 86441664369572614215221262)) (node (lf 516143) (lf 837768490630152236) (lf 516143) (lf 516143)) (node (lf 1827035) (lf 860268902083624972) (lf 1827035) (lf 1827035)) (node (lf 3375389) (lf 1004418179181199434) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1187975) (lf 3293523) (lf 846753699786588172) (lf 1187975)) (node (lf 90068884478223274941366282) (lf 810727101253877776) (lf 990889782341763122) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 1117002670831239220) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960523) (lf 105014366765092) (lf 7449960523) (lf 7449960523))) (node (node (lf 1187983) (lf 837759150552727568) (lf 801722101290909716) (lf 1187983)) (node (lf 64325255864371) (lf 8043591149838238384156) (lf 891820486144081988) (lf 64325255864371)) (node (lf 1089988771729391762) (lf 9150512907644345892928) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187077582389332) (lf 860290894329774122) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 6107389979) (lf 119857706909740) (lf 7305712384087305895972) (lf 6107389979)) (node (lf 138001394393259) (lf 109963645501480) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626072694859) (lf 1008926177123582030) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105591) (lf 1004413780195098684) (lf 2105591) (lf 2105591))) (node (node (lf 2214830097) (lf 927848738507571264) (lf 882796791798988838) (lf 2214830097)) (node (lf 614467) (lf 102262903357484) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 860290892316508172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244331) (lf 122610311200848) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1044953867785855064) (lf 1138821)) (node (lf 1400995) (lf 136352865214584) (lf 972870983906426922) (lf 1400995)) (node (lf 12027736550504854511682) (lf 1117005965339246636) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852564549) (lf 1044912086343999500) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3514795) (lf 7969876222341210996748) (lf 1155085)) (node (lf 11142328850567594852366) (lf 123158725263376) (lf 108859436351544) (lf 11142328850567594852366)) (node (lf 112713566560397) (lf 1117015864970772532) (lf 112713566560397) (lf 112713566560397)) (node (lf 16107995340) (lf 1004421475165995044) (lf 16107995340) (lf 16107995340))) (node (node (lf 14161436819) (lf 109964250284060) (lf 846758101591228436) (lf 14161436819)) (node (lf 103915996881045) (lf 1008918477186629660) (lf 990899677946413124) (lf 103915996881045)) (node (lf 51132995510293) (lf 1117005970708299854) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926621122665) (lf 882803389875388466) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 86322065875085) (lf 95668451377198) (lf 7453331372673524531236) (lf 86322065875085)) (node (lf 68723570860077) (lf 123158993141800) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810525) (lf 136354475212884) (lf 1810525) (lf 1810525)) (node (lf 8657969217) (lf 1004418178778546244) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 666609718449569804) (lf 2483134469)) (node (lf 1368103) (lf 119857706909780) (lf 93466273644586) (lf 1368103)) (node (lf 119310502125765) (lf 864786791604420654) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 882786897200971796) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093893) (lf 3309941) (lf 8560235083095773691916) (lf 112710479093893)) (node (lf 16107552912) (lf 963849493416689680) (lf 1044953867785797688) (lf 16107552912)) (node (lf 113813078204559) (lf 981884780365381686) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 860290894061338662) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626117) (lf 100066497314856) (lf 7969939277134040809492) (lf 99516339626117)) (node (lf 855784546461073558) (lf 98959536521256) (lf 945866980207509578) (lf 855784546461073558)) (node (lf 118211661586583) (lf 15034024060) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 107758515421240) (lf 2056315) (lf 2056315))) (node (node (lf 8117288054694580748428) (lf 878307492667850806) (lf 945846087204864036) (lf 8117288054694580748428)) (node (lf 103916399665309) (lf 136354475212840) (lf 103916399665309) (lf 103916399665309)) (node (lf 123709890863261) (lf 1117024664016584816) (lf 123709890863261) (lf 123709890863261)) (node (lf 3244301) (lf 972886377539240006) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617434119) (lf 3359055) (lf 747674509326467084) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 131956429316208) (lf 7305793456577180106802) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 9150422829054728552500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789404873) (lf 1044916484390510612) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13892706443) (lf 3383707) (lf 8117306064141126238228) (lf 13892706443)) (node (lf 102816485367955) (lf 109961632120860) (lf 1044938474622943292) (lf 102816485367955)) (node (lf 1728595) (lf 102262903570490) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 972868785353195558) (lf 16577880275) (lf 16577880275))) (node (node (lf 1777815) (lf 107214463729708) (lf 8117315080136474017828) (lf 1777815)) (node (lf 94300641436780481776877608) (lf 918833285130780712) (lf 990907374527807570) (lf 94300641436780481776877608)) (node (lf 15101272279) (lf 123158993535052) (lf 15101272279) (lf 15101272279)) (node (lf 114852675792889672658288700) (lf 120952655151160) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564833) (lf 927848738104918074) (lf 6936741474914936373286) (lf 1564833)) (node (lf 1564847) (lf 123157382332460) (lf 1564847) (lf 1564847)) (node (lf 123709890961569) (lf 738667311078342668) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359007) (lf 1004423676739420234) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1646737) (lf 3490135) (lf 945832893065134092) (lf 1646737)) (node (lf 129204361715851) (lf 79170474672144) (lf 103359462211640) (lf 129204361715851)) (node (lf 1679437) (lf 9150503893848021368884) (lf 1679437) (lf 1679437)) (node (lf 1958123) (lf 882810541331480612) (lf 1958123) (lf 1958123))) (node (node (lf 1319057) (lf 107212048072720) (lf 801722102901522452) (lf 1319057)) (node (lf 29140480991253) (lf 900822190524940316) (lf 8117477227315245695044) (lf 29140480991253)) (node (lf 48933972369477) (lf 123158187900992) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147479) (lf 1004410480452206634) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698127515) (lf 10939760684) (lf 7969795170742057713700) (lf 14698127515)) (node (lf 138001260109979) (lf 109964048203816) (lf 138001260109979) (lf 138001260109979)) (node (lf 104576584825608357357895706) (lf 1080987069696573518) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 972882535489667132) (lf 2056439) (lf 2056439))) (node (node (lf 10805813393) (lf 981891934036115520) (lf 882796794214907942) (lf 10805813393)) (node (lf 1663171) (lf 1116998268757737516) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1004410478438940684) (lf 1876163) (lf 1876163)) (node (lf 3457325) (lf 14966227024) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 1044956066809110620) (lf 1138823)) (node (lf 24741763391493) (lf 963882483530252364) (lf 7231970447087142141994) (lf 24741763391493)) (node (lf 118211393167559) (lf 123159664312364) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241477) (lf 122604942688268) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957921293) (lf 3211625) (lf 891789697402585100) (lf 24740957921293)) (node (lf 16040452267) (lf 1008918476381323280) (lf 1044946171204288568) (lf 16040452267)) (node (lf 14832738501) (lf 7084387493895012302902) (lf 14832738501) (lf 14832738501)) (node (lf 7449960495) (lf 1044940127917113380) (lf 7449960495) (lf 7449960495))) (node (node (lf 10182836931262867980292) (lf 981874339434151964) (lf 7969876226739257507860) (lf 10182836931262867980292)) (node (lf 99517749035156) (lf 963856087936303132) (lf 108859436433478) (lf 99517749035156)) (node (lf 48934106587207) (lf 131954818023508) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926621024313) (lf 1004413779524010034) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 121506572230797) (lf 837768497676632116) (lf 8560136017098110894116) (lf 121506572230797)) (node (lf 68723839311925) (lf 1117005965339246632) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718605901) (lf 136347764326484) (lf 68725718605901) (lf 68725718605901)) (node (lf 17248952545) (lf 1004423676336767044) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 738667308461096972) (lf 4630814725)) (node (lf 56628540153895) (lf 131954482479188) (lf 972870985785737258) (lf 56628540153895)) (node (lf 15638012103) (lf 981880382318870574) (lf 15638012103) (lf 15638012103)) (node (lf 16577781927) (lf 909808494965243924) (lf 16577781927) (lf 16577781927))) (node (node (lf 918820095555379338) (lf 3449251) (lf 972854493111320588) (lf 918820095555379338)) (node (lf 1466419) (lf 123154967003152) (lf 127551134302264) (lf 1466419)) (node (lf 1071978770998050958) (lf 900825491073138746) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323209296) (lf 891817740720455718) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10256777044238822162438) (lf 13423108136) (lf 8117540251321749930004) (lf 10256777044238822162438)) (node (lf 9076653868811560468630) (lf 13422133288) (lf 972892974139195472) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 9150512914241415659596) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615675) (lf 122608834625592) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615890572) (lf 107214598209590) (lf 90167738761252) (lf 8117414157133615890572)) (node (lf 864795044787683484) (lf 810743593928343596) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1008927827197264028) (lf 105014367084580) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3457297) (lf 1044943972181205062) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1237127) (lf 3244369) (lf 6936741460621285212172) (lf 1237127)) (node (lf 57728185999397) (lf 15033983100) (lf 882803391284674610) (lf 57728185999397)) (node (lf 129206509478091) (lf 1008911881727377460) (lf 129206509478091) (lf 129206509478091)) (node (lf 136905372803273) (lf 122605479559188) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7600842263877932630150) (lf 13086588963) (lf 7231871355800711905300) (lf 7600842263877932630150)) (node (lf 8929061901273753084066) (lf 1116978477548273692) (lf 8117540273311982485564) (lf 8929061901273753084066)) (node (lf 102157552558725185994768402) (lf 123158725656640) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 1044940128051331110) (lf 16309182643) (lf 16309182643))) (node (node (lf 1777825) (lf 107215269134380) (lf 6936741473815424745508) (lf 1777825)) (node (lf 33539064487979) (lf 98964368425000) (lf 1044953868591235160) (lf 33539064487979)) (node (lf 136904298930377) (lf 123159127425102) (lf 136904298930377) (lf 136904298930377)) (node (lf 1056891) (lf 12818743352) (lf 1056891) (lf 1056891))) (node (node (lf 1564827) (lf 123157785894970) (lf 846767993437749286) (lf 1564827)) (node (lf 11806492703664705601568) (lf 864791188308672556) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1153045214564941984) (lf 1004393985764278284) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227941) (lf 111058459811914) (lf 3227941) (lf 3227941)))) (node (node (node (lf 5033271307) (lf 3277145) (lf 76973599031308) (lf 5033271307)) (node (lf 1053944578863022218) (lf 79170474704912) (lf 103361878130744) (lf 1053944578863022218)) (node (lf 51132458688581) (lf 8043708256622689763380) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 1004411579561197604) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570207763) (lf 89619862355984) (lf 801722105317441556) (lf 5570207763)) (node (lf 33538930286613) (lf 900825489059872796) (lf 972885277557784644) (lf 33538930286613)) (node (lf 64327672045651) (lf 927853686846767180) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 93464864358442) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111115) (lf 819750800632234030) (lf 846766893926121508) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 1116998268757737512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139083) (lf 1080977168588996686) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023663) (lf 1044957721713770556) (lf 2023663) (lf 2023663))) (node (node (lf 1581217) (lf 1080971125838446656) (lf 945847188998209574) (lf 1581217)) (node (lf 11953868503918561476612) (lf 13422460972) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892547) (lf 1004413776973873164) (lf 1892547) (lf 1892547)) (node (lf 3440943) (lf 990907373118521426) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 115461539659858) (lf 155653)) (node (lf 1335331) (lf 113263121031246) (lf 801734195918815274) (lf 1335331)) (node (lf 112713432342661) (lf 13422788652) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 1004418175020449804) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 3440987) (lf 7969840193544191967244) (lf 13624254603)) (node (lf 33538124849165) (lf 810727103401459728) (lf 990899676335603768) (lf 33538124849165)) (node (lf 51132727140365) (lf 1116991671688134708) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175161549) (lf 90166329475108) (lf 16175161549) (lf 16175161549))) (node (node (lf 10403094675) (lf 783715955829489692) (lf 81369229623316) (lf 10403094675)) (node (lf 33538661720085) (lf 109961632448540) (lf 8117513256112264724548) (lf 33538661720085)) (node (lf 51133264076869) (lf 1080976074177642572) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577781975) (lf 990885382885965866) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129237020685) (lf 918841538044854318) (lf 945846087204667428) (lf 51129237020685)) (node (lf 35738222026797) (lf 119860189937704) (lf 35738222026797) (lf 35738222026797)) (node (lf 138003407855771) (lf 1117010363385823316) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445859000902036996286) (lf 909834883244310596) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335435) (lf 3440961) (lf 127551134302303) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 113262784577614) (lf 846770196219133994) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 136347764326444) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 1004393986301149204) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 3375473) (lf 945832893065330700) (lf 81000833945388945089052676)) (node (lf 8781505959233624260750) (lf 981863889644453904) (lf 127550328799288) (lf 8781505959233624260750)) (node (lf 44535523139655) (lf 864791189650931766) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194319) (lf 122606553301028) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182981059645553156100) (lf 1116999920441557020) (lf 909808493958610964) (lf 10182981059645553156100)) (node (lf 65424767508519) (lf 85770229153820) (lf 990900777458040902) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 1117010368754810966) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956185305) (lf 1044957721042681906) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 121506840682637) (lf 981891933230809140) (lf 7969876235535350530084) (lf 121506840682637)) (node (lf 68723570810925) (lf 136347495596072) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718556701) (lf 1117015867252473942) (lf 68725718556701) (lf 68725718556701)) (node (lf 3187075) (lf 107759924928580) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 7969732107153134878732) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 123159665205334) (lf 97861904039986) (lf 88859811084653856798556166)) (node (lf 1044953874296258756) (lf 6863008549512073887796) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282196226605860044900) (lf 945837291984273428) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5301739535) (lf 3391869) (lf 6567779561946705330196) (lf 5301739535)) (node (lf 92487031319406406334308386) (lf 85767544438812) (lf 7969876248729490063420) (lf 92487031319406406334308386)) (node (lf 62127843434513) (lf 109963645714490) (lf 62127843434513) (lf 62127843434513)) (node (lf 17248952553) (lf 105014501179430) (lf 17248952553) (lf 17248952553))) (node (node (lf 12282159251) (lf 15033983016) (lf 6567788577942053109796) (lf 12282159251)) (node (lf 66524816023607) (lf 136347495268392) (lf 1044953867785797712) (lf 66524816023607)) (node (lf 1549304248486510676) (lf 112158508220492) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16846250171) (lf 6375997496) (lf 16846250171) (lf 16846250171))) (node (node (lf 221199) (lf 107214598537270) (lf 8117540260117842952228) (lf 221199)) (node (lf 532543) (lf 123156979630124) (lf 532543) (lf 532543)) (node (lf 778327) (lf 120959097626716) (lf 778327) (lf 778327)) (node (lf 3293461) (lf 111057050402890) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3195219) (lf 7305712370893166362636) (lf 11208417415)) (node (lf 58827831877675) (lf 702640712344371216) (lf 945853786067976242) (lf 58827831877675)) (node (lf 120410416439435) (lf 109963243061300) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117024664621465800) (lf 1004396186398179364) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1225023081257508878) (lf 783715955024183312) (lf 765693304271880212) (lf 1225023081257508878)) (node (lf 33538930286643) (lf 900818891990007836) (lf 891820483728162884) (lf 33538930286643)) (node (lf 133605361344659) (lf 9150503900445091135552) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727597867061) (lf 122606687518758) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6107144219) (lf 10939433004) (lf 801730897383931940) (lf 6107144219)) (node (lf 103916399648923) (lf 100061195714600) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 1008923978100293710) (lf 1794139) (lf 1794139)) (node (lf 909407) (lf 1004410481660166204) (lf 909407) (lf 909407))) (node (node (lf 1564815) (lf 109964250579008) (lf 1044926379994841126) (lf 1564815)) (node (lf 1597507) (lf 109963645501484) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 1004400582834143244) (lf 942183) (lf 942183)) (node (lf 3211559) (lf 118753631862864) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155655) (lf 3211577) (lf 990910671653404760) (lf 155655)) (node (lf 417827) (lf 15034024099) (lf 909820588183715882) (lf 417827)) (node (lf 1026932878448541828) (lf 123158993141804) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852597349) (lf 990868890211549196) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624369291) (lf 3244381) (lf 7453367388276404027404) (lf 13624369291)) (node (lf 1433647) (lf 1008911879311458320) (lf 972886377069330488) (lf 1433647)) (node (lf 12249052438445024641036) (lf 1008926175378751540) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 131957100675276) (lf 1004418176631062564) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 14161207443) (lf 878304192388087836) (lf 1044916484390191124) (lf 14161207443)) (node (lf 103915996995749) (lf 1117002669220626460) (lf 8560262135479863541828) (lf 103915996995749)) (node (lf 48933972254741) (lf 963883583377424462) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 105014769909802) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280076) (lf 123158389964846) (lf 90167738564644) (lf 85837127663781805736280076)) (node (lf 33539064504349) (lf 13422788648) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956933029675162) (lf 1117012562409111636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067521) (lf 122608700489796) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 666609716033650700) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 1117005968225271886) (lf 945849385739747370) (lf 125355399856260)) (node (lf 8486430125394151096454) (lf 819750795330633774) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 122605479067668) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093899) (lf 3178869) (lf 76973599227916) (lf 112710479093899)) (node (lf 16174817425) (lf 79173159387152) (lf 1044950569250865208) (lf 16174817425)) (node (lf 100949364644900102929465358) (lf 123158725574710) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 1004400584578973734) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537312389) (lf 95668450738216) (lf 990873288056635412) (lf 10537312389)) (node (lf 93696104730989123407757334) (lf 1117015863360159772) (lf 1044946171204337738) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 119860190216282) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905708339416) (lf 122607492825138) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 121508719730837) (lf 107214464319540) (lf 7969885242734605287460) (lf 121508719730837)) (node (lf 95509714816837451367415836) (lf 123159932780584) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 123709890977997) (lf 1080987070501879898) (lf 123709890977997) (lf 123709890977997)) (node (lf 3318163) (lf 108858027147334) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3293515) (lf 6272640659568023879692) (lf 13221666949)) (node (lf 1035927981531652258) (lf 123159933640794) (lf 97864319959090) (lf 1035927981531652258)) (node (lf 50033081278475) (lf 7084387492795500675124) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282196226605860044840) (lf 1004421474092253204) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11745239183) (lf 3506557) (lf 738671708118220820) (lf 11745239183)) (node (lf 102816619602099) (lf 810733698323677212) (lf 7748542341442337062972) (lf 102816619602099)) (node (lf 12396716465226540220432) (lf 963872580610719802) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7852679251) (lf 945847187588923430) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429905047) (lf 95668450738220) (lf 7305658340891777351716) (lf 14429905047)) (node (lf 66524279119913) (lf 819754091852234792) (lf 8117540285406610391122) (lf 66524279119913)) (node (lf 189124053770324) (lf 1008926176989364300) (lf 189124053770324) (lf 189124053770324)) (node (lf 68727329235005) (lf 118760074313784) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319067) (lf 918836589504331834) (lf 990882085760368676) (lf 1319067)) (node (lf 1581247) (lf 864790088797028396) (lf 1581247) (lf 1581247)) (node (lf 1827031) (lf 666609717040283660) (lf 1827031) (lf 1827031)) (node (lf 3473693) (lf 972888583004946506) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1646727) (lf 3342675) (lf 882782497342423052) (lf 1646727)) (node (lf 90068884532266470469812234) (lf 819734300642836496) (lf 1044932977870307378) (lf 90068884532266470469812234)) (node (lf 8634004080183119200394) (lf 109963243388980) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 122606552809508) (lf 7449960491) (lf 7449960491))) (node (node (lf 10805715085) (lf 864780748316999696) (lf 6936777493816350752788) (lf 10805715085)) (node (lf 33538661834789) (lf 9150395794262824747036) (lf 909834882237677636) (lf 33538661834789)) (node (lf 1089990970752647314) (lf 927847084676726848) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187077582389300) (lf 1004406082405629994) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10537361555) (lf 119859854393388) (lf 7453286336677250744356) (lf 10537361555)) (node (lf 138001394393243) (lf 918836583665713192) (lf 138001394393243) (lf 138001394393243)) (node (lf 104576584825608357357961290) (lf 8855419053356566134862) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105583) (lf 103360469008444) (lf 2105583) (lf 2105583))) (node (node (lf 4362346525) (lf 107215269298240) (lf 7748515307749944885286) (lf 4362346525)) (node (lf 680003) (lf 109964048203820) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 1004406080392364044) (lf 1892581) (lf 1892581)) (node (lf 3309867) (lf 127550328922192) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 118760074543192) (lf 1204357)) (node (lf 1466531) (lf 13423370364) (lf 990885382684344362) (lf 1466531)) (node (lf 12027664488512300269574) (lf 15033073708) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852564517) (lf 1044957718492545036) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740152582155) (lf 3162467) (lf 8117450174931155845132) (lf 24740152582155)) (node (lf 11142328850567594819598) (lf 1080973871396290576) (lf 111056043720760) (lf 11142328850567594819598)) (node (lf 14832738507) (lf 123157382922292) (lf 14832738507) (lf 14832738507)) (node (lf 1957999) (lf 990896932388569124) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 927831143905607708) (lf 7453367392674450538516) (lf 7748434236364146507923)) (node (lf 846776247694688404) (lf 927827290783072284) (lf 1044942873474957380) (lf 846776247694688404)) (node (lf 64327672045589) (lf 117661166649428) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077785) (lf 1004410480989077554) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 103914386186389) (lf 107214061666350) (lf 846766895268331556) (lf 103914386186389)) (node (lf 68723570860061) (lf 1117004865827602472) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398294605) (lf 15033401428) (lf 51133398294605) (lf 51133398294605)) (node (lf 17249018097) (lf 972885278027612228) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 6125057699778824273932) (lf 4630618117)) (node (lf 30239724216359) (lf 119859854393428) (lf 8117513241818613563434) (lf 30239724216359)) (node (lf 128106595147973) (lf 9150449847353957941294) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 1004410478975811604) (lf 16040911047) (lf 16040911047))) (node (node (lf 702640716170477700) (lf 3342709) (lf 945832895347048460) (lf 702640716170477700)) (node (lf 131954281660560) (lf 1008926172962832400) (lf 118755041148984) (lf 131954281660560)) (node (lf 131405532717199) (lf 1116992771199762486) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657395039200723048) (lf 882810541465698342) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 810733704834072708) (lf 107214597963816) (lf 8117513229723985657876) (lf 810733704834072708)) (node (lf 1107989974220161190) (lf 100059182366760) (lf 8117540281008563880010) (lf 1107989974220161190)) (node (lf 135804116066455) (lf 136352864632952) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615731) (lf 122608700391480) (lf 8389615731) (lf 8389615731))) (node (node (lf 8117414157133615939732) (lf 109963377926198) (lf 972867685371740196) (lf 8117414157133615939732)) (node (lf 106115557138589) (lf 15033401384) (lf 106115557138589) (lf 106115557138589)) (node (lf 123160135155916) (lf 131956428734576) (lf 123160135155916) (lf 123160135155916)) (node (lf 3293453) (lf 1004421477447696454) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764917767) (lf 3457359) (lf 8560036924712169029644) (lf 4764917767)) (node (lf 31338833174565) (lf 136354475565176) (lf 882803388868755506) (lf 31338833174565)) (node (lf 99740291233316286277107722) (lf 837768495059386420) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136904835915977) (lf 1044957719029415956) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11745222791) (lf 3408255) (lf 8560027921910960783380) (lf 11745222791)) (node (lf 133602810945683) (lf 85767544471580) (lf 103361878294588) (lf 133602810945683)) (node (lf 50033618231379) (lf 1008923976758116410) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 1004421475300212774) (lf 16577880243) (lf 16577880243))) (node (node (lf 1319061) (lf 100066497314860) (lf 747687705881919524) (lf 1319061)) (node (lf 11511308769138242404404) (lf 98961684070440) (lf 1044950570056351826) (lf 11511308769138242404404)) (node (lf 136903762043081) (lf 1117004866096398412) (lf 136903762043081) (lf 136903762043081)) (node (lf 14020102025499227422780) (lf 122610311200824) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1826977) (lf 102265520816186) (lf 8560054953404329705510) (lf 1826977)) (node (lf 1581121) (lf 1116991671687872556) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 1004392886252634124) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490079) (lf 1044946171204460618) (lf 3490079) (lf 3490079)))) (node (node (node (lf 109960827551876) (lf 3178841) (lf 972854491232010252) (lf 109960827551876)) (node (lf 837765199679471754) (lf 123154966315024) (lf 945859281344233528) (lf 837765199679471754)) (node (lf 44535388921925) (lf 918833288352202804) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056427) (lf 882795693293994020) (lf 2056427) (lf 2056427))) (node (node (lf 1204243) (lf 123156242235408) (lf 7748434233061047418900) (lf 1204243)) (node (lf 64324987412517) (lf 837755298235498524) (lf 8560199085085080240196) (lf 64324987412517)) (node (lf 64327403610195) (lf 1080969471202066496) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147447) (lf 891806191083634730) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627475) (lf 13087244332) (lf 8117369123332002562084) (lf 12550627475)) (node (lf 138001260044443) (lf 918839882200645672) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733439179) (lf 1117015866715603022) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056431) (lf 1004421476776607804) (lf 2056431) (lf 2056431))) (node (node (lf 12953329821) (lf 123158188548160) (lf 891803991053746214) (lf 12953329821)) (node (lf 1728707) (lf 105561438289964) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 891789698409218060) (lf 1876131) (lf 1876131)) (node (lf 3506477) (lf 972892981051457618) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 1044957723861254236) (lf 1204359)) (node (lf 55528357437477) (lf 981896882039767116) (lf 846770193803214890) (lf 55528357437477)) (node (lf 127007486189767) (lf 123159932780588) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241445) (lf 860277698713649172) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143965709) (lf 3260777) (lf 909804095912099852) (lf 42333143965709)) (node (lf 11745419407) (lf 927820693713305616) (lf 111058459639864) (lf 11745419407)) (node (lf 13758931085) (lf 837769591886659638) (lf 13758931085) (lf 13758931085)) (node (lf 7449927727) (lf 1044925280483532836) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182981046450943836164) (lf 981891931620196380) (lf 8117450179329202356244) (lf 10182981046450943836164)) (node (lf 846776247694688404) (lf 981870486714220572) (lf 7969939304621831503942) (lf 846776247694688404)) (node (lf 48934106587159) (lf 136352864600148) (lf 48934106587159) (lf 48934106587159)) (node (lf 66527500640313) (lf 122607492530226) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121508719730843) (lf 109964250480692) (lf 846766897684250660) (lf 121508719730843)) (node (lf 35738221912093) (lf 113258019799080) (lf 35738221912093) (lf 35738221912093)) (node (lf 51133398229021) (lf 1008926177660452950) (lf 51133398229021) (lf 51133398229021)) (node (lf 17248952513) (lf 1044942878508122180) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1155205) (lf 3211591) (lf 6936714439023520940044) (lf 1155205)) (node (lf 30239724199943) (lf 136352529055828) (lf 8560280135584721895466) (lf 30239724199943)) (node (lf 128107668906181) (lf 123156979941422) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 1004413777510744084) (lf 15503777959) (lf 15503777959))) (node (node (lf 918820095354028164) (lf 3539321) (lf 8560280119092047478796) (lf 918820095354028164)) (node (lf 32439284441139) (lf 85764860084252) (lf 7305793462074738245692) (lf 32439284441139)) (node (lf 1071978770998018190) (lf 864793388674187322) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657395039200673872) (lf 891803992060379174) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 1237139) (lf 13423370280) (lf 972858891157831700) (lf 1237139)) (node (lf 35737953558581) (lf 112155286667304) (lf 990907372917112912) (lf 35737953558581)) (node (lf 9076798002144061472918) (lf 963882476215369804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255135803) (lf 111063492804664) (lf 8255135803) (lf 8255135803))) (node (node (lf 270363) (lf 981884785264377910) (lf 7969939285930133831716) (lf 270363)) (node (lf 105565801365660) (lf 819750793317302316) (lf 105565801365660) (lf 105565801365660)) (node (lf 121510666272924) (lf 122608700391487) (lf 121510666272924) (lf 121510666272924)) (node (lf 3490065) (lf 108859436351551) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1368199) (lf 3260753) (lf 765688907835981836) (lf 1368199)) (node (lf 1400875) (lf 131954482577520) (lf 891810588123512882) (lf 1400875)) (node (lf 113813212455051) (lf 9150449850652492824628) (lf 113813212455051) (lf 113813212455051)) (node (lf 9150666052579048063176) (lf 860278799299035172) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1187857) (lf 95668450910254) (lf 7748380189865518874644) (lf 1187857)) (node (lf 8929043885775664726162) (lf 85770228826140) (lf 8560262131081817030716) (lf 8929043885775664726162)) (node (lf 102158438002440724053245970) (lf 1117002671636545600) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1126035163082014898) (lf 1044926379995160614) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 118757994446996) (lf 13423108140) (lf 765702101975515172) (lf 118757994446996)) (node (lf 94905178124558541550665770) (lf 837769590141796392) (lf 1044956067614490716) (lf 94905178124558541550665770)) (node (lf 15101272265) (lf 1080977167783460942) (lf 15101272265) (lf 15101272265)) (node (lf 1056887) (lf 7785406520) (lf 1056887) (lf 1056887))) (node (node (lf 1826971) (lf 123158390063162) (lf 882796790993584166) (lf 1826971)) (node (lf 11806492703664705568800) (lf 100061195714604) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1153045214564909216) (lf 860280996711710732) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260709) (lf 122609103437898) (lf 3260709) (lf 3260709)))) (node (node (node (lf 5033517067) (lf 3293529) (lf 7231970430594467725324) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 123154966347792) (lf 909834881834975288) (lf 8633913991695749628042)) (node (lf 42336231399437) (lf 1008919578308886580) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 909832139095752740) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570224147) (lf 107212048400400) (lf 846758097833099284) (lf 5570224147)) (node (lf 64325524332597) (lf 864776895999770652) (lf 990899676335702084) (lf 64325524332597)) (node (lf 51132995624981) (lf 112163608494156) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 945849386612178986) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698373275) (lf 837765199141748782) (lf 882795691481956388) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 105561438289960) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733373595) (lf 1117005965608026190) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023647) (lf 122608163913788) (lf 2023647) (lf 2023647))) (node (node (lf 1843361) (lf 1116999922857476160) (lf 8560262118987189125158) (lf 1843361)) (node (lf 11953940561512599404548) (lf 119860189937708) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892515) (lf 76972189941772) (lf 1892515) (lf 1892515)) (node (lf 3457327) (lf 1004423677276291154) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 286725) (lf 3326259) (lf 115456506323026) (lf 286725)) (node (lf 303139) (lf 13423370324) (lf 801734199945347114) (lf 303139)) (node (lf 1026932878649893058) (lf 927853678659469356) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990819) (lf 972882532268441612) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 3473755) (lf 8117414146134136815628) (lf 11476787339)) (node (lf 1351112876580225060) (lf 1008905282241593360) (lf 1044942872669356088) (lf 1351112876580225060)) (node (lf 51132458639373) (lf 98964368687156) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175112397) (lf 122606553006116) (lf 16175112397) (lf 16175112397))) (node (node (lf 12013707411) (lf 810737553593761820) (lf 945837291111645204) (lf 12013707411)) (node (lf 64325524299813) (lf 981894680399265820) (lf 8560235113882099269700) (lf 64325524299813)) (node (lf 64327672078421) (lf 1117004871196672076) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577781943) (lf 1004423674591936554) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569877) (lf 95668451049518) (lf 972867685371543588) (lf 51131384569877)) (node (lf 35738222026781) (lf 15034023976) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003407790235) (lf 117656066375764) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105473) (lf 1004413780731969604) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597579) (lf 3473729) (lf 127558315049064) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 963883583041880142) (lf 882798990822244394) (lf 88255274414894044026257412)) (node (lf 127007486173319) (lf 6715425586424339398702) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047274567) (lf 765693306889125908) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 972854491232206860) (lf 81000834017446539126980612)) (node (lf 12953444497) (lf 123154966675472) (lf 7785283640) (lf 12953444497)) (node (lf 61028331806795) (lf 9150449851752004452406) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194287) (lf 860280998456541222) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537312403) (lf 89620667662364) (lf 7748542319452104507412) (lf 10537312403)) (node (lf 30239992635415) (lf 1008923974744850460) (lf 945866977925791818) (lf 30239992635415)) (node (lf 103367511432038389123694614) (lf 117661166960726) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058410315186392) (lf 97864320016434) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 121508719763613) (lf 123158390014004) (lf 8560172045895129923620) (lf 121508719763613)) (node (lf 68723570810909) (lf 8322187304) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718491165) (lf 123159664623702) (lf 68725718491165) (lf 68725718491165)) (node (lf 3219847) (lf 122608700784708) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3195211) (lf 8117306059743079727116) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 1117010368419266646) (lf 972875381952938034) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 7084369478396991160372) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820840) (lf 1004418175557320724) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5301985295) (lf 3416479) (lf 738671706507608084) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 123155771621404) (lf 8117450201319434911804) (lf 92487031301390908245950482)) (node (lf 62127843418129) (lf 1117002671233892410) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974505) (lf 91265841102886) (lf 1974505) (lf 1974505))) (node (node (lf 14429642899) (lf 131954482479144) (lf 747687701855387684) (lf 14429642899)) (node (lf 66524279136297) (lf 8321859624) (lf 118755041149008) (lf 66524279136297)) (node (lf 189121973370964) (lf 1008923977966075980) (lf 189121973370964) (lf 189121973370964)) (node (lf 16846119099) (lf 14965932088) (lf 16846119099) (lf 16846119099))) (node (node (lf 778263) (lf 864793393975787578) (lf 8560262117887677497380) (lf 778263)) (node (lf 516155) (lf 1116988373152940076) (lf 516155) (lf 516155)) (node (lf 778319) (lf 127556167467103) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 122609103142986) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3227987) (lf 7748434228663000907788) (lf 13355901063)) (node (lf 58827831894059) (lf 1008892088101863440) (lf 8117540267814424346674) (lf 58827831894059)) (node (lf 129206509461643) (lf 123158725558324) (lf 129206509461643) (lf 129206509461643)) (node (lf 1117024664621449416) (lf 860285396368900132) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9731956877) (lf 810737552788455440) (lf 8560054943508725055508) (lf 9731956877)) (node (lf 31339638579237) (lf 810733700471226396) (lf 7969885260326791331908) (lf 31339638579237)) (node (lf 1089990970954113218) (lf 927847081992372288) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528305913909) (lf 1004400584847409194) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3959644179) (lf 13086916652) (lf 6936777502612443775012) (lf 3959644179)) (node (lf 138001394393267) (lf 123157516566568) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398278219) (lf 9150548944137946316878) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 1004411581171810364) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826959) (lf 918841539252813888) (lf 91267250192422) (lf 1826959)) (node (lf 565315) (lf 123157785034796) (lf 565315) (lf 565315)) (node (lf 942187) (lf 105012756152332) (lf 942187) (lf 942187)) (node (lf 3309863) (lf 122610042732624) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 1004423677678944344) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 15034024131) (lf 93463857528874) (lf 1351843)) (node (lf 1630279) (lf 1117004865827602476) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1004423672578670604) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 3277149) (lf 882782498147827724) (lf 13624500363)) (node (lf 25841409253391) (lf 918844284810657808) (lf 990900775847247928) (lf 25841409253391)) (node (lf 121509793849541) (lf 9150566944242804670516) (lf 121509793849541) (lf 121509793849541)) (node (lf 16108044492) (lf 972882533879054372) (lf 16108044492) (lf 16108044492))) (node (node (lf 12013756563) (lf 864780749122306076) (lf 81371645542420) (lf 12013756563)) (node (lf 103915996995733) (lf 109961632776220) (lf 972885279436898372) (lf 103915996995733)) (node (lf 64327403610133) (lf 981897981886939214) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528440393833) (lf 122606955954218) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127663780156267462668) (lf 1080959579020197934) (lf 7231970443788607258660) (lf 85837127663780156267462668)) (node (lf 68723570860085) (lf 927853678659469352) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956933029609626) (lf 119855089664084) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034801) (lf 945863686705791044) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1089541) (lf 3178821) (lf 7748299120674179547148) (lf 1089541)) (node (lf 1026919682161262724) (lf 113262784905294) (lf 990885382684540970) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 1008906383766503470) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 1004406080929234964) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321394720901) (lf 3195253) (lf 7969939272735994298380) (lf 86321394720901)) (node (lf 12886327440) (lf 1008923973939544080) (lf 115456506216504) (lf 12886327440)) (node (lf 100949364644899552838074382) (lf 1117002670965456950) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 105014500982822) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147990677) (lf 98966985670696) (lf 1044916484390387732) (lf 12147990677)) (node (lf 100617327796375) (lf 123155772309532) (lf 7969939306820854759498) (lf 100617327796375)) (node (lf 119311441649815) (lf 131956429357168) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315186392) (lf 122608163455032) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 121508719730829) (lf 837769597188259894) (lf 909817290051633188) (lf 121508719730829)) (node (lf 106115557187765) (lf 1117012562409111592) (lf 106115557187765) (lf 106115557187765)) (node (lf 123709890977949) (lf 1117015867520909402) (lf 123709890977949) (lf 123709890977949)) (node (lf 3350935) (lf 122608834707526) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3342667) (lf 747674507715854348) (lf 13221798021)) (node (lf 1035923583015338118) (lf 1117012567442522202) (lf 8117414167024857743410) (lf 1035923583015338118)) (node (lf 99740291233317385855918146) (lf 900822192135553076) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13282196226605860028456) (lf 990873288258060308) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 13892722831) (lf 3539325) (lf 7748371182666264117268) (lf 13892722831)) (node (lf 100617462112403) (lf 819740897712635932) (lf 8117477222917199183932) (lf 100617462112403)) (node (lf 1513271052884099088) (lf 981886979388637242) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7852679219) (lf 1004418176765280294) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237141) (lf 98966985670700) (lf 747687703466000420) (lf 1237141)) (node (lf 66524816023593) (lf 864790088797028392) (lf 972892976018292818) (lf 66524816023593)) (node (lf 123709622509769) (lf 1080987069562355788) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020102025499227619420) (lf 118753631862840) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1319063) (lf 918841538850160698) (lf 1044925281288912932) (lf 1319063)) (node (lf 1564859) (lf 109963242799148) (lf 1564859) (lf 1564859)) (node (lf 1827023) (lf 1004384090159480844) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 972888576562495562) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1187973) (lf 3408215) (lf 909804095509299212) (lf 1187973)) (node (lf 102816082649227) (lf 109960826781712) (lf 882808885621522488) (lf 102816082649227)) (node (lf 8634058123378647646346) (lf 918833285667848244) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255266859) (lf 860290893927120932) (lf 8255266859) (lf 8255266859))) (node (node (lf 1187981) (lf 878307490117713936) (lf 7231925398996240449556) (lf 1187981)) (node (lf 33538661834773) (lf 810733703155580956) (lf 7748542345840383574084) (lf 33538661834773)) (node (lf 8929206034056095482002) (lf 963875879145603136) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434528969722038816768052) (lf 882810541734133802) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10537361547) (lf 15033720876) (lf 801730898994544676) (lf 10537361547)) (node (lf 102816351084699) (lf 102260219002920) (lf 102816351084699) (lf 102816351084699)) (node (lf 104575551798932480008470554) (lf 9150566958536455831630) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105567) (lf 122608163618876) (lf 2105567) (lf 2105567))) (node (node (lf 4362346513) (lf 963877535526600768) (lf 7969876236634862157862) (lf 4362346513)) (node (lf 1614019) (lf 105558753935404) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 882810539720867852) (lf 1925349) (lf 1925349)) (node (lf 3375405) (lf 127558314950736) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 118755041206360) (lf 1335429)) (node (lf 1351717) (lf 927853686511222860) (lf 1044928579018096682) (lf 1351717)) (node (lf 12027736546106338197510) (lf 136347495596076) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6778560549) (lf 105012756643852) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143932939) (lf 3309923) (lf 8560172032700990390284) (lf 42333143932939)) (node (lf 11745452199) (lf 1117002668415320080) (lf 972888576092618808) (lf 11745452199)) (node (lf 121509793849485) (lf 9150666023434607001652) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211023) (lf 990882084351082532) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 107212853379100) (lf 882786896194338836) (lf 1220629)) (node (lf 103366241173668) (lf 1008919576698273820) (lf 972886377069412422) (lf 103366241173668)) (node (lf 64327135043605) (lf 119860189937748) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 1004411580500721714) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506572230805) (lf 819754099167117364) (lf 7969840206738331500580) (lf 121506572230805)) (node (lf 35738221977645) (lf 112158508154920) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718605909) (lf 1117024657037197396) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249018081) (lf 1004421477313478724) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 6272631652368769122316) (lf 2483200005)) (node (lf 25841275035655) (lf 15033720916) (lf 8560235099588448108586) (lf 25841275035655)) (node (lf 13490512069) (lf 918844286823923758) (lf 13490512069) (lf 13490512069)) (node (lf 16040911015) (lf 1004411578487455764) (lf 16040911015) (lf 16040911015))) (node (node (lf 7526974222789667537028) (lf 3252619) (lf 8117540246923703418892) (lf 7526974222789667537028)) (node (lf 131954281660560) (lf 1080987065535823888) (lf 1044956066809086008) (lf 131954281660560)) (node (lf 1071978770998051014) (lf 100063880314934) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657386792662138960) (lf 882796792805621798) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1237015) (lf 102265520603176) (lf 8560235087493820203028) (lf 1237015)) (node (lf 1107989974220161174) (lf 102258474057768) (lf 972888577971781706) (lf 1107989974220161174)) (node (lf 9076798002144061571270) (lf 927853679062138956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615723) (lf 108864469516344) (lf 8389615723) (lf 8389615723))) (node (node (lf 8117414157133615939724) (lf 109964250497078) (lf 990882084149657636) (lf 8117414157133615939724)) (node (lf 864795044787683484) (lf 1117024657037197352) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1008927827197264028) (lf 136354475245688) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3326221) (lf 990900776048754758) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3178833) (lf 6567806579146423091212) (lf 4765048839)) (node (lf 57727112241189) (lf 136354475827320) (lf 7748515314347014651954) (lf 57727112241189)) (node (lf 99740291233317385788735498) (lf 900825490670485556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803301) (lf 105013293514772) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13892706439) (lf 3506559) (lf 738671710534139924) (lf 13892706439)) (node (lf 102816619585683) (lf 123155771654172) (lf 8117513251714218213436) (lf 102816619585683)) (node (lf 50033618214931) (lf 918844288031883328) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 990896932522786854) (lf 16846315731) (lf 16846315731))) (node (node (lf 14563942549) (lf 102265520603180) (lf 6567806592340562624548) (lf 14563942549)) (node (lf 11511308765289750364200) (lf 981883680853491752) (lf 8560280160873489334360) (lf 11511308765289750364200)) (node (lf 14564384969) (lf 963883575726997582) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675216444) (lf 127556167467064) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269911) (lf 981886984287633466) (lf 801731996895559718) (lf 1269911)) (node (lf 11806492703664705601592) (lf 98964368425004) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1013431976714764448) (lf 860278797688422412) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178789) (lf 1044957722653294666) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1138699) (lf 3211609) (lf 990868890009927692) (lf 1138699)) (node (lf 1053944579064422562) (lf 1116971880478474256) (lf 972880879511109688) (lf 1053944579064422562)) (node (lf 51132727140427) (lf 927840484922605620) (lf 51132727140427) (lf 51132727140427)) (node (lf 1925323) (lf 1004410480049553444) (lf 1925323) (lf 1925323))) (node (node (lf 1543675923) (lf 123158389719056) (lf 7969795161945964691476) (lf 1543675923)) (node (lf 64324987412501) (lf 9150422815860589019164) (lf 909834884653596740) (lf 64324987412501)) (node (lf 48933972369429) (lf 1116998268757901376) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986667575) (lf 1004411579963850794) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 810743601377476654) (lf 8560090981101837107236) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 105558753935400) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003542139091) (lf 123159127752782) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056415) (lf 1004423675799896124) (lf 2056415) (lf 2056415))) (node (node (lf 15100813469) (lf 123158390112320) (lf 1044926379995037734) (lf 15100813469)) (node (lf 1613893) (lf 112163608428588) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 1004411577950584844) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 972892974609006674) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 120954064461916) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 123158994116684) (lf 7969840210036866383914) (lf 88253503491431971867082756)) (node (lf 113812943986823) (lf 131956428636204) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876165) (lf 738671709124853780) (lf 1876165) (lf 1876165))) (node (node (lf 42334217707533) (lf 3309929) (lf 7969903243938975268876) (lf 42334217707533)) (node (lf 16040452263) (lf 8043708236831480463376) (lf 115454224498744) (lf 16040452263)) (node (lf 14832738445) (lf 837769594571014198) (lf 14832738445) (lf 14832738445)) (node (lf 7449731119) (lf 1044957720103157796) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182981059645553156114) (lf 123156242333724) (lf 8560172037099036901396) (lf 10182981059645553156114)) (node (lf 103366241058964) (lf 123155771981852) (lf 8117513257211776352326) (lf 103366241058964)) (node (lf 65426915254343) (lf 13422788692) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445950812216) (lf 972882534818578482) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 88521223348365) (lf 918841538447507508) (lf 7453367401470543560740) (lf 88521223348365)) (node (lf 68723839311917) (lf 119852807913512) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725718605853) (lf 9150566962934502342742) (lf 68725718605853) (lf 68725718605853)) (node (lf 17248821441) (lf 1044942872669577284) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1220741) (lf 3227975) (lf 7231862344203410636812) (lf 1220741)) (node (lf 56628540203047) (lf 13087244372) (lf 990885384295252010) (lf 56628540203047)) (node (lf 14564270277) (lf 95665833803822) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266164902) (lf 81370236452884) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918820095555379332) (lf 3187075) (lf 990868891620835340) (lf 918820095555379332)) (node (lf 63225878454323) (lf 864776894657396764) (lf 7453367414664683094076) (lf 63225878454323)) (node (lf 8781650092016033906830) (lf 9150449853951027707962) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194345) (lf 1004411579695415334) (lf 16175194345) (lf 16175194345))) (node (node (lf 1237127) (lf 10939433000) (lf 990873289667346452) (lf 1237127)) (node (lf 31339772813353) (lf 113254932512808) (lf 1044950569250865232) (lf 31339772813353)) (node (lf 9076798001593970114710) (lf 981896874993287244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 111057050353720) (lf 16846315739) (lf 16846315739))) (node (node (lf 270351) (lf 123157517459510) (lf 8117513238520078680100) (lf 270351)) (node (lf 103916332548252) (lf 837765192095219756) (lf 103916332548252) (lf 103916332548252)) (node (lf 123160135041180) (lf 107764958093380) (lf 123160135041180) (lf 123160135041180)) (node (lf 3522833) (lf 108859436556358) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1630343) (lf 3293521) (lf 7969759128750899150860) (lf 1630343)) (node (lf 32438747504683) (lf 136352529088632) (lf 891810590539431986) (lf 32438747504683)) (node (lf 129207314784459) (lf 864790092823658548) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621465828) (lf 1004393987374891044) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 44531361898509) (lf 100066497421366) (lf 7969741118750436147220) (lf 44531361898509)) (node (lf 8929061900174174208146) (lf 783712102706954268) (lf 972880881390387260) (lf 8929061900174174208146)) (node (lf 102158438020455122562727954) (lf 109964048695360) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306159669) (lf 1044957720237375526) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1269787) (lf 13423370284) (lf 7969759141945038684196) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 864791188308672552) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711950553) (lf 1117005965339295822) (lf 16711950553) (lf 16711950553)) (node (lf 1056879) (lf 14966227000) (lf 1056879) (lf 1056879))) (node (node (lf 1237135) (lf 102265521143866) (lf 91264834273318) (lf 1237135)) (node (lf 12953559201) (lf 123157516566572) (lf 12953559201) (lf 12953559201)) (node (lf 843877) (lf 765688908842614796) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 115455096930384) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597722763) (lf 3342681) (lf 7305757406889440149516) (lf 9597722763)) (node (lf 33538124898341) (lf 1116971880478507024) (lf 107757508788280) (lf 33538124898341)) (node (lf 51132458688525) (lf 9150512901047276126260) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250187) (lf 909817291058266148) (lf 16846250187) (lf 16846250187))) (node (node (lf 3422773267) (lf 89620666974236) (lf 882786895388934164) (lf 3422773267)) (node (lf 31339638464533) (lf 9150449837458353291292) (lf 1044942872669454404) (lf 31339638464533)) (node (lf 64327135158341) (lf 963882483865796684) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 1004418177033715754) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618171440365453450) (lf 878307492130979886) (lf 891802890870915108) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 112163608428584) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003542139035) (lf 981902372551442516) (lf 138003542139035) (lf 138003542139035)) (node (lf 2023615) (lf 891820484734795844) (lf 2023615) (lf 2023615))) (node (node (lf 12953329809) (lf 105564056027200) (lf 972868786762481702) (lf 12953329809)) (node (lf 11953940565910645915652) (lf 15034023980) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990891) (lf 122604942393356) (lf 1990891) (lf 1990891)) (node (lf 3522863) (lf 1044950569250971730) (lf 3522863) (lf 3522863)))))))
set_option maxRecDepth 524288 in
private def p35186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c29f5c79f27d54fb603e826a900322fc40053eb8b92080c2ee53e9822613ba195c3c90655093e1088069053e093a3fbc08508d502fe46987f6817702ec00980bea7cb084412753df810a11b29bbc21126ed4f6e0e280e2a7af05942b953d38d3208d414a53a18b9e03649d053cf810a11ba9e6c619278f19dc34653b98c3a2116023822c90770f3c3a286a10f091fa62e583cf0e8e1e120ddc6db02260b720dcc1b9039a06ea3e1c2f70a2e03e409147ad8c220892398c62b00ae1062073c0e727a51cb60838045035204d2111c2070fae20bc44c822507fe1b9c325419f8e621dac39640e7a7be039c1119297010a41d49508483033d1e969cc882e8447088c2f4c4752541088e07392b504461b3495485e90bce01dc011860b0be617c43e1882f0f4a211422a856509d9088e073861f2506088c3d692130106023c9f247ad844611cc3109187040e187c941883b01ce01dc0118013256a182c2fa85f10f5a49dc13f93e70fae1e943f493b920ea02140779297017e11ec33892b104da06ac1ac835b063e4f329dcc2230c3e4ee494147ad8f5a41d49dcc48325411eb62398013010a03bc94b80bf08f606bc95842238c3e4a0c1f38621230e081c07380770046006c95a860b0be617b47a887c3105e1e944228895033e41d40428083252e484c33885eb08aa114c314856509464784313928d086217d42f985f10bda094427693ba833f182c95a80e70c3e4a0c3e188370f5a1f7c3109187040e20ec011801b0bea17c49dc9297033e484c9e79365044a0a1417182f524ee4f5c923419f906e1eb43ef882f0f4a1fa43109187040e187c9418077003617d42f68223050219c412b826b033e47829dcc2071e9a3d44047808d0112484c14093bd278a44223e1c3e707fa00d483a8081278d067e146824e81cf4ad40cf8621230e1f0c07393de8f8717d42f9830b05ea4424923803f020e00b2073c0e708e64ad42f985ef0f861f5c3d2886327b600f401f9075221211f42438517252e4ac49dc846ea7b71f0c3ef87ad106e18848c3803b07ce067c95a860b0bea17cc01693db2212145c1ff53e5a0ea11f494b53db8fbe1eb441b83e7256a182c08492a909fe0ffa3e1c0e708e618848c3803b040e067c3058225044e4f3c909828120ea1ea601e80ef0171039e310918700760f9c103819f256a182c073803d007e41d4884830b278620dc3d687df277a089414093cf2425039e31091870076081c0cf92b50c1617d42f9802d27b620d441b87a90f5a1f0c3ef80e724264f3c112830b27c9039e01d93e901ea3d347a893e724ee0a0483a80e701de442405a830b0a2e060409153e9840e089c9de93e585ea4f9488453e7840e0c1c13f8226a7cb041c92353db87ce4f0c200910909fe042495453d583e20572073d3e103521f8c07380b4907718849ea419f9076067c9ead18700764f7a0cfc83b00b601640088f4d1ea2188c9418035007241d488480ef016a064c0cf81e8907720ec9ed93d4a7c70a3406e86b305654f860d180ed01694f6e02e91e10412016c02c801d256a182c2fa85f11e9a3d4412b822505c60c2c18382f5221249dc92382df06ca4f6a41dc01d00a2017c946883b27bf187c941483b8fbe1eb441b87d70f4a20ec31383e9256a182c2f985f108320ffc28c84ff09d64aa29eec1f103f60eda9e7c5f50bda095c9e753db82aa07a29ecc709029a0cda9ebc36305bd4f563109186a7a7186495953d1908a22fc41753cfa3c20a5c12753cd85be491a9e5c01b002601d29e4c845117e1f5a111c03504160a0430b8222a78f0f9c9e191091e9a3d441fe803520ea01fc9e2c155029e07a29e1c6130072145c20053c18d8a1afc3c253bf8a0603ec09153bd8c2a0c2c11353bb8e12053429d53b98aca15d495493b787da1b3407d84dea76b048c9d9c7dd2763228c3e153af8c3a08aa9d6c08301694eae2e485dca7530fcc341808f08d94e9e37785e50c954e961f7843d08154e8e3a28378a72f020c14b82788fc7041408181e8800f18a4003864b272e1f8a9d0c6b1097510261f78408a73f173c25d48438fce2244421539d917e21129cdc3ef08194e663d2883a800f001c000862904894e3e003800505e24e3a9cbc8bf11314e5645f87e8a72720f44234811828607a23d7c7af102121a63d488688013002400093918c4e105a44dc49b08191e9e3d3889aa71f0d6c36782c8907b1e9c41e538d909222dc433538b8c3a08b29c4c3ef08154e1e229884d0fd91f9646087e4a70b083c1145383820e04d2426c7ad109908b6107822c900722fc3f147eb900622dc3f55381841e08c29bfc6290c954df608481348f77229c3dd4693828e052c016468f8d2617bc347537b829205140165379827e04f4016448b813e122a9bbc06904a14dd62e5845909754dce3aa8ca79026234c46143db878a0f6a5b4c09b01c12d7e5af834b067a0d245b44b5f96be329c19f8b7a96bf0d041a68b5ea6e34dc4278850525014dc694184f925514dbe0e781d7036d4db60b7817308dd4da60cb81a103d14d9e0e881d9036d4d96103822285cb0b949b29369233a0b9c92842e5a6ce0bf417282f922f14dae3b8876902e20dea9b4c2eb0602459a9b2d36526cf4d9c178830722c94d9e8c682ed24994d968bd924305ea49ea9b1c4c11a214d86279850522694d7e1f3850d07f5) (ReplayFast.packedGroup 6 0x90e1048242848b0824122429587960a52148c3cb0521114e1f5845286bb0f1c1ae4225840e0892110c2070441089e10382268597083416542c9841a0b22162c20d05890f661e283d887af0f141eb43fd87ce0ff2416c03926bd0fe61f383f888030f9c20044dd87da137220ac3e90829105e1f4841689b30fb426c44e187da138226dc3ed09b515be2e1856e8ae7170c2b944ad8b8e12b22b6c5c30ad920ae416882a903720b440d47ff905a1ffa3dfc82d0f7d072e44981ca8f9f224c3e748519126214240fc89311111ef644987bc8fc3207c3f047b7903e1eda403c81f100d003e448800e90fb224443e485f9122217a3dac8910f6921ae448886a90ab229c42a47fd914e1ff23f9c8a70fe521c645d88709147231c4624883918e220a40ac8c710291fc646387f08fa7234c3e947ab91a61eaa440c8d31101214e46988529027234c409480991a6202244bc8a31161223e451888e90f7228c43d481d91462072407c8a3101d223645b888c90b722dc42d4849916e21223d9c8b70f6521de460887690b3230442c480d918220322f5c8bf0bd51e8e45f87a290c722fc431476791b21d9a44ac8d50ecd1f5646b87668fa723443b345eb912a17aa3e4c8970bd5072e3ea81ca8f571f4c0e5413b8f9204ea007c7ab001d1e8e3d1800ea8f701349cd435f878e0d7a1b0c3c706c115c62e185708a47171429145258b8a1492293c5c50a4d12be2e384ae88a30fac228445587d61152227c3eb089d137e1f684dea6c314349b054678426519a44dc3ef1135102e1f7840a8bbb17242ee5431842250c2206c3ef0819503e2e6940ea86f0fd4a1b4229841e08a2a06c67128191fde1f987f6a7d31b6c9f453cf87e64f3a9e1c3e727854ebe10793aea7bf0fcc9ef473187d21cc2a3cc61b27494e8e1e793a2854b0f4c152422b841e08aa25fc5cf097d09d6109827484f3084c13c4277842609da2c4c5cb0b11101e1f7840688e30fcc238446b87e611aa234c3f308d112e62e784b8896f173c25b44bd8b9e12f219ac3d106690ce61e8833886770f4419d44e787ea139a1bfc3cf06fd0de61e7837886ef0f3c1bb425184220942126c2110499094e108825284f7084c13d42d9842a0b6216ec21505b913be1fa84ee89d30fd4274424b8422092a217c3f1085d14fe2e6853e8a7b173429e453b8b9a14ea199c3d106650cde1e8833685c3085417042db842a0b6a16fc21505bd09f6109827c88630fc4218442d87e210b2214c3f1085110ae1f8842a88db0fcc236446f87e611ba276c3f509d914de2e685368a73173429c43e3879a0f8a2ecc5c90bb14dd635293748b23172c2c8458d8b9616322c5c5cb0b15163e2e5858ea6db0fcc9b645d78b92175a2eac5c90ba9176e2e485daa8bf0fc4a2f54558aae5152a3bc621108950be1fa942ea837084ca0d422f841e08ba9ddc5cd277506ee10a81baa7b30f449ec424f8c7a093aa3ad40307fd51ce07d8af68f8b22443e28120a8e3165c6424873912621ca405c8bb101551be3a38c8ea8d351a4377546d873e2f52a35c6ef07fe51a641b88b2a3e703e457b50dda1ba47caa33c299010e09e2a32d4071165518e030945d27c9518631d86330e51226e30f889aa8bf01a431e8430a8bb0354068802c87ff0f9c1ff545b803217cc11654598bf600849f2545787a21bfc0a08336a3db47b427a850f0a1644628f6d1ed0a0613fc88d51eda266145c98144eb87ea13aa86fd1ed23de145c86f51ed8a1e142c86d50dda8ae437428b91eca8af140c27f90daa8ab050ca1f5453841e0104a1885ed045951460f68387289f058c0c5544d8a064c12a25c5170a064c1aa24c17b019207a2331c6190cc51f4641687d0a88f05ac39e84d50ae12ea62a18ba88817010c20546a38b9a17242b146a18d461a84304544587a2050419948b9917622e2a21c6330cbd510614b8276a803188ca004be9a2424c3c27b930895ff44fc989850126a52bde1f380390242500c1ff44eb8db613aa56dcbe915fe2bdc1c28adaa87f173438284210a7947ce87191fb0a0247caa1ece5b201214047d3543ba2264b6428092c8a85707f42ae815c89d7044c2754be9a8562fcc1c38be8a87301149d6437b879e0dea206c04f081950de08484eca86b50b4a185433a86613e427891a4a86746f428291a2a8630174128542f8b961734273542d8c7618dc3c242c7841a0b1aa15c391073a32faa14c3f5021213aaa13c3f509d55096310822ca6d31dfc3be9368a847050419c5421a5d64bdc2529300a83f030c14a437d879e0df2a0ec171036d506e341808f04f55066307864a84d3082c03c82688d5f1abc35586088a93146c2a443fb87ce0fea136c20b00f209b22eec79b0bb9505e5478b0301362fdaa0acab901362cb2a09c485090611e497954118ee61da4397540f828614ea9c3c3eb0ce24e1ca06c20b00fa09b2118c20f046120de4488836845f188c027822ea81703ec01b830b0a064ef4a04d3b30241501e44887c48453011c1144231808e08c2a02c3e7090e06149e187c3280720e43e3c81f0f8d5006027822c8eef07dc3bb87690b66176a9ffc5f70bf21d229fec5ef0be21d229bbc63d26ed4fee3ba8777083612da25dc5c9019e12ea9fcc3cd0f3e080c1f153f78f3e176a9fac6990796030c14953f3a72a1f5a9f8c8010f814fbe1f885cf0b9a)) (q (ReplayFast.packedGroup 6 0x544617194a505c954061b083db102a208aa7ec08329d91e863d083fca9db19e413c54c384be0e1414487ef0fe602fc41382930ebe0f6a333c7d32a01199633285ed0ccd4f6e0f587bd0f9e4f6aa5fc03d016908c62f88230a9672cb42d38d50a94b041c16c546d829a14f296bc1430a7932661fa83f30b15325e0b881b499271bdc1954c8f88c205ec2c74c7f88b231fa645c1390dee4fda642c17703d131fe3b4876d18e7163c0ec939e98d7531c0c64c5d808a02d2629c14327792bb60ec858e95130ff405389ab8f6e20e23d0c64b0adb1e9c418448b95da15b42458c930eef07dca72448b891615b45768c9303ee176c64c879f28d9122e64b848b29862a22245c56d15da122c3d089ab098e13146398c9318d631fc0fb87770bb6175c64c87870f3e153c62e8c8b190a07bc1ed8829103e5294647873909aa165c96b857111aa4fa40af837b18a515b6a768a8929fa15b4a598c988adb15b464c54a9819e1a9420d84bc8adb324ca768a8915da52fc63981f329fa0ab462e878d295231fc06786a5273e111c3cd856d2756154c64554a998d6324c2d785dd191e153c22494a8a9fb52fc34754eda97e31cc576848b098e325c6498c6b03ee15742ee54dd8092226aa5fcaed0b66324aa59c2ad28db51b462e54ad879e53f2a4ec03f00b600b2a3fc1f52a2151be341939e985718e42174aeda9862a24a598c5d15da1e8464c83a1293a30ac639809d0b4e02ec8434c2b951252746498c2b192e1e6ca514c2ba93a2bb4a598c5d03da52bc41487cf103e122c2628c7f1856024ca3f83a103da52fc0c694ed02ca5374a378c5298572bb4a3f848b098a31fc239949d15da52cc62e81ed295e208405f8829103e1e341d087a1297e421c9d092cf013630ac9fa941f0e76234aa4ecc9315da52cc62e81ed295e208c45188290f9e207c3c683a1091652b463984c7293a325aa8bc57d03d1545624f80baa9d715749f554d38b661a3a245d4c3091553260a0815ca83b09e413a868329912f5620f84bc891753ac5ea8a89193252cc62e81ef0f1a0e7ca0e809329a6533c61580c518fe4e8464981f70916176c3cd951389321a3a245cc992966317454481ef17aa0e7c3c6941d0126533c0628c7f29a630ac9d08c93088e0f6c414885129d6164c2d9848b18e550765ea8c99296631741cf8a8929d61e848408c93013e507463955118f3a0f8aa75cc9917aa2a24576809b29d63174a59d4b31925543e40f8572a8e307dc2d994e4a83b07dc3d085b3036e50740b98c53191e0e24a3892d0aa1b0f6c0c6950b8f9e20a2a75ca8903d652bc41487cf0f7a0e84a7580e327b630ac06285a70b3e31fc63994a1191d5426a6d83feaa0f1a5c06293ecaa0b050c29f54e782c6539aa81c16d02de00b2a73c39529cd53760af816529b9540645286b8a9bf1e341cf94dea9ff1c043c244ad88921a7c25654fd8e820deca7dc6d50f0953e634f8292a9ef07d4a0e54f580964e02a79c64b29e31e9c3ec54ef8ee614eaa76c163070e0632a57c3a1295d53ae06180e2a9d3058ca73c73b06c153963cd85daa9c719e413b48118b9a2042a70c78d283d537e0f7809f299d530609694c0a9bb163c64754a582e65292a6dc7e11071536639e84490ae5535e3a38590a9ab050419b54d38186533aa68c045016d533e1ed949301c553360dd837ea99722ac35c54c982fa163aa63c7d1119d53160b5873d06c11f363e680e28f431e8464954c380e631aaa60c127005952fe2238459116e323aa5ec633297701749f254b983be05729edd3db031952de3cd9442a83f0f6ca0f8822a96b187c20354af8f1a0f6aa56c5930b5a323c64281650e7215c40c585030ea552763cd949c8f431e843cd94ad03ee52bc9d554b3a7d652be2ae8c6aa93705cc2c747a1a95e526c3d083e1293552c631e842ea95f1a3ca568c6b0b6607dca5354ada9361e7c1e054ab8e7215caa54c56d1915529e2ae85d68adb164c2d78c8f190a1ce426a87550ada207c46654a588b2163aa51c1fd0bb5528622c93a0a90f229405f8813290e0a4aa4fc1f70b66176aa4ed44318d5526e63594431925526622c86bd82fa1d1c2c746b78d7a1d7c35b549783da52563c983daa9271ef44145491a7420acaa47c0cf26e9523604280bc915720ac455548b8402176aa44c7390ea9521e0e28360a90b016c03a548382ca520639c84d50ae151fe2d28c84a8fb1a7c14a47bf8c6650c235dc0e50f7e1aea3e6c7bb0f99518e4348834a8931ce42b8544788fa4682a21c55d288307f49d5543583ee4eaaa11c04b0c3a4e02a0fc8a30ea9502e043808f273d016e02c805b03d11f2600787c8a80b186432f53f783961f529f6c0e30d721efe3df88aaa7cf1a9425e53e18c2651aa9ebc61928854ef620d853c916f1ce445b5397818a03929c2c04127094e46008801d0269088e3098222a70f0f44a11535f842250d25f4c21128c52da68f68be891b307ac5b448d78b96512246ac5c3288d234e03e938691a30844a2048c78796507a462c5c927ed2306103940a917f00e4a0248bb8ce24fb245bc5c327ad22c61f49390914f00dc9de48938c2a4f9a3d6c2070f59224601e93e08f8700e43e1488984264e5a10fc207043d0f761e283dc85270f2c149426b841609aa22bc3eb08ad104e1f4841288330fa420c432d87920cb2123c209048d) (ReplayFast.packedGroup 6 0x4f7a8f9c51723e53d6e01d8f5b04494e9638b848aa02353c43234f5b8fb21e9cab04ee1aa12089276dc83707fd3b2e041827c9d8b01e40534ec1879e0f4c341808f04f93aeea7886489d6b19c42294eab8c1a0bdc7554eb38c2253cc3d64eab8d9e5632753c00f0fbd397668884c31525388e7118e5d202a1c5c8084e5d8e3a1c648114e239e9a3d5c38a8f5a9baf19dc9e74c278c3e4e6a3e2cecb1c463aac75a87c5009a4e6c755861f1d691f167558eb50f8a397461380332af9309e2398eab1d6a0f3c1e9861f093a12446eb8ec1184e3aec334867104ee3a9a613cdd71d663aac75a861f0f8a397461382e3044e18449d28eda9d7701ec7628eab1d6a1f5c9ce8453094a3aec76bc43708153ace3e28e5d2af20a047534eaf87a60f341574eab9d663b5c75584811d893aae7598ed71d5614447704eab8f8a397401d86172b12309c1718401107220d43f08897044a3abc770834f1d561bba759c7c51cba309c1718eb32b423ad430b803b044e1f7c41b83fd2b423ad4ace8ec51d96388c24184751bae3b0402281ab29195686765959f1c4556767658e232b3a3ad4acfc04d113556762398eb30f8a397461382e32b37185c01d82272b331f7c41b83fc9da3189c2094ecb9d963b8428b8eb50c3e3b42acbc575279d3b467658ee10a2e3ad42878c451da15656294958580be10baa04c07d0ce211529d2c44108153b2e76587c51cba00dc61382e32b0a3b5ca0493a499a70e1c1d08cd2a74b3acc3e28e5d006e309c17182270c16185c3088eb51db6126cabf4eb38f8a39741e783cd274a55e47598ea70502375cac9c1af077956163e28e5d040e0f4c1e68ee12b0a564c45355858f8a39747658037184e0b8cac287deab2755e47538281055e03bc6eb5585a80e5612ac8c1b3030a2c7aac2d5850245563e0d783cf079a0ef2ac6c7150a1e1bbaac5c39517c5562675787c51cba55ec76d825b2b120f3459c55898f8a3974abc8ea70502375c65fc3d3079a32faac3c49d273556160c083cf079a061c1de8eb2aafb12746eb4eab8d9e55f47554ecb81f603e47658eab2b070f3c1e8958182261b6c170557f8882101aabec3cf07a21b2c36682e102263b2aabdc3d3079a1b1c1585479809a51e2ab3c7b3014d4e963e28e5d04fe55ea3e2d4770f8932fe07782ae986b0f3c1e995668f8b3abc1e787710efe0f4c1e68ee12b021f149c58edb0e521c5c65f8c3504be3a9c13b82750bde004c116538b80824e2a3e2cdd7184e55fc1898e2300623b841868eab1d5e0b8c3e293a51db51f166eb8c272afe0c4c71180311dc20c347558eaf05c618343e285172af956067708eaf07a25604ac295831db61c5c5f083431689560eabf95812b0a375c61383131c4600c4770830d1d563abc17193a58c3a560c3e2850f0a2e4e9476855859d5e0f441e68bf317b60d1c59c55819bae309cabf83131c4600c41868eab1dc23abc17183cd2b02560c3e295771671560e77086132af9560661387710efe1ca430e872b1dc20c4c7118517274b3ad402793a4aaff375c759957f1d5e074c0ed83d1079a560471181b103062b3c5688343157956067708eaf184e1dc43bf804b27163b6c3948717079e0f340978adaaaff0a0cabd557da8023ad2abdcea72af30f3c1e994e28f8b1b3c07c87c5068a5192abbc6cf01f21f141a39465824251943775575870e31523edc07901511ece3d987daaae706c40c18ae195c62b841c48aeeaae30f3c1e683b8aadf1c542455567810609d2ab2c61f0936101aab1c03702424ecc11255618c4e5062aafc52928515576368810109b9311621f840a984f3114755955d184d3116aaf8e5d2ac6309e1e883d32ac2309c1e78c451792097ca718ea6aabf55bc755822f1d6a5584770955f1c46559c01c85172aca1b3c3e2c2c70f8a2012ab7c3cf07a20b6c16c85f1002a4e02ab2d55d05ee3aaaaafcee1079e0f44a5295652abe3aaaab4c4412ad155b636786eeaacf0f3c1e880f501f20b647555561aace1dc43bf872b0e521584ab095691d6955861e695611d5e559c3b8877f0e5655ac770851702b2388aab5cb5506863162ab4c61b0815559eab083cd09163abc1a28347169d5596770804b2702187476d956509161c5c75755658ee21dfc394556385ce3abaab0d55d1d563b84aafc2eb1d5d55761e783d105b60b64a5285f1002a388c9c08ee106163972aadc3d107a6556602e824aaaaf0f1c39d87d2989f555c62b8389189d555e1c7839b197555563c994cf83de533aaa9c82b0ecd5546697954f9a221314549554da9b64d92a7dc6d929f5552e39d8754aa934414953830b23050b5616a831aaa8f1e6ca45420184021772aa2c7c10241550e0eb8590aa8305f43a3858c81970324065802caa6f1e5ca9b416d82de05b4a9fc06f00d600b2a9ec8d902c3524c1ee4097812e05840c6553b82c61cec1af553984062312a9bc1f70bb154d610093aa865b1bdc09c832ca9d30ea412f94e8aa67185c1ff5531a6f600b41678336aa5f053429f552d8de61c7aa95c16d036154a6088810d03d1549ea6a8141061e0572a92c171076606c2a91cab9098635d2a90c78d0e72166ca0f551f879e05c40f44bd581ae1a945ea551d82e20df2a37c2790d5251ba6d9cdb3157213146ba551b8d62036425e4c938272324aa62c38504be5312a8cc31129e9))) (q (q (ReplayFast.packedGroup 6 0x4d941a68c20ac2f0a0c14096159ef6579474f561381f600c4af1849108e612547d0901d0a02061408e93b1106a0feab08c48f08d7172c2e7846b08d2004c2f7939aac1f07540ee95e9045206cab06c5cd0b9657dab05d54d080158262438400a9f3031ca7c560788725772b02c12f29e9580e30f947aac031254af155f98a8e57d643b8830abe317242e68d22abdb17242e685cf1aca368c2628d2300e62aba6f6c4f32bfe381244ed5ed1bda382c70a860f1c36142c38a95f505c657c4a35803b113a3752af8c5cd0b961b2c3668e052ac30424277489d85c6183c1888de91bca57c436795610dde225c44e55f58c1e57d4ab0889f106e0ffc01d95f8abdb37b47058e150c1e373c01c850d07fe20c43d38e1b0e2a57d4ab055db8d661a2a6f6ce152bb637b4afa95ed02b2373cafe8e1b06122d52affc5cd0b9657eaaf6d5ed007205646e755ed9c2a57d43078de92bfe0ffc41887a72bda5582affd5fd1b9e17342e581291c3613a427f8e04abfb145c70d55fb821213a2afcd3851ba957de1fa93e8abb7576cafad5f11bd157ce0d685b8abe3096c6ea95e780825092aedd5db2bce183c1fe88310f4e5584af68de8abdf0c2c11255ed8e2e386aaf5cdf728be376aaf4c62129e9579e01d80391baa373caf2c621062653d2aedc4732bc6576caef8e0eabc7172c2e795e18cee11a2aefc5c90b9616d2aeec05f0855558630785cd0b9e55846fb945f26fe376aaedc47b090e37eaaecc0730571575e3a3817d06f9507e3c68739283d52c603494b0abab1e5439753f181f21b3c17b812127e20b22ae9c3f92ba315b432455cf8c1e1c7412c864aab9b1e5ca45558d8c1a5632ae5c35904f5572602b824488ab01ec07d818508fe159c09187c1273a218c22a85e709bd570633c95c0ab8f18c421655c590d6201220cc4dd001a1062ae1c307050a089aae0c36304f556fe2ad85dcab7b1c542a255bb8e9a2c92460c281118156d633c8690ab2f19e43465593852e53b2abdc67708d954be341846eaa1b0a5c9f2538d8b6a05cc2df50f38b6a16fc811c1730b213e0e17a90f29d9706042de4e839d0621b2757c1430a713a86384952e9d13017c2184de38076089a3f2c7e50fb1326e2ba94368477326c618823b1e2238c401b82f301f2378c70b8fa31cfb18543678225058e20043eb4e178f8a09547984de39862377678887c51b970c8c7984c2d83c2074c0ae423b997e372c6188de3185a377211cc209047208ec3e44c2d9c2e379c3e283231859385e28b8e16993b07b4a864c2d879e0f441e98c9d185a097c5ee4e6782021b4426f4dddaaf23772730c6770d21390e1c48bcc917b20ac45e4e1d892e565a708cbd9177f2efc11a8b369ba30e845f54c9b986239cc64d8e6a993f20e43e3811c993737447088c9b079e0f3464f8e1d0a2655ea64fc3cf079a06a41de4c9b9cce1f1419183cf07a20f347378c351cc20d6c64d8c9f073e2f62708ce110c263a82708ce671c2238743e283230ee20f443bf81591d421cac74787191969384673380f905d22bda618cc311c22390c7504cbd872a32f2721cc311c2239cc7578dd12046390cac48e1d00720f3c1e882e101ea560c74484ff05c639f423993c31d2b20e4741c7c7024139f661895831c223a243668eaf1ba2408c1718e7309fe390cac48e1d079e0f44170801501ea008c01c8e7d2b72159426f886d0f8e048c0c080bc9cfb3a2427f8e7d1d2a20d49e184751d053a5601c93b10241390e76595831d121b3427f85ff1c86398472b8473093e126474a8e7d00fa19c42b384df271a1152765d5831d1213fc36682e3000a3e0c70e830f1cde3b2c41a88970de21d3474a849f1cad3b2e74484ff1d9555eeac98e94a0470f3c1e883cd294a0b6c1dc8ea11c3a074c0ed8e6f0612395c24f8e95036a1d340c38aee9c233844a3b8e169c234014a3b8e111bcd40161e783d106225292708c3cf079a384418683b89c23074c0ed8deb03620f3c3b8877f079a55ec70887290e2e2b6a757cc311d5e18343098f9d1ce64ee46f74eaf98623e8c3078ea11c2e4ee48114c319862185c30a8fa2986330c47574fd9802a008c05c4f0d803602e2618cc3101de55ec708423f847e099c2f54ecb880211cc72bc5f10bfe1a42721c3cf07a63b2a618c7c5079e0f4412b95b7007630c4a5282e30f5a1f643d387c50c521904a0c81591c45380627f87170ddd30c6adb95831862390c6e58e0109fe395a700c03b0f8a18a412b83ff10621e9c7864c31ab6e30c401d87c504ae1eb43ef88372b063f646eb8e009fb300ec3e282570f5a1f643d387c50c523c36ada86489baf14041ff4c31ab6e00ec1f387c50c52095cac18209079e0f441e982e306160b6416d80f500461b2c2ff827d1c2e3c3480285011bae4d941ff882f0bd609841328c309baf0f9c3e282090fae1f7c43185eb106e137c33884010aca3f642398dd6ab7312646eb55b7997e37baadac6b307a60f3407782b4ab674e6420b55b19bde0a0477755af80fa19c425284528f8b556c3e255ad8c4e19229c9d39308a556aeacc82249f0703e407d8e672b063a22760c07900f63bbc7608f82ab530c0411255a7ab4e18443078e72ab4f3e7430b8e9aab4b06b41de55a38bda17dc34855a18d661a3aacec5ed0bee1a32ac4c3cf07a255f608382e0a9e70d0c65a548d8cee) (ReplayFast.packedGroup 6 0xd4a128e7689af015416584d71a6e567caff870e9c0319e413d4db987fa39dc69bc04b2849135e26b959f08aa17242e58611006616d42dc8473030206b469b883907fa3e1c78a8f6500f60bb405487b3200134de01986110f6e1f84054936500f62cfe12d8f408ad32cfc2b48fcb09fe3f7259fd61f0802120c7e34a898c52189c72f945f1cf5135eb06959f09ae5814387c5c91cee3a9474684ff182919ae36683011c0115a623e83fc89af1154acf84d700661154308960d03c61dbc3be83390e5215a479a8f4b1e823ac47af847d04ae13fcb0545698ede075412d8b35168a0d041a28b3316720c3c1f144d78066184410381072c1a0854acf809303ce17340ee85cb0b9e517c2b480910cd6096c79a8f4b1e823cec1f3847d00f600fc02e83fd005a20bc4b6896309ae25a2335c5c9168515a62e785cd28be1dbc0ea8679052e2344a76836300ee006c12582cd07c60abc06e866b04b615a459f8f6b1ede12947b3466b8066184479a8f4108fa2a222b4c25b05f22cca165c05508aa173c71e963500f615a43358e350c1e00d423e83fd105e4e64400939d1c82129420b8f0b08a600340288e250bce19a43388e29052e2344a76824b06b2004c19094250596388471583631c5e38b4142825b167d19ae7208479094a126c2e485cf1a7115a671b85691c2a38d22b4c0551c7a38dc03d845508fa00d430783fd10621e9c41c87b70b9e1734a2f8e252c6a17242e585690c9619242dc8181014a39042628d651ab6150cb038e4c8ad3095c291d5e71c41015622a8d371ca238f47d0962f00aa581c71b40559cb6394471a85110c1a00d4b04882f273a11fc03d854100aa11442528e4080ab58d4288860d006a582441a8897105e4e641f58db90b9a17042e585670ad2391c1fa93e91c56083436796330e1e1c4c2f5866b08961f5443996370a46149402a8416ac6f17242e685cf1ac958d62e685cf0c52189c712945f1c6d58ce36786ef05d638b2b17ce5b1ca238d428884550ede17243be8e4d2ac31c9c7ebc7151b253e8672d84550ede17243be8fa11c9a1c9c38a96309f433e8472385671c8210fc7eb8e151c6d3f5e2e585cf094a343a7d0d42f0be2311269bcd371f4258bc7eb95610d4710fc3b7877d0e521a8aab0d5ff0ede1df42e587272ac258cc2b384f11b1958ce2e490092c63141c6c955618b9640647fc84fb2ac13f5e69b962f2bfe05642e485cb1fae406480484f12c393f5e22a87151fae3fe2b17c4551fba58c4b1787171e8158c63b7877d0e5158be7ee95ff1f9613ecb16c5c91b253e860ac8fa08833179c2f1841889af135c20887a2ac0f17342e79606ac571c5c79a56238b9a173c31486271d72517c7c04fa19a6e11543b7877d0e4e3e847c38fa71f2e1c5428396230ace58a6aff8f92ac47172c6c64fa18efa1dbc3938d3708aa588c7d087170e2a3d427dac5cd0b9e3b54a2f8fb4ac47115480c877d0ede1c9c7d0871d1ebd58762b38d88ac2b17342e78ee528be3f027d0cfa11fba406428295ff0b964024ab0c5671b194fbe2e685cb2ac13e862e485111b2534fe08382de9a6f4084aff8ffd1a6e00d40198f9b1d32188c9f74d37a04257fc7fe86cd08aa18347e9807b2c3a5854b018f9b09fe11f42e685cb0b9e34f469f8d370802135c2258fa1105d587681095ff1ffa58747cd861f27df4fbc622900ea7df13d49f7561d81260fdc2505615840e083474c8f212c0b1884a8c4fa1a73a0fac22987a30bd601442088fa0aaef19e434553ef8b9217346c0851b204f38547dc501d8b92172c60e50018c2200cc1134fef8f4e19127d0c62527de3ee27acc35b2819378e30b8de29e4b17242e585bb893e16ea785c0570c56105a74fc0490c3e561a72ac05f27dd38562e685cf1d3d115622a8e150b9a172c785900107ea4fa4aff84e9285e3c9472a801501ea17c481382f71ef6407428a8fa1093a3d627d0c51527363d667d0861315ed3c2e22a8e150b92172c7858f5920393c2e8138f0b2c393f5e2b384fb2aed3dee2e485cb1eb3127c2da4e9f80be10dc2154455a04e115480e8fef1d3e58547ac4e9fabfe4004acf8fa109fe3c2c7eb96051d3e18540198f7b2c3f11f42004f7b806618542e485cb10721f8411382852be63deab02c5c90b961884b0285b8ac2b0c0417e96149fdf409c7f78e550062588c800961f276220d49e18fa10936577ab0fc0fb2c3e00c42e485cb2c4f0474b12c1810b71588eb0f85cd0b960fd49f484e91e4a005407a82f7113604847d093b1106a4f0ab0fc5cd0b96145c2818fa12002226c00a84e89fdf3c2c7eb84791fdd115622a80312c3e395222ad0272c3e1152b10c5f905b9587e78590272bfe4004b0ec4fb1fae159cabbc5c90b96362222acf0b1fae17342e58e55030a1454b0e8fa107de500474f861506161154092900127624fa43ee8f25044a55dc7ac561d8a2a06147858fd708fe22fc9e18f25107258343e3900101f60472b0dc28d01ba0abab0cc40129b6378a785c5cd0b963c2c80085cf2c3211c401184e8ac333c2c80085ff285d3c2e2e58f0b2b723852b09c5c91b293c2eb098f0b1ca9585e2e585cf011e1a0c2384f0b8ede17243be85cb0b9e578c33b849108e612542388fa1203a01dc047803509f23c2c1fd88390f6e1f84b0b80a903123decaf281591d3e3d6439786171bc6)) (q (ReplayFast.packedGroup 6 0x3ab2af5c039007634dc72f4eab87ea4fa47568eab1dc950f6a1e86a3081e19042a08444a9bb537476c543da87a564674f8ddaa87b564476186a30c8201547d5943cab97129476455918d46150420786412b22584422255918c821a8c20785412b96376cac88054ab974e9c22255918d46150420786411f56111408b8ed90b9207540ee93a72b22376a7dacfab0a821dbc3be86410e4e3ed468e543d8b92173c76493f3894a356a9f7c207114e4fcc45d4fb59dca1c5476a4fab9f563ed40f185cd0efa172ca1e8eb927de3e4aa1ec11703c617343be85cb0a2e50f477293ef87ea4fa4a1783370bf250c27dacfab0a02140c7d34fab8c3e3114021889b1f5511ae248846a9f573d9c810850f201d3d9e28a850920313cee2f68ef78bee1a2a774c0ef1d7f06a462e46a38d4617ec3b785cd0efa173c32096151dd23afca2f96071c2a3ed43938eb90e2a142cb164ee98b9a172c36686cf2c964fa4b264ebf9dd239ec1038ebf2c2a183435185f90bee2a243208f671e76015471795eb27de58f4b258fab07da17ac33888891ded3cee7748e7b2c2a18343b7877d0c82045c01b830b1e761ca438b825b0916089418d87dd2c1a225cb2a964a9ecf22643068a891ece3cec38b864a9ecf096c79d4ee98d4617b46ebc04104591a8e3208e552b965934b06964b1e761a8c73d8d372c2a0c0c38b8dd728023e026ebc6cd01f6183c01c850128c91a8eae5964d1e76395432086a305c6593c17c80551c5e3d9c39695ea8d47572cb268f3b04b61844103960d2c960fb472a8a890ede1df43208dd71dee59447c086a32bd64e9c7d586712cb238bcb0a87290e2e1b3424585eb061e1f5c7b3827f04411a8e72a96511f02572cb268f3b04b61844b06964b0c823ba401982250fbe501cb2b86a31f695946ae5964d1e76096c308960d2c963954320803b044a1f7c41b965b2bd63ba428096512c123eacb008fb8acb700ec72a85cb0b9e135c23987f72cb5375eae5964d1e76096c3088e551d7e017410886411bae015471795eb007e041c041802d07de3e0401d82250fbe20dc26b96172cb73eac23a8fae9baf3954ae5964d1e76096c308960d2c9600dc11287df106e59646eb8f80acb3572cb26960d2c963cec01b825b0c2208943ef94072cae3ed432086a2acaf03ec27b8120acab140c37756518a02587aae5ce551d7e01740f1877d05760cdc128420d900208342f582c90cd2572ab11c03d01de01d2544c6250c52189c72a962315123ceab11c6290c4e588cb0a83031e75593e17f8f3aac9b17342e7964e9513588c17186270c52190402a8d371c5e57ac54482e705f23c5c3968f66ac47189c31496231f6a5944b25964d09ea5852b26c6290c4e3cec320964d1a6e2a2412d96231f6a1c743be876f0e5e2e92b29c1ab0b6d5946320964d2bfe38bab27cf1728be3ab2b26c1e303aa588c08b815cac9717342e78ecf28be3ec2b1ac25b0449588eb25960d0c4e581c7d881592c6a593cb2680fb0bbe190409093b1106a1a8c1ff9622ac9f189c31485032c295936b268037151159363208d3700725004b11564b83c61df419b86270c521894b0394311d7d3cee2e685cf1e76517c7585649abfe3b3aaf5c5cd0b9e57aab23c03b1dc12a262e685cf151159160418278ac8719e44444e659c5e01547328e0eac830a34121563f9fa611d47f5489d913a37ca78ac61f2c7138be72d80551b9e115469b8e211c8238bc74f8e349c5f3c542e595b91c7a0fac30882072c6a00ec23a83fd105e20e42f587e10cd219c4714808304f658fc11282f5060e38bc715563f84ae2224712563d8b96173c0428470ac7301249c453a78b96173c24987f69c5f0d8c7174f158b9a172c36686cf1c8e57dc71545bb8b92172c0d585ba9ccb2274acf8df29b730b741bf4d3780aa34dca3b8dce8e1f012c116454d8c1e14441fc88351062225c3d393a680ab172c2e780552c2e3ba4af18677092211c400996390e1e1534a128e648a9b172c2e7867708e2004caf184912c0211546dc94252bc611cc26b883510f6580474c81591d2614142a6871d1cd936e62398e771f3657947b2828303121f6c3db883908e6115478a8db8ac770a0c0c480a8ac73509471056378b3e36222b6c56d07f93c3e36686ee9dd300cc22a861100aa585caf18473092258dc1408ef307fa20e43f086111dd2096c11283011e1d58de02a95e3092211cc01984550c2258e441c83fd2c6e3e32b1cc5cb00aa173c33b8471004601dc00995e308e600cc22a86110f6e1f8405493652002060412d82e3026a38b2b1bc5cb00aa173c33b847100ee578c248803308aa1844b1b87b50fbe4d9412d8f34ac6f588c23980330c22029cb1b8f3504b63aec9b256378b92173cb19c4c5182158be14283072001582e3118c449fdf12947854f4b880226ae4d580a88dd73fbc41845698c224d9226bc60f07f90b2e591809b1555015616580552b3e135c2b4866b80661c3a2b4cd370b92172caf98f4b0cd657fc74684552b3e3c5473885691d4a20d427f86cd112e582c37783a50dd5582e38b8e6cac0b0964736466b850a3d2c22a959f1e2a57fc2e485cb0ad219acaf98f7c8cd720d444b84552b3e3c54aff8fa11ee219ac7974fa18b92172caf94f6f866e092a7a5d59f0b92172c69b8e77050a57cc7b24f158c1e18347d3470f805e) (q (ReplayFast.packedGroup 6 0x5c263c986b511565252967c28123894afe967848108ee4afa967d2cf08ea4b1aa63d4c70ea94a5623e9294ac2b075c0ef809126f10d7eb0a81c306bd5c1e18d85f105c15c1602b8246adb75b6ca73543fa87e1822b81c38d071e2c02b80c5af293554b62618d72917b22f4a9656ff8aa60572b7ec30522615bee9528715254d5be695093470e2e4d12921d0fd24860bcc8bd4c538aae314ab7bc11309d95b7e16696df06f559e637a83452cf15bd637286e7155953c6a788220ade7033c25c56798f2259e2b78c0650f015bbe31a8428addb0e0c1cc839b15f15b861a58cae8f031e0c3ba87810eda5b82b75c08100fe07a2b74c10f06ca0b62b73c06308595b9604581e8adc7155c96b56e1a85a094a303c60709d95b7e0eb8336adbb1c5c9ac56db994e552aa66c3f52a822942a0ed541283a5332b6cc67d04ed5b5e7448444adab157c10056d3803e10b2b68c15f06fd5b3e3c486e32d855b362e394d90e7a5afab65c1cf0a755b262ad9534ad8f19cc34556c58422085419a56c3aaae1cec1ca88c30ea55b062e294830e725afe4418894ad7b19cc34654398d5a50e2b5dc019004e02f2a45c5b329155ae61fa83f10a6d25c64b789710c110b461688336ad6f0b44a6a56b585ee45cab59c76d0ef61caab58c17309d95abe0b981b2ad5b036c0f456ab8dce1b945d356a9810e09e26aacd351a3e1b9c6364c759aaa1b9c63a54c7a98e062ab53c6e909155a961d08ad6ad47027456956a18046007406d569f8a9e1772b4bc2cd27b105360a6833aad2304e429250f9a1f25a44b4b91ce9f073e0c8dd90cd05ee45bab4ec3af05c20c6ab4dd0ab0e2e42b2b4cc05f09715a5e17b830b22ed5a560eb833aad27163c2c48177284d5a4687c90d4ad1f189c759568d80761002169c31b05a60ef2b45c17d02ea13b2b44c14d06711f963f295c8ad0f00ec112522d89fe48b2aa6c03b2a9959aeb3587d6ab9318acae45675821e59d2aa6d54d2c9d5a160b28c6b29115a0eb3b858e83230d8c18d418f831e06f40c856818616145ca01567f80ca0942b38c0812ce159f60be837eacf701a49f2567987b21c8645e8720acef05f40b983be8a5f019c297842eaceb0d9416f5673a3760bac8b75671833202d2b37c36904f559b608382dcacd74e5445d5669835e02ea5e8cbd118321b9460b44efaa5213baae3c43b00be571ab33c077014d2fae24b93de97c72f8c1cd838317d52f8e5f1838f17e9599604180b8acc71ba43738c24acc3042c16e565f807a02e2b2ec05f0859596e36780f905912df6ae883fc957f2df41d48abe87cf2d1c55e83a11671088e1f382228b371e342cd47a18c1e1e82a9ec1ef2a7958ee03c963a9cfb0bd473e4f5b8c1e3d6a9afd55b26bd537608794dca807185ca01565981de52fa758c0371d61587e01a961eab9f18a4ae75609806a5822256c0c7095953660b594d8a9071664a4153d387964f4ab27c6172c9d54ee1ce9496a95f0e54a9d48c583da52ba0ffc1ff118922ee10588ba914f081c4535651822e34da76fc0cf27cd106620c8edeac9f00ec1fe51f58c4e18a48fa564dac9a593c4ef8387124d593e1c483a1121559364e389ff072a243ab25c215042659261dc963d878258d60b8837eac5b184c1ff56278aea11bab0cc7e3026955fe22e80d3097151b6307803b2c6918be384946c8c5b18b43178784aa1b18cca86461b8c3655fab0ac6f5065558462d78776abd707dc2eb55cb80ce10aaac8c1d7039e06caab5c06303d1091631482449f073e0c179830b24c53e0e7c19130a1f355ac936830b21f155ae17a82f32281543e3e2825704aa3d5aa6ec1dd03b651aea7d82dea87b173c06781e89b4b17146d254398d52182263fc5ad08b231fc2ed81cd03a2163c3ba939ea85f02342be846ea80700ecb0c4c85810609ea46bc1f911ae54fc2e58c848b37166c39c94892a4223340de950ea7d307d41f153b58a1e14347d3440d8c4610322a6c7170602096c2a653a78d9e0b1a7dac30b05ee39a2770c037276a089276ac2ff16653b260d494389d8717242e78d5a8247500c0914eb185fe0892755c5ff0d15397e14b82748833190420c80551c5e376caff8ecf1cbe3b9427f84fb29ba3ae272fc641083234dc72f8eab0c223ac412d8ec31d7257ac7704ec38c82106402a95909d573b941808eb0883310647724ea9aad6312a20ccfab08323ae4307961115ee3aac76784191d72183c3668fab0c8257ac1ff882f10c6584426f88390f8e17242e582e30616397c7548ec30ace589c76c4ea99f561a8c20c8eb90c8257ac30783ff105e0fa454485cb0b9e585c754820b0bd619a4310847100264e0220ccfab08323b5435185cf1d9211ac76184a5087e342a755c4191daa3aac7da843f1d713ed62e685cb07ea4fa475696111f56183c77282f715ed3aae7d584191daa19046868eb90c1e57ac6868eb90b9a172c1fa93e91d5a17242b1942f0e1a3b9436582f728d534362e685cb285e13a42f88015271110663518641287a106475c8fb50b9a173c02a8e2f1bb657fc9d38ecf1d86146cae58d0c88331a8c54486410c1e57ac7558d371c5e397c103964907d2146c27983ff105e4e6443184190bd61b347724eab8c8257ac307943d0d4617347d583ff106a225c7558ecf0a363452755c5cd0b963aaab08c5cd0b9603ec07c8ecf2bee) (ReplayFast.packedGroup 6 0x5aac6808d0319fe15dc2e8852b2d7a1e12b55c5c70b86125424f8fdb1c324f0603d84508bc32fa472c97c3200e00e46e485c70b8617141fe85e10bbe183c81293c1092a3f6c2278847107a104c7df86312b294f062e185c10b8a34046818cff0aee17442a8852b27825aaabe1c0390a020feca318ee2af8306142d54ee38b86171407d84da97d33b8c8128be92f7355a47d24ee397d23e9477197b91fb6171c2e185c50c3e3a7c70c807b08a2211c76b883d1da23efabdfc49d017550fe084802c88070fbc201943eaf7b1e6c2ea57bb8dfa503abdccbe91f4a4f7e026861f09224e6a771c47317d2580c7d248338b8e20ca5f4cbe909064f7c70c4be9807e579c7518dc90b8e17042e2964f105e20d4418939910f6216426580dd2f72053c0ac81551eba405c2a585470e3a13cc2829025200e407c1fa810900ea10ec7df97b70e62104c0f48ee30c4a2fa2bdcc5c70b8a014402f84151f7d20ceb27883309954f7e01f8dc90b8211cc2408475203e3f6c0d595b90cee02149ef857d016e033c9e2579f8b8e5e7abdbc57909da13a438092d6af6b1564bc1540b8d4a502ca7657b3898a31f2bd8c04100ba01d272ece5d1a055ebe1e886ff0f0954be047952eaf5701a4bd545d783fa175a328c6570ca21822bd6c6fd0e515e9e3cd86a50bb6074425e50efaf4e0c2c17a90eead47027cb5157ab8c7a10b2bd4c7050a795e9e86582f722d15e96a7d82da9aab3554b538c650dca34724d6d7a5147e297c37389acaf4b5a9c51e86e513415a9e37196a6af471b5c3698784af431c043c286d70a7d351628884ff237d350e6a28c6f0dca350abcfd64f10661322653cca706c1539e3c4873b29ce329c3a944d189a220ce42d8832917b07bc3c888bd07b95e760f583a901360632bcdc6cf02024e9cae284dcaf331ce42cb874ea8fb07bc7a8c39f07b531ee063947c98f317342e585cf18f231ec26a8c769e9b3d447a681e8af2f1bec37c8608af2b19e464257938f321fe2bc8d2a9256a13fc94146bb83de03143c98697098a1aeabc7c41b277a5e360ef84bcaf17196caea57898836546a711ce2309155e1e92392b505ea461abc2c21905155e0e37e853caf0313942c8577f87665472bbecbed069e300abbdc67708e15de621496ef2eef18e43c256ab8c5a1972a45d6ab29155db6627976caeeb1284bb9c61f2711188e31193888bb31e5c2af85d8aee313e42889354aec704b409383d328ba07a40b794c0a917122c5d286e9177107febb185b328e207dc2e481ff2ee20334a4597670eda175c0ac81530366547c0b7816d1c02084415257718b6654e4a3882b8aed716ccaf5406380c610aa0ffc5b328e25dac0ff82b0aedf07bc1ed576d99be0e0c664576ba8e20acabb4c59709aa4d4a0b0c16101c55d9e30085f30d155d06ba09314ada717f4b69576592be2f3c5f6839b1809257e4af8c57073e31b24afc397074a337a092c697024925764ae895f005955562629554aec751c405885b32ec354e415c4e439796390c5eb568580be01d2390c72107b954060f583a901365a12204c04d081119fe33f8468a92b19d434547f9876a4fa20dfc38504be1e4c34c87f9052606fc0e295008ff31fe405f881510420d840de9494aebf07f42af94cb8f2e4eaa092c79329960f5a08fc125000a047a77bc6190d8e3bdc330573b8c6210ec3304ea79d4e087ab64cd3319b60e8458456b7a6f2235ab44c1f9025e05b40d842d18e060b42b3dc7972d91339638196b699631c24b444ca38c7a59ea5eecbdd1a612dd65ba8cb119463392658c343069e32c2651c347194532beb9d8caf068e0d3c650575da566461c12b91e0995f32bc1a18cdca3fb34c41a78cdaa2a347f412d825922a147f68e3825523f94a9695291df04ae460a907d071241e0a048c1515384b2096c8a9575ba3ce095c8c65759890e1204838571ba3c64adc12b918897bb5c6c68c4bc397ba08d45e1575784ae5d02baad0a7265211f497d575396d247b428684f322715d468cd974fa1120a04911574d8a0e1414980574b8086226aba4c61f08155d1e02e972c8b5316a44468832a13b11ec84e521d85024872ad5c617007656aaba2c50321214106821847520815d0e81a828322855d069aa850122815cfe27f8517219e095c89b50dba1b6095ca259314ae47433cb9190d6a19f13fc28b90cea1b7432c86d8257223d4fbe14093eeae7b0d145b246378c6e0932455c8ab2e195cee5b98b8b068a2d82b85cb39168a0d1459a4b75972a2dd41a28b62915722acb8557398a22100275ac07d1d695cde27b850926a55cd6287850709ea44d290fc28504fe4132842d085232e0a0490f5733a09e0a048e855099bc6185c01d9508a8e7184ca3957318c26473ab97d0ff221e13fc8834af781f6140457b572d8c6e4f92b95c637053e4f92b94c6292e4f095c759424584ae0912b92d7250a2e14049575725a512140c94057238a02470a378c6cd0de15c869e88452ae3f468c865850323515c7630c8660ae37150c6915505aa0a158ab8ccd07069e335a9b1d3631a055c5e5c58ba917055c5601c851727c15bde36d96f6ae275c4c57d8bed072232eab89d713073a0e1c5f2571395a60e14579567983da59e2b88d52909d102f600b802501794d8e9b18d2eae1f44d427f911cae1b1e4c1ee554d8c2e5532b85c7930d69))))) (q (q (q (ReplayFast.packedGroup 6 0x223426584c90b561acc0c0868f09b237c404d900106023cca26cc5c70b8612647c2845100ee5962111cf990c8217bc2e385c30b8a088c7c886cd09f61364432886710b2212444684c90b561acc3478e791be212646e984e11f09088e7cc82451066377c2f885c70b8a21044168f7f0a52088c27348419cc637c42e18841111e3a2e2d58e79830a39626efc5c71bbe14a47bf882d107e216cad084c89cc712646ef8cfd0a9e3502419c2451f0a20cc6f884a11ef2377c42385291c4f20f470fc82d1efd20ce7c282450c4239d432085ef0c1620cc7198dd31b763bc26e9cc850d7a384a6ddc5c70b8601f4228884f1a8b1f84453d6bd1e6520ce7c285f10bde171c2e181092abe13b47bf86bd105a321441f8ef1109201f422842459f32145472c4103893203b604280b8812b136c04a80ed0205088e22c8d568207182c310810309023a5c01d82230a9a0914806454d8b8a142c38a8dd307fd0916305803b1eba3fec2f8955f1c9e145c1ff88390fc25af47a9422380763edc313882d2732088c12d8f52820718842f7860b0b8e170c2a6882f10624e64401939d10b220b42648103088e3de4228844f0006002c03b807d0bce20cc4538df51dea09e4444828d048a3af2453c60b1eba37642f78d45114e380c77e827911120a341228ecc9a8b3824781827911120a341228ed2914f17c42f7955f0a52139c35e827b1e0a389c288830b2b56190c9f048338b8e182c310854d105e4e644168dd90bde170c2e28e911cf23514731852904f609e435e93a11ac51536b2783f90a223a5a081c621020639e47db854d1e71040e3058dd90c42229c6dd8f090206351401d8f5d1c0612644194d459a8a3a2c771946307f120ce2e1803b2c9e20cc7ae883501ba3fec44785111c3d3c262e18e91201a3824b2788330a22126441a80dd111e387e2d581810175377e2e28d3c9b7739fc7e8854d1e7d229e3058dd90c4200d47ae87c302063a2c7fd854d1e911f0e748900d0a9a3d3a081c5290be217b4a13801d087210ba076c09509b617c430587c301da120c01a8dd91eba0ff44179399273a20b47bc86211d1639e473f8e910aea14a427340ed8f86025426d860b114e377c27f8f5d1dc600bc01c886510d220f441a882d07f211cc23a86210bea17cc2f785c11b76387c73c8e7f00be06ac0428beb005a040c0764ddf89b602543e188a70be217bc30585c70b86188424f8e8b1c3a39fc23a8dd91d22377c73c882d1d3b20fc9cc8849105e114400183fc9bbf1714aaf85291c3e145c69e4dd98b8a142c38a83f91ba757d42a248a78c42374a3e1c09509b61f0c453847508e6182c01d8f5d0bde1a3c6ec8ddf017606040d58f230076145c1ff88390f8e3c226efc60b00763d742f885ef1c0637e4b138575004613b26ecc6b30c1600ec7ae85f10b8e0374267885710b24e64418882d07fe142c28b80ef1b99370615683c0914f182c01d83fd2f3e20bc3598803273a1a3c2f785c70b86127c24a8df908a2002c03b807d1bbe09e414b828d048a37623e1c60b00763d7432085f50be617c42e385c109060ff4419979f105e20e43599399273a1f844168f791f4a37047e48fa900be1a3c74e85790b5a16c44538e3b007e0424aaf802d0f864f140698d5a914f145c453809b163d3a76a1b8e9d1c753e9624a868e9ef3171c2e193c09e4738ec70e8e449b9b380c6e68df52abe3822784c5170616047a74ec5171c25025604a84da9c27171c2e185c51a2e35646bf8d891b8f106c2a784448f87142c288900d1fee326c7e74415851a0aca04ac60b1d3a00ec7ae8e1310665e7c30c8e9d2c9e20bc9cc88390fc21f1c9ce85c70b8a025472987c300a2017c20a8fba8f87182c01d8f5d1ffe042401f8dc72c9e20bc9ce85f50be6171c2e185c1005a01dc2288fd5011a02249e240958eca171c2e181c103921d8445386b511521ef407088d90502025414287c31e1211447bc8f2306c6506c7ea4e138902384a7aec4ff1eb93a7630c86211d39384e24184751c253d761ff94631dc5384e2f786191c26406c7ea8e1d1ffd3b8e2e185c50d9a1362270c44f0ce23bc2076c03d279e12cc042857d03d203b405b413f8d9a36fc2fa85f30b86171427084d901ea03ec27a8e331f2a01140d5802d016e04fc0ab943c9d470174a864e5982b238ca70cc503061603ec77180371d052fa6042802c8bc302049e244db8bc22fa472c85c30b8a3d747d280390906120423a8e19203e3f6c33b8e1d200e03ec28084db10d220d41ff861728ee3a8a7dfc86310e93d762f08473184f010c61345e18bc23d7481245e18bc25ee27aecf5d0bc23e942e295f9087e10dc80b8fbf0e3a20b42a5887b108157e62f097491f492e4603f8085273d2e3e2e385c516fe2e3c20d8b909da310dcbb9482d8b8e171476845e19eba2fa472c8039105a405c2f090250c1e0ff441c87e12d7a579c75145e1888657e480b85e12f86186481257c397d2396401c95f9202e178430583fd10721f843108ea31eba5af612d8eb0abf32fa472c882d8b8a1434afc882cad5721ec2a345e197d2396401c85c70b86178480f851307f620bc41a8831273a223c42c85ab0992132c0c081850d66037470c80bb09321a2c7ed8669089d37262948d148bc32fa472c97c3200e171c2f0882f10624e7442c84c90d6637242e185c10b8a) (ReplayFast.packedGroup 6 0x3e147bc884b108e21a441e8ee31f22387c297c52f1125216e267822300ee11cc26d860d012a171c2e183f9105e20c49cc939d10c621644168ee309921acc12288a70b8a174c7e484391b9109166fa85d31f51088e03b8833099e11cc26d860d012a171c33b8223048a0fe441887c390b23112122c4db099e20cc03b82230cee11cc04a8df10f8609147bf47c38b8e20b4687883e848b12547cc84730b8609147c88ee310ce223474542458872170c2e285292bba11646bf4223892a088c122454baabe17e45fe452f88722e3a111c5110a2e056472740779066133c23984db00ee088c24a87c30a5e3e54288900c8a5f18346ec85071f31088e239860d0b8a22bc38a8dd91be23e147bc854b109501de239860d093e126403b8dd91f32141c1118047008a39d443f8e3280ef183432085c70b863e547e7900d0a22384c1fc86bd105e4e742288c0700ee380478142238c1a171c6ec852f1f0a3e6443a8879273a216c4468c070996088c77880dd19991f0e41984cf08e6136c24a8d451f2a579c3e14d45899e19dc23984db012a171c29788791a1f216c622d5db099122be7ca8e090ba63f3a419c4cf08e60254457849d092231147048fcf1ef2211c41e8ed71065311604a8c44990b171c2e185c5190a591435e93a11ac6343c2a78d6a915f22bc2674ccd83024eb2457c473093a126c248809509b622bc2838e0d1fa23de4423883d105a3b5c7db48af812a136c2e3852f10ea21e49cc939d10b620b426486b3115e3de476b8fa8915f171c2e188a79bf221de22786690d1521063cb85d4899f2104267486d9c9e143c806485d8a0e1454725485790b620fa420c0950a9b010c9cd44cf8a9a133a2e9c0351ef24f441fe454d89b602544208483090211d46a28e611fa21a4433c88570ba615347b445d38b8e174cb3448578c1a215c42e88592732218c43d8831105a201c771852f07fe00e445348078a16145c27f88a68a9b3be42ff860d100e3f242a6850b0a2e3f3c71d81ab2852154c2df454d8c1a3be44038fc910da21dc2a683ff1f9e20bc9cc84eb105a14a47d44877807600e473f95191c7521b61c08ef90c1a3c649d186cf05e20d6c4368fcf0e2a14bc3778877115d21b62e28cd1198a153c666480789fe3d74771803b007221b473f8e3b100e54649c78f189a8b39846fc4cd58d821e12435c86b1165302e7018dcd1bea17e47048bfd88725652453c5ff0cee3f247d48fcf2abe38ea420c4db0c1a376404a85c70b861a4434786690bfe19dc35984c910ae21649cc939d106220b422793c307f23ea47e78e3b09fe557c7e444cf914e133c6f895e71cea21049e480952b6a3bc46038bfc9083136c3068840899f025460584cf0d21301e2e385c300fa19c422b44cf8b8e170c33486750cee19e47c28ef100fa115c423883d10b220b47bf8c07099e3e12665c5c70b8617146ce841b1ad5133e2e3868f0d661324267847701ba3e64b348f632a3a335420d8c111aee0e4c6654cd58b8a335460d83931b4d302e320809509b6171c2e185c50d2219a433a86770cf23e14778807d08ae211c42c8c0b03ee5c043478e132d3e56fc6d086e31b3d302e2e38c078176174e06e85d2914f229c60394771be1301e04a8c0b180e340a605c5c70b861a4433a86730cee3e1423c8cfb1a0212ecb809416980f11e45fece611f09229e26d8e75114e3e5438a86411e66067c12d8b8a90ff1834287852f1a8a21fa453c4db17fa3e440ac8e33114e1f5c9cc882d171e3dfa453c60d114d2ff626d8e191cb12fae2818e58971f565429485f90c7a13aca1494271d6e3c4c71980f504ae00dc73e83231e65224eaf38e74812b187c04a487d835a0c3c09a485f90b2211a419c82d1f65152e43d854a8447170c111452f8b8a56f2111c5070b5504fe2e185b10b6634a204ac4db012a088c297813e8ba75684267452f8c323e7c3108e750a5e37c423985f10c161a3c42086b308f23e142e385c30fae1f7c9cc885f10fa20b426788331efe027c7ca84392d462ffcb088bfc8a5f11cc2978f6301de59a2297c6211cea11cc07785c70b8602ec3d481ab00ee02140418e331f0a3bc401b867111264f2422b413f8446025426d813f1ec614bc5c78df08a5f04fc7b186211cea18647cf8dbf0be217b42e385c30b8258bc3eb87df27324e7443e882d1ef23dfc7c2849510663e5421c8cfb1a06340429784b30ba6545a5c7c6211cea186424f8b8f04fe3bc404187a8971f171c2e28c0b17ee30346e38c06827f188473a86191f3e182c2e385c5027e2e3c6f8849f2cd2302c5fb8c0729521a3a5c7c5c710821f5c3ef939d10be13243598f790d1e12547c2413f8c4239d430c8f9f0b8e374c7c284950d1e1acc26488572732218c4168f7f027e37c41408ef1011e564c75b8257171d04fe24a85ef010a56e470e813f17d5374e3108e750c323e7c2f7860b0b8e170c6e98f79089e11446f8867100ee127c77882792cd20aac3474dd38b8e213c42387e110b21324359868f093e37c4420c0331e6615f612d95a8827f3e442be813e9067171438a85450a1e13d47198c9b1f21088e04a82230c323e7a111c0951f32136c1118473090a11dc6f88f85010a1ea2270c4fb0a2a3e44aaf8e3289b3060408f42239f32171c2e185c50c4239d41118f950e2a141c2a2887510fe21e49ce87e110b6)) (q (ReplayFast.packedGroup 6 0x3e422e0cf9509fe14447fb8575201912c626d8003089e04fc25885c71ab619ecae385c08cf71a4c80945c18b8e356c2e28d650286113c2e285c71aca5e0c2e384db1aea1b8c6bb44b18b8e17146b284371ab635dc0a197b50dc635d209fc5c71a2209142278003012a136c3b285c1038212c41fa887909c6283468c94390c5a14c421284cb0c12118c9cf81d903ca033c2c78785152619ec69784c71a0604fc69986e31a621e6466d96c92e1119ee3ca8d330dc634c2316d439096e12f423181df2f521822258c5c51a46091422784cf0c5a1dec3ba84b12a8614ea316c143089e133c21283f1048a025429d87730e02156c9cf8463141a18222adc1d909661642267c5390a6e077c3bd84bc848b170c122867b089e136c6d885c30b8a36746c486e32f7636ba122c5c30b8a091431685c50b8609146d08a2d09b5091633d844f0006025426d84cf114e156c122841b084a201c32e887f83fa17722add4cb0dfa5b2a267c44f0cf6136c2ad853b0a6e073ca6585c310fe106c267455b889e171c2e1876b0ef64eac0e8855b273e35622adc44f0cf61dac9d581cf0a720fc42ea94350e0a1bf438080950ab6136a1ecd50b07b1156e2e1887f0b7a28cc2ad467b8b8617144578da10cf617142e188af1126136ca2187971b3e28b63718d7e915f113c33d889309b6229c20d975f10fd229e0fe94cb27561dac3b6853d2f1a21fa449c67b089e510433d84db0b861e5c267487f8b8e170c1228d588cf7170c33d8d288d27142c7cf467b8b8636242e185c71ad6332ca8d8c41089e17146ce862f1972025426d86931a9a21fc6d684c7156a5bcc06784bd0ef619ec29e846f2de2004c9cd8bad046a3b4c2858eb690ff332c2e385c31ad620ce35293e7096e02243c0c67708dd1a4e2e185c71ad6332ca8d8c410b8a36743178cb914960fd4abf883303be1a4c0a584bd080a1e0401f8bad046a437a419d7a9277a1dec38084b70ab7116c304444f8b8e170c2e2844f1066156c6ce8d6b274221fc29484b72de61a9415948079ffe13fc281880690ff156c41985c3089e17146ce85c71ad6216c6658d2890b712dc25c877b03be14fa2adc44f10b621fc2ad8439096e12e43ba888d83b216422adc85b089e22342ad84b6911b10e443f455b90fe216c2ad8833012a136c2e2888d1b4e1b8c2b08da4911b0fd42718555287229543718a5890ff20cc69988330b8a348c26d855b0dc620cc2ac8d3090f317146914877896e12e43ba8aec90b7171c41985c51aca136c2ad8d770dc6216a3b1c17d29ad156e2ad88331b29156e41985c31b1220cc2e38d5b012a113c41988770ec612dc1f88a370ab51d8e3ba877b012a113c41988770ec61d8451b8a392872138c2c490230b221b742c98b1f02fa0aec66894af072a4dca43bc8330b8a3602419d75f0aba20ca433cfd508ea3e7a41fcaa3098e360a419c5530b8a345441f84db0dc620ca41fc5c51a4920ce2e28d268de335246a586e31a79152e2e385c51aae171c2e2854a848b171c2e182448ab712dc9cf8529084a07642c884cb8e7e1d0c304445f8d4a4e7a228c61509f61d3418386f0889f113c2e385c508a2156c22c845f1ace136c6b486e31aad117e2e285c72ebe3592228c55b08b2171c41f883310ce153c2a88d5f1afa11442d28b192c221992228c83f0b8e156c22c88670aa228b42a78d5f1066117c265809509b617046e288771ff611443cd866490ef13fc2818f9928f2393a228c3f308a1219e2e3855b08b220fc42dcd750aaa3442228c58109c61142419c83f0ab611642658003012a136c2e3883310b615546ba48338b8e153c2a888331abd216e2e388331ab520fe2ad85c708b2154c26d8d7708b2171c3718d5a8ab7156c2a985c31b12170c26d883f1b5e1b8c6d84847819e12f241fc5590ab520ce80d85110a2a201e7cf8e530f8701349c4455b8b8a170c26d855b1b3e35fc2e185c50dc636822adc5c30b8a36742ad8d208c5b5d7c6cf454b9ace1b8c6b4452f8c263d72270cab30dc62ac2267cd171a5a1b8c69544cb892a113a228c62d0c11113e33b80950d2109166b786e31ae1088e29485752c4e17fc2734077852e328a001c4cf0006127c419807704463e6424c8f8508e6136c2e385c3048a114433485ff089e1384713884688a320cc26780770006088c24f847309323e1404a8450848b133c2398833000601dc1118499093e025426d82451f0a11462e38c851de2301c3e18846848b127c7cc84991f0a11cc30685c70b8619a42ff86750cf2113c778884b108e21a4447883d10b23b8c2d5882d09963e440c08f7f01ba14a4aaf84e71c6636ec6478e75008e02d2111c499093e11cc26d860d0b8e088c1fc882f10624e644318859105a3b8c26486b3048a3ea47e48f3b17f909162e384db0c1a088c1fc883110b21324359882f273a02542e1887684471834288851709fe3f447278ffb044620b42a58fb68447171c2e18e9c800701dc41984cf08e6136c30685c70b86088c42d852f100e0914416883f2732212441783fd000600d42288df8900f136c306847309fe145c2a085c7081e201c35984c910b220c41fe80351815201e26d860d08e613fc28b8095100e174c7558dcc900f136c04a88070d1514be6f88f851ef2211c41e882d1efe14bc5f58f9090b7133c419822300ee11cc26d885b1be2) (q (ReplayFast.packedGroup 6 0x3bba311c6290c9111ae01f9619032e4f12103c62906460964325889910062004123800d058d003e00795e71d31013e0278622801f081c7cd8e9f001d08362528b80840f185c01d800f041a172c2e78207100e4d943ef883707fa11cc3fb963e840f003c2e582072b723f4a103cfeb0b9e571c3938fb8801f08340078807040e3fac2358f9b0f82110c80795090b9e571c7dc872d1ffa146c36395ec8e5b583481082f51e41081e7078033041a003c403846b1f361f042e795c71f72185c7cd8e0f0b96173c7f584830e5a0ffc41c977b040e1edcb33446b8b9e083400788072b8e3ee4220846b1fd61cb67e985cf094a2fe2103c5c90b9e03743639550801f1cb47cd800f08d63f4a007c00f0c2a4082007ce0f00f61cb47cd8e151f720fa4019820d040e4d943ef883d0e62003c02b8fab100a408241ece151f72394402a94792bfe11048078ffd0a3657c2402c7310616558a396ce0f0066083430b93650fbe20dc3e0961f0e5a3f4a3e0d0210a2e13fc42e8e508e5b100423995e28e4f11d4252964f105e4e649ce8f0b1db218cc02e93e51d6a0a5c78343eb8cf22022106d021041a3c1c13f82811eee383c1f582e306160bd4728872d1e410fae78385cb2b723f4c338807d1fd617342e783eb1db2517c7dc84a5007a03bc02e80750eba1c9c7cd475d88ea5c84b2743eb8b9656e47e98feb07d610d47cd8f150e4f1274810876f0b921df42e780ef086e110421f8fb908aa403c39384a50e2a548c69d443588ea56aa1f5c2551ea90836810875d0c2a585c7e9883d107e1cc401b830b041a383c03d867907d63e6c28b961f105e20e440087e1086a08944688ed91012095c22a43eb8cf20c2c01b87310eba185410381e30efa0fac3eb822510ca3b6446882972b260d8c00d8f6e87d7585c7e983eb10021e8c21a88d11db2015c813443586b20d8c1648f20841b408441f830b0e6220f4b0b8fd307d61d7430a8083100a1f047908867100208341648625086a0d6472f8ed890cf0c2c01b86150fae0894433886511123b62433c615061600dc3eb82250f82078c3be85f710ca3b6414b83370499219612b956908a91f06041830b006e585c7e983eb0eba1854103960d06c63ff413d82750cd217dc14b8ed9086a17ac3e093bf0302596221ac5cd0b9e2a2431584551f7210d42144805810620f47cd88052b823c82402c83f20421cc43ae8517061600dc30a8e0106b20b2476d880490bb57fc7fe483f907a19e441f880908a920fe728864100aa383c0d480832cb120f681086151eee0a141838e0f010653f433c9593051a3b6440484551512095c7aa8717000e3aca404c6190d8e1a2a398c0fb01f21cc2403c45504b63d523aec6cf0d9a1cc6790960d1ff91bc699184ff2639137e36684de8da71b4c87d84ff21e91b4e28b850124c91a4e30f93c686bf0d0415e873b0f121b941af88c30ea119ee0fe815c86bf2024409835e8c5b165c46a45c18eba1d6c26a85250ae21536441886e8a97155ca0744e582f61a4a271c03d17d11386635875289b717d434844bb82fa1d1c1bd444f83f60f8a1edc82b07b509162a68444827f340c54984c71a5d025635684250979000e09f844f288204fc22785d7089e091409f80950f364fac00187650b8e07042d784db19ce35846ae84bb1629136e2e384db027e1e5c04a879b09c6113c9f5800309c233b46be8b9d0eca07041a788aa89c3171c26d813f0f2e0254122879b09c616bc22793eb00061382271cd7b0dc635e2270c7650b8e07043718ceb163212ee1d0970889631db43b5978e812b025409f879b048a31fc9e384db012a000c227824509621db409f87970f3631fc25d84b708361094203865d10ce33f225dc54b096e106c21284070cba19ea258c13f048a02542e385c5096212ec3b687970f36359c6d48c7f1a92131c2718ab08977113ca20813e896304fc122844f012a136c2e385c509c2139437184b1275607446b4854b273d12c626d84e50dc6138409f8245089e02542e385c50f3635a463f8d4b096212ec2a5c85d0b8113962e385c51aae091409f8c7f09c2113c04a85c51a7a51043cd8d83098e2a8c271d3c709751386386813f048a113c26d85c50eda1754a9a85ad0de2152c352883f09631c3437184e1098e36aa09fc44f027e138c25884db0006139421d867a896312c426d844f048a139427185c1027e171425b84b90ef6077c9de8da70dc65acc6d244e3896204fc2e2873109c612c422785c5100d138e2588245089e02542e283f509c612c409f85c50e611396258813f048a113c04a85c509ca1b4c39883ef0b8a138e6c084e3146e18b2369c4b1027e000c27286d309b5201e2678d808e63106c6c046d38b8e171421b84412a363eec7ff8ee310ca20f420987310c4a52ec76e44e5827e113c00184db09ca110440344e589b602542278245096221741f7813f00061b4c43c8435096e5bcc25c877b10da077c06980d7277a12c435283ef027e091404a85c5148650e46d184e5005a131c2028d4690f3404c2878e528da7217408485c510f2509c6d386d30dc636940cf872b086a224e3b684b690f3106c629877b096d21b62e288f5155e106c271862c90bb11649cd804d10ba21b42ba88790a1e140c7fb48799c9613d47224807a02613d47ff469382ee00b22e0c5c10a16141c27a8f990aea) (ReplayFast.packedGroup 6 0x5fa177c2ef060e0b12177c2ef21ae0bc486242ef85de0c248bc4d4b892a4e7a6a4d10d250e14049564d45a1b2479c9f891d69a870ce469ec6390e12561269dc23523c934b69e281b296d72dac1c78b8c9a570e24aa54d2780de5ada5e1cbc3168134962bb8748907f43bc41f46738ce619d43c24d23add65ab2690d13d21a20bd487b4d15a57e4b44960848721011cb69d0872c9a23044c9dd4d0f8f2e50d2676d1a5237a14048684ceb85fe14345ec4ccd8ef61db4397446781a6119a665d1c70e2e472265fc1f12ec6057265cc3d301a202340f44c85a50213d49444c75a242141c88e4c6b8f6642bc27f90ba98ab0fe431495d098a706b409a4c478c721bf42184c45890600d41fe4c4189325232164d5c5059130d62618ce89863130c5cc4c2f80720ff2616c60f0c522df2605d18b0e2a46325f5cbeb08ea11f48534beba652120c84f446788ce4e7a5f4c495278d2f6630b9646977f033c22f4bbb868e311a570c1412cfd081e36782eb040d29e6a3a811e829b1c240a6483f907e46a2460c74506fd1cb6396945e903b5a8c53c4683811e1a0c13c43c3af4613b2194c57b0cfd0c9e1ac83bc85db0bd4183830b21d90b1616282f3060a4942162d11305da43ea147c2e3291509f637f9386847b0e9c3728758845f058c1ca818c84431e6422740ff879a03fc7b98221079e0ee20e9cae12dda5c0c57840ff81fe392480a8309051e03fc724838104420f3c0e981db079a55cc70340ff844203fc10f823d045e3a3a11ec3cf04420f44a528f1f05da0f3480a823d20161d3411fcc5518be0e145eb423d81fe567c10f42218f8a07840f281d303b60b8c11e8f1f2b063fd411f900b058a3dcc1938e49200a3a3c7a6901504aa114430a88b50fc209f41104327858a3dcc11f900b047a3c7cac18ff503a6076c08b818709fa06d4add9014858b076c11e8f1f2b0608fc80581d31fea0b8c3e281e103ca0c341878e8f202a39247a6861509f603ec12a9562847f03fc10f81e103a6567c0ae423d847a3a3c07f9401043d08f611e823f1ee609f43e283cf07a20f4c1ad8e1084fb09fc11e423f851e381c13e8e8f2af23c041408e8f0f8a07840f281d303b60f447a68323047d0a3e07f8e9f043d09f60f081d30626057207fcc2d04fa03fcabc8f012bca3dcc14190051e3e0d6c3e281e1079e07940e981db07a23d341918bd884fb03fca3b8e0681ff3a3c80a88c117d23dcc142827d1e3e0bd45df80ff047b55e478040ff8c2e00ec56787df106e2f0480587dd103a1ed43eb8801272a0a1413e8f1f0d9e0bd46e187c5078601e41ad82c504da09a4a0682c9064e0ca4336866f051e3f3407f823d092a2eec7654be984fa3c7c80a82f50076185c1e783cd2af23c0414082270fbe20dc5e0900b17d2145cad28e4897d3405413e8f1f05ea55e47808281177d2f062889608918332fc703427d879e0f4480a827d05c60c2ca528e4884fb560c7fa901507ee30c41e783d107a62f04a5282db05b239242ff802304fa23047804bc1ab063fd480a84ff07ee30c4616830f1ee60a145dfd40309063f8a120c80104121b3c07c85eb0f4609049d34bbd80723a525ddc4ff0a223fd42ba900a973b1734a7f4b8fa9f60b825aec2e509152cc636680fb28c92c6614e93e495db14d4218436586ca0b82567c6152b852ace01f943e95631e340b2859f19392a4e062955494ab15049f54a439e765012519c78b2a950a2e050828a945b38847da8ea4871f0e3c1af4a0d84ea021cb7242c58d9e0d6c16249518aee139a468d7252e5d22be6a196a718e922aeb7b8ea0914f10fca5a4889a16248d414091be91071844110487990f2511c8d7487988f2120c8cf486f8ef65d1c19c486d890611f47e144db8c06136a433c86720da41c423a906e90cf219c93f847924f9219e241929490cb5dec250485dadee0c5a303c1110c0e540a41fc21721de496c1799120907b183cb9847b389e6142c85a40a38066089c3d980a2900f4a0c95485012211197e2fb85ef0cbd1bc637892e6900b12943ae47f78bf617cc32f47c18bfa17d432f474b8c0217cc34447318402534caf5472da7764dda393c62f194632c21f6c3d30f361a9c3c243ad859e0cca1d5d503036108f61d680a307561d2c0f793f6843f579c73983d10e620fb410f95b71d8200cc3968e31047a3c447d1830b100a2f2211ec7c507a20bcc393823d17911cb6af38e732b6e00cc76083ed043e1cc43e283cf07a252947888727047a1cb45e4423d84120b0415e8235047a2544753472787a20f4c5dd82bd17790fb6398877103a60f441e987270f823d846f78c350fee3bbc12f958f0bb630ba10fc3d1043e201a11fc2551669087e6ee82e30e62579c73987c504120f3c1e883d3079a56046188f8f00660fb441e8e31061e56247988f610d9617fc7d1825504ee185410f8eef0fae1f7444b883f10ba08fc5e0485d87120d14376483f87a20f345ed8387025e2b3a41ec3d105c62014403cb352bce385c7394805abce39cc3e283d3079a201412b82b10d8e3e72402c3d1079e56047c783ed2bce39cc3e28c3100663b0407d820907a6087c3eb87a3047a2cc2398c7310f8a0f3c1e98bbf0fef1f143e08c311b963c423e0d5e71ce6024cabc95b08e630f441e795e71ce61f14798825516b91cb61738f308e4f579c739827f2af2)))) (q (q (ReplayFast.packedGroup 6 0x4c224f9c3ef07e213cc27a851b25d527be1f783f50f66424427a909893db08bc1d08a5e93cb2084b8649c9916e21f44b389a52ebe28f24d2c3f5134922de481887d07ea291445b896714722696279850b25b122de30285f30c0217ec52b8221116e08ba4b4c39d12d1259e1f783f107ea4b0c28d92bc92c70fc41fa907f0a36420a4aec3f107e60fd4965851b2599240e2a08952916f0e744b8487d8a82254c48182e310fa181401589c91462257445b82dc92bb25744b1830b12cd268e8c69219050241ea4cfcda528b251124cec78d07ad25b615696ac92cf0fc41fa92650a36497a4b1c3f107ea45c428d916a92bb0fc41fa90f50a3643c2481c87d120606b42a083f107ea268448b830f12a628c44ae8a0700e623cc4b3851b22e2258c8334967a2d641944b1c09b2a1125761f783f107ea495c28d925292a70fc41fa8eae920721f44d0831b10fa0e042c985410c0a00ac2f9860107e60fd451f88b705c21d8c1d983af146a259c48b85b9045e05943c688db11e6080434548db8136327245bc541028205740fe8a3890fb22dc28584f300560fbc00c83f5089221f493248b780560fbc00c83f5089221f41f783f524ae13d492d484d855601d23f6c1dd0f091e8e63590928e63185cb43444d8dfe0cd2105d45b041510460b8837685db0aaca2c420b84160bb420886050be618042fd8731003211cc6ec441184160fbc1f98beb2eaa4bc423c909285db27b422641d383a6358a105c96105da082c4f687a303fe10444d347a385da082c4f6802b003204d445b84111341113600c802b026a22dc4b344118c0a00ac1f783f308220c041739269266e4c3c16f964f06b20d8c41789e524751046302802b07de0fcc225928305be593c1ac8363105e4e54208444ba48e0bd495a4411a52e503490942ed84160fbc17692c52c9e20e43f083ef258a378c96f830124ed0d6e9f585b885db27b44a9835b05da240a1adc20b07de0fcc208835b25e2593c41c87e11bc60be494b441187de0fd4981964f10721f846f182f925510d6e10589ed06b610444ce899f0b6226844d284d51b76268a208c2f9060e4ad21adcd7b06b6159c4b6435b87de4c2cb2788390fc2378c17c92b0841727b401386010416457c1ad919712a609e46d2839b12e90d6e1f791a500560084013801906b600d401c904521a206a462e807312b90d6e4f6835b0416457c4f783f1235a0fd48de83f323620fbc8d280270c020f9446d827904f636743b1836312c625b48b9844d089610421adc02b07de00641fa943319da04d40d691c4841727bc1f891ad07ea46f41f991b107de46944f6860500560f94105807d0ce221343f6940d06b20b7c8b9835b232e27cc2089433238a2724676441182020fec417939d10c61e8c22984112ab927ce1f791a5004e00d401c90451dd24342426c3f3236219c403e83f1235a213422984a5236927be1f991b107de469423a91b493db27b417186050be618042fd83f107e627bc8d891ad236a12944b184b709721db40e893ab12e127be01380190c0a17cc30085fb07e6378c3ef88372c9e11cc5f580b92d761cc6398897093db0fbc1f992f107e24b9c97d84a512c627ae6ce84ad1bba0aca4f3c65b088927969ca940c939300ac00c8c5293670fbc1f983f525e213fc997497f8ee61da4395495b8ace5022488c62b2e0923be1ea82b8916f0fbc1fa91ed261e215689e8501269d20564e28ea1149112b61f883f32de508be1178a0088931504ba9422f93ee08bca5b89e4845f08bc48881ff0e9508be2568da512fe0f2c1178da113fa26cc3c4844913ee215445b8895102a53a44ad48b78b86171c4f98c7f13d521564fb885513de221e0a18a0a90ab36844fe8789089236944bf83cb13660fd41f989c90ec627ccb6089ec895b0fcc1fa873b1b3d11266d2897f07e20fcc34a869f096e27aa117c74b13ee08bc47784492daa27f2224c9f70e9637744f5844913da0fd41f98763139236944bf869f0b8e279c2d389b32d9d08be1fa83f313ee1d2c6ee89eb08921d8c4e48da512fe031c4f385a703d60274261822e889327cc4f385a7030236944bf8449116e221c42a84ad0986130447789fb0b7a551a6eec3f107e635c26d2d767055636926e3cdc714b50bb61d383a312e90b1617682c49bb3009c05c4dd387e20fd42e285c71456289c2a98eae94170fc41fa85530a71272e1f983f513961d8c5054dcd93823a845224dcb839a0f8a6d2cda505525d9a6e4d1cd22ea0bac8c44dc79242167c52647cd9242169451c422f8f9a02741174da59b4a37162f986010d2126ce1f883f50dea1bcc4d98ea113dd36966d289f711de370c50085ad13e651c4488859312b654043c4975f13f9370ea38802707de00641f980b5094136fe2d78d7a9b770fc41fa8daf8286155c29c4dab8dfa1544b5c4da9872a552a6d2c021003201d44fb855d1b42368e1f783f10fef1fdc2224d9d8d6236726d0d75f13ed367e4e487390ec627ca6cec3f107e6036425f4d8387de0fd46bed34d261613fc9ac4d7b82e632626bcc5a10b2a29426b8c6a5096d35bea3897669ad307c409781b49acf26ec7508a3082931bfc1e88337066a078c0a4972b0f0906460c8831e9acb07c4a8f41d38742074a6b1c1d32dda55d26aec1f12d5d2c4e2d28b129aaf46a494482ff22410bc600a8013033a) (ReplayFast.packedGroup 6 0x71c0b1818106b200ac01385c904ce082c3c7879114ba36941178ddd12d2080c2d6817f14a209041e680b70042009c2e0813712d9099e1f983f50e661cf452885ad0b11082e4b383c712c203dc51f81c7035e0fc41f983f5041628bc6ce8ddd18fe265452e885b102a294434c89f71491082e4b3896101ee28fc0e381af02c6082c52e89690b5a294413389951b4a0aac1c388fd11b625d2133c5c7078e1a7c3ea881f11aa09064438a48841703dc3598a150aba368a0e3c3f307ea164c2cc8a51038e296a07bc18107e60fd407b85930f9a167c2d28a35038f32642c481cd0ed2176a07bc39512ce1e2439d8359016e1814015820b134e03dc4d682df13421d4c1af88c9137622e438f834b133d03de10582e301ee07b451c822f0f3e510c50340f781ee374c1058a25134e0e544b38789038e26246d283db12ce1e244678da8838f1cec1e3869f112a228c6d440f78416269c1ca89670f121cec4b08163078e0f946ce84ad1bba26244798a3b03d6030c34c83bb038e1d9cb6187d10ffe206c370818d0dee4fd414a94af00f200c407b8267048255121ddc3f107e60fd451c8c7f10b612dc40a869527ed082e39d89670f120e5437187531186204ca57818106b20fbc1fa820b287626641dd83d51b4a0fbc1fa88d105765164a2290dd12620c8c1a6893493330e5437187890e761d4c4618813295e0aeca2d831a84171cec4b38789072a1b8ca738753119a1f3c08b818f28b602dc0ac820b050247224bcc85b145d25864b0873b0e96288a4b0c97912c12616a5b8a1492f325e42d385a3147d25e651185a5143125864b3874b144628643c483950dc61d4c46188cf102620ac4628da5130a53a44b0493192f2266411a893093ef5afc46a49a792ce0fc41fa89a692c7423c4b190a493e71a5cb6649eda43e5d0a4f3c4d52d21269e37986f51acd259e4b38a56934b44c427f911692d3551c6e14967aece1e6ca218a1292c713fc856495383da53820d7c3f107ea1bcc0d7494587621042492d213050241d2481d45b22a123de1f883f50de61bd46e648418766325a40ac5c50b8629023a5c4731b891bde1ca944e8a3f1d8c4f041af8dea20520d2c0c301c1066e1bb8379039a03963b483e2816f15044a98541016e066c4208a5b034a039452941a58a8202dc0cd884112c6283a072c541016e066c42089ef147203941f983f50f9a1e2c0d28a4d12fe16220d2c541016e066c420887d01ca24844b383f107ea1354b60851f263d066e05b85410bae25a44b340e5816e15040729537148a150405b95371af60694097819b016e15041f783f5149a269c26a8945035e09f4a2c8da506924dc495541af928a02dc1fa89c1067e4aac2a083ef07ea4dc20d2c541016e54dc6bd83ef07ea066c9b08a4d09aa446428493048337150405b95371471039605b8541033603940d285d7147106961f783f50891039649280b71af60fd409780e50a86293c52f89ad2ed103960728a388337291450480e583fe52dc3a540b7934a283c4d28903016e03942a089e714a625a40138019128a01cc47b80b513de21f42e283f307ea06bc0cd81a50442270411786f70f2607bc1a183dd104a208440587d319261ccc15d902306f6293439e89dc93cf15041f783f113ce26944818969016d272606294ce934b2694a5b8903139202da4d2d75f0a82368c48180b7124b284c2a18a0692330e8455840b7948a02dc52a822e834b06ac0d294c8816f2914504807301ca024c0138019124a292448c80b7074216b45588a40931b321428584f3255d25c60f881b10a93075c0ae44dd8a92146c08086d11f7e1372072d45b01c922de34a84b681cb15044d288b701ca11cc4b88a390a86295c1f983f50e9616fc2da865b2822408a4b8c8b7141d1aee1f783f112e1039645b8a0f01ca22dc4d2854107de0fc4222865b12d1039645b854107de0fc435d80e5088a283a43ec3c5079636944c646bb916e294a35bc76313b9039645b86bb131a27b44d2887d0576039419dc073141d03964f7864107e20fcc47b80c301ca131451584b9096e077c3bd833b114a1ad43c58a5a8677030c4f780bf052a08cc19d89c127a62512072c5930d6e22a43de881f01ca06f40f589210b62296c51c948114991aee45b86411b3a369451589f30d7623da4f9c5f30bf601cc33049ef8d2e1a645158d9d131927b650f88b78a8222dc4d289c9940e150cbaf8a12934b15044a9896692e31b1c2224967948a150445b8a089127224ca2148b7a96e0fbc2fd83f12ebe5014222487d920622dc43e8919124b282452294b70b661d2a43ec8b710fa249452d8967134a28e24b3c96712d328e42a18a5692cf0884117839f0c0a17cc30085fb12e1258e1f783f113cd24964928a3f0a86285452f895d8f2e510a492c541124a150c48b81f70b6617743a5492592ba5d7c49285b3144125761f783f512ba249451e844913de27cc4fb812f2d4d25764ae847307e60fd44b185bd04421d8c11783891219258e2a08d0e916f22dc4b48543140e258c45b870d0a821fde1f783f1296e1fda4b1c8b712d2150c51c495d92ba258c23e896692d3240c43e8a451492150451889a507424fac11748b7920621f445b8a47146226944b48221045d26961f783f5134a4b0c27a92c8916f22dc43e89c927f25d7c4f649f787de0fcc1fa933308fa)) (q (ReplayFast.packedGroup 6 0x202c1968a091b56283a010ca11003201cc47c40198032009c101975f14a5006600c802101ba01d2117c93d128e080e101802683ef009c37f8021003209f411781f704825e2c17680748483009c2b0855f141d08be6d2945883ef0f54aec8a10816f009cbaf80b7141e009c0fb82038ac21aea0fbc2b31b4a0f54aec40b780e6283c01085fb03ee094401380b70be659ec49e96d50abe198448141f7804e17cc2fd86ff06761e5cb3d96d50abe198439741c7901a1f620e1c7990f2a0ad20d7c3b127d104de373834b117903de16694d48057135429281c32891009e07b8027016e0fbc1fa802b26024d049a3850102b22692015c02b01ee0d7c4b3402b910e03dc013802b12ce0fd409b8a1504061b8c9a040f781ee28e2013c0271472009c07bc137140d009e01580f7004e221c10181378aba1fda013c027026e00ac1f983f503ed03de013813700560fcc1fa81f712ce03dc3c483f1038e0fd499081af094a400c05b934f026e00ac1f988870aba272c5028913141212dc37986952d8103de1f881c707ea4c840d784a5004e04dc01583f313c228543b180f70b71071e4b386e3142a04dc4b386e307ea0fcc01589e10ec6009c2dc81af016e0fbc1f880f7094a157437840f787e20fcc4498a2e804f04dc07b81af0e96259c01383ef07e20fcc1fa81c7094a08bc13382410dc613fc28b8a23145e44d425096f318b9090609b80f7045e099c1fa824126a5099e01583f307ea371c3e6851e848303dc27c83ef07ea2bfc05b81591b0508be01580b707ea221c117824109f2360c2ae8a1513965da45044241816e0fd49a9934f0aba28542d28912845f259c05b86e30a2228542ae8d82838f0fc41fa81c70a2213fc98f41c787e20fd40e34137845e04dc3bb9766838f4c8427c9324826f1d2c1178137048235ec0d7896707e20fcc1fa887d149a165cbb49353148a071c42d83c709aa28a2120c22f0056259c371824113c108be4b3822f04ce16cc193835f8dc6296a193c22f04ce03dc0d7874b064e0d7c08b83f107ea4c840c083ef11a2127c85a807b0776579c8e143bb80721294b27875d05fe20bc41c85e327321f1c20b800d02350d7e1fa8327016e4d3c0ac9138864f08bc13385b3035e259c193835f09aa0eea193c5b307e212947de8a4d038f129c2b584d5038e000c3c49799118623dc3e942678e96259c51185b5143a1b8c19384d504cd0c9e3a580b707ea4d3c2e89443140508be3a5802b07e60fd411740f78e9600ac1f983f501ee0c9c117832701ee1d2c4b383db0dc6288c2d98a5a87b70c9c07b874b07de0fc41f983f528424c241af84d507b6285c42d8a1a87b70fbc1fa930901ee0c9c1f983f128420d7c26a85b307770eec1e3ca271b7628121ddc3f107e60fd442d8a4486bf1d2c50e85b314990c9e07b81af07de0fc41f983f51af60c9c120931328424c242b389eb145109060b889ad076635a207bc1af12ce0fbc1f883f307ea03dc120832706be1b8c49494cd0b324c1497484d5094a25e4524435f87de0fd498993090ace24742d294cc864f00ac4b383ef13c22764371859726250906015896707de0fc41f983f50ec621dc4f089d30dc6508207bc02b12ce02dc1f783f307ea03dc98493030dc627843b1832681ef00ac1f983f501ee07de35b85b881ef02dc1f781f7261e00ac443824109aa03da120c0b707de4c3c2ae8a0883ef00ac4b383f307ea1b8c4f0876314a216e426a8240835f00ac4b383ef07e60fd40fb92ef25ee1b8c27d89ad0a0627840d791150ec6294426a8a49025e221c2dc422f8b621d8c4e741f787e607dc1fa93330a0244a405b8159266d07de0fb83f307ea26b427f8517025e449a0fbc967016e07dc11786e30a2226cc0d783278b72157450a422f83ee00ac05b83f307ea4ccc99b84f9035e16e4443855d0407282426a89ca83ef1d2c015896707e60fd43b189e1121a273c37185a5267216b44ee41af87de0fcc1fa92f3266213fc99c40f78aba272a015c74b12ce03dc3c4873b07e20fd40d7802b1b7e08bc50c8a1d0dc6165c0fb8ea1143618b4440820283ef08bc50c80f7035e00ac4b380b71b7e28744dc86f503ee099e4438a1a845f06bc6b7802b835e03dc133822f0712259c01589170dc60c9c05b92df0aba244a193c32704cf00ac3cf9443122506be0d7802b1241082e0de8ca6835f082c6bd81ae8417287c2d881ae8407230c3a741af835e36ec50741af835e03dc4b380b71472291447b8a4d138207de4f3854d0c5906be51c83f107ea3a8440a896701ee1e2439d83c707e61b8c52288f7149a18b426a881f26664c843ea84ab13de28ac6ee8a5281ef00ac49480f7026f080c51140f787e20fd409b8ea114921714015892901ee259c0d78a3f078e0fcc0fb820b14a2235452d881f130a29743c782670faa22dc517420b805624a46df8a5a83ef164c6bd8d78826f00ac4948a3f14b636fc1058a231af200ac4948a5b1b7e29444b383c7147e03dc4e28137145e082c51181f7035e02dca6c888510e2279c524826714ba5a7c50a4267878e1e3c4f9420b805624a4101c1ff14b504de2e181af016e0fc41f983f51b3a37744ca8a5d026e1e3c3ea887313ce216c52441c7949236ec50a40f787e60fd4399873d20462942015c0f70056296a09bc69f0d3228bc6ee8a5c8057259c4b080f7147e) (q (ReplayFast.packedGroup 6 0x53a448a420b85861484014820f0bea180c109820b04be456c26d868b28e21a6c058905b101208e44a1420b837e02f434f820b139a16844ea420b817a17d4301821b0d1506fe05e820b037e17d4301868b09b6086ea3889da84170b0c34f85210052083c2fa86030426097c300915b24421a2c26d849f09361acc239905b2436202411c8617244618a4ae8964e837f02f4161869f0a42099401481bf121e242c12f873b0f1a34ac10594e0837f06fc05e82c30d3e148413280290436271c12f816329d2206440b88130f9e1ff4461979d146623b44fc85f30c09086e29080290d3e231441080bf10461fc440994e90ae620a43e7869d058602f4290820f2332086c140831d13351a760df80bd09b616b44ed45f3819e4dd426d4573837e02f41618521005217d430194f913a20a2434584db291e15aa0dfc2650a421a7c16180bd0be600a4487891b12161ce412f94c502d606fc40c88171026248c40f87fd104215cca7c869d088e2efc48a45f3817a0b0c34f852104ca00a42f989f113ae1e3412f96da8be702f4161869f0a420994014873902ca17cc4e3825f29d2206440b88130f9e207c3fe88c32f3a15cc51988ed088e27e45df8605a9f227a22f9c2c30be61a7a05ec2c30d3e085410981f706ee18140b880bd0d5626f4316890884c7098c48f46ab817a1a7c3c6821504260ddc0e683790ed21ccc0b881f705861aaca70875503da233c47f882b06862672355c78d0b26176c1eb88231146247c3aa82638b3e292a05ec2650c0a26c4131821504260ddc0b880bd04ca07341bc8769093e176c4fa4263858614841328029041e180c1088809127208d4131914885871a7c2908265042a084c1cf83a905861044487469f8a42099410a821313fe1a7c1c2839d13be1044493469f8a4200a410786030426252c34f8235138618144ef825f22b6095c40492228d3f1a7c47d8521041e0844109914923a60a0407790508d3f00a4132961a8d3b1e34bb788c511c10c7610a820f031e045c18e468980063db2290c69b09b61a24132869d030259344b9852112b2255c4b7878d118a07b439d81632a8e20a441185930b5a1f3c40f88a312ca1d4c0c5896b0a0615c234ec4db04ca00a414682b1120251c44b7469b84ca1496014828d055d0f5e10a821107ae14944a1452180520a3415844af8b8e214caab87ab0a4212ba344c973042a084c1bb81710d12240234ac0350fb51a26132868907422562344c21504260ddc0b881f704ca25644b589010c5b167c2f9c1ed283d09962fa860304ca17ca302c2150422084c1bc83770ee65a52300c0290422084c12f839323a517ee0e783e28be700a414685d98566113e3ce844e8b83097c49b456b9216026c475454da8e2136a292c343288a26fa256d1512eb90afea22893281c308541089444805300a425582ab057e23d425580290422084c15482bf0d4e0a9425680e1146d12b6014821104260aa415f89f512de1a9c15280c1123e149446c40e193ea07bc4b780c1095a024c07085258f76209c52c851f8f1a51f2256c9f503de25bc0e881d914b21e341cf947d1046228c25685930b2e4d9c0d98a4b025e07dc1dc44ad8f1a552ca0f89db03ee292a255c5f50c061a2a1b0d1e104ae4aca1aec215042658d215fc0290bea180c15f868a858725644ff8393138d0b069f582b8857f0aac00fc79b003e005ca218074805300a4039898084c7084411c905104ae422211cc21104260a048e98257244500a601482ae846f4874840421b842a083c970919905ea493a0dec28121c900a610a8211005251144bd402983f60d7411b802912fa086c11c8977043a264c482894d0e76058c14988e504c61f3c46681bd0ead0a4e2fa860304cb0ab43454263af3a164c2ec898a847300a415f897c843707ec10d892c843b0854107812f076a0c5210dc991046e0d1c10d898f0f82190c95d421b805225f446e8215041e00941088213002e1e7415683e3129a23941498977076a241405a809b209e4164831903b04ca098c16182c1043a086c11c4293857a0a4a1aec381042a083c1ae831712ed0d76014897d0716253215fc2bd129a24b4149c215041e0cfc10c9164846f264c11b975f131508de4c886e3130d00a610a821300520ebc0cd4029932625dc10a8213128a24140148017130e04d408c86e9042a43ec10890e3288a25ec191910e83ef05f40fb41bd8b4a261a0b4c6ab0549059e3ac875b0ead026610c80c30e76097c14387f50fde1fcc3de80bf1026232c149829106c20d743af869b0d3a08dc0de816702d20afc3a880e10c1a02643e444a784be1a64a4386b488931dcc3b583af1b960dea1fac3b12bad0b5e16b837e87e70064077968887e305ac39e836107df0a243f9881687cb0a5c158408583560214a6843db8f4a0ff21e3cba917410eee6998b090b3e34a21afcd3d270d0cee314861104ae192a196c03901f6327c1ff4327a3da2da4224885485db010c03a429580321d043a2865084cf142c27a93048483141c28284f1261108be2cc85a51b61080e84092d1030a44420fbc21504261d1c1bf40c78b7e162a05bc01903be034c06b8ab302b9009e013839b07322c92013cc8707422b9a010c6190d1100662f986012bb600841018021003208bc0fb80b7004e0fc44db88f11dbe0aac5028983018e1a7c11a82950ff6) (ReplayFast.packedGroup 6 0x22e480484f109f24064a3c8fa69173045c02a8e1a916f22dc80e85970b92308a45bc5c9182922762c981d503ba06d4aff81b70ede172444e8f711172305445b8d949173206c24e8f930a22402244ec1dd0b2613540ea81b70b92172c2e7889d1b12159c62085c9182a1dbc7b588b787260e7c66881af19e5227640d84fb09f2225624e8fa69127173c62044d58b9217342e58da71b6213546ca461da9ea1874b2848878ace3812442ce810ace3a3243ed5ff2c1a28b243bc1d503ba06cc44e811700a921ce01e8f0d00e9206e2e4881b0b96216e6a68d530b2e350242ad00906163a32429c8531cb6388417a8e2a90a73ed479682f31d49206eaf1881b08ee11ec7c695e3103611fc23b8e9f1bfd206e40d8f8709023f1a40dcfc7090a3a7c6fd46f780223c3210dd50f043517ee4f691d320a20a048a4402b919a207c46488710055112622496df066e1da42fd412589820492327c6c919a917063428687083114962628d90857f0f343ce97a2828f193c0a38538841f06ec3b141bf803e06fc4978029051a02f415f81bf125e0384499894b1256238c05e8029042a00941088213002e060404d80b5041e0ebc49b825f20ae41341919058857f23fc1da82ae841f060405e8939077a24640fb8940837f06fc107801f057e0d044a486c7033e158449d420f841e007c0df82e3005214943ce86f68a4b14940d7892b0b82206a37bc7690ded083e0128017016a007c10a820f11c624ac47f809b107b40ec83d82f520c520ae18590ea904f1bf439542bf842a084415f481b842a083c109920522b20bd490c4819803e24fa40bc01f12552056a9c82b4901b186434547ff80ce55aa3fec59f2a011fee0be87472a8213ac1bd47f78ac25e2a3f9c62d03651fb63b381b28fab467417b9166815f035c01640ab83e2075c0d880ab015e12c23e6cca327425eaa3e4c4c514e9193e29b862f0e020b72090c4930c3e3982000c001001a0482326c77b0eda1ca22efc64f0bbe193231ac6352eed006600c8d268f83006465f46078032181a3ddc0191565138e00c84e28997006426544e5803213921d5c01907551d9e00c95028ebf0064bcb475b80325d8a328c0190ca11d6600c96888eaf0064b0a4753803250e23a8c01911ad1d2e00c953e82db00640b640cb8032032a399c0192a611abe00c94c08d430064357462d80325272304c0190d4115ae00c937a896300649bc402d803200b220cc0190c110d760fe94a684c712c4a214205892a578200fc099040a00a414682b3003e25ba10ec6fd0ab21caa102c2930132081410e8029051a0d74158421d817a0e041d981f7075e24044b9896b0c5a2562102c21d0132253c19f8263042a084410291d705ea479a1aec0bd03e60ab41de42c3a21a095c863421d81320872131c099005208d410ec0e112a9026610e8029041e084404c823504c6451c1a180730526278a131c21d01de0b0c3a54099842a0844a228099041e084c131841922b20b0c1ae4419817a0e04014825f135e270c1d981f7075e24244de862d1361098e10a8211288a026405e802904c6097c14089af13860ecc0fb83af0831098e108821304c6474412d82c323a9098e109825704aa0b0c90b421d813200a414680bd041e00941098017055e0ebc10e80e1016a098c11a88e9135e242412f809b206e095482c4263804a005c04c8029051a0abc10e80b5017a0ebc107821104260b0c3a59143206a097c2b542058052083c1088235067e451a04cc0bd070200a41468215041e009410282110426511439982af05661b1c00f87512cb20ec413188e9132e237c4e189af0432097c04c916284c700a41088213046a1d4c10c826323aa096c8e84753805208d410782110426451c8a1833f04c51d46108820f042a511401482130e9626fc11a9147228640d419f88e704c6026c4a289068e6702f425581f31b8110664d88909123226f21aec20f0422084c8a1825922c509963e2841903d1086e3e28e9b04b239aa0f9c0ef04ca07cc363874a83e71ccc13286c7055a0854a2b807303e600a4075821b046a26d210dc029041e084410991472286106412f821b06ba547c0a994108437086c4e3473380e6099410a8211055a511407787328e970844109874b04b61d3e12a9055050247523a5c21104261d1414091d104ae485a3a2d04f04ae41e2399c029041e08441098caf136a08d4b9991468e3f076c3f642678a0e099a0e9c3d503a5033e0678d4a85df0e0417741498f3205222e9c47d0ba515f6308857c8def592c05e42d782ea0b5a378c63915d91b9e36b895086cb043c1b246e180662b3a35dc61317811ade30b883c87db1844b5e43ad8b920fb20a2c14507591a4e24886928d6b127cb34417782ee5e02233c6a908cd1aae0018e3e8d3f000c7c5469d80063fb234dc0031fd118160018ec68c07000c7a2460180063a122f9c0031bf915ce0018fc48a9b000c7ef452180063fc2226c0031f5910560018fe487af0064146802928b90e0e2879736863b0e0cb8142c38c062022132c54d12dd098e014899b04be253a11cc0cf273d086e10a8211068611344d7420b80063bea0dfc415005102f6014828d04ca0abc0df8593017a551c25540bd817a1484132802913ea276c12f84ab0d3e082c0df826309b602f4161852100521e341eb8821017e204ca7c948f13a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134c2b18fe68cd7028c01c887d0162003c2e485cb2c4a4efa269c0a307ee1dbc3be872b02b219ac2698e410a022252335c77d0ede1cac0ac870d0b9a172c33584e70d963904051887d2e2a3fca335c0a310fa02c400785c90b96402472386130072145cb128a788c3b19ac30e851b1fc2028caff960d1fe63c7442a8e408cd73ebc46b889d08aa1a8c72a85ed0cd637fc46688451d0d235e44e84550d46028c30780350cd60ffc41887a72b9e3d1a466c0a310fa095c5ec489d8b9e571c7d748619e82224c6f4466b81460fdc44e461d8a8221f42e485cd191202c400781e30b9207542e585b9025e0572051c0b1001e5d2c051416baa463542051c0b1001e218424f8df30c3a11cc33588d71f2e581c7c08f8d11aa3e1c252816b1f4e21f446684551cca183401895e71cee237c06e80a31eca23841408ef30cf2237413b83af05612386ab390008147060c14280a291bb17242e788dc91bf02c40078861093e37cc46684551f1a579c73b8e650cd6235c7cb96071f0223547c384a51f4e17242e782b3051a4fbc77988dd852e3ae412b8b98919b19ac46b8f972c0e3e047c688d51f0e12942e784430c323cd4af38e771702198412a86331d71218605895df001d19ae058800f2bbe235c7cb96071f023e3446a8f87094a17242e78c110d0a233405888d71f2e581c7c08f8d2bce39dc6f9866b11aa3e1c23c861d0d6612940b585c90b96173c14082851de63d9446e84c91ad633a46bb8861283e1edc0f781ed0149237615483af04ed23360b580b1001e127c46695e701de59a418f48d581625804007416b91ae3e5cb038f8110fa02c400785cf02d6110c63188d51f1905ae0b58f8d11ae3e5cb038f8101622354007416b88aa3e9cb15887d0b9e115454485cd0b9631dc63c8f932bfe139c71a85f11f5608ac0b58e7691b317e42f8866091af22742a08fa70ede17243be88d72ac2115246bcf8d0b9e571c46b45eb8c5617aa46bc0b1001e3e0444e8ec311ab1294b008f868c3b01ec03c861c919f096c75948cd8162003c2e485cb2ca5232e42a8e689193390443e8af71fc258347f988551e39230e2a18c8891733a34aff8e20913b4ed444e8fa71cb613ccaff9008913b4ed428584f52c5238d242ac61310a9225643e8e411fe63f84a398f8c910f58347734885ac023a0243ec87d05c63d7c4428f2f060e0c247368e2d284634da442c87d1ebe2254442887d05c62274443822b1cd9221e43e8f5f0162003c1858e2d00aa06b44438de8916f008c13d489d8c4221f47af88958162003c2e485cb1cda0c2caf98e2c910f02c4792800e910b0b8c9d7487d90fa0b8c9c2487d910a02c443e800e910b221475283031c41221617f83011cb521f643e8ea505fa3e84738487d8162003c18082f91f423df243bc03f0269215617b91f290a71b1c521481ba7723882377d5f71f611ba636394048d9f17dca5d461d9f0e585c77944d98d9a1b3c26c8e8c8a4b17342e58f1b2bee3f2a26cd60d1cd110063078039080113565de93c2895f1cc430b94db2d1912a61a794f2846314946ad422f9e363c742528f16816302c411885c90b9608bc2548597165d12a62e585c9092708bc594443d8b2e16645974231ac2602c42e48b1f0b92172cb1b40b18b9202c42578c83046212a47ee843d06063d02118c493095e10f4058859303ba075426a81b30b92172c6418d890ace08c4b078854846317342e584e7046221f2257c43d110e3d9a249c0b1116e17242e58493095e165c6468219175912be05888b70b92325410c8bb4892702c445b85c90dd2320a21ec4d50926391c21e85c90b9612a4b0e8e3c895313542c981dd03aa224c0d94493887a02c440d859303ba075426a81b3016617242e685cb2c1a139c2f8938110a6320a21ec4d51cb610f4442416b806e5c9a058c2e309aa206c23985c90b9a172c30e8887016238bc72d816b0ac61c349c58e21063657dc72386cd092655a471a44938c2651a4b46416b89aa02c471784430c3902c630e84d902d600e421f80b082d7124c30e88870b2607740ea84d50366060440d816b093a02c20b5c2e30c2629e2058cdbd0c3a221c44e83b3076a206c2c981dd03aa13540d980b1070217242e685cb0b9e581c7c68f81154e33cc6688d5b1b1236046ca878d03de5dbc06284a5095205ac257882089b3124c30e888705c6164c0ee81d509aa06cc0c0881b08e61dbc2e485cd0efa172c2b1870d023e1ca49d8938b2ad220d418d86ef278657dc3668f9289271874443881b08e61dbc2e485cd0efa13649d88835112a124c2b18729271655a443b8ea48927221c40d847309260fec7d34895807200dc7d3960b1d49136630e888705c61362249c8871036164c0ee81d509aa06cc2e485cf092610cc7ee8ff327e63f02443c59303ba075426a81b3103610f428a8513112910f67178e5b09f614447238e35087a3432442c5071c9921de7d3861708011bbe40d84732762501c41a88b327861bbc30a849d1ced18760ea84d503c6057226ac89d09aa0c4c30e44d58b92135443b812f190521de2e484d5022e22740d495ff0b96362445b8877101219dc374888490ef0154443881b0b26015443b84911bf51ba610c8ba089ab57fc44e81a9022e1ba426a8e0500aa402428385111ff251e47c946e9825e22740d485c90b96165c64686e92bfe) (ReplayFast.packedGroup 6 0x2486914922b08f648fa48fc2510ece15ac091491d83b207440da491b8ee61da439449099236242457d491b873e0e745874917922e0e7c1ce8b24922f33e41d48afc922b23c48664913957e0e741cf8aca90af215c266490f83e22042486d27b061643f2485c627120d23a647492d48093012424e80b892130ea466f49078c1e2df2482c15302b6048a481c30323390f6e1ed8fee9203136405c40098c1e11d4252800907f923fe3b3812281e3041c01640e981e203a409144e182ca1ce427048fd80b25a6247dc1d903be045247cc4b127a923de3b381b491eb0234091458d89ca16322c4c4cb0b1123ceac0831a91e30bfc18191ba91db185401b95ee8ee31dfc3b8872a91d70234044841691d30c2c88848e788260b72472c5850e3d238e2c3874891c3161c23848df8996163a46ec3cf052a075246bc4e508c2024246ac7990e552336690830b05e649a2465d05304aa41c2464c17902ea00b245cc72b0df20b7229ac53518552276046846e912b18645f4460782e6181a449c3d10282048a446d63d06f11f56094813107ad1d0e0fc80cd024512fe16287d52191118e2318743111a12fa224c2cd075e11222a3c5050a8d221e0fe81432dfd22161d793f890fb185cb46486187ae0a9242cc2970d0501960328061024521160188185277d20ee306937e9037511465884ea8fff130460847f388a6064c09147e388f6256a3e0c7c10fc644e428891188fc713e427d91208f835c3c89f478581b24f9a3bec08b02451dbe37f87288eb71864a4a42bf96be2d342458345169d000600082be8ddf00043ff4635800218d2365c0010fe5193e000864e8d470004bd24673800232e2335c0011a4518b60008d2c8c3b000433943c380020f0a2f0c0011ac9173e00087c08b9b000450645cb80022e3a2e4c0010bc111ae000846a8b770004b88452580025e82291c00128d513be000875a89b30004b7544d780025e8a269c0012ef11326000948488ab0004bd744538002586220bc0012789104e00094fa87f70004a8f43d9800254a2117c0010c59081600094ac80b7000402d41e9800250b20f3c00126bd078e000883a83bb00043f141d580021e12091c00103d103e60f6838707b25142058c0012f4613ba051c7f9045501569d0946e801f00cc01890c6801718c45fe40018246056407c85cf0002002c02a95c70146134c24180350162003c2e582052bce08bc73d8e9311723a041fd851b00f612944179399273a104c2f18452824703e4000852281f3000400580550146134c241803510fa185c07c83fd10721f846f1828107d638a207cc0a309a6002c241887d01f2500c14082850002002c02a80b1001e3e841f58eec81f302c400795ff0146185c269800b090600d443e815907fa20e43f08de3050a3e847ba84f31ee1002e00080a30016048c6e78ded01f1048e00084d30146173c44981d52b8e048c71e8e3708ea12940ee964f105e4e649ce8fef1d6a3894b218e2883bb000440d41d5800202c400785c90b9638bc0d585b708e6000471795ff0146115469b83f710fa079c0f181d503ba056411795ab04b626347a6422f8002028c45c84f31d25002e005822f1126048c05186170002134c2e78e2f1c7a571c23a8e372d1a12944179399273a3fbc75a8e251d4638a2117c001024651dc7104123816216ec007400b800221f40f1877d0b9e373caff8e0500163754b2893af2b8e37a41888df71c360cdc6f287bf1bb60c8cbcd851b01f30564705400b8002134c05180b1001e172c2e78617040a39946fd95c708ea37dcb4684a5105e4e649ce8fef1d6a376c7518de08003235400080fb0146140401c84d310fa02c4007800b090611d46fd94771e4a21140c081232a65002e43e80a30072000407d85011d2a0fea000c22f0cd608bc20b800101464024b068f2d001620bcb27876e801703e4269822f0b9e0004ae38fc1094a21f49cc8801273a3fbc0058ee509920b1a005c5e70bca002a264c3210f7d105e26980a308ea19aa117c4d301461324117847511aa1364292422f8146184c01c851707fe20bc9ce93990b9e0004ae384d30162003c2e5841709b23c5c1028525045e3fbc26b8ea31d59105e9ce93990b9e0004ae384d30162003c2e685cb057657dc7d882050a4a08bc7f784d71d463b3a117c4d30b9a172c2928eb5045e1294377400b88a6002c20b44d990aa028a264c0a30c26132226bc8871dfd0006058800f2c020002264c87d15ed000643095e70002115430e960509a6028c01c84550d96135c41888590c3a21f435184a51d4a1364b8a86430991000626980a30072115436584d710721f1c41793991512187443e82570d463eac2528001082d2186af38e8108aa2cfc30e46cb8146115430e84d3090611d446a8dfb28ee211412d88608cd702c400785cb0b9e08147ee461d814600e4058800f0b92172c335861d08aa135c23985b48c3b19ac30e80a30d964f0c3b7d38b1d491b2e3b786ca908b134c051847501622214007476f89a617242e780730e6330c453a46cb8b922e1a335c66b0c3a579c752466b8d964e2c051861d10721f1c3358e8d2c1a232a365c61d10621e9c05184551512506438b95e71cd91876058800f10fa028c39887df106e185c2698c4517b23decafe44d38c3a3f9c05184d30886115430781591191134e30e85c90b9a)) (q (ReplayFast.packedGroup 6 0x52d407582770cf2217c10089091a06275449742778bf609dc4ea8866858b0aacad194bb002e0ab407781f310f201cca5a806f00d603ac07986c7017a19dc24989051022105c1009585063e3b7c16240a580e652d4037806b03e603ac07780f30d8e0aac00b82ad017a568c43c94bb04fa27344f98757014a1d442de49f38cf2217c0cf40a5817a17ec3ab80a50245273633b8493120a067a4e2c17b02f21d22162ce570d0655ec4e285fb00460e1416f82c5231e43248b3885523390b1616289cd16b1276684289d920be09fc82249d985060a148af49cd84ae5d3a4e2c6832bae578243cc3cf2af20e14436ce6f1bd60a04775449389ca22720f9c1f301d603bc07986c90d821b1c00b80bd092601ac037816d0756224c0ac84171c46544417283cf13360fea249c0ef002e02f43ac421d90f227cc81f41f788ea428a0f9c0eb01de03cc36486c7002e02f4035806f02da0eac0db8159029e4da439740a5938a345413b4017855a0294249886d2daa1e5410e80250bfa005c03995851dbe07cc1de81f72ef601cc2dc80ef2ee921b605286c709261a143ca8687126d15b6307856d0c89136e8e582812479124e36380a500e65b5426d806f13b2067c075890504362e1a21ec2dd2c910db6242847709024232132d08f0502489a11dc36d077a05cc9fe411b878203dc1de40c9819210f424940c99b2a03246c440ffa45e0a048db40c98b3e10f458f40a5855a03cc075806f014a224c07089d8814b01cc04c807300de5dcc13282ad00e6029406483cf077a51c42b180fe81930294156806f13b20aac035824b00e603ac3638905040232bc5c38bdd2eb9029613282ad00de2764239806b01d603bc07982ab0d8e03740a1881101920f3cab895a7043e0ef41718181025e1fb411d8495006a215c01680f507fa20e43e387b70236029403d8e3884cb136c03994b50d921b0415682650cee568c34885f110da56143858edf2af6578401187e905c20ef41dc812f063521b603994b5055a01bc4ec80eb01e61b1c40883cf2ae20ef4097821b0636560465788d1170509de5bf89cd186d09965df82ab00d6092c039806f01d603bc07986c90d820ab436386b301ba09dc3ab95a313b2215cb2e8123005a55c410f8129047621b45ba826481ff2f7407f4a018a4a5ea420c4277aaf219e41b581d52b461a442f882768dd7183c37583f893ff1c1431f49fd883225b6382896c93f748e496790b693f347748be8257250d27de12c825b229527d612a920293e721e482049f1aeb24a8c24190768e8b1d1481d485781221d9c0bc83bc84cb048c1328f371e86215c79e49efa41641b4140917c93db1a9cba349eb93b2224a4f4c9d91209279e3af88dc83e707cc49d49e3879e048a15fcb5f057d278603381430861277e13c808b1021276e01d89da89a3311424184d093bb00ec31489db84ae241a4e2c90902e22712266c47909992766035816d13af23241de49d580e632ba4e9c08d09ca11c242fc27901162412266c4a5099a217c75a48579fde129442b49d188ea273e338807d094a4e4c7f749cd846a32a204cc0991275272e258802d03ba05722e6cb7f19ae0d0c13e8ca8870b271c1c28af107262c022c2d0b323820a0491b436983ae14fc2c284ec857f0afc245834f177509de1b482770b9a17fc0a1870a86eb0dd438f4385870a0e7c57c49c7873a0ea41c88cc0938b271466f8393197527161cf83851991270e1cb83a3074a2c024e0c6d9062d245633a869091e324544788301226126fe3818336937b1c0ca6a49bb83be0744221815c93730134bb949b78cea1d224dac08b2cdd135628b84d4936714c40ea49b1811609ea4d7c619133926b6284913e86d30da4408870a859b0b341de49a79a224f623a0c3cf03aa078e0f187409287250c2e640c9a9da251cabc80c90245269693f89a18e2e4c02178c36d0afe0bc24cfc4752141267630e868a84a7518439486ff04a50dae340836a9337042c47349998e8e59f24cbc61d0e910dae1b58276932b135ca13499388ba4e7a29ac5350966048a4c8d0b90e2e42ea3b7c7990edd263e3cc946093171bbc21749898046036a1e3c3c71765261e032824a930b5a4c27349838e0607524c0c77306ce0cda4bed18d22ca0bdc863497b83d209424bcc1d503d21c0c12841478376051a4bbc5130f8125d63e0851715fd1d063a0841892e72e74382841892df1e243fe4207a61e4a0c92c930d040e47ba466cd21119a5ad48e4496d884218fa4b5c5010a2e42d24b4c4d712cf0f64a134965a05640cc27f902e92c341d438a907892b7256c28985152511256e942851725712566288910a92af145c28a930a8a13143428785092625255631a842c8e071c1c381841892a30a3401483d304de0da42588122929f132c2c7c4e50b1d18b60f8862c929b19e420c48f38f7623ca4a5c1d506fe104c3854949adea2a124a3c369128b022c700494386d2048a4a0cca1068233723a1c3d309621d0a29ac0670a6924fe04380da925b24b449f92e30e324b7249fc7170e3a4b7a49ec1f1036124e601a8906926f1d7c39449358142027c531493382a2055c0914931ad3641c2497d26f24e211d4939492da4f649e438a9276840f1c5c3068206925718743484929811a55ea05ac0810169249e11987c508260cc430e841892474854905847b2419) (q (ReplayFast.packedGroup 6 0x2cec601864318012396886918b05e6492a1e1c8e50785043e087810b13c60b6a51fc48b16a2190c6344a3dae76546a513ca272c9d233643c88cc947715d42744a39a11e11fc9764a3799225ecc543447da5fe11f49964a3588aa25ea519c3a9073a317a518c3d10dfe1872516ca2d0d0528ae01d8a2a93070f444c14183a5a242a40c1912c88fb11f48554a2f8af213b2383c707297519862fb85ef0cc128b6a8d93a8859b0c7c166831a945700cc01b902a94532a6c69c84c51a9d1b763bd87750dba1d4a513c7a51e1513e627c934e87132bd4592838915f928962f8868a8f932ec43e48b9893872dfc68386431a09266e2c085770941255e2d685d111bb4ffc0f44757959a2f5c1ca8bca8a031e5446e40a38f3a028a09bc543026d00ae2cb802a865b140419640b783a202da2e4c07f0b910eae05e83aa89df07c4277439993860e621cdc76b0735134633b84d08d53143c4ab41e183c2266a149c293037d0a2e1d4828a846b1b6411a44638d52118a2e0c03b2a65125e51185c0810b125c04242638a9e098a378c6d90ead019e03386f082ef1cfc0bb4a23802e06fa0f4c23303d1288600b82ae943f17146454a1d8a062cc246dc39d11b508f63c4823c94370444bdb4733ad8a1cca50cd3a1194517a694185e9252d1826304863e8b4316845974a17933e2c7a182c305060e443a50acae10b9e046a4d6c5051359142650a850918e92856985930f0a2a446a27bca1521fe13dc94044a9895232941a38cf6935b142c4d64a1589e614348834a13802a1322478c8f12a91284618d8365063d15ae19b96c50ad526fe4df821106650db600c932b215211f497e401986da00624bbc4fd12ee4c22507ccf9074e2bf24a0c941067a5b824edc9f113b612148364a03974a5cf45bb4a01821e048a065c0bd019527ae01181791b7127a63ca8728871f2d4c5cb8b6316da0e3c5ca49df82864b5c3bf8a0093b727c4942499f8b46169c6ca499796ce2ed45ac8bb3071e2dc207cc79101f1063ea85818e92eb2bfc4ba944d0f810f0e1ec83c280330064a09899e92e725cc0ea486d97ae27ac5e643f397c6390a1ccc39913b50e6e10887730e06079a156c34d05562fca11ac36705b5080603293e481d3186434840ab82e6265a053c5770b69005e00b82ad04022ce40538b4703f20e0440b839b07420e245998abd166e04bc1e78171015603a2100c01707e60ab411a82010aba2fb21f9c23504021574053801713be08d400b80a70402157443680a70702005c40b83f2846b0ab400b823517e1276e56883a717e908d6053801713b6029c00b823513d10aae1a4834f091508d60fc80a70702005c40b82ab025e02ac5e28c23046a0e245f3817101d303a4a924387870e37424f5c3a1159927a6611839b17a5277e602839b179d276eb528c22826704ac099802c932f076c38f8171132d21b660283a115a5134630f84910d210e661cd839915b908d61e887c5046a2f7a053c0a7002e2cec053801709a1029e36380a681e7224c0879444814f01cc4368017055a5df403980ef01e6005c15580dd24e641ac93c80a724de500426694bb0bda102a053c483006a183c62288390f6e029c762807b24121a0c93844cd899a45ec8a4825923351336266825b04aa47a24ebcc151842150c60d495f826204a4016493987b213b20bac1750e95217e449967528891d66449808d0e95033e1e780ce81e71b1c079421b9946350a079c21b002e205c15680f301d601bc4f544d196861574100421b8eb2086c10fc43f2e91086e3ac886d01de0ab400b86b301ba217c10f95e704365c2c7ab8f431bce183c26849098ece275a470c07317fd1d6603982010eb121b636396d50bf61d6242fc017102e0ab4075806f13d11d6600b8bfe8bf715840cf4277aa8213ac4cc4205846609340f4c7c503d102962cb8c1c802f579c00b4019a5fa504c84a401781de005c1568073003202f4484875912bd0066052801900e61a1c2054019802e21b4052868508e61b2436382ab0d6603cc07580191dbe0814250868304ee52ecaac81e900de238213bca032ea217ec31489db207a24e412c8276899b476c12b9278840b029424a80170d8e006407580f310da1a1423986c90d820aac35980dd040a280cba884cd141e00eca5d8625120e096c13b420590be53b4a7189df0116008c1028417284e080449e87630b71283e50197510bf6277426640cf9192241200cc2ab00be03cc0528017019e551c250868303e627cc0648017014a1284075886d017a118400c49f3817a06dc0dc803f0ecd033e00b80a50d0a01cc07980eb0d82033c02f886d0d922554b2e80bd141e01bc4f94a0f90225772506c4210846253a505c4e50b1513368ad903d232a464426691929413411c1419160940f0a1413f9060940b1c0c19c4a03a0fa463c140921a91c317e405e868311c22714230812327fe0cbc1bb48e18ad6238409149f38bf227142bf802d02ea4ffa4eac1d7012215aa4e6c9c315c60e7c577486daaf221b2497c39115c521e627583268eaf0dcc162c10f05c109de835917b050248220f9d221210e0a048cc40a5814a01cc07580ef01e61b2436082ab002e02f4ad194bb03e6224c6589445021e1d2c0bc808b29ba09dc0ac831e84ef005c1008bdd13b107cead18073058a0aaca5d8017055a03bc0f98879014a) (ReplayFast.packedGroup 6 0x269497f4beb8ef6218254cca99252d2fa695c92b10e2a4ada0f2c1e50f064e7a5f2d3a1056d2f8620e86ad096d10be9cf84b90d5a10ba5efc6db02262f125decbbd0a2a13ec8954bcb80ba0bb255bd3a119462ada5e2c0af0ea71d4c9cf4203840600c401b904284074334019902c830f061c1014bc1a19a46cc28191ba977f2ef499e850322592ef6898934109fa4d225ddd13b26b2140c9a64bb1abf605cc5144b6da6864d1c27d933a92775ba450982d88d6f007c49d452d96da1adc8d4860d234d0f0e296852b07852eb605784bc960f0f3c16c4abb8b721282265c4e50995264e01680af132511ae68d86431a390b6e23581b0841f083c16d4187830e06248164ab5954e2aec2cb8ab48b47364c2cecb2d0b4a36da2cac595160633f42cc8d008b2b165468b859d160916562ca85a3160d26269c88453131204d24d9c4d7136529465288d5528752ea64b390f2956f12e425b80d72e5928a6a1495fb0bf2237a260c4c114511f160ec81d103611bf6119824b0f8a1bf49c844c7811255ea260c4c71542130455b46e5949e1b946d940af81a602ba5cec4bd01a61e025cbc9770b9505de0bb82d8834306840cb8122971f1b5c69249b3a86e15dc4d988e896fb2a2c55683a114c92dde9bb824f13052dae97a8479212d24464888b6a96e71b64a8e437382460dcc4f84b718a522ae2177c2db05dd2db635b86150c224c5246ec8dd27c923a626b942884cf5dc447442418482099a474d30709f64c5227cd35d262213fc9a84241848213e428888e889f3090427c930e9223244428285072591244696f8511258913ce0a1853b0ed624421bcd5d72dee0de2133cd7d04ce4c4c279935296d74b6c970850b258d0de61bc83770dae5a2a595c1730b15285e50b8d4092231dcc3bd8972804f31645738c87190207b4013941e9087210c4884b17806a410a533cb2b14ce131458b4b698ee61dec3bf8972913b19dc44e410f821e0b725b3d51b26ee2afa474c4fb260516de23987810b6e0062183c8e9060e46ec18490cc86971efc9bb8444855b0ab41a5496b8bda17dc2fc8d3f13790e461c883a9199122deba0944b226e13fc88f4681963e026c55343718d020dc445b85ca8d872c044b244cb89961642280c6c30a0103165fd8cd919fa2a4468f80c51a1525964b2896b2e8a4262501c4a914052d9693f84ff253d2d8e2d28ac694c754bcaa0941a805700acbcc4a47948e006c00e8a6294db16e43e04a6b94ee29b41a08a6a96c31c6438e90c096272c4c6a94b0196022cea5afc24d126514960a1852486972ce45a2834b1665294e33b8a5296a71c0c9c340f9960603e4661413799ae33f45478d0719fe04dc6304b4f877a0c3c4cc4af5a44e48b4919494192822bd23bec0870ef92bd62458c49068a315a56acaf515aa122c1a38bc8969b5aa44a1434d869a0cfc65a40ad816602b42584b4782a22cfe26c8c5c96532664341876295872074a0b4935a54e41ec2419288903b24d440e4a71a84e234225dc4bb0b6929865308ac3013629c24e0cad3072a2f924adc9c1165125664ad90ff12b2443a4ffc52913fe125a59bc08908dd27560ef89d496630224091474197b2460a33fd51d2bae19fa31fc63f0e812cbe1f182ae8e631cc45c9498d931a5e4255cc4d709cd2abe5538aaf0a862ae2594c3172afa0c7a51cca3919c50aae1558b7316a20d2c5c548c38916230c6414a99a5361c5494e40a19532028404f8a6495332c4404d8a98960329bc04d8ac095ff07a41004339af560ce2062c0c529bd1c9e393924495f72d945bb833d16a92be60a1862f2f52094257acb45166a0d045994aed97162d841a08b5095c7277c5ee42ab855633741a68c56855b0aac1568bcc95bb1b1c15c427384e60a9256ac34d067e2f821e1c3c302452b3ea8d87c8867332c421495cb0c720ce2530c0a1013e2982565c4730d1d2afe35880d905492af67f792969567075431a870a95631c0c19a4a8d855e0ae406682a49513546c1594a858a1614348874855a21a4a1c95d8855249521764a7885c94f307641524a6382fe1bba1b7c36f02fd2836506943694332864a2f4a5f8502484252ec78b0ff9296e1548ca292c3258483d465f8cbe0082138c271055d2966173830124d11c9e95382f523051bf60ca80648a6f4eec9bb85370a7218ecb3f42b18dfa5752126c3cd0561052e393824b194609340a597a894af1e6452b46618cc2203252bc79505712436486917a93e325dc16f49db93b627c493f4a558ea612da507c027141e31621e9d51b056d0ac61e982af85620aba4d6c9ad0a11160ea0d93a08af313b42bc8583094129060b88e00944b17fc512438994820e2465e8cf8948f291c2174a4d949a0db2529c495285d2946627976d18d922f645e8d46949b43745268a50860f0c1cb7e48e991d24652263c4c72a5929066698388947330d4546436dae465c7a00cc01906da290451c4a51a1b64372527cdb5157613146bb41698bee50c40b44a4dae7e5d5a525d3991e15292600b868e8563005c15844bf89ea4242177c2ef097d07de24181f6922f245c60c8bef07422b52523d3ff0c692916a9793a09483121c84e456f82ca15ba500c1a7033a048a0d1c4e50b2106660d1819902451cb63968ca292ef042c50045338a6614b4222497596c22dac5c547c192ea1f0428a897693c7)))) (q (q (ReplayFast.packedGroup 6 0x24140ac8909063e157c0ac8af28117160c00b807302a601bc0fc80eb049a022c40b875117f6154c2dd89e30cca0564bb988b681170934075858302a601bc035808b0422033c3a895e701c20a9c3cf88dc81c3074c045801707ca01bc035807301d60844126890501de056448482cd140d022e12680eb01de160c00b80730cca05640a9806f03f2022c1ea82a727f254e44a1838105260c84070885f0666206c224875105c60c342de847308d65dcc52688b712ca0db446883510066071c3d6446b8cca03cc2c284a72ee62f9c5834293abce022c149858301164fe412680eb120a005c0ac806f00d6033c23544a7974a2e8c5b78b9f16921e3c39e84a688d72894162ca11077d03ce2358b8281170934075815300de07e4157828d00521d440e9833301e6022c5ba41d3849a03ac157828d005201bc03580cf120a05640e99385077a0b120e9c0170a8201cc037806b01d60abc1468029019e160c2a981d30eb207e412681530ea216ec0ac88d1057e0ef418f41d380e6013c0e9475997065c4c23589c28b0701cc0a985630b0603acaad821100d61d443ac825126ee17e431d89390a7d1d66aad821100e607e49ec88ab12ee1d643e6458380e61adcaf380eb049a01cc481815902a6160c00b80730cca01bc5f59773149a289449c4beb80e62e1a2c1c24d00e603ac4828159002e19940fc8b8308d62894508810f21f231921dbc58316cd074e037806b00e603ac157828d0052033c126890502b207e400b93890be228441db810f03a524e60fc8751127122ae45593d897af5a9cb318bd6938733646558b052cf23472092ccaf05c60c7c18d838109d623444e18cd91a3604946854bdbad3a0c7a587ce83276d2bce17d8c66959b49d493d84ff24dd290e61185a515ad281e1cc8d55140d2736521899d8c321c8c392899c86ef0f041bb49c1811a11b22c3c58708dd240e658827d0ac523961a4833f17b50c1e11b8183060e2b32436cb690a7d217ea2293870ed61b5442f83e287330e644e6886c83a7199415f890311ca490c0e989e29207199451f890324f10b166eb83190be20b121c8c9c107222c3c1c98af296eb2fac9c349c1938230124e1c66513862dd4583408f885e023c5b34aef970e2bbc6984c1b86064e92583d28725764ab4583910c97fb09548f84be78e9e2f9a5f6c25904b61c5c8aa4be7a39e469c86a8b0781f613521dbc3b7055e05d414680288d9f52c41528abf2ddd074e0e9890287a3511436789be81170f444498977011529660cf8a592e2e2ffc633821921f234c438e8c0a94b3319c0cf8d312f0e2964665417982f25c6a1b7c71d2db9022e045836e95df190c69747ff981a1ffc60f4179a3960954900417582f205d208ac1df022a02ba317c29912a10e5656b8c23072a2f9a0a3c62f028d2bae9f5868f2ed60f02574c60f07f128ce35e9436939b28cc4e64ae788362952177c3b905dd239e58388e692e709344b9426584ca4682015c48b15de2ba4575802b15cd25be4b78a7280571e24b5386f3005525be5628ba5174e25bc5cf4be3825e16fa20fc011003a107a5e9cdb3176b293c371823097632cf45a94b8fa97625acaac4b6396c62ed25b9c4c318f9282e505874896d72a9c2618d5a96cb52cc6db4b3d8ff626f24d5c75f13d113e662284831355099e13384f888fb07440ef87d502b9087612c91b883ef219c10e847d04b607dc5b5447d90ce087412d847c91f70a9447d8860874b0e941184b318d8e067a578c0fb09fa3b8253dc543164d291630894f10c95287e6af8aab098a365a47bcc83192a165c64646578cae23da3bfc78b0efd0c1612c8304935b15044d6467fa75219fa4f3c0170d190e5e1cb8be293530ec4a7b494d8cea2e3a33ec78d1ea109ce0688272854719f415140f1842a03c24a5c213129925160df80171351215e00d8856924f0f3c4a5491f8422247a47bc79513cd0da63b983688eb307e43ac44e18b3e13823fdc215124d1fce02287f28eff1314a8345918792287a29ac77f0a690f361e682b903f61a3c126849f0b22054c26c94be8b2306fc059815900da23da1e6c43f2bce0acc2ab868f079a128433b85912836023c3fd84710872546a2c8c55d02b210e418f82fb2a3629ea1e6c1bf0d1e0ae41598a4503f60f8c3b48a25079a155c2ae84950b724e84578829912ce1d8c4a2859095e315740ac831f05f629ee51b823717a529160fd8159036254ac0b78bf2940f281c845423184622a9a504cbb10be250a2503d225050246724e7d299251e48544e791e2883f107c5d649d591a222dc12c90dc9327307c497d63314f920ee2508433096d1c0e97e95ab236d07ce41d8a0903e50f6638183d8874b299c2d28a4e8747264c218438b8ece06da0e9c3a303a60e2c5784397872e0e2c1d28cc0830f19dc4064183830e060a486c1072cda2dcc16c43d993aa0cda04ec09d14f50c2604e8b3c8507291455f414dadee139c276814d053a0f6211bc283061208da481c1d3189a24bc5e642a385465aa2150c2a10569227644e8b310f0120ee50381f286130a1413f905c8507410c8ae828323290c1638b883a85fb2d9495342fb860a2fb417d890321910bee17e82fb21ad0c164868305231a0c248634bf380e201b40164b698ed62da24d5c03513552fc6b7c96fb0e321c749a54bed85fe0be41809112934b) (ReplayFast.packedGroup 6 0x49b431495e722f2095c30892630f5a3acc3ef871d106e49a4622821f24b5002e303807b23b2579c8bc800b04aa4932005c00b00d6015caf391792c9e20bc401803f00f64764315925f2b920a3436382b28c5701ac21d968480af498c2408475090649ac930808520d1002e931807b23b2579c8bc90fb0c6601acab4925b0c2e143436992690886002c926831b24be095417f8eb10c56015c54187d72b56130cad946338c0e579c8bc90fb006e01ec8ec861707fe20e43f0924d0b2b0954758426b807a579c8bc8f29249a0b941f696710b2a43ea0a4c05d2c4501ee03d926d0f7e01ac31986c70dd20ae43ad814882af055c383407babce45e430886b7052e481c14e828d1e52493412d874b0e220b9417f90fb0ea241a403d8281045a1f5c3ec93950f4e09ac2f1864b0e3a19ca388c05d0d6e0a5c90395e722f2493412d874b00ea184414e828d1e523cac793871f062e0c6c3a8906900f60a0411687d70fbe1f649ca88370f4e09ac2f1866f0cda1924522878f0e221c743339269188a10fc92d475181de59c420b471f8d6e0a5c90395e722f2493412d874b0c820a747948b3304fe0a04928906901de59c44829269033e1c7a3a5d24d2bce45e401e803f20d243ec18d82811da91d0e035873b8bb20aba38fc71d09151c1e0358b468d6f52ecaac85ed07a305041e8469780d60aca03dc07b00f21a5c930407580d601d234bc859240d19ce0ac92688cc31ad424f8a488c0f55a492d411fa766047a2fad51b1325172601e96712796224426445959d7e01fc20b4587886e12da067c0cf15f5160e4688c8289ef06fc00a801d1fb21fb219cc8610565071619c8ea0831b1e5432d82c481bf071406f818c89e325bc5a0409d813a3022065c0cb0f4512fe01f815c82f35c6c8a9817882ff0ebc0bf446b8502485a229cc0b0e3a1c648e74449a84e09021f2c14f09dd0f261cc892c848b091420343ab81365e121bec9f12d420b7a186c6a72d8d0bde56b830d05ee2b621a4c06b05710c3656b830d15a253ac569430d95a60f5435995d885ef52dc56942c58e521be437d849685271e343aa427b96c62e8213cc4b7097a077c44e410da84e50a4086815c848f0c3c9c1422d80664d92109c213096207e613d827907ae17820baca9701362c320b6d6a9273d057e17b965a829b341454784c519f5049668584c5152103ae00a801d00e9036e02c80da819b076408a40cb8f660a4c84c408f977a2efa045d58b17e901ce314824680d70934066806a80df1abc0ae406b81de01bc035808b03f201cc0a78127019627cc0ca80eb082d01ce039806f00d6022c0fc801707560534a9283b501d60abc146802902da1d0c48288931022008c047819f024a102c0279706829b07e40458073029a102c02794b50be217d40ff816d01d624144498811021e29620a6d38501d601ac0fc808b00de0eac0398017029a05740cf81430282057c15395590891057e0ae8141033e0abc15f828d00520d244e5414d80de01ac0458153120a28040b686070f822062065c1ad0196068207cc4f10a0e4d02045c24d0116033600b80730cc1022e03780732ee6022c0cf808b0792053c11680cd03f201ac037828d0052272c33993a1058a01cc2e4841702ea1d4408b837d054e005c07c8ce5029a05d4039971302be045c037806b01160c34a9a85d712121e1c2c9892d19ba2c3469a8cc703da1ceca63430d9a322e1c8fe898c81f30c34657886701f2128450d898c879308b41be82a703f201ac066806f01160a3401489cb00e6005c0ae94c90286023c0cf8125abce32bc171831b094e049427580f308e62c1a1bec1f900d608b4066806f01160a3401489cb00e64e1422982a7033e022c0fc815d0282033400b82bf069305740a0814303ae008c1a4810f05b213ac36c826f07ca2bac1be422d88d6022c15793eb045a03ac20b80ef0252053c039806f002e1adc3a58751011a16e4bba868e845b11ac039808b03f20574a64813d045a013c20585f1063e0c6c17083af055d08b623581f9011653240ae814303be01cc0378017045a067ca64955902ba050c1e484a790f20c6a116d559045a067c2f88967064e0f265c18d1d19560d1c1e4446ba70a01cc04581f9094e057423581df0286050420585f1021e0abc9f58a58894f01bc0fc80eb08a511ae045819f08d50f961f28d1888d7022c0fc815d028255640a1801700e64e141578449a7d6319c5ee88cd17060d341e443e589ee201a1e4cb83187203cc69d8caa86a30ccc38394d481f3335c683859501f10d2642a8a3f01e65e1c542883e861b2fec5828d1b01e634746558cd91a2e3314685953b0f261a741e486f50e7a1a5caa942c580e659742f680732bba5974b6985f70bf224e4279429398d612fa0e3c4c710cd038604685870e3d033e7548349067e329204ccac1161a190c585408b811602642af88e0813303acaf3824d120a022c0ac807300de01ac00b8099019e0a4c153822101c22364a5e827d05890386045829303f209340a987990ab201cc2af80990ea216ec070806f00d6033c0ac9773116e19343b78b97038e43e46414293849a022c039855f013201bc035890502b224240e9c31f15e50386320824d011605640a9806f00d607e4067875101c20a9c1108799077e237413e81c78c9a2e5c18d40e1849a022c037806b00e6)) (q (ReplayFast.packedGroup 6 0x27c4d682fb2cd240ca21ed5e721ae105c8a0806b221e096c0cf913d0e3a177c35982b9085f4fac5d94417882e4e2c86b4417882e01ac30c86c7147a0aca20bd5692242185c01d91312b8e448c1fd912908ea12941fe882f27324e747f78eb521c63a8c87443fb8cee2022076c03d01d90b9e887820f85ce002a0bbc1bb041e1d8c0bb43f58c32567432e43f383b24db421743cfa482430414091ce872f294463243938b5e158a1bdc1d903a206ca19cd3d90ff632c2031d4b1157e018c36743358d0e182424b42db8f3a0aa446e4229a8be0cd2022c22918ba01fc02280b50543093420b4229825e08a214acd552eca49ea139c1ab2a2909c611f93e928fe1db419c423f85720abc35382a4845f093411740a5814a308a0f0cc91002e2a1a0dac0351e95031630c8f3b133a1972059c7830eda1dec35f89ae815b07c403581bf2a562fca053c397047e0fcc1c9839f1899021e2b0819f1376195432c81f10ac253243df806b037e15843b881f100da01c44e595d911aa1be413982b2808f07c4023808702ba011c05980ad010e077c0f894c902e201ac3df897f2d66029c1bf82a503860782053c047010e25fc05383b12d6602b403581bf057209c432b40a780d606fc4b880a72a3902ce056808707664e2c18f40ad808e067a053c03d015a5992044cc0d14fa130c6084087824e011c0b883cf03e201ac0df80a700360f94043827d0dfe52f40e1872e810f0f3c0b88417011207c40238127014e01fc9b389a900d606fc00d83e5010e04bc4bf89eb2c921b540e1872a810f07c41e78171024e029c0448083010e18b2053c06b037e08ba044c12f024e011c0b8806b037e06b411080a7011202cc0d581ad025a04bc0938171079e07c41eb82da816701ac15a40a7825a049c0238171079e07c403581bf04fa224c03283d7015e24fca5e94112a3902263ca808911720dea044c2952821011e0ac80890ab2157c2b0817103e201ac05980c5014e06d402384bb0b6a0ec43b18b292a3614d44f482b8808f01ac06280472a36070c044855f036a07c406280470b6a1d1c03585610ab2029c231951b01660fd4150814110de11521fac06b037e17c449b42a1879e02242af81b503e2031402385b50e8e546c03585610ab2029c3b18a2d2efe0fd408784b503aa01ac37d82b4808f06d4044855f0b6a03142ac817103e20f3c2b0898b0bf252c413e806b0abe022405381bf0e8e1d8c2ad846507f6043c25883b32a4a011c18f41b580d607c42b0855f0ab2022406280a702e20f3c0d98841036a13dc1d8843d054252c44c5827d2c410a8603586f703e213dc2ac8561037e138c37b842f096e35c4150443daa8210f4274952f054513a6b2488c10eea4f3c25b443d879e568c4c540a782e20f3c27580a709ee13a4a1387471332526c2fc898b1459029e27583cf014e16d42ba837f27420a8c4c586ef0bee5aa421742a3896e0a8c25c40c5811215642b081f100d6031421e84eb02e206cc27b86f709d210ac3a38999145a526a21ec0c5087a077c2ac84eb0112157c0358171079e07c4053837f0efa0a6406d443d8ab202241e781f11cae259a062c0890abe01ac2b0817103e218cc1fd8893027a140472e83b1076603142da87470ec64ea472b843c818b0ec404780c48c6702240358171079e07c40ef867f0c6606ca33fc0890abe16d426387628a0306d433f87630b6902ce0358725035e06fc05982b8811301ac04483b1057201ac0df86850d0e11c63af84118f2a1b1c39440b38e461402044c56100d607c40448171036202cc1e784c8811305c41e78127025a24cc1eb84710ac215640968171079e24cc09383d700d606fc0578089025e07c4a8e84110ed2243413e9461040111c60a881f10efa53b2044c1a9035a5dd4044868304ee11c443285ef0f851d2e9e580da8e43096412d914c8e3f27dc4fc46fb8df21bec3b983cf0ab2157c2b084970b7e4e342da81f113161c7caeb85590df601ac2af86f9092e0f3c3b985bf03e215849c6898b0e3e1e540d786ff0766284c21e471f8cf228b4a338ba883b7075c0ed89428e233c2c8bf470780660a0476243dba30645f401a918b22fe451c8c0860f07b51a8617d848a865f08444bb832f11ea00b2139c4190d4209ca369c3271a391a3636696548ce71e441a787208c9750446668a348c93077c319c03d120118ae5488cfd1a16130c0624607a86a16f22cacb9d2bc110d624894b4868305ac51c834f0e6109be0e894b884d721fc5ee407b8046004c137886080af0ae415993eb159d002eaf39179001600ec019925b1d3e41a2005c05720d200f4af3917924c6002c936807b23b2095c03586110206498474f925b086a11d4acc826a80af579c8bc800b24da01ec8ec82570c52184479480570c9222843f0856905020a1490392510cf226d4a33924d0b2a105c87d40578d66493402b860724c219dc1a0925b0c3e1244346434180f64764005926d0c52579c8bc82570c22498c62284832a9a20bc418828110061e9c90394190d060d04b204607801649b4931924d2bce45e402b82ff21f601ec8ec825705ca3ca423c860724b618acaa64607801649b492695e722f2015c17f90fb00f6476412b82e51e52187c30385690c570a049038679136a519c20b4607a4c601ec8ec87d727323fbc76b925e80af493403d91d90016) (q (ReplayFast.packedGroup 6 0x20844118263101602fc4518d7f27ea1bcc12e823d2aae320466780f719660d1409c832b0f560aecb68405383d603f402986a919e903f61e283cb1865014e26281eb28861dac3c3975f0006014c3548c3280a71ce40b281eb01861a640298389141e0e8407b8ce7194a098c2c88cee80a707ac029941f19ed014e34c80c30e7205940f5855d03fa014c3e588210316231408b8ce704c6532467785911949014e34c80c30e7202fc44087ab0fa64fd446394ab0ae21bcc37a8eb500a603f4424813a8d7f07fc0358d1f160a346c0928c7f0d5b345c52e8bfa8d530e84a0f463180d62a745568c7f154a1ce43188aa304c62a42318c06b15522a0434c83cb155a5d7c555878903fe299400186f30fa6208454894eb01432314545409993c6026404d8b010c6205d204ec0a1013a0bda33fc4531996461a32ec7dd112e1a3232cc60f1889195eb2783fd0c1e462a161c2c321b112e605784b8844714a451d8023044513f69bb82af047e2d9cb73442f81f62c3a1c1c42f0706145427e934e8cab142435489ad0a264d62319c60f18a918c63218a948bd71d342838d9487d30fa42f546098bf2339412840898ffe005c04444f7804a13da2fec24d0fe51006289840083b707640ed4157849a055a2d9c1fb10bd0dce3bc837286e31da41b8459780c22c622b4c67928cd156e00988568a6b08445bb4501969e0f0227bc01b11ad085610a8bde86e71b641b944e9849a2cfa271c5fd12d50dc63ba8370896b210c785438b817a07c41c543ef809a4df21d5c97516a10c2653082f7061229a2148c1eb0efe1e2c59d8b810ffa2e1c63f8b84850f19e4abc8b4c834b1a3c227806b034a330c3478d0917ee2a3c1c086c7055230dca7180c304be0a1c1da8b0315860fbca74428796fe2fdc63093850432458c14391590fde096405f8290834b2dfc3478bf7151e0e041d783b118c22c0c56181eb07561fd415487bd034a30da235c46b231505fe1da817e885b14ec29c8639085911ee5218c14884f07c43f64425870206e448b40ff81fe42a2200c47b080100ae2fb85ed0d1600ac35684b70c6217f42fb85ed13550ad65fe91a6847308e48dc860f234108e6308861725fd07965898a16805700ac356939f03be07440ec84b7084a08e45f081e50569102e541809b15c90ad6264803f0ac6057205cc95f063d00ae2f68be10d5a08e425b842708164e7c06981e5274200ac05c85fd12be18e431e93870bda05b425a879f056912d60ea831b063e0d9c07585ca82db1e6c49540b98bda2f843568239096e109c205802b273e034c05c81d1084a18e40f285fd0bee31fc25085b30d161e6c0ea8a4712be0c6c1b3831e80571ab411c939f2742074401585dd27d60ad2015cbe10d5a08e425b939f01a602e49d0816d03be07440ec84250c7218c431e81e50c4a17f42fb85ed0a8212d427186b30f3624ac2398c7f03fe2dc40ac8a05099203ac01788e7005643e445b848b160e25bc1a38c4a805700ac41f8d55120e268c4ea834c8057122c01584e913462344389894919021ff464344e989162fb4535871b16b61ff45ab44e38d5a08e4a4840b9a97e00f40ff80b8896b1ab411c93a1056617e42f686ad274212dc5f08239084a4e7c0ec81d103be17dc31e85fd140a056431c81e50f36176c49585b318fe291c1ac84c901d62b540178a7105ba2f0c6a244b1923a127c3e2416d8d5a17dc341816c88c708c45278597156a35ac2628dac885f0e0c5dd4417807a08360778102801310bc89082ed2262002410642ed85da017c891842f08c50bb600482ed224612d423142ed8012005c271841705da448220bc6b32bce435c20b914113ba12c487144e389d2138c89044e988e652d2271c01707ee118c89184e3206612ee01e968488c7579c86b91210076105c8a08611002e1acc31384bb2b5a241c45087e10ad200242398a6f08c6027c81944bb882e4504af384bb21ad138e241913088c7002443942e780ba01d2106c06b0d1e105c8a095e721ae118c106912909760b9a231d5e721ae11ccb27882f273a4e6401e84992252118cb429122896301a4af3800900ea435c01e90332262105c2589140896b010c03a44b1896a12c425dc25b221d12d6140807721d112c6308822d0fbe20dc62291210962124430f8211122a19dc34986c916ed083622384b121c6111c81995e721ae105c8a0825700122cec14090e90cf2519c25a807500be23f41069122896b579c86b9033082e450412b800916760a04874844708e60044009804300aa44845c089dd094a1acc79d842d224512c689480092bce435c02e8ab700ea1f34009803d2246564c81984a521d20a045fc42e7abce435c217912108e656acaa695e721ae12648198281050a43a4889941b06c60b9a231c4a51fde3ad487190e92796564a217d749001300248908437224610fc89e913100d6579c86b84172282443c0cf825b0e3a015c53b842f055e546c5cd84a5098644a45ca8bb3091e5ef221ed5ad0d66015a004c06b082e4504af390d70c22443c12d843d087244c489180092b5a1acc1e682b305720f84a8d94430f91002621e8439224644c403584172282579c86b86111132227c9cc8837188a00248199129007a040a21ed5e721ae105c8a083f700d6443c12d913d033e1c745a28a77087a227c45088370fc2593c2e0946d08e6) (ReplayFast.packedGroup 6 0x5345c1896502c600ac24a878107262c02015c02b2b0a35c20b5c5cb14a6117a0b1c9652796036c31a8b00829b056415a89d50142046603595e7029a10e40d2811902d620bc9cc816323ca4a447858fef094614a494d416babce069437786d507ee14b46224163abce06940a6843902d6053415982af2bce069408c86ef0de605640a9815b0aba113c143821d04aa1d3c0b190e0843b43548e785171a81069610e92a482331bcc0a695e70dde1b5401a860f07fa20c43d388390fc21edc417939908720fdc0d282af05661acc0a9815b089e0a1c08c87210c4e2fb4322411982b2579c37786d50de60b0c08c825708de0f6c25185299252144e26385ca8233451c8e88079050202a48008119181111be12b8710834b0534af3843902d7546c379854102b215842ae855702d6350426082a914720d041618517117a2a6a0a6d5e70dde1b541fb86f301d64f2c0ac815b0b9a0b0c28981a5029a11bc4438d02829b4a94a8d957b04c605341ed855329ca174436082570c9e437467e41a5834a0aba289d5e70b9a4a949e586ef0daa00d437991e50cae20bc9cc851325223c2c7f784a32af64a6a289d5e702b20b0c1fb86f308de14a46a48cfc88df0564af386ef0daa1bccaee95850dea17dc015817908de144c0c28d5d1621173637985cc8deb5774ac285f7005650bc25985ca8b9b06942e697188de711ccaf388a7056a1bbc36a86f30906087236ac6d50e890ad64fc871f0569087610e825504b647da10ec21d229d1b5636a825504b64152379d2a509061d12377c7a9010301fc04085ca8dab412412c9034849b09344ce46d1849a2732197c24d065d031612680c482db09340b646cf849a23aa365c24d0ef9192612686488c970934325437d849a0df213cc24d04f1080612682008d7f093444e43c3849a0f0a356c24d11d11aa612689b2834309340d044f3849a13ca351c24d13111a661268b968a4b09342924673849a2ae2335c24d12010dc612683708ca30934559464f849a2652321c24d12ed18d61268a00833309340cc4631849a28d2316c24d13951876126898a8b97093448245c9849a25522ddc24d12f5167e12689868b2309344874065849a01922b8c24d125515be126891e816309340584527849a1bba291c24d0c69147612686ca89c3093432744d9849a1a8a26bc24d0cd5134e126862c8993093430e44c5849a172a20fc24d0b75104e12685228823093426c440f849a135a1eec24d09a50f2e12684c8878b09344084387849a104a02dc24d00b5077612681dc83ab09340ea4123849a048a1c2c29f2e8d0dae126896886bb093449d938522c90d163cd85ad29450cae12689788593017cb1141398a2604e215dc3010011046e08d8221057509f601f9382823709f437f811b0f3228c4404876e8237046c02383b884fb093413e86ff059207ec11095270ede52f415489cc8593093437f83490f2a339403581bf0e52187432842a3870a0a8a15dc6ff00d6104415c42a385ee022e1c3808a8527157c2da41e38ee6078a131d363002e397211ec24d0efa272a0f6c24d03e223fa0edc1410b9d072e12685c88317010c7684163ad02480a09dd51b0d060a8a09cc511001103f617d95aa81ef01ac56140df849a0a5c1b582af07be0f840ed8afe80a701ac0fe975f00a653942c985ad014203dc07e8cf91b362ab46c7879101bd03f60fe805329ca16b4a5b8d1701ee02840fe805329ca164ca5b81ff00d6245c07e8cd903d6507a07ec73912a62a2a07bc053296e07fc58240a180a652dc0ff8b0500a60aa40fe94e50b5a164ca5b975f00d6347c61c8a911a3a345c5fd81eb0f1205941d4809b2f3a13843e58d5510262214a748cc480a707fc02994eb160a54e42d680a11a3e1ab468d4053814207fc0298b2115fa13140f78b05162a0d7463f8593163a2c9439c8afd122e5382029c0a100a633e46cc8793098a347c6b0835d18fe164c6c780df82ca236c60c405380a6037c4628cf481bf028402988c501be29745f740df80a6028407e84c5027631fc4628cf080a702840f5805300d606fcbaf81fd000620944148821104621c440587cf114603dc07e84c50276546c63f93a10d62103c68b8cf11b1a11741ae855d2f12107c1e283a10b2635fc06f86f3047a32044af94c919660d1409c832b0f56149c3688e670202058c164413b80d6356409285ad06b903f66c585ad06ba346a07bc823114620a440f975f00d605942cf94ab088e4e8450f878901ee33d41d0948881ef167c0f584c50d52339a050c1ff00d6299455680fd154a04eca758a8b16fa03dc050413b80d62a42050c06b155a028453240fd80d62aa42d68c7f06ba0492050c06b014103de2cf87391046228c149405383fe01ac0298a65155a2aa431884a3024a53ac1ae8a8b16fa164c2d681ed283e2a92029d75f03fe000c23986bf29d60d74a2185930b5a1e1c07e805316462c8457e8adf164a2c7426281ef0d321ce458a826316361bcc56287d3069e2792029c0fd28861dac3c3975f000607ac0298cf91b3230fc6cd8d8f098a04eca4b83dd0712283c1a280f7196d04ee6b082631b0e1bcc0b288db0d32030c0f588291042207c0e580bf0fa64fd439e88d30ade2e9c28e86430ce5014e0f580fd28861da43b587872ebe000c0298d8b19e230ec6c684c5118a030c34c8d59104a))))) (q (q (q (ReplayFast.packedGroup 6 0x6b40c08677285e005c26886910c42182c07495a31cae06fc2b085570b9601c438584c70b2e045405783210946028c1678b59051e0bb46ab832d264212d48fd41618cee005c26880e92b4606fc2228161035a069c2ee85b500e223e40ae846513c10586a5b85be82af19dc36087690af60ca459b84bd0872181c2da4151923618c209bd5392c2217542a782770779028e45380a2823309e4af040e39a662c242d28d1881671b1c3ca82c5016503560cc83bc81671b1c377819e812719dc081849913cd020e01f807480ab06a40ab40038a42000c04980d50d3e184c2f980350ba614bc2b9854d0cee015424a869b01061a7430c880d0166288c32986c5081e106202ac6130ba615cc33b80e900a90356049843f000614842e285f3082a03542398491093615cc34d8f790a0e5aac42540d5882a187c29084d10ae60354071870d0e2a1a74363865e81c717142a28875273a301cada820a81ab143cb0186aa8127035434f809301c6148430985d281c7000c2f94093812615ca06ac0930006148430f85f30ae60354ab2869a81ab170c23f8f791096223c3e186ab0a2a5f02049c0030a4217cc04984350d3d024e1fd80558d3a19dc041869b092a1a4472b86210c02015428b84ff0d56326c2a64055806a01542268093106a1702049c5c510d221ec771854d044656f420a4083806a170c35d84870a22024c41c88350e9a1f8444786890b56061435595e501061802049c5c30d76121c28885a880ab58b43d2882c8093062424381b4808b15443cb8826800701ac00180490a420154049868f08e6127c105869b0ae61444603939d105e21f49e18601008a1aaa049c68f093a1a7a02ad51300073a7c00194770c01000e34f86c70d3a012410585210076000c02a8573180e213c3f080838afa180a02ac0172b721264b0880ba80071a7c024820b002e14840018a7d04fe1a2435a869b0a222a9a001c69f0d8e1a74364804904161acc04980030382072407187b9017e0154301825b0076148434e860d0eca0c0438b816f1eb618a42268605118e01a41298c4280ab1b1c34e8093000607243b082a900aa533c0b0827f04b62d0a02ac5c719d2105c9d040498126148400181c90ec201aca7e80830092035402a86b30d3e1b1cb2182a90c261a7430294770c52180401d825702de29d40b08b7880ab1484049806b01aa0464041867928ce105c02a411980061d942e381c103921d8455093ed1ae50356a7e806b0126000c3b285c70b8607040e4876102321a3c24c93a101aa2a7c9f68d6c82331acc035808300921a7c36396430c261a7430294770c52180401d825702de180a06ad7950e8e01ac35e97012a2902ae3b98373066d00be038806d0d5e23e2015c3870635004600881ff0d1d00463cd961102da01bc2ae85530abe07fc0f886c11cae568c13c802b0bde004415487f9035e1d24270870b297601ac3a585b2802300ac2f781ff2c2207c40b686c104f201bc2a9879b0ce6157c2ae82c1296a054415781190156050406a802f0022006c00e81f910c10356035862a81570abc015961100de154c3cd86c103fe568c72b87770abe1c2c1d680ab27fa172c15781ff00de01ac2af855d296a154c06a81970cc20ecc09b419782a201bc2ae81f12c4606c208cd61100de154c3cd86c10ce607fcad18e570eee157c2ae94b502a207c457085970bc2048c31a80ab02321c2a09bcd55128224d409b402bac2201bc2a9879b0d8219cc0ff95a31cae1ddc035855f0aba52d40a8857112961c2c01581d902e206749fc823f023301ac19883192f620bec1cb402b83fe395c037855f0aa6568c3cd85710e1607c444985970056046406a82ae82df1c5c808857c823307fcad18e5700de157c2a9879b0d8215c4385815103e2224c2cb802b2c2219cc0b6827900d6157416094b5005e18aa051c119056900ae0ff806f0abe1e6c360855d05820aa4051802a805f437445b862906420abc14689d511a22134af38243005e14b41b688030fae3ac42be800882db01bc2ae855303fe07c40d5861d0bda18e40b6806f0aba07fc0f8855302de17442d794b1032e0a0c34b41ab82de16bc0ff81f103ae1afc0f8806f0aba05bc2e885530b5e07fc0cb81d908be1a3a0cbc46f08520f740b893fe82df0544037855d0aa607fc0f8806b02a6017cac295dd0bee0fcc0d9803d0cd50546037816f032a4fe403581730326065c0ff855d0812054409785530abe07c415b813682df01bc0b781ab024e04b403581bf16be02bc0ff855d0812157c2a9812f035a4fe409b82ab038d0b0636383f4856f1afc00c416f80d601bc093812d16be0f5ca9c8777056d05860f78160815b24f40b780ac80df01ac43f82c080b307c403581bf03be0164069806e88df149c21543db87b630e2205c14303e212fc0f643db8d2e52dc61e4383adc6275a0b1c16307065cd40044393850222ea143c40b050d0bce4be839300120bcc005439385ea20aa143ca8318ae31a45498c62843b4394140902882c70e0c5dd800909f644ca0a6c931029a058c38b95c1241d058e8dd82812b8248ca0a6d1b905025704918402b80d64f2ca76815b07c6072c07581590abe154ca9c95650c9e00ac0d288f1029a2e945398b4116aa24c404d87f9158905364b18bc115ea0a0459d402baa7255942a9855f00d6072c9e5815302b2) (ReplayFast.packedGroup 6 0x1243d887d7105e1c1c11381a701ba0b8c17990ff1796062c21f9109033e051c2eb89d68093442caf390c7050201e402e9395273a06d487f8959009204e487e41b58922062c88291032b5e440209cc28100f204e4a0181b505c60bcc0c083bf07820d641b383e104d20a340d5421dabce431c14080790c225d2c24a90ff220a440c32c959b105e13e417182fb272a0604163940c82775d2c87f95e7218e002437090fd01be439434795a305021a54a5d8181051a0aa409d41bd8a8244348638009033e0ab438a80df037a303a108d1052ad2579c108910b00120ab416082b6842311dc24282ce820711cc2418475205203b488140fd8c3244340048621218e187c87f85ef0c1617b407e82c32976165c570807728620a3414b910121ca189c08186b30d0e4414a8d82d32c9e20bc41893950f4e191438a91090b961bbc4e090290726440a081c11b00d60ae40fd8123020609fc14090fd205200f4b38410380d6278ca1585f5220903f630c805780ae441203bd5e7218e062c87f807721ca093c651828d26ee18f4570806900d6084488282d301fa10e403885cf04a60ae4364813b2052040c05d8a190d0e0ce209dd64f105e4e5414082692b360d6418e83bd21f903f6af390c700ee4394651806b00c612ec443902905022ffa02bd10d00ae439409d90ff2bce431c01d82d32c9e55344178835050209fc9ce887b205243f4077803d02061984881910b1d6a128c252910101fa087421c90d92212286428c854681fb017cbd5842b21b2221caa78c2c80af04ec87f95e7218e441416980fd220a251c02b80df21b2579c863813b21fe44141698569128e593c41887a7221a0cec176822480af15a403586190d8e172cb9d8056844b172c884413babce431cab4910d0c22187c021822d2e9210dc21f82f52736442488090c7220a126c24e8491221640a4881800f05020a14252822521ca43f4171813b06225ef457543119ab6141c004422dae92579c8639569221a184417a822d1d3e40a217ac437220210fc03595e7218e55a48868611220a1f643d3843c843b44348639105007618a4169964f2a9a1e84417939910060bb4884843922023fbcae49103051a105c341821c85db1c5400442d388ea120c167d103082e40a2156c2fb063e0ab2163c359077d0b0623c84d122050ade3309028855b1504886819f2add07a60f485be831f169c0c788c4852318f4034856e84534f64218863904510a0e157878508722cc213bc6cb012107360e6854884eb1c648a84257aeb64aea03fc03f01de3afcb38807f054106de8eb8257249505be12c915482db2fec04d8a9082972e245c68a6f15822c0414840e580ba18240fd80e528a62f6c18d829d0c850406072825328620aa479d40e580ba0564080816d04ea0a740ac805d020205b413a814b01c905b602e8159029e01ac0df85cf04ed040602e803f00ea05640a781fb00d606fc080812f02da173c0178767171e01fc1d881b68203053c02e816f02020d44125410180ba00fc0ac81fb00d606fc080829d0c59040601f8023026a07ec0a7815902de0a0c189805d0c1201ac0df80d105421394276853701920b8c20886cb0d9e0a3414f83e1055a1dcc0f38631064204044eb8889056e0aee91f90bf0502473215bc4f5155e2c7c04d90770e32364a080d359269a499c99a923913f61b3408082c70fd622ea156c0d129aa07540b489c4850707ec1f1876b29aa514c18b416f80ba00fc0ac814f03f601ac0df810701e209f412383110d9e1b2c208860904420f8c227876b0ed2163c27680c90a7607cc15989d7051a4d648e2933525b642dc91c966b0dc1039602e803f00d6165c14e85ed0bf218ec12583d1285205bc367807f01ca09e412385d884f304bc4d484e281cb07ec03581bf01ca09de0d685d881cb16e412380e5034509d601f806b037e0a84272835a84a707eca6442518e2a00dc18588ed1d661f742f288972b19090e27d8f0e84475e24159421380d606fc0a1940f02ba017c9e587ba840b1ca448d86ff0409082e0aa823c83ff35546558c65198a0af400541f98a4a158a0f4d3750b71072600b81bf03c6249a0e3d4a30ac500ae0158bda83830bfc15d41a78c265ce20cbc1970826008c0d38642835707a49f241a7853209d20ccc84707a5065e14d96d88007000c333418983e21b2c109416f81e215aa0b6c12d03d9058615681610236239459c833d16690196032825082c32ccc5e682ad0686046c5e44157828207b209bd2b923120bd49244119935a142432a81392275045616983c081d31b0433b869109a203a431081150232111409b84b30836111402f97bd033e005c07681bf00e2124c26982a102ae1e741ef8a5b06d60c9c50b809d02f20f1c85b415787820b342538a17013a280c83b4137802e134433b80e90232111402f81152b4606fc234846d0862004c0a181370b0214c42704137a9de163208cc115002e03b436084390b2a04640b98137097a07440ac81b2826f005c36080ed0872165408c8173022a131c26941198cee04644e0851282331b0421c85950cee005c08a8119145a03b426886910c4203a4ad18bd508ca546c9f280a3087206fc2ab815900e209dc5d683bf1686051453088f312ca2e8208cca2d0f365e9c09b8468822b05842ae85bf02ae138436081610872069c08c85752c22)) (q (ReplayFast.packedGroup 6 0x31c400b81f729fa1bdc05d80b30cc20ec424595a318a24f9412f80a3124609d449043298d8e0aa49c28b590d660784638809f002e568c1948c5107625efca5d86d48653187c48a8e6105520e0461486b303c231c404f825f07e23234ba59682864703a463340c3888e1acc0f08c71013e030c0f794c30b3631446468c6701d2575a18ec99f0b42285a189c2eb20710c463a385b8819f20fc17981c12e46033a17ac1bd0e4d00ee17a803b0066423a17acb1723410bb6367895e811b02bc016808d273d0b9e0738c6e85b31e5416242d387320f0404c4137886e5612018ca2b207e00c486540e781ce04da167c06b146d02360468122858f2dac6a0413f827e35c472e42c397ae2f42160cca30c6e12f215bc06b0bb105b6582806b02d9093e25b84b9020e1b7205ec06b2aa10266af380432ad25d2421f843701323a7c30f974b27be093c037806b017a01b40aa814f07160b0415b89d90ad208f215bc2b7211240f4835908704b609ea160c0bd1b5e515442e83ee856f1a04160809b164e2b1c2a184cd056e5052160ca7505822aba127c06f00d6093c0368b430583133415bca570c95093e127806f017a01b415b847b25b50ade4eb83831b5e5154380894f286d093e036838a832713d426e4099a80255a4ba4843f063e02620bed569033d05c6496807281734b4c8ca825b24e50266496819f0d4101ce094810716b9016e32e88ec801b2004401832304b24e9c0068072808302f40fd8099008202e401e801b00b6064c47c40b9ac460266020817112e1010622793f90442010404c866515de4b7204cc1fb07c61dac9fc8221049d010603593cb0442113c15b81fb07c61dac9fc80bd072202641e5805b008202e204cc06b279652fc33281cd02fa04c41dd85b92d0a4b5c5ee90b701324d5a15bd3f9056e31b457283a9179d0ade69983a71611093e5ee8143042614f20b8c1fb07c61dac096824f024e04bc03582b705b205c41e542b78442113c33281fb07c61dac096824f025e35549fc936b075604b403580752d0a017496b8bdd23fe024c12c935a855b0c0438b968e85374cfc9a2851b2631093e1739386845b0504b3041db80da01c446441698992519c3658e0105360dd409140ed8d8e5c72073c1bd1b9102967c1831b0915024e073805d0126029403581bf05720acc14e80ed20ea00f40a4834b03f60504208862c81db029494180ed2bce461cb2788390f6e20bc9ca809300d60acc14680e70092484c01d828104d21f6cacd8359071a060417183bf24ed039e049806b049e4a8407395e7230e0ae4159836127d61f24abb8abe8127039c15680e702d241d401e80930d66029494180ed049e4accb2789dd105e47849ce822d0292111431e945f13da0d2c364833882d31acc052928301da093c95980e71bae461c4ee91e10092484c140816910fe2ffa0b4c0a5250603b40738dd7230e093c95986b313ba478402492130502566c36486c10696111431e87fb0895029607382ad014a01ac0df80e702d252fc017963882d341d402180e72712029403581bf086e01bc94681db00ba564c9098169005e0a0424d847b2561076e12792b30c220b0415b86b300d64a848f083610c461cc444c849127322af2052c01b05864a3415b887f05824a840b481db014a4a5c2528c10814b118424780a52561076e00d8169049e0adca00918705864a3443f82c1254212440ed929706c212945cc41db893a01244924169849e50048c382b710fe4a84160806b0e620d8404481692b4652ea0b4d401230e06fc0738297053a484c140869120ea05a40ed97be8583039c15b82c10d4a0b0c25e93df04dd0b0e0738ed685833b5c6b842b781ce010c9c480e700d601bc95082c11326375c8c384c1093a0ada160c4372a361a5a15bd075050255dc90942ad9bae461a076c3f700d64a8423985e9090603b483a424f849e55a4941429f81d621da127d2a101ce1b1cb9d928d2bce461c30b803b00d60ae40a382b327d64784a8d84c108e60ff441793991fde061c94b422da52e128c9d08eb529fa484a113c133036508968698c1b2399044608896b0843b07541b384128423101c2f69584841f0c3cb3641bd8602083a0dac48b0e2a11ac4b041a785f60c7c1e4848a82771d8c29887e88273244c1f341038ce6103c4fe40a5814a305207eca290b1503e607c933d09ea4d2206ec6c70da101f61df96770e8e323ca0e40778ab2509a02bc9b50b95003eaf3800f00ae01dc00790d90c32186c363973b21fe565c9e6910121ca440c4e8910480ef003c86c95e7218e11cc06e86192ad21b1cb9d90ff2202185c01d910507fa20bc9cc8fef07f6440a007c14700ee11cc0074077a20a579c863804921ca01dc8148281028e03f4035807d031610e487f9109020606f207ecbf7296a0b4c87f407dabce431c02490e500ee40a41408147221a184402e806b00fa229c87f81030cb2566c417883905f64e543db87e1027604e4885407d80ee40a40a395e72212111410881bc80ef012487295e7218e00f420b9105220603f403b807d0ce24404252875d2b0e43fa0a3c06b0f7e1b1ca5e93d70eb60a7c52b845481bb579c02bc2c300ad003eaf390c7009243940079029093a105c87f9105220601dc03e8671100a4402024c06b01be0a5c39d400fabce003c00490c7221a1844140821d2216) (q (ReplayFast.packedGroup 6 0x4f2cac9815b01d6176c072856302ce4e84a8d8b67012a19dc69e83390d0e03820b3d7ab038a07e41b485ba81cb176c1e18562814b00041a440a191a222dc12d836c80af0f843fc81af08260b7c36085f12d8d00c61758303218900ae04d86d48003579c0358159000210e421f84430aba00ac159828d2a3600c402b81030f9223c48fc934b254e46ec98d93010fca51b202bc00100d600ac159806d00e2157421f81d3037e054c0ad81592bce0a742e581ed0d1e3cec0ed967109ca0efca188abb065e0c6a018c001087201ac01582b32a36155c03680710aba1584221843f03a60f840df815b02b2579c0188057014236cc47881a5014a122c14e83b501ca172c347832f2ce203162728aba81432ed429688f1034a26941c2829d15ee0dac0b34057812e1f244d28517174100c60078031012e1f2438b912e8063003c5e9816e8057000422195e7087e14b42ab806d00e215742b081d300ae0f8403581bf02a6056c0ac86b305521b0405084730056092ca5d81ab06a217e4312836709d60b6c2b284e5018a0df426b82e303822d0c04b81cb0062003c38b817f21a9072e2968009079e268c15381ca838314b40e080090396079c12d928915ee4aba0f3d31515ee4d520e5d1c315ee46a20e0c52d0062003c0e090d52196433c38b86ea8383096c0bfc8b7050105be866825b225d00c60b7803082cf4cfc8d9825b253d00c601881672502468c153930682df145c57b8c151b26161438b918514be41ca062c459156d00ae05086870d0a11cc22195e7087e14b42ae8561087201ac0df815302b2281406282b501e630bc41781030a2e00ac1ed414b819205e2015c51700560d341858c151b2645fc8a391590dbe082413083e88207095c12f825b02dd03ce00780f304b6096486140f3a1aa0954870402b89aa145c07a802b1905031603581bf02a602843428687140a01b4038855d0ac2110c21f843902b2579c06286870d0a01ac0df8d710932125422c842702061f0427840c582b201ac055838706ca172cb508bdb11cd02ae18d8b59051e0532050c0710aba1584035815302b6056433584430872579cad180e9297612dc0518731012e23c44988b59076a0c22000c0a10d8e0aa40e983e12bce00042af820500fb0b141444001843e028436086c70552074c1f081592bce01f40558563018a55645c380a313aa00044ff40c583a60f8405082a90d8e1b0403e80ab0ac6087c03581cb037e054c0a589028157087c03581cb01d6054c0ad81590aa60044a72864f01562754361407d970603cc0e983e101420aa436380c50ac6087c360806b039603ac0df815302b2579c0a58cb1014605e406e83b1075e01f4064414b85520f8402e81ab049652ec52d8675130217b4ad193ff133621b2079c1d307c2028415486c7018a158c0a9815900d6579c07995a32976028a079c6c1055203ac1f081bf0d0a1a1c5b4897301e6253429f821b01b903ce1d8831081bb131418d81fe818b054c0ad95e729ca02ac0d28053014502ae02e81ab049652ec4c089572b45028603582b303a6015c0558553043e00442af80c5051a072c9e580eb07c2056c0ac95e70bb6289434794270b5a125406e817f0b960a7405089d50295028605080f306264d2a06ec0dd014223c463240dd91a222dc1b681c1147d02ae0e980c500ae054c0ad815900d6037415980eb07c202ac1d882250ede193448d88e703ce29e41bf4225844a319a02bc67928ce015a112c68f2bce23c45ff8b87017a0864a5093a1077612548c48225239502ae15995e718ce23c405e951b01b21ac41db8d3d015607520a6c00900160ba417940dd80d60acc0e981cb279603ac1f081592bce0c6c06e83af144a1a3c170876f1c020c8c4f1830d060e12549d09551029a34c2186c0eb0c3e010c5e5830d10c10c8e5ff806b2796380434782b303960564af383cf06461a4c24a830686470a349d09551062742ac8dc912f24624fbc996430780d603ac51282e10d1e0acc0e584a10cee071c4818709070a0a740ea88e30b95074e0ac806b2bce4fe422783cd03a50a06873903105023052153c25b1d760fb2145c5770a561382144c0a3170d0a0e00b81bf135509d641e81bd0626412a12fc9f5239d063e03581bf03b601c4317837e82cf140c21741659716025e5a28bb3012e1e7c0b38b4b05522edc1538a771772063c5ca949f159254e452e8164831f025c0b38b4b05522b2a0b3c25f17664f8ca5b8bb682cb16b45d7409786922ecc04b8ac9177251c45ca8b7b002e29dc0f78b45073e5484b088bae812f2d145bd8bb9002e29dc04b81651729025e0f7867d1046228c3f8882910a21f3c04d8919073a063c2d3828b29c2059c9ed809711da1cdc39a830b09861f5cb8a939d08ae12320b2cbb328e22b245d2801714ee09d41a2887f175e2ee42a981651756520c44587d12f3a2d1213ac59917660d145d7425f80d629da0fbd5a327c907869a2825b0125060e9488715252504ee0c181b9046e0bda061c1b9060d027e35981e118e2027c36086c903ee316c0f78c950cfa0e7c3c688232a421fc4646828904ba09d41418c2904be030c62884b713321d8c09d84ea85071acc0f08c71013e07dc62d8c95073e1e3413a86c72742546c63380e90506122c21c892c84eb31f45b989c883ef113c19183290d8e0aa4614938516b2) (ReplayFast.packedGroup 6 0x334404d8087023632ac5d0809b010e5e4c6328087008e5e4c08d822103f6086419f82bd06b9026e58f975f1b2a5d7c0c78aa7182a07ac04d877f1a3206546ad418f9b22063c0d08cf4815b000405641a180d623ba0cac1fb0442046c1598b6701b20edc0388950831f53ac68d418d89b642f2008c1f1000200440dc81b109364e320c4c001048d05fe00083ee82e71574037416b99fa05a66a0816929d633820b4c06b07aa3504a5b82b882cf4e84157416183e20f14237845f0246125424c959080c3092c03082c082b7133c5ee4153800221da0a8c5ef0bfe19dc52a414d94f62cb209ec5fb0ac201b4038811b037e1efc32d96b312fe21841528a8d027a07444dd847d0442008c2e780f1031e0efa043c001010d04be1468029047a0a92096c00100d60a7a093c25b02c904762aa819e8223067c24540fd983e01ac60094eb057103e639382f52ce503d6013844481e722dc1b6972921b900c601882f281cb11cc05d801880630534180803081c31a4c06ed3a10d2d033e18e81e4818b009c9f540c181f22db205cc0b9063e0ed405c831f076609bc0f8806b29920abc15c86a701821b2434c40c1863602e6038942481572fc40b2405794122caa000c0c1017202ac093812d029e07c40ca812307ae01ac0d481ad025e57a400882b3055e20241d88057019e511406293df1372187cb01818d016a265c081817900020b0c47b84ad0432114cb1840cf832a06a40d6812f03e21bf413c8200818b049c09781f100d606fca2280010a3a1b3c0cf84a1003222bc081838e818302e40558127025a053c0f8819502460f5c03581bf035206b409795e9002217dc2f785ff0cee237c27682b3055e1a1402b96030032000442d824105cd02e60a78127025a19e40c440ab8172053c093812d025e07c403581bf019e0314bb980c102c20abc15c83d709de02ac09181a100360a440b989db2a3621945fb40cf829e049c096812f03e217f41eb8742817302e4062c14f00d606fc06780c5055d033e0a7806b037e0adc062c06d09dd02e605c80c18442053c093812d002207c403581bf00820adca3f83e30ac60f5c2778a250ed609c42c8801b02220a44a8240b9855e04b4bb9814f025e57a4093801103e201ac0df83d709de048c2fe81a1003605cc13882370522546c4328262816b01ac0df80fd28aa237a055c6a710c10036175800c814b1da40f140a384b633aa045c9c70115018e03580628027004c27b40a1886e084204bc06b037d0096012855a812b183cae9407dacee162a031c1d10c91014e2a0826a807306fc1f2402782b2009c05280012bce1acc221843f0072014c2b0855d0aae025c5d0806311a213ac055406380c6206c275831b057d018e29688b706da437438b8629054e0022029c039004e029400086c100ba1b24157829d00d606fc21f815b02a6157403885570b960dac0f684e514da2e8201cc0a52bce000401386c90d820abc03581bf088610fc0ad815300e201b42ab80530072069414e85cb03da076c1c489090171014e050836b053a040c0798517056900e6029802700e215742b08439014a0004af382af0f0a110c21f852d00d630541638cf316d6364c34286870f220d3c1cd800f02060ad401c83ff10721f1c03180c107ae03d426a811d2a7a5bd2031c06b037e172c11f81db1361014e013855700da01c42ae856102a6056c21c80a50002579c15787850d9201ac0df8443087e13240b48053058e018c03e829d0b9607b405a89d3018901f634386c90d820abc0df93870c7e218419a88fb05aa1362031c6c90d820dac207829d0669014e27086c90d8206fc05086e706d6103c4ac829d066a0d02013c001004e01ac56e4027abce009c000807d0206014c0bc80a5002e056407985150d921b0405182c50d0e1a14157815b012a1b5403180eb051a00a410f81c70952109406e82b512e6133445f8367036e459203ec0a502b6014c03e4095a79603ac01e94bf07962904430407d8d92176c5c34063814a1b240ad80530bb6009c4814053ae96009c052801702b203ac36486c100020abc14680292bce025402985ff0be20e1c2388b5306360afc06788d118c9014e052801701d60254ba5802702a6056c0ac86c90002579c03e806301c2014c2b182c50525014e05295e70002005c0ac815b02a6009cba580eb012a01f403186c90d820abc14680290abe004400b85bd0d0a1a1c4c180e5002213c402981a481cb32bc46840638d92005c157828d00521dcc33a891b0e924e1c0b4823f01ca154c0088063066a16f2072c5b90b6a12c41d98367057e033c2c1407d814a005c07580952e96009c0ac86c90d820004af3807d0aa6156465880e10e8e131418d82bf05de029c1dc8acd190501f6052801701d60254ba5802702b24f2c00082af2bce01f40088345297e028c37a83092a362594315407d804e029436495e700fa158a070c0a509c2009caf385530e0a125c14440958d921b0420784ed0516193a013c0a5002e03ac36486c100020abc14e85cb012a009c2078a2e804f029400b8001055e0a7404a816b0b96017403a86c10d9205445e581592bce03840088027059a0f041558294804f164c02e95e7286216ec2fc82f10afe284417d8399057e2b3401340e1af56158ca8281c50e0a50c204ac0a5002e0004157829d0b961b0402e86c902a2)))) (q (q (ReplayFast.packedGroup 6 0x246045849b22ea124430f800b0122141c10f9172812345b48ba916f00d645940058717006a190404a91710b12159c04d8d8c808f02cc8ba8109006a2894048903900d645940058717008e044c2458317035a06dc285815922e5044e03582e305ca0b0c0d683c129d65052023c08b22de042424a800b00d600d4320811d12ba50a48b884ff008e2f94118410980164594862831b0062306c28b80bf92ba320a059c00b0a22459401a87170b2601ac04d97611b2502a60cf806f1b250246035800b0c1a459438b808b010a126424f916d22ea1444574882f106a4e7444b8091015245c412187e305ca3b248ab40a9a2de45940058717006a190404ac06b2852088c08e8a1e812345d4005860d22ca1c5c32090c5063600c460d8243023a246c4c29170811700d43474085959600d68b78027006a02148ba8c2722d212048b997bd0a0a3502042c035010a309c8b44085802e45940458475090645b481c80850166198486283151836002a045c3f7006a005c0df864122ca1b2401391730e3a022c12c914500ba192c683844500de0d2c31e859700e2055c2df408b804e01bc5c94035a2ca00d48b7849b092245b40c5802722d635c459891732f7a129438e8d74806b022c81c916f0d0a1a1c23986b322ca45a401a865910621e9c0488259228a009c1cd91730e3a15b431294d52861024635985df0e2e002a045c49d0d0a1a1c00b81bf22ca024412c914501160522048c49d22d211cc24f917501222ba441887a70c1e12643428687002e06fc35980950c6656b4312914522d62adc045965c81231444005408b937a009c1a540798062319a03bc8f1225a4d248db933d00b7185402d407383f65762032c249167900ce346886b09bd00360199569087e003202ac109141a509a019c9b90005007e00189b9000610fc0018007003e500421b91b5003e4c5c0498441268a4d1c15680331d3e429a016c10702560702010c1890381007e2a09569001b067c0554007800e000ca009569003e01340d2818b001a026402e8075000205540a7815900d60e14119819f17e201cc5d6802d0d96104411b8c1305ee29fc0f593970f7202fc63d8bc7053a0a840ed8adb27f206c2006d569034a00040aa8159004207642cb829d0b3e18ec006952704f90086ab4804d034a017400081550316007c15081dd09ca21dc0d2815900ba2be40aa830f033e2fc420f802103c20154953825b2695015603284f500aa361428d925c80cb4a7c12d933e80ab13d46c284dd0536096c9454021a36a46cc8d5916f032646ea003c0032802001c0108002805305bc0074021808655a40d2805d00ea10fc0e6829d052e0a3401488f1033e2fc4245831f09a2006c74f8090803700bc016862d07be0452003c0032ad250040d280432ab201740038074801b1adc0d24007887e094c1574003801a4bfc93f89a10006003497f95e72342049c93f4003801a193448d800d25fe579c8d0927f04b6000c913856900d6001c0e194fd29da1a0c0ea803b00364e7c62392e5055a4c02003d30124fe579c8d083010006489c14b91eb0e1a003497f825b2e52000c913829723d60a34af3800d0472001c97f400d80060fac913400380061b1c79d86e900061b1c79d825d00d606acb8e4003a4fe579c8d092ff04b6008438693010602015488b83ed0fba203c03c807724fe4bfcaf391a100aa445c1f687dd112e1f5c400825b00421c3411c93010602016c97c8003258206ec92a800d02be55b48f583590a2a0efc1dc92fd03ea263c0ce806480f30c841ab407780aa579c18d927f23424bfc12d80210e1a08e49808301222e016c97c8113033e1b6c03b4055804249fcaf391a125fe096c03c92ff2bce468493f93010042067c02a857d0fba225c180870d04b608e400192c104ba4be412192fd0cc20994baf8b4280ab000c96095e700aa00ea03cc19f00f21e543cb8a25285215545c340798c9a5eb43564021a4fe579c8d092ff04b626940b24003abce4684980927f04fe0e04001908f00421b1c3478f3b093e4bf43a68079184a198c38c806b079a4bea03cd3010e9a1b1c12692fb2e9a3062010c003211e4c0493f95e723420be413f8381134a0084239868f002e02cc612848b0e9a0c7c13992fc8043579c8d0927f05f24bfc12d827f11061f7444b87d7273a4e544d28003211e4c040108499093e4bb497e8f592812114492a856503a5008634780b3181d000eaf391a12602185493f82f904fe3e2401980790dc21f5c3ef87dd0fb24e543da8897101e1e9c045826d281a09a42f185e70cda19bc01092ff134a096c37686470f161d3400186b91152229442880bf091202a476283a1118e0c941a94021abce468413f93010dc21f5c9ca808b281a4bb4136866903ca1f7c3da8033004222540f1408b86b20794af391a126021b843ef87b500f200cc13f83810d1e11cc054818101164fe41ca41e5abce468498086e10fb21e9c93f86b30d8e4bfc4d2825b0bbd078e239963b25f9074eb7b92f8819b03343a94081810252fa0e5c4331705071e18f831b075e56020e2c06b037e036411e8abe8383067c5f880f9091506de1658c1683630404430410f841e09bc08741ab827a1a5a0a6c14d163d06a62ff845b15cd068693f928b2306289c8ef419588920904084811881370ae4023d75f0136021c5fd809b008e) (ReplayFast.packedGroup 6 0x296c31e85972862062c02f86c70f9a1cb455b8a19002214cc11485312d2e0c3c27080d5129a006408c8168804b017c31e8ca3142a50c200fc531002e06fcaf393cb0426017c3dd81d103f607c41de83c1032208fa008c6c90d821b1c00886850d0e005c0df80f5003e18f45d89376803f1a143438017037e1b1c00f86c90d82004407a8439004a0e1c24b852300562d4cb36402b802e06fc5a9826f046a0dc4227823e804b004436380f50d0a1a1c00b81bf0d921b040128b69084225cc20c86d70a95009600886c701ea10e403786850d0e005c0df801f135608ac23980250062230c01c4025802e06fc34386851562007c363801101ea10e411589ab007e0554012841d02a600043638017020a0774351856905520f041bb82a302e1009600886c701ea10e400b814f0002055401f805f0d0a1a1c0df801f13561b2436096d707460714082940b144207241df844e803f004436380f50d921b043428687002e06fc21c805f1bae007c2fc8387081e0c6c01f815509e6053c094808d2dad007e00b86870d0a004436386c10d92007c07a8439166200940378dd700be125c4b6852305c611cc0df801b02aa0bb4000814f025213a455d8747098a00e41e3814d13ae00ac5574039840e12b40b295ab0cfd006e0df831b063e0d9c2628015004609bc00d4025837e2d4a00fc0110d8e03d436486c10d0a1a1c00b81bf14b618f4034853526ee10642cb80a50ff608a4168845f03ae073c24a849908ba089c1de83170e1e0c62008c017037e1a1434380110ebe1fda008c43f003e127424d84d10d0a005c0df806f00221af4a008099004a113c151949b26de015c39f8402804b134435e831f008e05dc12980a6803f10fc36384d107ee005c5989401004a001c05540118936134400b9401003e010c04c849d0072004409c4039813210fca0086c709360fdc0038039095a040c2f5817880730abc21f94010d921b04363849d0d0a1a1c00b81bf00920e6c02e829d015a01942708039034e1bc415040438936134400b9401089e007e1fb8025000e007c02396f717420fdc012801f011d009621f80350c3e010c9cd8685037e2cc403786c10d92013c0128d92809f00d4363861f00864e6c34281bf009e1b2436084371ae201bc0128ba1095a040c38c8d5b153212940c14025886e01b444d861f13be009402384eb02c500960c4814f02aa000401294670479013e01a805d0c3e010c9cd8685113606fc36086c9086e037c195839b25ae00e41c3836709d6282a01cc0470d6e00e40124035809a0144027803517fd014602695652ec101363478f3b0c3e1a2cb638693037e01340d48137096d0136347849b2ec250044c980358d26187ca4a868f09360144a4d849d2aee1a2cb6381bf00fa4e7c23380d706f64d9c099804d031200d203ed55108c60aec5da80871b650146ab4868f0936187ca4a96c70d2601440648c730749014630f8693144a55dc347849b093a014403e96c70576010cbb980830b0e08c2041c68f093a126c30f96c70d265dcc041883b042a058a041cbb50bf636ca03ec1bf009a041c5e28231149e299c12385a503e5014630f9577004b0144023806b1d3e567c01280e10462293c4c98a670b4a0aec5da821f02fa36ca012c0472b3e01ac03e80351d3e0144ab480830c3e51ec2688317037e013434282d907b200940448c1518461b8c042408981160222012ce9f037e567c0b28d930b3a05e410f805d004a5562045c717031a06fc06480b500da1392044c2bb019209ec280810305525562042d59f08f64d7438e821f26b1020eab4861f008e567c035807d006a3a7c02884d128f611cc0418437043e0c5c0be8093010a273c2d1847b12c2268c2838680810b06fc02e86b7004b11f44af81010049020e0238035062e251c2b482a080a305cc03e403580fa05cc023861f28f601f4035803500a21244023817f00d606fc026861f000204d421b8023020a093c15082d30552036a03ec9b9008d014651b84371511011e18d8035008e014426886c7086e10fc6b8806f03821b04364807d0106027c04440838c3e1acc4a286c7087e01bc04184370d0a126c6418163081e07ec4ef810c8107067c00b8341057e1a144de407d833e122c04981831532129463e4051808e0144a5a879b0936528a028c31b006a319a023c06b0d1e126c30f949506361274abb8047006a014403e953918cd01f6b24888d014e06e41438bce80a3011c347849b0d260c6c01a93a1102a319a023c68f093a126c30f9577144a52542558693063600d41fb806b080a05cc0238223130a0332023ca370186001cb4188f701fe2cca022d14f23ee47d4467403585ca00c4acf82e302fe309c248807d01ce00d40008030806b0b8c1e080c50191002e00591770c321b1c0c3957722da455c01a8441087645bc8b4916b13a2051c8a2403580163bdc8bb400ba2de024402391650016022c4dc9169006a125424f916d20721964417883127321e9c18291450f9a45ac25288b100a2020a01ac047006a02444dc9169001618348b28717010a19048ba851107f234740c788310c9a1e9c18291451a325734a9c8045024a52c40cc4091808e022c00590c50122145c28a9169093645d2048c31b00623192023c0351e762894255800b011645940239169093645d404890c5063600c428a80bf1835)) (q (ReplayFast.packedGroup 6 0x23c403b87ad0fbe501c0019341005e595c9a34003806e1eb43ef883700b64a7c00180250019000e01e8f15041a000c2009326800b023c478800f001244b4897912b219a00a43068243115a22d443187e10f5a51b400282030006137c0908567224900be9a0934915e206040c2802f001901ae04b8bf2809b01ac0264017812e005a03ac09703b501b6035813c80d3025c176406780d60b2a032c09712bd018e035817480c3025c0d1405980d624ba02bc0970995015604b80ae80a701ac372405180d613a2027c06b2795012e04b862c8093025c05b404780d6264a022c09709c9010e0358db280770ec49b581ae807301ac00882b8806b004434b402f81de0202016c01100d600d2015c317125a044200fc0010171006e1b193dd06c6065a00bc03f041500360088697000e579c8218027214e0034816850d0b8220e43f090ad11da41c4465825b028e42aa006c0072bce410c01390a7001a426c856850b0b8220e43d7828d002e0fdc01f805d00ea41c4035834b0e320c0419088ef06a9005e85395e72086414c46580072bce410cae487e7106e170428590ac801b41c401390a72bce410c003805f001a42ac12d80a30e3a40b401f807502ca01ac6668a570c9605540a7813d053204ba006d071004e429caf39043000e1a3c21d8473215a142c18084af1196199408d87be800f423c00394012085001e003908f003642ac00b800d2059006eab4908e802f42b4003908f04a2429c00b85152152126c4534017800e423c00b8641042e00bc856800704a2429c0e5908e803300443474017822e5004101401180361b1c00b80110032007c10f8244803f1b1c00b801901e9006e36380170032187c07a4017804e005c0df802b005a2cc400d86870072024c698801f195a2e1c5a9805d00ea0d3c01f825319b500e600d8687004e005c0df802b005a2cc436486c100322b8a00fc347170d006e0138017037e00ac59886c100360064131801f097a02dc0ad401f80321b0400d802b04c612f4013801f00b2018c07b80e3216d007e00d802b04c6007c00c86c1097a005c09f80270aea10d402c806301ee032c68c402d8036006400b81bf0d0a0544131402b8d92009ca20401f803220ca00dc6c70d92006c01c80190d4a12f40ef81d12a36005c0df81511ae2007c343845900c2260c4df86d9136e2604597401f80720064352801b097a035ca8d81f68037579c01c80192a36502c0d2801900721a9425e81df002e06fc0a88d7109461acc00d84730d0e00442488499140a000c01d81a1003e0b8c0138b3115d9006e01c802b034a006435284bd01ae034c0e881d9002e06fc6b886b300361344001803b005e00fc11780f101f2007c07a8159005a2072015c6a5002e00aa00dc01b004e2fc200dc203034a010c0b2803900321a946b885950aea069400b81bf02a2128c5988283114e182c478800301e6006c1ff8bd9008a20bc52591aa8087080c01c80191ae21a940d284bd03a2076400b81b3005e04ec0748ac28073009c363819f17e2006401c84451a6a005c01386c7033e2fc454b8d131806010c66e80c51a61010e0f7851f29264e5a01cc0270d8e067c5f883f7000e0592017d071213642ac82182ad2159007ead5801f2371009617f81850a2a047c476401fab56242c8d5401b80060bf43a04019804e009400c801b002e0044360801f015a00ae5c8965e803f006c00895a3003e3a22012c01b0022007c0508e5700de006459880250b7e06542278916804b004400b80bb00de1b1c4968b650b7e00ba00fc01b08361b1c158806f0022006400b801f017616fc06780250056113c0d3402b9cae005cb01844f005e245c151802b04824ea41bc402f92220274843402b922e0a8c5198240804b006c008806f0b7e005c72b81bf0c4210343488677004a0464120804b00a9009631086910cee103400b80e502d5007e00d8423002e06fc000826f0815006e00c801705925a1401f8971089e579c59886c7034d006636380172bce062c36086c9033e009400c80392d0a03ac01f826f039a006caee958500a6193cad184ad064e058422c896f1675006e00b801900725a1401f81cd04de21fc012835f0cee017c0df801f0286102c1e284f3085a07a40fd85ed0d0e298c27e4019804a1b2402f801700325a1401f826f08be1724aee8773003e503a00cc02b09c2006c1ef80112b46395c03780250d921b040c5805f2bce1b1c00b81bf003210c422f81d901a602dc03180590b7e031c2db804280334e1c038818b27f6050ca07815d0cd61aa410780010032033c0bc80e70e621c0a015c01b07be0044ad1806f0316017c00b802b076a02ec017843100ce14c40ae8be30032010e1208168805f004400b802b0ee6395c01286c7033e1b2436081bf0836117c328814500e202ba015c77300360f7c15480111cae0094363819f0d921b0402f80170056106c22f865103be034c199807101e2094a015c06700e2057400086a280370044ad180250d921b0402f95e7002e06fc1578167086232c400d84e100ce173c1e082af037e01c42e7847d12120ef411f82a10321006e15795e7122a08ec015801b0faa0a82015c2af037e0ee41e0807b005d009636486c100be005c31e943114b6009401c872d156e286401582290a62269c10e40258c7a50c40df8d3d004900e600880e88057) (q (ReplayFast.packedGroup 5 0xc9f595e7000a004457597650055002e03780050022579c005867928ce070400782cf05ca00c44da82a0801f579c002800b03820a5c00c978929424e8424a941b005a01bc0088349007628940ca814b1741002e03795e70032001400880210d26105c22281c100be002c07e805901b211741a4801b07be01c4025400b80de006401080110d26579c0028495082e009400780e7037a002c33f82eb2352472428280a8801f01bcaf3801100421a4c20b8019092a009400281c1033e122c167867f001e5e2406c94a10d620a14496834916b20f7c1f0825b0162099c6414025800a067c04989a3036a27bc4d1850b04ea3f5c235402180de579c0cf8005002207049d08047059e010c17280310cfe01fc0de80531345006e0088349033e0014172819b0056122c05687570cfe0a140074005800a006c16e80111449006e083810b003619ec001401b8216041c006c01100e60572002c005007200440a081fb02ba01c4083869707ae048c03a8a2505bd00160028141025a0572002c1fd0007000c0088a25004e579c002800103e205741168078800b000c0088f3b01da289400680272bce0f041ef8021021e001405e81c0800b0034001801b000a0efc01280188043006c002800d0006009c1df8019005e0084012d4990191008601f800d000600440138f3b01da579c05e80208037001400680030022009c79d8a2501da0f041df819f07c20f7caf38bff0012122c073801b045a59d41b3810f02ba048c16b807f007e015405e80fe800b004479d80ed0032127c24a80dd0009000e0148011000602f40168027003200941938241029e00fc0008155025212542dc8055024623f4022402980223cec0768027033e289400695e70052024c019831b04de00bc50183df0c862f6a019c00d00fe004479d80ed004e067c019402980223cec0768027033e0034014807f006700046c9816d001d00a60088f3b01da009c0cf800d04de07345ee83c507be0d22012c011000602f40168a25001a009c00c8049005201fc09485790541000e0088f3b01da009c5f880111e7603b401395e7033e00940088f3b01da009c00c8003005300bc0144003833e000c24d86d2805f0044129834880530044af381c7069100360088349004e0102002c011004e067c05e800d17e20012012c165034a013c02e8064801f25845b0899080132fa41b7935d0e324d5a002c0631805000e04795e711e2001400191b7237646cc8dc860d0d1a03ec4598033280e15942b38845235e56e40064003abce0014478803700064cfc9a586151439000eaf38005006e23c4308800304b64a7c50e92a680071844af38005006e) (ReplayFast.packedGroup 4 0x4e01bc00180050aae0002002c0010286000c0048437000600340088007000a01440fd8348800b000c0008009084600140068019001601a4250400b800600040048423001600140068065000e006400885b90026034434b400b801a19e4a338016801300440018a250002001c00280190a72004400681290262576403581fb286e014434b83d70d96004a003c0050006009c00f4001800a004451280270006002c001800109ce0064008819f001211141fb849d2e96013400f800717e203040338c168013000c00084e7086e000400f85b90482067c06480091b25000600c800100060054008869729423cec00786190035003e0088a25292a003c345401b804e5b5a00ac011144a1a4c30f94952d25003e33b9692800300445128001001e50a427595e706360012000c0270036004451294270002579c00a401b8032004424f8495000601ac0a781550d2e05ec0688276802b003c00c84950ec6004451285b106360c7c17083bd004e094a007c019092a1d8c0088f3b0b620054011801d00ae01843108773000a1ccc4ad83bd07be003c18d810b004e0572007c129000b009c000c0050002002e30c80110d2e214cabb806c800b01bc0014001806a001400595e70006003c172803100024fac1e0400f8016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35186 : (runProg 6 (evenMask 217) (s35186,get4 s35186 0) p35186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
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
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h48 h68 h76 h84 h86 h88 h92 h104 h106 h118 h122 h126
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,Z6664,(R u1 Z3 1)⟩,⟨(R u79 Z793 79),(R Z4552 u126 126),Z7392,(R u79 Z793 79)⟩,⟨Z1737,(R (R Z5379 u36 36) u86 86),Z1737,Z1737⟩,⟨(R u113 Z2535 113),Z6078,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3733,(R Z6985 u104 104),(R u65 Z225 65)⟩,⟨Z1082,(R Z4806 u106 106),(R Z7646 u92 92),Z1082⟩,⟨Z1935,(R Z5567 u106 106),Z1935,Z1935⟩,⟨(R u113 Z2744 113),Z6204,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4126 u86 86),(R Z7109 u92 92),(R u1 Z426 1)⟩,⟨Z1303,(R Z5147 u126 126),(R (R Z7753 u104 104) u122 122),Z1303⟩,⟨Z2145,(R Z5756 u36 36),Z2145,Z2145⟩,⟨(R u127 Z3056 127),Z6330,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z671,(R Z4330 u36 36),(R Z7230 u92 92),Z671⟩,⟨Z1500,(R (R Z5269 u36 36) u84 84),Z1500,Z1500⟩,⟨Z2338,(R (R Z5839 u48 48) u106 106),Z2338,Z2338⟩,⟨(R u127 Z3260 127),Z6536,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3614,(R Z6700 u122 122),(R u65 Z27 65)⟩,⟨Z886,Z4616,Z7440,Z886⟩,⟨Z1799,(R (R Z5413 u48 48) u86 86),Z1799,Z1799⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6104,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨Z267,Z3800,Z7012,Z267⟩,⟨(R u88 Z1165 88),(R Z4879 u48 48),(R (R Z7668 u92 92) u104 104),(R u88 Z1165 88)⟩,⟨(R Z1972 u104 104),(R Z5598 u36 36),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2834 127),(R Z6230 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4176 u48 48),(R Z7136 u122 122),(R Z483 u12 12)⟩,⟨Z1341,(R Z5175 u106 106),(R Z7786 u122 122),Z1341⟩,⟨Z2209,(R Z5774 u36 36),Z2209,Z2209⟩,⟨Z3096,Z6436,Z3096,Z3096⟩⟩,⟨⟨Z710,(R Z4396 u106 106),(R Z7250 u104 104),Z710⟩,⟨Z1516,(R (R (R Z5294 u48 48) u84 84) u106 106),Z1516,Z1516⟩,⟨Z2365,(R Z5856 u126 126),Z2365,Z2365⟩,⟨(R Z3316 u126 126),Z6560,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3647,Z6909,(R u68 (R u65 Z64 65) 68)⟩,⟨Z937,Z4676,(R Z7487 u122 122),Z937⟩,⟨(R u68 Z1860 68),(R Z5499 u48 48),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2647,(R Z6144 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z300,Z3868,(R Z7035 u122 122),Z300⟩,⟨Z1247,(R (R Z5063 u36 36) u84 84),(R Z7690 u104 104),Z1247⟩,⟨Z2033,(R Z5662 u126 126),Z2033,Z2033⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6262,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4234 u84 84),(R Z7171 u122 122),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1398,(R (R (R Z5201 u84 84) u86 86) u106 106),(R (R Z7822 u104 104) u122 122),Z1398⟩,⟨Z2242,(R (R Z5798 u48 48) u106 106),Z2242,Z2242⟩,⟨(R u127 Z3163 127),(R Z6464 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4456 u48 48),Z7280,(R u15 Z730 15)⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z5316 u86 86),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨Z2401,Z5923,Z2401,Z2401⟩,⟨Z3412,(R Z6600 u122 122),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3696,Z6942,(R u65 Z126 65)⟩,⟨Z1027,(R Z4751 u84 84),(R Z7611 u122 122),Z1027⟩,⟨Z1906,(R Z5542 u36 36),Z1906,Z1906⟩,⟨(R Z2696 u84 84),Z6174,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z3978,Z7065,(R (R Z374 u4 4) u24 24)⟩,⟨Z1287,Z5103,(R Z7729 u122 122),Z1287⟩,⟨Z2109,(R Z5718 u106 106),Z2109,Z2109⟩,⟨Z2976,(R Z6290 u122 122),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z620 15),(R Z4280 u86 86),Z7198,(R u15 Z620 15)⟩,⟨Z1471,(R (R Z5237 u36 36) u84 84),Z1471,Z1471⟩,⟨(R u76 Z2288 76),(R (R Z5822 u106 106) u126 126),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u63 Z3235 63),Z6494,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4512 u126 126),(R Z7338 u92 92),(R u79 Z752 79)⟩,⟨(R u88 Z1647 88),(R Z5350 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2510 49),Z6044,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3496,(R Z6632 u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R Z6672 u122 122),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4568 u36 36),(R Z7423 u92 92),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1760 u106 106),(R (R Z5383 u86 86) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2540 113),Z6083,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3739,Z6989,(R u65 Z233 65)⟩,⟨(R (R Z1100 u24 24) u54 54),Z4824,(R (R Z7651 u92 92) u122 122),(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z1945 u54 54),(R Z5573 u48 48),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R u118 Z2800 118) u126 126),Z6210,(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4138,(R Z7113 u92 92),(R u65 Z441 65)⟩,⟨Z1307,(R (R Z5153 u36 36) u48 48),(R Z7758 u122 122),Z1307⟩,⟨Z2149,(R (R Z5760 u36 36) u126 126),Z2149,Z2149⟩,⟨(R u127 Z3063 127),Z6339,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z691,(R Z4344 u106 106),(R Z7234 u92 92),Z691⟩,⟨Z1504,(R (R Z5274 u36 36) u84 84),Z1504,Z1504⟩,⟨Z2342,(R (R Z5843 u48 48) u106 106),Z2342,Z2342⟩,⟨(R u63 Z3265 63),(R Z6541 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R Z6889 u92 92),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4632,(R Z7452 u122 122),(R (R Z911 u84 84) u86 86)⟩,⟨Z1812,(R Z5427 u48 48),Z1812,Z1812⟩,⟨(R u49 Z2598 49),Z6112,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z272,Z3831,(R Z7018 u104 104),Z272⟩,⟨(R u88 Z1217 88),(R Z4886 u106 106),(R Z7673 u92 92),(R u88 Z1217 88)⟩,⟨Z1983,(R Z5608 u36 36),Z1983,Z1983⟩,⟨(R u127 Z2846 127),Z6236,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4188 u126 126),(R Z7151 u122 122),(R u76 Z488 76)⟩,⟨Z1356,(R Z5183 u48 48),(R Z7798 u104 104),Z1356⟩,⟨Z2217,(R (R Z5779 u36 36) u48 48),Z2217,Z2217⟩,⟨(R (R Z3119 u92 92) u122 122),(R Z6446 u122 122),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨Z714,Z4410,(R Z7256 u122 122),Z714⟩,⟨Z1520,(R (R Z5299 u48 48) u84 84),Z1520,Z1520⟩,⟨(R Z2369 u48 48),Z5860,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3324,Z6571,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,Z6914,(R u65 Z68 65)⟩,⟨Z961,(R Z4692 u126 126),(R Z7574 u92 92),Z961⟩,⟨Z1873,(R Z5511 u36 36),Z1873,Z1873⟩,⟨(R Z2670 u36 36),Z6150,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u79 Z328 79),Z3876,Z7042,(R u79 Z328 79)⟩,⟨Z1260,(R Z5071 u84 84),(R Z7696 u122 122),Z1260⟩,⟨(R (R Z2051 u36 36) u48 48),(R (R Z5671 u36 36) u126 126),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z6268 u104 104),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4246 u84 84),Z7177,(R u79 Z555 79)⟩,⟨Z1405,(R (R Z5215 u84 84) u106 106),(R (R Z7829 u104 104) u122 122),Z1405⟩,⟨(R (R Z2266 u12 12) u36 36),Z5805,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R Z3175 u126 126),(R Z6471 u92 92),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z739 15),Z4472,(R Z7286 u122 122),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5327 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5951 u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3425,Z6607,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,(R Z6970 u122 122),(R u65 Z130 65)⟩,⟨Z1044,(R (R Z4768 u84 84) u86 86),(R Z7626 u122 122),Z1044⟩,⟨Z1918,(R Z5548 u36 36),Z1918,Z1918⟩,⟨Z2700,Z6184,Z2700,Z2700⟩⟩,⟨⟨(R u88 Z382 88),Z3998,(R Z7081 u122 122),(R u88 Z382 88)⟩,⟨Z1291,Z5109,Z7737,Z1291⟩,⟨(R Z2131 u106 106),(R Z5728 u48 48),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2984,(R Z6304 u92 92),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z632 15),(R Z4292 u86 86),Z7217,(R u15 Z632 15)⟩,⟨Z1481,(R Z5245 u84 84),Z1481,Z1481⟩,⟨Z2303,(R Z5827 u126 126),Z2303,Z2303⟩,⟨(R u127 Z3248 127),Z6503,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4522,Z7350,(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5361 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2521 49),(R Z6056 u92 92),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3517,(R Z6639 u104 104),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3587,Z6678,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4580 u36 36),(R Z7428 u92 92),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1783,(R (R Z5393 u48 48) u86 86),Z1783,Z1783⟩,⟨(R u49 Z2545 49),Z6090,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z244,Z3756,Z6995,Z244⟩,⟨(R Z1150 u24 24),(R (R Z4861 u36 36) u106 106),(R Z7657 u92 92),(R Z1150 u24 24)⟩,⟨(R u118 Z1956 118),(R Z5581 u48 48),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z6215,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u65 Z450 65),Z4148,(R Z7121 u104 104),(R u65 Z450 65)⟩,⟨Z1322,(R Z5158 u106 106),Z7763,Z1322⟩,⟨Z2153,(R (R Z5764 u36 36) u48 48),Z2153,Z2153⟩,⟨Z3080,Z6410,Z3080,Z3080⟩⟩,⟨⟨Z697,Z4362,Z7239,Z697⟩,⟨Z1508,(R Z5279 u84 84),Z1508,Z1508⟩,⟨Z2347,(R (R Z5847 u48 48) u106 106),Z2347,Z2347⟩,⟨(R u63 Z3271 63),Z6547,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,Z6898,(R u1 Z40 1)⟩,⟨(R Z915 u86 86),(R Z4652 u106 106),(R Z7471 u104 104),(R Z915 u86 86)⟩,⟨Z1817,(R Z5447 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2623 113),Z6130,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z288,Z3847,Z7023,Z288⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4892,(R Z7678 u92 92),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2015,Z5623,Z2015,Z2015⟩,⟨(R u127 Z2852 127),(R Z6248 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4200 u84 84),(R (R Z7157 u104 104) u122 122),(R u76 Z499 76)⟩,⟨Z1382,(R (R Z5193 u84 84) u86 86),Z7804,Z1382⟩,⟨Z2229,(R (R Z5784 u36 36) u48 48),Z2229,Z2229⟩,⟨(R (R Z3123 u92 92) u122 122),(R Z6454 u92 92),(R (R Z3123 u92 92) u122 122),(R (R Z3123 u92 92) u122 122)⟩⟩,⟨⟨Z718,Z4426,Z7267,Z718⟩,⟨Z1529,(R (R Z5307 u48 48) u84 84),Z1529,Z1529⟩,⟨Z2383,(R (R Z5865 u48 48) u126 126),Z2383,Z2383⟩,⟨Z3372,Z6580,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3677,Z6921,Z88⟩,⟨(R Z967 u84 84),(R Z4708 u126 126),(R Z7587 u122 122),(R Z967 u84 84)⟩,⟨Z1893,(R Z5528 u48 48),Z1893,Z1893⟩,⟨Z2678,Z6156,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z340 79),Z3880,Z7048,(R u79 Z340 79)⟩,⟨Z1265,(R Z5077 u86 86),(R Z7714 u104 104),Z1265⟩,⟨(R (R Z2056 u36 36) u48 48),(R (R Z5689 u48 48) u106 106),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u49 Z2932 49),Z6274,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4259 u86 86),Z7183,(R u76 Z595 76)⟩,⟨(R Z1415 u12 12),(R (R Z5225 u36 36) u84 84),Z7837,(R Z1415 u12 12)⟩,⟨Z2274,(R Z5812 u48 48),Z2274,Z2274⟩,⟨(R Z3199 u54 54),(R Z6476 u92 92),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z744 79),Z4482,(R Z7295 u92 92),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5333 u86 86) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2492,Z6034,Z2492,Z2492⟩,⟨Z3458,Z6615,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3719,(R (R Z6975 u92 92) u104 104),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1064,(R Z4775 u84 84),(R Z7635 u92 92),Z1064⟩,⟨Z1923,(R Z5555 u48 48),Z1923,Z1923⟩,⟨(R u49 Z2719 49),Z6192,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4012 u36 36),Z7098,(R u88 Z393 88)⟩,⟨Z1295,Z5127,Z7743,Z1295⟩,⟨Z2137,(R Z5733 u106 106),Z2137,Z2137⟩,⟨Z2990,Z6311,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4300 u48 48) u86 86),Z7221,(R u79 Z647 79)⟩,⟨Z1491,(R (R Z5254 u48 48) u84 84),Z1491,Z1491⟩,⟨Z2318,(R Z5831 u126 126),Z2318,Z2318⟩,⟨(R u127 Z3252 127),Z6512,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4534,Z7359,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5369 u48 48) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2527 113),Z6063,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3528,(R (R Z6651 u104 104) u122 122),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R Z6688 u122 122),(R u65 Z23 65)⟩,⟨Z875,(R Z4596 u106 106),(R (R Z7433 u92 92) u122 122),Z875⟩,⟨(R Z1789 u36 36),(R (R (R Z5402 u86 86) u106 106) u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6099 u122 122),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨Z259,Z3793,(R Z7000 u122 122),Z259⟩,⟨(R u88 Z1158 88),(R Z4869 u106 106),(R Z7663 u92 92),(R u88 Z1158 88)⟩,⟨(R u118 Z1960 118),(R Z5586 u126 126),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u63 Z2815 63),Z6220,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z478,Z4168,Z7131,Z478⟩,⟨(R (R Z1337 u92 92) u122 122),Z5170,(R Z7779 u104 104),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2189,(R (R (R Z5770 u36 36) u48 48) u106 106),Z2189,Z2189⟩,⟨Z3087,Z6419,Z3087,Z3087⟩⟩,⟨⟨Z705,Z4372,Z7244,Z705⟩,⟨Z1512,(R (R Z5288 u48 48) u84 84),Z1512,Z1512⟩,⟨Z2355,(R (R Z5851 u106 106) u126 126),Z2355,Z2355⟩,⟨(R u127 Z3297 127),Z6555,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,Z6904,(R u1 Z44 1)⟩,⟨Z925,(R (R Z4660 u48 48) u106 106),Z7479,Z925⟩,⟨(R u68 Z1853 68),(R (R Z5466 u36 36) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 Z2634 113),Z6138,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3860,Z7028,(R Z296 u86 86)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4899 u48 48),(R (R Z7684 u92 92) u122 122),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2025 u104 104),(R Z5643 u48 48),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2883 u24 24) u54 54),Z6256,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4210 u84 84),(R Z7162 u122 122),(R u15 Z531 15)⟩,⟨(R Z1392 u92 92),(R (R Z5197 u84 84) u86 86),(R Z7814 u122 122),(R Z1392 u92 92)⟩,⟨Z2237,(R Z5792 u48 48),Z2237,Z2237⟩,⟨(R u63 Z3127 63),(R Z6459 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z722,Z4436,(R Z7275 u104 104),Z722⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R Z5312 u84 84) u126 126),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R (R Z2397 u106 106) u126 126),Z5882,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨Z3392,Z6588,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3690,(R Z6934 u92 92),(R u68 (R u65 Z115 65) 68)⟩,⟨Z979,(R (R Z4718 u48 48) u126 126),Z7592,Z979⟩,⟨Z1899,(R Z5535 u106 106),Z1899,Z1899⟩,⟨Z2687,(R Z6167 u122 122),Z2687,Z2687⟩⟩,⟨⟨(R u79 Z346 79),Z3886,(R Z7056 u92 92),(R u79 Z346 79)⟩,⟨Z1282,(R Z5085 u86 86),(R Z7722 u122 122),Z1282⟩,⟨Z2104,(R (R Z5710 u36 36) u106 106),Z2104,Z2104⟩,⟨(R u113 Z2956 113),Z6280,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),(R Z4270 u86 86),(R Z7190 u92 92),(R u76 (R u68 Z606 68) 76)⟩,⟨Z1447,(R (R Z5231 u48 48) u84 84),(R Z7845 u122 122),Z1447⟩,⟨(R u76 Z2278 76),(R Z5818 u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3203 u54 54),(R Z6484 u92 92),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z748 79),Z4496,(R Z7331 u122 122),(R u79 Z748 79)⟩,⟨Z1629,(R Z5340 u86 86),Z1629,Z1629⟩,⟨Z2503,Z6039,Z2503,Z2503⟩,⟨Z3489,(R Z6626 u122 122),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3727,(R Z6979 u92 92),(R u1 Z200 1)⟩,⟨(R Z1072 u86 86),(R (R Z4789 u36 36) u86 86),(R Z7640 u92 92),(R Z1072 u86 86)⟩,⟨Z1928,Z5560,Z1928,Z1928⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6199,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u1 Z414 1),Z4040,Z7104,(R u1 Z414 1)⟩,⟨Z1299,(R Z5137 u126 126),(R Z7748 u104 104),Z1299⟩,⟨Z2141,(R (R Z5737 u106 106) u126 126),Z2141,Z2141⟩,⟨(R u127 Z3045 127),Z6319,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4316,(R Z7226 u122 122),(R u79 Z658 79)⟩,⟨Z1495,(R (R Z5264 u48 48) u84 84),Z1495,Z1495⟩,⟨Z2328,Z5835,Z2328,Z2328⟩,⟨(R u127 Z3256 127),Z6523,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4542,(R (R Z7382 u104 104) u122 122),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1733 u36 36),(R (R Z5374 u36 36) u86 86),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2531 113),Z6071,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3538,Z6656,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3557,(R Z6669 u122 122),(R u1 Z4 1)⟩,⟨(R u79 Z794 79),(R Z4556 u36 36),(R Z7396 u122 122),(R u79 Z794 79)⟩,⟨Z1750,(R (R Z5380 u36 36) u86 86),Z1750,Z1750⟩,⟨(R u113 Z2536 113),Z6079,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,Z6986,(R u65 Z226 65)⟩,⟨Z1084,(R Z4816 u36 36),(R Z7647 u92 92),Z1084⟩,⟨Z1937,(R (R Z5568 u48 48) u106 106),Z1937,Z1937⟩,⟨(R u113 Z2745 113),(R Z6206 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4128 u86 86),(R Z7110 u92 92),(R u65 Z434 65)⟩,⟨Z1304,(R Z5148 u36 36),Z7754,Z1304⟩,⟨Z2146,(R (R Z5757 u36 36) u48 48),Z2146,Z2146⟩,⟨(R u127 Z3057 127),Z6331,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z688,(R Z4332 u36 36),(R (R Z7231 u92 92) u104 104),Z688⟩,⟨Z1501,(R (R (R Z5270 u36 36) u84 84) u106 106),Z1501,Z1501⟩,⟨Z2339,(R Z5840 u106 106),Z2339,Z2339⟩,⟨(R u127 Z3261 127),Z6538,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R Z6706 u122 122),(R u65 Z28 65)⟩,⟨Z887,(R Z4620 u126 126),Z7441,Z887⟩,⟨Z1800,(R (R (R Z5414 u48 48) u86 86) u126 126),Z1800,Z1800⟩,⟨(R u113 Z2577 113),Z6106,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z268,Z3823,Z7013,Z268⟩,⟨Z1171,(R Z4883 u106 106),(R (R Z7669 u92 92) u104 104),Z1171⟩,⟨Z1977,Z5599,Z1977,Z1977⟩,⟨(R u127 Z2837 127),(R Z6231 u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z484,Z4178,(R Z7144 u122 122),Z484⟩,⟨Z1343,(R Z5176 u106 106),(R Z7790 u122 122),Z1343⟩,⟨Z2210,(R (R Z5775 u36 36) u48 48),Z2210,Z2210⟩,⟨Z3105,Z6439,Z3105,Z3105⟩⟩,⟨⟨Z711,Z4400,Z7251,Z711⟩,⟨Z1517,(R (R Z5295 u84 84) u106 106),Z1517,Z1517⟩,⟨Z2366,(R Z5857 u48 48),Z2366,Z2366⟩,⟨Z3317,(R Z6566 u122 122),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3649,(R Z6910 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨Z939,(R Z4678 u48 48),(R Z7567 u92 92),Z939⟩,⟨(R u68 Z1864 68),(R Z5504 u48 48),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2665,Z6146,Z2665,Z2665⟩⟩,⟨⟨(R u15 Z308 15),Z3873,Z7037,(R u15 Z308 15)⟩,⟨Z1248,(R Z5064 u84 84),Z7691,Z1248⟩,⟨Z2034,(R Z5663 u36 36),Z2034,Z2034⟩,⟨(R u88 Z2892 88),Z6264,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4238 u48 48) u84 84),Z7173,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1399,(R (R (R Z5204 u48 48) u84 84) u86 86),(R Z7823 u104 104),Z1399⟩,⟨Z2245,(R Z5800 u106 106),Z2245,Z2245⟩,⟨(R u127 Z3164 127),(R (R Z6466 u92 92) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4466 u126 126),(R Z7282 u122 122),(R u15 Z731 15)⟩,⟨Z1553,(R (R Z5320 u86 86) u106 106),Z1553,Z1553⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5935,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3417,(R Z6602 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,(R Z6959 u92 92),(R u65 Z127 65)⟩,⟨Z1031,(R Z4758 u36 36),(R (R Z7617 u104 104) u122 122),Z1031⟩,⟨Z1911,(R Z5543 u36 36),Z1911,Z1911⟩,⟨(R Z2697 u84 84),Z6175,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R Z377 u24 24),(R Z3982 u84 84),(R Z7067 u122 122),(R Z377 u24 24)⟩,⟨Z1288,Z5104,(R Z7731 u122 122),Z1288⟩,⟨Z2121,(R Z5721 u48 48),Z2121,Z2121⟩,⟨Z2977,(R Z6291 u122 122),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z621 15),(R Z4284 u86 86),Z7199,(R u15 Z621 15)⟩,⟨Z1478,(R Z5238 u84 84),Z1478,Z1478⟩,⟨(R Z2289 u106 106),Z5823,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3239 63),Z6495,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4514 u36 36),(R Z7339 u92 92),(R u79 Z753 79)⟩,⟨(R Z1655 u92 92),(R Z5352 u86 86),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2514 49),Z6050,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3498,(R Z6634 u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3575,Z6674,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4572 u36 36),(R Z7424 u92 92),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1762 u106 106),(R Z5384 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2541,Z6084,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z237 65),Z3741,(R Z6991 u122 122),(R u65 Z237 65)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z4852 u106 106),(R (R Z7653 u92 92) u104 104),(R (R Z1102 u24 24) u54 54)⟩,⟨(R Z1948 u54 54),Z5575,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z6211,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4142,(R Z7114 u92 92),(R u65 Z446 65)⟩,⟨Z1308,(R Z5154 u36 36),Z7759,Z1308⟩,⟨Z2150,(R (R Z5761 u36 36) u106 106),Z2150,Z2150⟩,⟨Z3068,Z6340,Z3068,Z3068⟩⟩,⟨⟨Z694,(R Z4354 u48 48),(R Z7235 u92 92),Z694⟩,⟨Z1505,(R (R Z5275 u36 36) u84 84),Z1505,Z1505⟩,⟨Z2343,(R Z5844 u106 106),Z2343,Z2343⟩,⟨(R u63 Z3266 63),(R Z6543 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,Z6891,(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4636 u48 48),(R Z7467 u122 122),(R (R Z912 u84 84) u86 86)⟩,⟨Z1813,Z5429,Z1813,Z1813⟩,⟨(R u49 Z2610 49),Z6120,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z275,Z3832,(R Z7019 u104 104),Z275⟩,⟨(R u88 Z1218 88),(R Z4887 u106 106),(R Z7674 u92 92),(R u88 Z1218 88)⟩,⟨Z1989,(R (R Z5610 u36 36) u106 106),Z1989,Z1989⟩,⟨(R u127 Z2847 127),Z6242,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z491,(R (R Z4190 u84 84) u86 86),(R Z7152 u104 104),Z491⟩,⟨Z1364,(R Z5187 u48 48),(R Z7799 u104 104),Z1364⟩,⟨Z2218,(R Z5781 u36 36),Z2218,Z2218⟩,⟨(R (R Z3120 u92 92) u122 122),(R Z6447 u122 122),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨Z715,Z4416,(R Z7258 u104 104),Z715⟩,⟨Z1521,(R Z5301 u84 84),Z1521,Z1521⟩,⟨(R Z2370 u48 48),(R Z5861 u126 126),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3325,Z6572,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3666,(R Z6916 u122 122),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R Z4694 u48 48),(R Z7575 u92 92),(R Z964 u84 84)⟩,⟨Z1885,(R Z5514 u106 106),Z1885,Z1885⟩,⟨(R Z2671 u36 36),Z6151,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u79 Z331 79),Z3877,Z7043,(R u79 Z331 79)⟩,⟨Z1261,(R (R Z5072 u84 84) u126 126),Z7697,Z1261⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z5683 u48 48),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z2912,Z6270,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4250 u84 84) u126 126),Z7178,(R u79 Z556 79)⟩,⟨Z1407,(R Z5220 u84 84),(R (R Z7831 u104 104) u122 122),Z1407⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R Z5806 u126 126),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨Z3190,(R Z6472 u92 92),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z741 15),(R Z4476 u36 36),Z7287,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5328 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6030,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3451,Z6608,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z3704,(R Z6971 u92 92),(R u76 (R u68 Z172 68) 76)⟩,⟨Z1046,(R Z4770 u84 84),(R Z7629 u122 122),Z1046⟩,⟨Z1919,(R Z5549 u36 36),Z1919,Z1919⟩,⟨(R u49 Z2712 49),(R Z6186 u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z4002,(R Z7095 u92 92),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1292,Z5110,(R Z7740 u122 122),Z1292⟩,⟨(R Z2133 u106 106),Z5730,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2986,Z6306,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z634 15),(R Z4294 u86 86),Z7218,(R u15 Z634 15)⟩,⟨Z1482,(R (R Z5248 u36 36) u84 84),Z1482,Z1482⟩,⟨Z2312,(R Z5828 u48 48),Z2312,Z2312⟩,⟨(R u127 Z3249 127),Z6504,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4524,(R Z7355 u104 104),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5362 u86 86) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6058,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3521,(R Z6640 u104 104),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z6679,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4584 u36 36),(R Z7429 u92 92),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1786 u36 36),(R Z5395 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2549 49),Z6091,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z247,Z3763,Z6996,Z247⟩,⟨(R Z1153 u24 24),(R (R Z4864 u36 36) u48 48),(R (R Z7659 u92 92) u122 122),(R Z1153 u24 24)⟩,⟨Z1957,(R Z5582 u48 48),Z1957,Z1957⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z6216,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4152 u36 36),(R Z7127 u122 122),(R u65 Z452 65)⟩,⟨Z1331,(R Z5161 u48 48),(R Z7765 u122 122),Z1331⟩,⟨Z2154,(R Z5766 u36 36),Z2154,Z2154⟩,⟨Z3082,Z6411,Z3082,Z3082⟩⟩,⟨⟨Z702,(R Z4366 u126 126),Z7240,Z702⟩,⟨Z1509,(R (R Z5281 u48 48) u84 84),Z1509,Z1509⟩,⟨Z2348,(R (R Z5848 u48 48) u106 106),Z2348,Z2348⟩,⟨(R u63 Z3273 63),Z6548,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R Z6900 u122 122),(R u1 Z41 1)⟩,⟨Z917,(R Z4654 u106 106),(R (R Z7473 u104 104) u122 122),Z917⟩,⟨Z1846,(R Z5457 u106 106),Z1846,Z1846⟩,⟨(R u113 Z2624 113),Z6131,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z291,Z3848,Z7024,Z291⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4893 u126 126),(R Z7679 u92 92),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2016,(R Z5633 u106 106),Z2016,Z2016⟩,⟨Z2859,Z6250,Z2859,Z2859⟩⟩,⟨⟨Z502,(R Z4202 u84 84),Z7158,Z502⟩,⟨(R Z1388 u92 92),(R (R Z5194 u84 84) u86 86),(R Z7807 u122 122),(R Z1388 u92 92)⟩,⟨Z2230,(R (R (R Z5785 u36 36) u48 48) u126 126),Z2230,Z2230⟩,⟨Z3124,(R Z6455 u92 92),Z3124,Z3124⟩⟩,⟨⟨Z719,Z4428,(R Z7272 u104 104),Z719⟩,⟨Z1532,(R (R Z5308 u48 48) u84 84),Z1532,Z1532⟩,⟨Z2389,(R Z5869 u48 48),Z2389,Z2389⟩,⟨Z3375,Z6583,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3680,(R Z6925 u104 104),(R u1 Z102 1)⟩,⟨Z969,(R Z4712 u48 48),Z7588,Z969⟩,⟨Z1894,Z5530,Z1894,Z1894⟩,⟨Z2679,Z6159,Z2679,Z2679⟩⟩,⟨⟨(R u79 Z341 79),Z3881,Z7049,(R u79 Z341 79)⟩,⟨Z1267,(R (R Z5078 u36 36) u86 86),(R Z7715 u104 104),Z1267⟩,⟨Z2083,(R (R Z5692 u106 106) u126 126),Z2083,Z2083⟩,⟨(R u113 Z2952 113),Z6275,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),(R Z4260 u86 86),Z7184,(R u76 (R u68 Z600 68) 76)⟩,⟨Z1416,(R Z5226 u84 84),(R Z7839 u122 122),Z1416⟩,⟨(R u76 Z2275 76),(R (R Z5813 u48 48) u126 126),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3200,(R Z6479 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z745 79),Z4484,Z7296,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5336 u48 48) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2493,Z6035,Z2493,Z2493⟩,⟨Z3460,Z6616,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z3722,(R Z6976 u92 92),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1065,(R (R Z4777 u84 84) u106 106),(R (R Z7636 u92 92) u104 104),Z1065⟩,⟨Z1924,Z5557,Z1924,Z1924⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6194,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R Z4024 u106 106),(R Z7100 u104 104),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1296,(R Z5128 u36 36),Z7744,Z1296⟩,⟨Z2138,(R (R Z5734 u48 48) u106 106),Z2138,Z2138⟩,⟨(R u63 Z3024 63),Z6312,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4310 u86 86) u126 126),Z7222,(R u79 Z648 79)⟩,⟨Z1492,(R (R Z5258 u36 36) u84 84),Z1492,Z1492⟩,⟨Z2319,(R Z5832 u48 48),Z2319,Z2319⟩,⟨(R u127 Z3253 127),Z6514,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4536,(R Z7361 u122 122),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5371 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2528 113),Z6064,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3531,(R (R Z6652 u104 104) u122 122),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,Z6691,(R u65 Z24 65)⟩,⟨Z876,Z4600,Z7434,Z876⟩,⟨Z1796,(R (R Z5404 u48 48) u86 86),Z1796,Z1796⟩,⟨(R u113 Z2570 113),(R Z6100 u122 122),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z261,Z3794,(R Z7002 u104 104),Z261⟩,⟨(R u88 Z1159 88),(R Z4872 u48 48),(R Z7664 u92 92),(R u88 Z1159 88)⟩,⟨(R u118 Z1967 118),Z5587,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u63 Z2821 63),Z6222,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z480 u12 12),Z4170,Z7132,(R Z480 u12 12)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5172 u106 106),(R (R Z7781 u104 104) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2191,(R (R Z5771 u36 36) u106 106),Z2191,Z2191⟩,⟨Z3089,Z6420,Z3089,Z3089⟩⟩,⟨⟨Z706,Z4374,Z7245,Z706⟩,⟨Z1513,(R Z5290 u84 84),Z1513,Z1513⟩,⟨Z2356,(R (R Z5852 u106 106) u126 126),Z2356,Z2356⟩,⟨(R u127 Z3298 127),Z6556,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R Z6905 u92 92),(R u1 Z45 1)⟩,⟨Z926,(R Z4664 u106 106),(R Z7482 u122 122),Z926⟩,⟨(R u68 Z1854 68),(R Z5489 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2635 113),Z6139,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3861,(R Z7030 u122 122),(R Z297 u86 86)⟩,⟨Z1235,(R (R Z4900 u48 48) u126 126),(R (R Z7686 u92 92) u122 122),Z1235⟩,⟨(R Z2027 u104 104),(R Z5653 u36 36),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2884 u24 24),Z6258,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4214 u36 36) u84 84),Z7163,(R Z536 u12 12)⟩,⟨Z1393,(R (R (R Z5198 u36 36) u84 84) u86 86),(R Z7818 u104 104),Z1393⟩,⟨Z2238,Z5794,Z2238,Z2238⟩,⟨(R u63 Z3128 63),(R Z6460 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z723,(R Z4444 u106 106),(R (R Z7277 u104 104) u122 122),Z723⟩,⟨(R Z1549 u126 126),(R Z5313 u86 86),(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R Z2398 u126 126),Z5887,(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨Z3395,Z6591,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3691,Z6935,(R u68 (R u65 Z116 65) 68)⟩,⟨Z985,(R (R Z4720 u48 48) u126 126),(R Z7596 u122 122),Z985⟩,⟨Z1900,(R Z5538 u48 48),Z1900,Z1900⟩,⟨Z2690,(R Z6168 u122 122),Z2690,Z2690⟩⟩,⟨⟨Z349,(R Z3910 u86 86),Z7058,Z349⟩,⟨Z1283,(R Z5086 u86 86),Z7723,Z1283⟩,⟨Z2105,(R (R Z5713 u36 36) u48 48),Z2105,Z2105⟩,⟨(R u113 Z2958 113),Z6282,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 (R u68 Z609 68) 76),(R Z4272 u86 86),Z7191,(R u76 (R u68 Z609 68) 76)⟩,⟨Z1452,(R (R Z5234 u84 84) u126 126),(R Z7847 u122 122),Z1452⟩,⟨Z2285,(R (R Z5819 u48 48) u106 106),Z2285,Z2285⟩,⟨(R u63 Z3232 63),(R (R Z6490 u92 92) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4498 u48 48),(R Z7332 u92 92),(R u79 Z749 79)⟩,⟨(R Z1630 u24 24),(R Z5341 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2504 u104 104),Z6040,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3491,(R Z6627 u122 122),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3729,(R (R Z6981 u92 92) u122 122),(R u1 Z201 1)⟩,⟨(R Z1074 u86 86),(R (R Z4792 u86 86) u106 106),(R (R Z7642 u92 92) u122 122),(R Z1074 u86 86)⟩,⟨Z1929,Z5561,Z1929,Z1929⟩,⟨(R u113 Z2738 113),Z6200,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4046 u126 126),(R Z7106 u122 122),(R u1 Z415 1)⟩,⟨Z1300,(R Z5138 u36 36),(R Z7749 u104 104),Z1300⟩,⟨Z2142,(R Z5753 u36 36),Z2142,Z2142⟩,⟨(R u127 Z3049 127),(R Z6323 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4318,(R Z7227 u92 92),(R u79 Z659 79)⟩,⟨Z1496,(R Z5266 u84 84),Z1496,Z1496⟩,⟨Z2329,(R Z5836 u126 126),Z2329,Z2329⟩,⟨(R u127 Z3257 127),Z6524,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4544,(R Z7387 u122 122),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1734 u36 36),(R (R (R Z5375 u36 36) u86 86) u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2532 113),Z6072,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3539,Z6659,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,(R Z6670 u122 122),(R u1 Z5 1)⟩,⟨Z811,(R Z4560 u36 36),(R Z7411 u92 92),Z811⟩,⟨Z1751,(R (R (R Z5381 u36 36) u86 86) u126 126),Z1751,Z1751⟩,⟨(R u113 Z2537 113),Z6080,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3737,Z6987,(R u65 Z227 65)⟩,⟨Z1093,(R Z4819 u106 106),(R Z7648 u92 92),Z1093⟩,⟨Z1939,(R Z5570 u106 106),Z1939,Z1939⟩,⟨(R u118 Z2782 118),(R Z6207 u104 104),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u65 Z437 65),Z4130,(R (R Z7111 u92 92) u104 104),(R u65 Z437 65)⟩,⟨Z1305,(R (R Z5150 u36 36) u106 106),Z7755,Z1305⟩,⟨Z2147,(R Z5758 u36 36),Z2147,Z2147⟩,⟨(R u127 Z3061 127),Z6335,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z689,Z4336,(R Z7232 u92 92),Z689⟩,⟨Z1502,(R (R Z5272 u36 36) u84 84),Z1502,Z1502⟩,⟨Z2340,(R Z5841 u106 106),Z2340,Z2340⟩,⟨(R u127 Z3263 127),Z6539,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R Z6707 u122 122),(R u65 Z29 65)⟩,⟨Z888,(R Z4624 u106 106),(R Z7443 u122 122),Z888⟩,⟨Z1808,(R (R Z5417 u86 86) u126 126),Z1808,Z1808⟩,⟨Z2594,Z6108,Z2594,Z2594⟩⟩,⟨⟨Z269,Z3826,(R Z7016 u104 104),Z269⟩,⟨Z1181,(R Z4884 u106 106),(R (R Z7670 u92 92) u104 104),Z1181⟩,⟨Z1978,(R Z5601 u106 106),Z1978,Z1978⟩,⟨(R u127 Z2840 127),(R Z6232 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4184,(R Z7145 u104 104),(R Z485 u12 12)⟩,⟨Z1350,(R (R Z5177 u106 106) u126 126),(R Z7793 u122 122),Z1350⟩,⟨Z2212,(R Z5777 u36 36),Z2212,Z2212⟩,⟨Z3114,Z6440,Z3114,Z3114⟩⟩,⟨⟨Z712,Z4404,Z7252,Z712⟩,⟨Z1518,(R (R Z5296 u84 84) u106 106),Z1518,Z1518⟩,⟨Z2367,(R Z5858 u48 48),Z2367,Z2367⟩,⟨Z3318,(R Z6567 u122 122),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,Z6912,(R u65 Z66 65)⟩,⟨Z940,(R Z4680 u48 48),(R (R Z7571 u92 92) u104 104),Z940⟩,⟨(R Z1865 u104 104),Z5509,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2668 u36 36),Z6147,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u15 Z309 15),Z3874,Z7040,(R u15 Z309 15)⟩,⟨Z1257,(R (R Z5066 u84 84) u106 106),Z7692,Z1257⟩,⟨Z2040,(R (R Z5665 u36 36) u106 106),Z2040,Z2040⟩,⟨(R u118 Z2896 118),(R Z6266 u104 104),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4240 u48 48) u84 84),Z7175,(R u79 Z550 79)⟩,⟨Z1401,(R (R Z5206 u84 84) u86 86),(R Z7824 u104 104),Z1401⟩,⟨(R (R Z2263 u36 36) u48 48),(R (R Z5801 u106 106) u126 126),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u127 Z3165 127),(R (R Z6467 u92 92) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4468 u126 126),Z7283,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5323 u48 48) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5939,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3418,(R Z6603 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3699,Z6962,(R u65 Z128 65)⟩,⟨Z1032,(R Z4761 u106 106),(R Z7622 u122 122),Z1032⟩,⟨Z1912,(R (R Z5544 u36 36) u106 106),Z1912,Z1912⟩,⟨(R Z2698 u84 84),Z6176,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z3990,(R Z7070 u92 92),(R (R Z378 u4 4) u24 24)⟩,⟨Z1289,(R Z5105 u36 36),(R Z7734 u104 104),Z1289⟩,⟨Z2128,Z5723,Z2128,Z2128⟩,⟨Z2978,(R Z6292 u122 122),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4286 u86 86) u106 106),(R Z7215 u92 92),(R u15 Z622 15)⟩,⟨Z1479,(R (R Z5240 u84 84) u106 106),Z1479,Z1479⟩,⟨Z2295,(R Z5824 u48 48),Z2295,Z2295⟩,⟨(R u63 Z3244 63),Z6496,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4516 u36 36),(R Z7340 u92 92),(R u79 Z754 79)⟩,⟨Z1659,(R (R Z5353 u36 36) u86 86),Z1659,Z1659⟩,⟨(R u49 Z2515 49),Z6052,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3500,(R Z6635 u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3582,Z6675,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4574 u36 36) u48 48),(R Z7426 u92 92),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1763 u106 106),(R (R Z5386 u48 48) u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2543 49),Z6087,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3745,Z6993,(R u65 Z238 65)⟩,⟨Z1129,(R Z4855 u48 48),(R Z7655 u92 92),Z1129⟩,⟨(R Z1949 u54 54),(R Z5577 u48 48),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6212,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R u65 Z447 65),Z4144,(R Z7115 u92 92),(R u65 Z447 65)⟩,⟨Z1319,(R Z5155 u36 36),Z7760,Z1319⟩,⟨Z2151,(R Z5762 u36 36),Z2151,Z2151⟩,⟨Z3071,(R Z6346 u122 122),Z3071,Z3071⟩⟩,⟨⟨Z695,(R Z4356 u48 48),(R (R Z7237 u92 92) u122 122),Z695⟩,⟨Z1506,(R (R (R Z5276 u36 36) u84 84) u126 126),Z1506,Z1506⟩,⟨Z2344,(R Z5845 u106 106),Z2344,Z2344⟩,⟨(R u63 Z3268 63),(R Z6544 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R Z6894 u104 104),(R u65 Z34 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4642,(R Z7468 u104 104),(R (R Z913 u84 84) u86 86)⟩,⟨Z1814,(R Z5436 u106 106),Z1814,Z1814⟩,⟨(R u113 Z2621 113),(R Z6124 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z282,Z3842,(R (R Z7021 u104 104) u122 122),Z282⟩,⟨(R u88 Z1228 88),(R (R Z4888 u106 106) u126 126),(R Z7675 u92 92),(R u88 Z1228 88)⟩,⟨Z2001,(R (R Z5613 u36 36) u48 48),Z2001,Z2001⟩,⟨(R u127 Z2849 127),Z6244,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4194 u84 84),(R Z7154 u104 104),(R u76 Z496 76)⟩,⟨Z1366,(R Z5188 u48 48),(R Z7800 u104 104),Z1366⟩,⟨Z2219,(R (R Z5782 u36 36) u126 126),Z2219,Z2219⟩,⟨(R (R Z3121 u92 92) u122 122),(R Z6448 u122 122),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z716,(R Z4420 u126 126),Z7260,Z716⟩,⟨Z1525,(R (R Z5303 u48 48) u84 84),Z1525,Z1525⟩,⟨Z2376,(R Z5863 u48 48),Z2376,Z2376⟩,⟨Z3326,(R Z6575 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,Z6917,(R u65 Z70 65)⟩,⟨(R Z965 u84 84),(R Z4696 u48 48),(R (R Z7577 u92 92) u122 122),(R Z965 u84 84)⟩,⟨Z1886,Z5521,Z1886,Z1886⟩,⟨(R Z2672 u36 36),Z6152,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u79 Z334 79),Z3878,(R Z7046 u104 104),(R u79 Z334 79)⟩,⟨Z1262,(R Z5074 u86 86),Z7706,Z1262⟩,⟨(R Z2053 u36 36),(R Z5687 u106 106),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u49 Z2920 49),Z6271,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4254 u86 86),Z7179,(R u79 Z557 79)⟩,⟨Z1409,(R Z5222 u84 84),Z7833,Z1409⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R Z5807 u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨Z3196,(R Z6474 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z742 79),Z4478,(R Z7289 u122 122),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5329 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6031,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3455,Z6610,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3706,(R Z6972 u92 92),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1048,(R Z4771 u84 84),(R Z7631 u122 122),Z1048⟩,⟨Z1920,(R (R Z5550 u36 36) u126 126),Z1920,Z1920⟩,⟨(R u49 Z2713 49),(R Z6188 u92 92),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u68 Z390 68),Z4006,Z7096,(R u68 Z390 68)⟩,⟨Z1293,Z5113,(R Z7741 u104 104),Z1293⟩,⟨(R Z2134 u106 106),(R Z5731 u126 126),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2987,Z6308,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z645 79),(R Z4296 u86 86),Z7219,(R u79 Z645 79)⟩,⟨Z1483,(R Z5249 u84 84),Z1483,Z1483⟩,⟨Z2316,Z5829,Z2316,Z2316⟩,⟨(R u127 Z3250 127),(R Z6507 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4528 u106 106),Z7356,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5363 u36 36) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2525 113),Z6060,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3524,(R Z6643 u104 104),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R Z6686 u122 122),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4588 u36 36) u126 126),(R Z7430 u92 92),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1787 u36 36),(R (R (R Z5399 u48 48) u86 86) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2550 49),Z6092,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z250,Z3765,Z6997,Z250⟩,⟨(R Z1154 u24 24),(R Z4865 u36 36),(R (R Z7660 u92 92) u104 104),(R Z1154 u24 24)⟩,⟨(R u118 Z1958 118),(R (R Z5583 u48 48) u126 126),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2806,Z6218,Z2806,Z2806⟩⟩,⟨⟨Z455,Z4158,Z7129,Z455⟩,⟨(R Z1335 u92 92),(R Z5165 u106 106),(R Z7767 u122 122),(R Z1335 u92 92)⟩,⟨Z2155,(R (R Z5768 u36 36) u106 106),Z2155,Z2155⟩,⟨Z3085,Z6412,Z3085,Z3085⟩⟩,⟨⟨Z703,(R Z4368 u126 126),(R Z7241 u104 104),Z703⟩,⟨Z1510,(R Z5283 u84 84),Z1510,Z1510⟩,⟨Z2353,(R (R (R Z5849 u48 48) u106 106) u126 126),Z2353,Z2353⟩,⟨(R u127 Z3295 127),Z6551,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,Z6901,(R u1 Z42 1)⟩,⟨Z922,(R Z4656 u106 106),Z7475,Z922⟩,⟨Z1847,Z5462,Z1847,Z1847⟩,⟨(R u113 Z2632 113),Z6132,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3849,(R Z7026 u122 122),(R Z294 u86 86)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4894 u48 48),(R (R Z7681 u92 92) u122 122),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2019,(R Z5636 u106 106),Z2019,Z2019⟩,⟨(R (R Z2881 u24 24) u54 54),Z6254,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4204 u84 84),Z7159,(R Z510 u106 106)⟩,⟨(R Z1389 u92 92),(R (R Z5195 u84 84) u86 86),Z7808,(R Z1389 u92 92)⟩,⟨Z2235,(R (R Z5788 u36 36) u126 126),Z2235,Z2235⟩,⟨(R u63 Z3125 63),(R Z6456 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z720,(R Z4430 u36 36),(R Z7273 u104 104),Z720⟩,⟨Z1538,(R (R (R Z5309 u48 48) u84 84) u126 126),Z1538,Z1538⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z5870 u48 48) u126 126),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3378,Z6584,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3684,Z6929,(R u1 Z103 1)⟩,⟨Z972,(R Z4714 u48 48),(R Z7590 u104 104),Z972⟩,⟨Z1896,(R Z5531 u126 126),Z1896,Z1896⟩,⟨Z2681,Z6160,Z2681,Z2681⟩⟩,⟨⟨(R u79 Z343 79),Z3882,Z7050,(R u79 Z343 79)⟩,⟨Z1271,(R (R Z5081 u86 86) u106 106),(R (R Z7717 u104 104) u122 122),Z1271⟩,⟨Z2084,(R Z5694 u48 48),Z2084,Z2084⟩,⟨(R u113 Z2953 113),Z6276,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R Z4262 u86 86),(R Z7187 u122 122),(R u76 (R u68 Z602 68) 76)⟩,⟨(R Z1417 u12 12),(R (R Z5228 u84 84) u106 106),(R Z7841 u122 122),(R Z1417 u12 12)⟩,⟨Z2276,(R Z5816 u126 126),Z2276,Z2276⟩,⟨(R Z3201 u54 54),(R Z6480 u92 92),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4486 u106 106),Z7304,(R u79 Z746 79)⟩,⟨Z1606,(R Z5338 u86 86),Z1606,Z1606⟩,⟨(R Z2501 u104 104),Z6036,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3465,Z6619,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),Z3725,(R Z6977 u92 92),(R (R u68 Z190 68) u84 84)⟩,⟨(R Z1070 u86 86),(R (R Z4780 u48 48) u84 84),(R Z7637 u92 92),(R Z1070 u86 86)⟩,⟨Z1925,(R Z5558 u126 126),Z1925,Z1925⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6195,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z406,(R Z4034 u48 48),Z7101,Z406⟩,⟨Z1297,(R Z5131 u106 106),Z7745,Z1297⟩,⟨Z2139,(R Z5735 u106 106),Z2139,Z2139⟩,⟨(R u63 Z3025 63),Z6315,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4312 u86 86) u126 126),Z7223,(R u79 Z656 79)⟩,⟨Z1493,(R Z5259 u84 84),Z1493,Z1493⟩,⟨Z2326,(R Z5833 u48 48),Z2326,Z2326⟩,⟨(R u127 Z3254 127),Z6516,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4538 u48 48),(R Z7363 u104 104),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5372 u86 86) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2529 113),Z6067,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3533,Z6654,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,Z6692,(R u65 Z25 65)⟩,⟨Z877,Z4604,(R Z7437 u104 104),Z877⟩,⟨Z1797,(R (R Z5408 u48 48) u86 86),Z1797,Z1797⟩,⟨(R u113 Z2571 113),Z6102,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z262,Z3797,(R Z7009 u104 104),Z262⟩,⟨(R u88 Z1161 88),(R Z4876 u106 106),(R (R Z7666 u92 92) u122 122),(R u88 Z1161 88)⟩,⟨(R u118 Z1969 118),(R Z5591 u106 106),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u63 Z2824 63),Z6223,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4172,Z7133,(R Z481 u12 12)⟩,⟨(R Z1339 u122 122),(R Z5173 u106 106),Z7782,(R Z1339 u122 122)⟩,⟨Z2193,(R (R Z5772 u36 36) u106 106),Z2193,Z2193⟩,⟨Z3091,(R Z6424 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z707,(R Z4384 u36 36),(R Z7247 u122 122),Z707⟩,⟨Z1514,(R (R Z5291 u84 84) u126 126),Z1514,Z1514⟩,⟨Z2357,(R Z5853 u48 48),Z2357,Z2357⟩,⟨(R u127 Z3299 127),Z6558,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3644,Z6906,(R u68 (R u65 Z62 65) 68)⟩,⟨Z934,(R Z4668 u106 106),Z7483,Z934⟩,⟨Z1858,(R (R Z5490 u48 48) u106 106),Z1858,Z1858⟩,⟨(R u113 Z2636 113),Z6140,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3864,Z7031,(R Z298 u86 86)⟩,⟨Z1236,(R (R Z5057 u84 84) u86 86),Z7688,Z1236⟩,⟨(R Z2028 u104 104),(R Z5656 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2885 u24 24) u54 54),Z6259,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4216 u36 36) u84 84),(R Z7166 u122 122),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1395,(R (R Z5199 u84 84) u86 86),(R Z7819 u104 104),Z1395⟩,⟨Z2240,(R Z5796 u106 106),Z2240,Z2240⟩,⟨(R u63 Z3140 63),(R Z6462 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4450,Z7278,(R u15 Z726 15)⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z5314 u86 86),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R (R Z2399 u106 106) u126 126),Z5914,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3397,(R Z6597 u122 122),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3692,(R Z6939 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R Z4728 u126 126),(R Z7598 u104 104),Z1023⟩,⟨Z1901,Z5540,Z1901,Z1901⟩,⟨Z2694,Z6170,Z2694,Z2694⟩⟩,⟨⟨Z353,Z3915,Z7062,Z353⟩,⟨Z1285,(R (R Z5087 u86 86) u126 126),Z7724,Z1285⟩,⟨Z2107,(R Z5715 u36 36),Z2107,Z2107⟩,⟨(R Z2961 u122 122),Z6283,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R (R Z4274 u36 36) u86 86),(R Z7195 u104 104),(R (R u76 Z614 76) u92 92)⟩,⟨Z1469,(R Z5235 u84 84),(R Z7850 u122 122),Z1469⟩,⟨(R u76 Z2286 76),(R Z5820 u106 106),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 Z3233 63),(R (R Z6491 u92 92) u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4500 u48 48),(R Z7333 u92 92),(R u79 Z750 79)⟩,⟨(R Z1631 u24 24),(R (R Z5345 u86 86) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2505 u104 104),Z6042,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3493,(R Z6628 u122 122),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3730,Z6982,(R u1 Z213 1)⟩,⟨Z1075,(R (R Z4795 u48 48) u86 86),(R Z7644 u92 92),Z1075⟩,⟨Z1931,(R Z5562 u48 48),Z1931,Z1931⟩,⟨(R u113 Z2739 113),Z6202,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4048 u126 126),(R Z7107 u92 92),(R u1 Z421 1)⟩,⟨Z1301,(R Z5141 u106 106),(R Z7750 u104 104),Z1301⟩,⟨Z2143,(R (R Z5754 u36 36) u106 106),Z2143,Z2143⟩,⟨(R u127 Z3050 127),Z6327,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4322,(R Z7228 u92 92),(R u79 Z660 79)⟩,⟨Z1497,(R (R Z5267 u84 84) u126 126),Z1497,Z1497⟩,⟨Z2330,(R Z5837 u126 126),Z2330,Z2330⟩,⟨(R u127 Z3258 127),(R Z6532 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4548,Z7389,(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1735 u36 36),(R (R Z5377 u36 36) u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2533 113),(R Z6075 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3540,Z6660,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3561,(R Z6671 u122 122),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4564 u36 36) u106 106),(R Z7422 u122 122),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1759 u106 106),(R Z5382 u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2538 113),Z6082,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3738,Z6988,(R u65 Z232 65)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z4822 u48 48),(R Z7649 u92 92),(R (R Z1098 u24 24) u54 54)⟩,⟨Z1942,(R (R Z5571 u106 106) u126 126),Z1942,Z1942⟩,⟨(R u118 Z2791 118),(R Z6208 u104 104),(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R u65 Z440 65),Z4134,(R Z7112 u92 92),(R u65 Z440 65)⟩,⟨Z1306,(R Z5152 u36 36),Z7756,Z1306⟩,⟨Z2148,(R Z5759 u36 36),Z2148,Z2148⟩,⟨(R u127 Z3062 127),Z6336,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z690,(R Z4342 u106 106),(R Z7233 u92 92),Z690⟩,⟨Z1503,(R (R (R Z5273 u36 36) u48 48) u84 84),Z1503,Z1503⟩,⟨Z2341,(R (R Z5842 u106 106) u126 126),Z2341,Z2341⟩,⟨Z3264,Z6540,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,(R Z6708 u122 122),(R u65 Z30 65)⟩,⟨Z889,Z4628,(R Z7446 u104 104),Z889⟩,⟨Z1810,Z5418,Z1810,Z1810⟩,⟨(R u49 Z2597 49),Z6111,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z270,Z3830,(R Z7017 u104 104),Z270⟩,⟨(R u88 Z1216 88),(R (R Z4885 u48 48) u106 106),(R (R (R Z7672 u92 92) u104 104) u122 122),(R u88 Z1216 88)⟩,⟨Z1980,Z5606,Z1980,Z1980⟩,⟨(R u127 Z2841 127),Z6234,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4186 u126 126),Z7146,(R u76 Z486 76)⟩,⟨Z1355,(R Z5179 u48 48),(R Z7797 u104 104),Z1355⟩,⟨Z2215,(R (R Z5778 u36 36) u126 126),Z2215,Z2215⟩,⟨(R Z3118 u122 122),(R Z6445 u122 122),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z713,(R Z4408 u48 48),Z7254,Z713⟩,⟨Z1519,(R (R (R Z5297 u84 84) u106 106) u126 126),Z1519,Z1519⟩,⟨Z2368,(R (R Z5859 u48 48) u126 126),Z2368,Z2368⟩,⟨Z3320,(R Z6568 u122 122),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,Z6913,(R u65 Z67 65)⟩,⟨Z941,Z4688,(R Z7573 u92 92),Z941⟩,⟨Z1871,Z5510,Z1871,Z1871⟩,⟨Z2669,Z6148,Z2669,Z2669⟩⟩,⟨⟨(R u15 Z320 15),Z3875,(R Z7041 u92 92),(R u15 Z320 15)⟩,⟨Z1259,(R (R Z5069 u48 48) u84 84),Z7693,Z1259⟩,⟨Z2046,(R Z5670 u36 36),Z2046,Z2046⟩,⟨(R u118 (R u88 Z2898 88) 118),(R Z6267 u104 104),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4244 u84 84),(R Z7176 u92 92),(R u79 Z551 79)⟩,⟨Z1403,(R (R (R Z5207 u84 84) u86 86) u126 126),(R (R Z7826 u104 104) u122 122),Z1403⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z5803 u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨(R u127 Z3166 127),(R (R Z6468 u92 92) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4470,Z7284,(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5325 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5943,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,(R Z6604 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3701,Z6965,(R u65 Z129 65)⟩,⟨Z1038,(R Z4764 u48 48),Z7623,Z1038⟩,⟨Z1913,(R (R Z5547 u36 36) u48 48),Z1913,Z1913⟩,⟨(R Z2699 u84 84),Z6182,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u68 Z380 68),Z3994,Z7079,(R u68 Z380 68)⟩,⟨Z1290,(R Z5108 u106 106),Z7736,Z1290⟩,⟨(R Z2130 u106 106),(R Z5725 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2981,Z6300,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4288 u86 86) u106 106),Z7216,(R u15 Z630 15)⟩,⟨Z1480,(R (R Z5243 u48 48) u84 84),Z1480,Z1480⟩,⟨Z2300,Z5826,Z2300,Z2300⟩,⟨(R u63 Z3247 63),Z6500,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4520,(R (R Z7342 u92 92) u122 122),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5359 u48 48) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6054 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3505,(R Z6636 u104 104),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,Z6676,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4576 u36 36) u48 48),(R (R Z7427 u92 92) u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1765,(R Z5388 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2544 49),Z6088,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3746,(R Z6994 u104 104),(R u65 Z239 65)⟩,⟨Z1141,(R Z4859 u36 36),(R Z7656 u92 92),Z1141⟩,⟨Z1955,Z5579,Z1955,Z1955⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z6214,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4146,(R (R Z7117 u92 92) u122 122),(R u65 Z449 65)⟩,⟨Z1320,(R (R Z5156 u36 36) u126 126),(R Z7762 u122 122),Z1320⟩,⟨Z2152,(R Z5763 u36 36),Z2152,Z2152⟩,⟨Z3073,(R Z6348 u122 122),Z3073,Z3073⟩⟩,⟨⟨Z696,Z4358,Z7238,Z696⟩,⟨Z1507,(R Z5277 u84 84),Z1507,Z1507⟩,⟨Z2345,(R (R Z5846 u106 106) u126 126),Z2345,Z2345⟩,⟨(R u63 Z3269 63),Z6546,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z6895,Z35⟩,⟨(R Z914 u84 84),(R Z4648 u126 126),(R Z7470 u104 104),(R Z914 u84 84)⟩,⟨Z1815,(R Z5439 u48 48),Z1815,Z1815⟩,⟨(R u113 Z2622 113),Z6128,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z284,Z3843,Z7022,Z284⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4890 u48 48),(R (R Z7677 u92 92) u122 122),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2003,(R Z5615 u36 36),Z2003,Z2003⟩,⟨(R u127 Z2850 127),(R Z6246 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4198 u84 84),(R Z7155 u104 104),(R u76 Z497 76)⟩,⟨Z1381,(R (R Z5189 u48 48) u126 126),Z7803,Z1381⟩,⟨Z2224,(R (R Z5783 u36 36) u48 48),Z2224,Z2224⟩,⟨(R Z3122 u92 92),(R Z6452 u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z717,Z4422,(R Z7265 u104 104),Z717⟩,⟨Z1527,(R Z5305 u84 84),Z1527,Z1527⟩,⟨Z2378,(R Z5864 u48 48),Z2378,Z2378⟩,⟨Z3328,(R Z6576 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R Z6920 u92 92),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),Z4704,Z7584,(R Z966 u84 84)⟩,⟨Z1892,(R Z5522 u36 36),Z1892,Z1892⟩,⟨(R Z2673 u36 36),Z6155,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u79 Z335 79),Z3879,Z7047,(R u79 Z335 79)⟩,⟨Z1264,(R Z5075 u86 86),Z7708,Z1264⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z5688 u106 106),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u49 Z2921 49),Z6272,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4258 u86 86),(R Z7181 u104 104),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1412,(R Z5224 u84 84),(R Z7836 u122 122),Z1412⟩,⟨Z2273,(R Z5811 u48 48),Z2273,Z2273⟩,⟨(R Z3198 u54 54),(R Z6475 u92 92),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z743 79),Z4480,(R Z7291 u122 122),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5330 u36 36) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6032,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3456,Z6611,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3718,(R Z6974 u92 92),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1063,(R (R Z4774 u36 36) u84 84),(R Z7633 u92 92),Z1063⟩,⟨Z1922,(R Z5552 u106 106),Z1922,Z1922⟩,⟨(R u49 Z2718 49),Z6190,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),Z4008,Z7097,(R u88 (R u68 Z391 68) 88)⟩,⟨Z1294,(R Z5114 u126 126),Z7742,Z1294⟩,⟨Z2135,(R Z5732 u106 106),Z2135,Z2135⟩,⟨Z2989,Z6310,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4298 u48 48) u86 86),(R Z7220 u104 104),(R u79 Z646 79)⟩,⟨Z1490,(R (R Z5251 u84 84) u106 106),Z1490,Z1490⟩,⟨Z2317,Z5830,Z2317,Z2317⟩,⟨(R u127 Z3251 127),(R Z6508 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4532,Z7357,(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5366 u86 86) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2526 113),Z6062,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3527,(R Z6644 u104 104),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R Z6687 u122 122),(R u65 Z22 65)⟩,⟨Z864,Z4592,(R Z7431 u92 92),Z864⟩,⟨(R Z1788 u36 36),(R (R Z5401 u86 86) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2551 49),(R Z6098 u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z256,Z3773,Z6998,Z256⟩,⟨(R u88 Z1156 88),(R Z4866 u36 36),(R Z7662 u92 92),(R u88 Z1156 88)⟩,⟨Z1959,Z5584,Z1959,Z1959⟩,⟨(R u63 Z2814 63),Z6219,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z459,(R Z4164 u106 106),(R Z7130 u104 104),Z459⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5168 u48 48),(R Z7777 u104 104),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2156,(R (R Z5769 u36 36) u106 106),Z2156,Z2156⟩,⟨Z3086,Z6416,Z3086,Z3086⟩⟩,⟨⟨Z704,Z4370,Z7243,Z704⟩,⟨Z1511,(R (R Z5284 u84 84) u126 126),Z1511,Z1511⟩,⟨Z2354,(R Z5850 u106 106),Z2354,Z2354⟩,⟨(R u127 Z3296 127),Z6552,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,Z6902,(R u1 Z43 1)⟩,⟨Z923,(R (R Z4658 u48 48) u106 106),Z7476,Z923⟩,⟨(R u68 Z1848 68),(R Z5464 u36 36),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2633 113),Z6136,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z295,Z3854,Z7027,Z295⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4898 u48 48),(R Z7682 u92 92),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2024 u104 104),(R (R Z5637 u106 106) u126 126),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2882 u24 24) u54 54),Z6255,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨Z512,(R Z4206 u84 84),Z7160,Z512⟩,⟨(R Z1390 u92 92),(R (R Z5196 u84 84) u86 86),(R Z7811 u122 122),(R Z1390 u92 92)⟩,⟨Z2236,(R Z5789 u106 106),Z2236,Z2236⟩,⟨(R u63 Z3126 63),(R Z6458 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z721,(R Z4432 u36 36),(R Z7274 u104 104),Z721⟩,⟨(R Z1547 u86 86),(R Z5310 u84 84),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2396 u106 106),(R (R Z5871 u48 48) u126 126),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3380,Z6587,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,Z6933,(R u1 Z104 1)⟩,⟨Z974,(R Z4716 u48 48),Z7591,Z974⟩,⟨Z1897,(R Z5532 u36 36),Z1897,Z1897⟩,⟨Z2684,(R Z6166 u122 122),Z2684,Z2684⟩⟩,⟨⟨(R u79 Z344 79),Z3885,(R Z7052 u122 122),(R u79 Z344 79)⟩,⟨Z1273,(R (R Z5084 u48 48) u86 86),Z7719,Z1273⟩,⟨Z2096,(R Z5708 u36 36),Z2096,Z2096⟩,⟨(R u113 Z2955 113),Z6278,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4266 u86 86),Z7189,(R u76 Z604 76)⟩,⟨(R Z1418 u12 12),(R Z5230 u84 84),Z7843,(R Z1418 u12 12)⟩,⟨(R u76 Z2277 76),(R Z5817 u106 106),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3202 u54 54),(R Z6482 u92 92),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z747 79),Z4494,(R Z7320 u92 92),(R u79 Z747 79)⟩,⟨(R Z1628 u24 24),(R (R Z5339 u86 86) u126 126),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2502 u104 104),Z6038,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3488,Z6620,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z194,Z3726,(R Z6978 u92 92),Z194⟩,⟨(R Z1071 u86 86),(R Z4782 u84 84),(R Z7638 u92 92),(R Z1071 u86 86)⟩,⟨Z1926,(R Z5559 u106 106),Z1926,Z1926⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6196,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4036 u48 48),Z7102,(R u1 Z408 1)⟩,⟨Z1298,Z5136,(R Z7747 u122 122),Z1298⟩,⟨Z2140,(R Z5736 u106 106),Z2140,Z2140⟩,⟨(R u63 Z3037 63),Z6316,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4314,Z7224,(R u79 Z657 79)⟩,⟨Z1494,(R (R Z5261 u84 84) u106 106),Z1494,Z1494⟩,⟨Z2327,(R (R Z5834 u48 48) u126 126),Z2327,Z2327⟩,⟨(R u127 Z3255 127),Z6520,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4540 u48 48),(R Z7380 u104 104),(R u79 Z788 79)⟩,⟨Z1712,(R (R Z5373 u36 36) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2530 113),Z6068,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3536,Z6655,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R Z6699 u122 122),(R u65 Z26 65)⟩,⟨Z885,(R Z4608 u48 48),Z7439,Z885⟩,⟨Z1798,(R (R Z5412 u48 48) u86 86),Z1798,Z1798⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6103,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨Z263,Z3799,Z7011,Z263⟩,⟨(R u88 Z1162 88),Z4878,(R (R Z7667 u92 92) u104 104),(R u88 Z1162 88)⟩,⟨(R u118 Z1970 118),(R Z5597 u126 126),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u63 Z2826 63),Z6224,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4174 u48 48),Z7134,(R Z482 u12 12)⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R Z5174 u48 48) u106 106),Z7783,(R (R Z1340 u92 92) u122 122)⟩,⟨Z2197,(R (R (R Z5773 u36 36) u106 106) u126 126),Z2197,Z2197⟩,⟨Z3094,Z6430,Z3094,Z3094⟩⟩,⟨⟨Z708,Z4388,Z7249,Z708⟩,⟨Z1515,(R (R Z5293 u84 84) u106 106),Z1515,Z1515⟩,⟨Z2358,Z5855,Z2358,Z2358⟩,⟨(R u127 Z3300 127),Z6559,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3645,Z6907,(R u68 (R u65 Z63 65) 68)⟩,⟨Z935,(R (R Z4672 u106 106) u126 126),(R Z7485 u122 122),Z935⟩,⟨(R u68 Z1859 68),(R (R Z5493 u106 106) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2645,(R Z6143 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R Z299 u86 86),Z3866,(R Z7033 u122 122),(R Z299 u86 86)⟩,⟨Z1242,(R Z5062 u84 84),Z7689,Z1242⟩,⟨Z2029,Z5661,Z2029,Z2029⟩,⟨(R u118 Z2886 118),Z6260,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4226 u84 84) u106 106),(R Z7169 u122 122),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1396,(R (R Z5200 u84 84) u86 86),(R Z7820 u104 104),Z1396⟩,⟨Z2241,(R Z5797 u106 106),Z2241,Z2241⟩,⟨(R u127 Z3162 127),(R Z6463 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4454 u48 48),Z7279,(R u15 Z728 15)⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z5315 u86 86),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R (R Z2400 u106 106) u126 126),Z5915,(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨Z3399,(R Z6599 u122 122),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3694,Z6941,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1025,(R Z4732 u126 126),(R Z7604 u122 122),Z1025⟩,⟨Z1905,(R Z5541 u126 126),Z1905,Z1905⟩,⟨(R Z2695 u84 84),Z6172,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z357,Z3923,Z7063,Z357⟩,⟨Z1286,(R Z5095 u106 106),(R Z7726 u122 122),Z1286⟩,⟨Z2108,(R (R Z5716 u36 36) u126 126),Z2108,Z2108⟩,⟨Z2969,Z6284,Z2969,Z2969⟩⟩,⟨⟨Z618,(R (R Z4276 u36 36) u86 86),Z7197,Z618⟩,⟨Z1470,(R Z5236 u84 84),Z1470,Z1470⟩,⟨(R u76 Z2287 76),(R Z5821 u106 106),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3234 63),(R (R Z6492 u92 92) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4510 u126 126),(R (R Z7336 u92 92) u104 104),(R u79 Z751 79)⟩,⟨(R u88 Z1646 88),(R (R Z5348 u48 48) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2509 49),Z6043,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3495,(R Z6631 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3732,Z6983,(R u65 Z221 65)⟩,⟨Z1081,(R Z4797 u86 86),(R (R Z7645 u92 92) u104 104),Z1081⟩,⟨Z1933,Z5564,Z1933,Z1933⟩,⟨(R u113 Z2743 113),Z6203,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4122 u84 84),(R Z7108 u92 92),(R u1 Z423 1)⟩,⟨Z1302,Z5146,(R Z7751 u104 104),Z1302⟩,⟨Z2144,(R Z5755 u36 36),Z2144,Z2144⟩,⟨(R u127 Z3051 127),Z6328,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z669,Z4328,(R Z7229 u92 92),Z669⟩,⟨Z1499,(R (R Z5268 u36 36) u84 84),Z1499,Z1499⟩,⟨Z2331,(R Z5838 u106 106),Z2331,Z2331⟩,⟨(R u127 Z3259 127),Z6535,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4550 u126 126),(R Z7391 u122 122),(R u79 Z792 79)⟩,⟨(R Z1736 u36 36),(R (R (R Z5378 u36 36) u48 48) u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2534 113),(R Z6076 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3543,Z6663,Z3543,Z3543⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35186 ok35186)
