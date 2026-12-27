import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s32837 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 115454224236580) (lf 57349)) (node (lf 127005875364007) (lf 837765192095219736) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 1004384090159480844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990771) (lf 12818743400) (lf 1990771) (lf 1990771))) (node (node (lf 9731907719) (lf 13087014936) (lf 801732000922091558) (lf 9731907719)) (node (lf 855780147877691534) (lf 9150404808059149271080) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5704933397) (lf 122605479460884) (lf 5704933397) (lf 5704933397)) (node (lf 68727732019293) (lf 828737105206640648) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 720655664502898824) (lf 1135009371618508858) (lf 1062964968028782640) (lf 720655664502898824)) (node (lf 101717107859607) (lf 9150539919346505515054) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555817045) (lf 891817740988891178) (lf 53332555817045) (lf 53332555817045)) (node (lf 3260675) (lf 7453313345080875483148) (lf 3260675) (lf 3260675))) (node (node (lf 14832607393) (lf 1134986279256260624) (lf 7748515319844572790844) (lf 14832607393)) (node (lf 1548475) (lf 9298122900026426048596) (lf 1548475) (lf 1548475)) (node (lf 6912794663) (lf 103361878417468) (lf 6912794663) (lf 6912794663)) (node (lf 3440955) (lf 1062930883168043028) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3391869) (lf 882806686598234148) (lf 1335435)) (node (lf 57727112241161) (lf 864793387331960856) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315431437) (lf 1004411577950584844) (lf 7315431437) (lf 7315431437)) (node (lf 8121131093) (lf 666607514057605128) (lf 8121131093) (lf 8121131093))) (node (node (lf 11476787339) (lf 92369916264488) (lf 801734199945347114) (lf 11476787339)) (node (lf 11216124826914795094032) (lf 9298086847040151207976) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510330785941) (lf 101161445556260) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153060609606910140) (lf 945830696323792904) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 7748434236364146507923) (lf 1116999922857476160) (lf 7305793456577180106802) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 8855301946572114755638) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 122608700391472) (lf 794719) (lf 794719)) (node (lf 3293453) (lf 8707745985290935238668) (lf 3293453) (lf 3293453))) (node (node (lf 778267) (lf 8855220860888101011472) (lf 1062952873937961020) (lf 778267)) (node (lf 96716463925156082222497824) (lf 1080983764853325914) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7181262891) (lf 1062957271447494724) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 8117396136133673811988) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 819744752043212816) (lf 107759119400996) (lf 9463472261)) (node (lf 12349415560) (lf 1117005965339246616) (lf 12349415560) (lf 12349415560)) (node (lf 8781650092016033906830) (lf 105013292859412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781943) (lf 909801896485879816) (lf 16577781943) (lf 16577781943))) (node (node (lf 1171471) (lf 981880387217866798) (lf 891813885987192880) (lf 1171471)) (node (lf 3825623061) (lf 9150666016837537234984) (lf 3825623061) (lf 3825623061)) (node (lf 1108007568553853078) (lf 120952655151140) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056439) (lf 747674506507878412) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 981902379597906006) (lf 945853785262669874) (lf 14429642887)) (node (lf 136902151184567) (lf 7896161332227578953792) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925349) (lf 14966226992) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 1062926485121990668) (lf 3178789) (lf 3178789))) (node (node (lf 1826959) (lf 7896161305839299887120) (lf 1062957271447568452) (lf 1826959)) (node (lf 680003) (lf 1004393985495842824) (lf 680003) (lf 680003)) (node (lf 16175177957) (lf 1062972120894373958) (lf 16175177957) (lf 16175177957)) (node (lf 3277139) (lf 8707745989688981749780) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355786375) (lf 1134996725959720976) (lf 7785480228) (lf 13355786375)) (node (lf 12617859212) (lf 138546787385368) (lf 12617859212) (lf 12617859212)) (node (lf 133605361361107) (lf 882786897200971796) (lf 133605361361107) (lf 133605361361107)) (node (lf 2056315) (lf 945830694041813000) (lf 2056315) (lf 2056315))) (node (node (lf 1187857) (lf 100066497658934) (lf 990899676335603760) (lf 1187857)) (node (lf 7852236821) (lf 7822284274044454305838) (lf 7852236821) (lf 7852236821)) (node (lf 51133398278219) (lf 1004406082137194534) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034785) (lf 801717702841729036) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627475) (lf 1117024659922944112) (lf 882806689014251576) (lf 12550627475)) (node (lf 138001394393267) (lf 9150666030031676768320) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852597349) (lf 882806688410271800) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 747678905225494548) (lf 3359023) (lf 3359023))) (node (node (lf 1368227) (lf 9150666003643397701648) (lf 111058459885642) (lf 1368227)) (node (lf 12027736550504384708614) (lf 945860934235734024) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943791) (lf 115455701016658) (lf 16040943791) (lf 16040943791)) (node (lf 3473761) (lf 828753594659684388) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 286739) (lf 3506545) (lf 7785021476) (lf 286739)) (node (lf 8486322021408760414342) (lf 963865983540641816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 981897982089117834) (lf 1004393985764278284) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111830139851395719213236274) (lf 129750157590623) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11342585993) (lf 138551552344088) (lf 8707691956389057855526) (lf 11342585993)) (node (lf 8781505959233624260750) (lf 8855274917277769089064) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 122605479559188) (lf 64327135158293) (lf 64327135158293)) (node (lf 68726792364093) (lf 7305757404690416893960) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5570256915) (lf 954870336271843392) (lf 120954064437296) (lf 5570256915)) (node (lf 135801968418983) (lf 9150548926545760272430) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605909) (lf 1004418177033715754) (lf 68725718605909) (lf 68725718605909)) (node (lf 3326211) (lf 828739305035202572) (lf 3326211) (lf 3326211))) (node (node (lf 14832607373) (lf 7822176171160722800656) (lf 7453376421863937851452) (lf 14832607373)) (node (lf 16980123837) (lf 9150666041026793046100) (lf 16980123837) (lf 16980123837)) (node (lf 16577781927) (lf 1004411581708681284) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 7231925398996240449556) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 1062950674377408548) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 1116994970222805016) (lf 31338833158153) (lf 31338833158153)) (node (lf 1495254456089526284) (lf 1004418175020449804) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 2023543) (lf 6789068426640514777096) (lf 2023543) (lf 2023543))) (node (node (lf 13624500363) (lf 1080971124227833896) (lf 828760191729549360) (lf 13624500363)) (node (lf 92487031319406406267060242) (lf 8855392010868080934952) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 990909030104334484) (lf 107758515421220) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153060608667254972) (lf 74774576168968) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 10182981044251920580612) (lf 963883583041880142) (lf 882803390479368242) (lf 10182981044251920580612)) (node (lf 66524279136281) (lf 7822284280641524072506) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 122609103093808) (lf 1827035) (lf 1827035)) (node (lf 3490065) (lf 8707754992490189996044) (lf 3490065) (lf 3490065))) (node (node (lf 1319067) (lf 8855256889685120040976) (lf 7748542345840383574084) (lf 1319067)) (node (lf 96718788228421268019740704) (lf 1117024657037197408) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906726059) (lf 122608700784708) (lf 15906726059) (lf 15906726059)) (node (lf 3162443) (lf 7231970434992514236436) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 927831143100301328) (lf 108858631045156) (lf 13221601413)) (node (lf 10994736881380117200906) (lf 1117009263874179096) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1974417) (lf 1004393986301149204) (lf 1974417) (lf 1974417)) (node (lf 8121147497) (lf 1062924286098178056) (lf 8121147497) (lf 8121147497))) (node (node (lf 5301739535) (lf 107214061436974) (lf 101162049536048) (lf 5301739535)) (node (lf 7852236851) (lf 819750796135940142) (lf 7852236851) (lf 7852236851)) (node (lf 5839167513) (lf 14966128676) (lf 5839167513) (lf 5839167513)) (node (lf 2023663) (lf 846753699786424332) (lf 2023663) (lf 2023663))) (node (node (lf 1677893641) (lf 1117010366271782998) (lf 1062947375842918450) (lf 1677893641)) (node (lf 136352328261814) (lf 9298113881832055013440) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925351) (lf 882803388063408178) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 765693303332306964) (lf 3309861) (lf 3309861))) (node (node (lf 6509830169) (lf 9150539902853831098384) (lf 8707773038774536716358) (lf 6509830169)) (node (lf 1728707) (lf 122604673695752) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 945866985240674378) (lf 1957999) (lf 1957999)) (node (lf 3211609) (lf 909808495569223700) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13355901063) (lf 107214061027352) (lf 828753594659766310) (lf 13355901063)) (node (lf 15839232140) (lf 6715398561528040243240) (lf 15839232140) (lf 15839232140)) (node (lf 120410953375891) (lf 1004411578487455764) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599027) (lf 74774575710216) (lf 16980599027) (lf 16980599027))) (node (node (lf 26940249612301) (lf 1116992774085738550) (lf 909835981346619440) (lf 26940249612301)) (node (lf 11363716799950965997588) (lf 8855301942174068244526) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 121510733439179) (lf 1004418176765280294) (lf 121510733439179) (lf 121510733439179)) (node (lf 8657838145) (lf 909804095509233676) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698373275) (lf 756683904919994384) (lf 8117477220718175928376) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 963883576398102606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693637) (lf 945860937456959544) (lf 7315693637) (lf 7315693637)) (node (lf 3244337) (lf 747678909788897300) (lf 3244337) (lf 3244337))) (node (node (lf 1368103) (lf 819747494782369816) (lf 1062964968565866578) (lf 1368103)) (node (lf 15503909063) (lf 990866691188293640) (lf 15503909063) (lf 15503909063)) (node (lf 8855513644349823500462) (lf 115456506323026) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162467) (lf 91266444738596) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 891810587452260388) (lf 1204357)) (node (lf 31338833174565) (lf 1116988373152940056) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241738821) (lf 860288693293219852) (lf 6241738821) (lf 6241738821)) (node (lf 16846315699) (lf 6567671468958578475016) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885787659) (lf 837761900606865448) (lf 882796793409601574) (lf 2885787659)) (node (lf 35737416622097) (lf 7896071247040891846696) (lf 35737416622097) (lf 35737416622097)) (node (lf 7852433477) (lf 105014769303588) (lf 7852433477) (lf 7852433477)) (node (lf 114852675792889672121417788) (lf 846751504521461768) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10403094675) (lf 981890282822516800) (lf 6936804531906789441586) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 9150566940944269787182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402717) (lf 122606955954218) (lf 8389402717) (lf 8389402717)) (node (lf 3457287) (lf 8117414146134136815628) (lf 3457287) (lf 3457287))) (node (node (lf 990895282853200012) (lf 9150341744470226436112) (lf 8117477222917199183932) (lf 990895282853200012)) (node (lf 516155) (lf 9150566962934502342742) (lf 516155) (lf 516155)) (node (lf 13282196226605860044900) (lf 945863680263340100) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522881) (lf 801722104512135188) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3506559) (lf 909830483788398628) (lf 2483101701)) (node (lf 57728186064937) (lf 963875879145439256) (lf 57728186064937) (lf 57728186064937)) (node (lf 12322920488879339945998) (lf 76972794044428) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986667575) (lf 666607519426314248) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957189) (lf 819750800632234030) (lf 909824986230177840) (lf 1140957189)) (node (lf 133603213598867) (lf 8855401018067335692328) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761367) (lf 122608834625572) (lf 1761367) (lf 1761367)) (node (lf 1007727) (lf 6567707499954620760076) (lf 1007727) (lf 1007727))) (node (node (lf 1237015) (lf 1135020366734786638) (lf 7748524321546269409330) (lf 1237015)) (node (lf 3825541145) (lf 9150449853951027707962) (lf 3825541145) (lf 3825541145)) (node (lf 843877) (lf 122610311200816) (lf 843877) (lf 843877)) (node (lf 3195157) (lf 909804097522712588) (lf 3195157) (lf 3195157))) (node (node (lf 1826977) (lf 7822284257551779889168) (lf 909834884653596740) (lf 1826977)) (node (lf 1153027620231151800) (lf 860264503768612872) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846250155) (lf 945864779774967878) (lf 16846250155) (lf 16846250155)) (node (lf 3391821) (lf 8117414150532183326740) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1543577607) (lf 963877532305375248) (lf 111057654333476) (lf 1543577607)) (node (lf 12550758539) (lf 1080981565829988376) (lf 12550758539) (lf 12550758539)) (node (lf 63227757748243) (lf 122605479002132) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121032761) (lf 6936723444023752441864) (lf 8121032761) (lf 8121032761))) (node (node (lf 11745239183) (lf 1116999921649516590) (lf 891816085010481200) (lf 11745239183)) (node (lf 4094107685) (lf 7084387489496965791790) (lf 4094107685) (lf 4094107685)) (node (lf 8120967253) (lf 12818743332) (lf 8120967253) (lf 8120967253)) (node (lf 1958079) (lf 76972793561100) (lf 1958079) (lf 1958079))) (node (node (lf 1269787) (lf 1117012567442522202) (lf 7453331383668640809016) (lf 1269787)) (node (lf 1531963) (lf 9150548936441364922432) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 1004411580500721714) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 846758097832935444) (lf 3227943) (lf 3227943))) (node (node (lf 1319057) (lf 9150548910053085855760) (lf 108859436630086) (lf 1319057)) (node (lf 15369674949) (lf 882810539452432392) (lf 15369674949) (lf 15369674949)) (node (lf 7584210991) (lf 122609103339594) (lf 7584210991) (lf 7584210991)) (node (lf 3391835) (lf 945837293393559572) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13745036271623) (lf 105564055535640) (lf 909818389160394790) (lf 13745036271623)) (node (lf 61026049810471) (lf 7895990182247599030312) (lf 61026049810471) (lf 61026049810471)) (node (lf 8043744303020015894674) (lf 945860935041040404) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315739) (lf 7453286321284087955464) (lf 16846315739) (lf 16846315739))) (node (node (lf 10035244966473436872716) (lf 864793393975787578) (lf 108859436351536) (lf 10035244966473436872716)) (node (lf 65424633258007) (lf 927837187193028654) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003407855819) (lf 105014501474342) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018097) (lf 1062926485121531916) (lf 17249018097) (lf 17249018097))) (node (node (lf 12684845197) (lf 864770297587499024) (lf 945857084602859576) (lf 12684845197)) (node (lf 1548349) (lf 1080977167783559246) (lf 1548349) (lf 1548349)) (node (lf 6778560549) (lf 122607895380024) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 801722100888240148) (lf 3359031) (lf 3359031))) (node (node (lf 88859811120682653817520134) (lf 954855485616750616) (lf 129750157590632) (lf 88859811120682653817520134)) (node (lf 13356277897) (lf 122604674154504) (lf 13356277897) (lf 13356277897)) (node (lf 62129722695729) (lf 122610311299164) (lf 62129722695729) (lf 62129722695729)) (node (lf 3342691) (lf 846770192460890148) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 97863514603556) (lf 1204359)) (node (lf 26940786663433) (lf 100062001020952) (lf 26940786663433) (lf 26940786663433)) (node (lf 6241738765) (lf 882782499154460684) (lf 6241738765) (lf 6241738765)) (node (lf 8389566579) (lf 7453115184498247565320) (lf 8389566579) (lf 8389566579))) (node (node (lf 9597722763) (lf 878307491728326696) (lf 846770192460939306) (lf 9597722763)) (node (lf 62126769446953) (lf 9150449844055423057960) (lf 62126769446953) (lf 62126769446953)) (node (lf 51132995510293) (lf 14965669924) (lf 51132995510293) (lf 51132995510293)) (node (lf 141304224653533) (lf 891787500795248648) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14161207443) (lf 107215269396544) (lf 7453331380370105925682) (lf 14161207443)) (node (lf 3825655849) (lf 1135002771931267118) (lf 3825655849) (lf 3825655849)) (node (lf 14832853205) (lf 105015977410608) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 7453367388276404027404) (lf 3260681) (lf 3260681))) (node (node (lf 270359) (lf 7084333429808762830864) (lf 8707854098070271393852) (lf 270359)) (node (lf 1564859) (lf 1135024762163822678) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860028456) (lf 107764958167108) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3260741) (lf 7231952420594004721684) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630618117) (lf 107212047581200) (lf 1062952873400696868) (lf 4630618117)) (node (lf 101166412513416) (lf 1116998268757737496) (lf 101166412513416) (lf 101166412513416)) (node (lf 13893197967) (lf 1062972117002059788) (lf 13893197967) (lf 13893197967)) (node (lf 16712130743) (lf 828737101985251336) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155211) (lf 954858789453594670) (lf 1062947375842476080) (lf 1155211)) (node (lf 1089973376418857106) (lf 9298140890235679752232) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 118211661586583) (lf 115461539381284) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105591) (lf 7453151215494289850380) (lf 2105591) (lf 2105591))) (node (node (lf 5838921751) (lf 116561319559252) (lf 891810590539431986) (lf 5838921751)) (node (lf 66524816023593) (lf 1135009369001033786) (lf 66524816023593) (lf 66524816023593)) (node (lf 843843) (lf 129755190755376) (lf 843843) (lf 843843)) (node (lf 3424537) (lf 945832895347048460) (lf 3424537) (lf 3424537))) (node (node (lf 1826971) (lf 9150449830861283524624) (lf 945863681672626244) (lf 1826971)) (node (lf 1597507) (lf 666607518017028104) (lf 1597507) (lf 1597507)) (node (lf 8389533805) (lf 108864469794886) (lf 8389533805) (lf 8389533805)) (node (lf 3457359) (lf 7453367392674450538516) (lf 3457359) (lf 3457359)))) (node (node (node (lf 79187223900077411688054791) (lf 1080953530431176720) (lf 120953259130916) (lf 79187223900077411688054791)) (node (lf 12684976269) (lf 1117012562409111576) (lf 12684976269) (lf 12684976269)) (node (lf 102158438020455122562727954) (lf 1004400583371014164) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140754200477880) (lf 828737101985349640) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 11745222791) (lf 864791194952532022) (lf 1062952873400696880) (lf 11745222791)) (node (lf 7852204069) (lf 8855274920576303972398) (lf 7852204069) (lf 7852204069)) (node (lf 1549304248956272724) (lf 122606686961702) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8658067569) (lf 6567788564747913576460) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269907) (lf 136350381572192) (lf 7305793459875714990136) (lf 1269907)) (node (lf 94905178124558541550665754) (lf 9298140903429819285568) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990819) (lf 122607492726834) (lf 1990819) (lf 1990819)) (node (lf 3195179) (lf 945837291111481364) (lf 3195179) (lf 3195179))) (node (node (lf 303139) (lf 9298140877041540218896) (lf 945866980207509578) (lf 303139)) (node (lf 1630279) (lf 891787499385962504) (lf 1630279) (lf 1630279)) (node (lf 16175194343) (lf 111058459811914) (lf 16175194343) (lf 16175194343)) (node (lf 3318163) (lf 81371645935636) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061023700435124228) (lf 117658683621400) (lf 91267250126886) (lf 9740061023700435124228)) (node (lf 96218744414351) (lf 9150368779262130241576) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 990873288258060308) (lf 1744981) (lf 1744981)) (node (lf 16846119099) (lf 8707664918298619166728) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956873) (lf 107214866743354) (lf 1062960569982206000) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 7896161322331974303790) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 860288695306485802) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162371) (lf 8117369110137863028748) (lf 3162371) (lf 3162371))) (node (node (lf 12684894357) (lf 981863889643962384) (lf 1062950674377801784) (lf 12684894357)) (node (lf 8389140541) (lf 9298276019115222040654) (lf 8389140541) (lf 8389140541)) (node (lf 7449944167) (lf 990895278490615868) (lf 7449944167) (lf 7449944167)) (node (lf 3506487) (lf 891794094777827348) (lf 3506487) (lf 3506487))) (node (node (lf 100616656707719) (lf 1080956277062172696) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 105012488208392) (lf 1663051) (lf 1663051)) (node (lf 13577380161132188991536) (lf 120954064461916) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3260777) (lf 103358119936036) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 120952453464100) (lf 155653)) (node (lf 6715398561535624495238) (lf 864786790262095896) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129207314800843) (lf 105012755988492) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679251) (lf 7785480287) (lf 7852679251) (lf 7852679251))) (node (node (lf 11342520455) (lf 131952334995480) (lf 7231952430489609371686) (lf 11342520455)) (node (lf 1071961176664260774) (lf 9297978760649094119464) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045651) (lf 1062930883168428052) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329366109) (lf 8707691939896383438856) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1204243) (lf 1135014320964337722) (lf 115456506216496) (lf 1204243)) (node (lf 135802102669479) (lf 9298113871936450363438) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 1004411579963850794) (lf 6510321755) (lf 6510321755)) (node (lf 3285391) (lf 8117396131735627300876) (lf 3285391) (lf 3285391))) (node (node (lf 12684796045) (lf 6420223621556246741008) (lf 8117450201319434911804) (lf 12684796045)) (node (lf 16980091067) (lf 1080980466318442580) (lf 16980091067) (lf 16980091067)) (node (lf 16040911047) (lf 122608163913788) (lf 16040911047) (lf 16040911047)) (node (lf 3522875) (lf 81371645476884) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3416479) (lf 891813885987192868) (lf 1597579)) (node (lf 31339370061861) (lf 954865381221548056) (lf 31339370061861) (lf 31339370061861)) (node (lf 7315628045) (lf 909832137485139980) (lf 7315628045) (lf 7315628045)) (node (lf 8389566565) (lf 6124985639985762959368) (lf 8389566565) (lf 8389566565))) (node (node (lf 13624270987) (lf 92365419733032) (lf 7231952432688632627242) (lf 13624270987)) (node (lf 1466419) (lf 7896161319033439420456) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 105015977410596) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153060609606779068) (lf 990866691792273416) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1220629) (lf 1135012670153392192) (lf 7453367409167124955186) (lf 1220629)) (node (lf 66524816023607) (lf 9150449851752004452406) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 108864469516336) (lf 778331) (lf 778331)) (node (lf 3326221) (lf 882782500563746828) (lf 3326221) (lf 3326221))) (node (node (lf 188431) (lf 9150368766067990708240) (lf 7453376426261984362564) (lf 188431)) (node (lf 96718788228421268288241712) (lf 1117012562409160794) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040960235) (lf 1062972120760156228) (lf 16040960235) (lf 16040960235)) (node (lf 3260743) (lf 828743702276407316) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000343173) (lf 837759150552727568) (lf 1062957271447273508) (lf 10000343173)) (node (lf 1400875) (lf 963886874261880856) (lf 1400875) (lf 1400875)) (node (lf 1974479) (lf 81370236092436) (lf 1974479) (lf 1974479)) (node (lf 16577650871) (lf 945830694041714696) (lf 16577650871) (lf 16577650871))) (node (node (lf 1140973579) (lf 95663954444323) (lf 909828284765110320) (lf 1140973579)) (node (lf 7852204083) (lf 9298239969427482083368) (lf 7852204083) (lf 7852204083)) (node (lf 9076798001593970114710) (lf 122610311200804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056431) (lf 76969035464716) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 117658683703382) (lf 945853786067976242) (lf 14429905047)) (node (lf 136901614297257) (lf 954868680561950784) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990885) (lf 860288695843356722) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 76973599424524) (lf 3195173) (lf 3195173))) (node (node (lf 8191210140627507527822) (lf 8043735258429244735504) (lf 107759925002308) (lf 8191210140627507527822)) (node (lf 1614019) (lf 860280996443275272) (lf 1614019) (lf 1614019)) (node (lf 16980517101) (lf 108864469893190) (lf 16980517101) (lf 16980517101)) (node (lf 3293523) (lf 882786898610257940) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11208351879) (lf 92369915805720) (lf 129750157590564) (lf 11208351879)) (node (lf 15839232170) (lf 1117024657037197336) (lf 15839232170) (lf 15839232170)) (node (lf 120410819158163) (lf 1004410478975811604) (lf 120410819158163) (lf 120410819158163)) (node (lf 8389615707) (lf 990866690986606600) (lf 8389615707) (lf 8389615707))) (node (node (lf 9346855575561) (lf 107214598307894) (lf 107759119401008) (lf 9346855575561)) (node (lf 7852040213) (lf 7896071250339426730030) (lf 7852040213) (lf 7852040213)) (node (lf 104576584825608357357961290) (lf 1004410480183771174) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8658034753) (lf 828739301008605196) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111123) (lf 1117024662070427760) (lf 8707746009480191049784) (lf 14698111123)) (node (lf 138001394393259) (lf 9298239982621621616704) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047258181) (lf 891817741928415288) (lf 7047258181) (lf 7047258181)) (node (lf 3457327) (lf 6789149498030877360148) (lf 3457327) (lf 3457327))) (node (node (lf 1400995) (lf 9298239956233342550032) (lf 1062960570519355466) (lf 1400995)) (node (lf 14430101703) (lf 945830694914506760) (lf 14430101703) (lf 14430101703)) (node (lf 16040911055) (lf 122609640210514) (lf 16040911055) (lf 16040911055)) (node (lf 3490145) (lf 846767993437601828) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 828760191729549348) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 981880382318559256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053955576127045770) (lf 105012756086796) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880275) (lf 129757338304620) (lf 16577880275) (lf 16577880275))) (node (node (lf 756683911430455428) (lf 783718705078321192) (lf 7231970444888118886438) (lf 756683911430455428)) (node (lf 35737416622121) (lf 9150422822457658785832) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241820741) (lf 105014500835364) (lf 6241820741) (lf 6241820741)) (node (lf 114852675792889672658419804) (lf 8117414143935113560072) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5570453523) (lf 963875879145439267) (lf 129749620686896) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 9298122879135705120814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369947) (lf 122606955855914) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 7231970430594467725324) (lf 3350935) (lf 3350935))) (node (node (lf 846764701211852940) (lf 7895963147455695224848) (lf 891816087292264508) (lf 846764701211852940)) (node (lf 16980123837) (lf 9298239993616737894484) (lf 16980123837) (lf 16980123837)) (node (lf 15503777959) (lf 909834889686761540) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 7305712375291212873748) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3383707) (lf 101162854842404) (lf 1089541)) (node (lf 57728185999397) (lf 1135009369000722456) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 990868890211549196) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 6936642379230459625480) (lf 8121147479) (lf 8121147479))) (node (node (lf 7453250302387237781643) (lf 1116985077504344104) (lf 846774590507466800) (lf 7453250302387237781643)) (node (lf 102816619585683) (lf 9150539916047970631720) (lf 102816619585683) (lf 102816619585683)) (node (lf 120960574963860) (lf 122608700391460) (lf 120960574963860) (lf 120960574963860)) (node (lf 1056891) (lf 1062924286635638792) (lf 1056891) (lf 1056891))) (node (node (lf 14295408787) (lf 113260637192270) (lf 8707746006181656166450) (lf 14295408787)) (node (lf 4362543145) (lf 8043645209526441345082) (lf 4362543145) (lf 4362543145)) (node (lf 1827031) (lf 115461539381296) (lf 1827031) (lf 1827031)) (node (lf 3522833) (lf 891789699818504204) (lf 3522833) (lf 3522833))) (node (node (lf 1319063) (lf 9150404794865009737744) (lf 8117477227315245695044) (lf 1319063)) (node (lf 106115557171361) (lf 1135039055815114848) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040943819) (lf 909835982755938374) (lf 16040943819) (lf 16040943819)) (node (lf 3195211) (lf 7305757411287486660628) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 954852740864573456) (lf 1062958370958917668) (lf 13221666949)) (node (lf 12550791339) (lf 1135023662652096536) (lf 12550791339) (lf 12550791339)) (node (lf 16107815056) (lf 860280997248581652) (lf 16107815056) (lf 16107815056)) (node (lf 8121131113) (lf 74774575611912) (lf 8121131113) (lf 8121131113))) (node (node (lf 5301985295) (lf 1080959579020197934) (lf 1062950674377408560) (lf 5301985295)) (node (lf 3422855189) (lf 8855256906177794457646) (lf 3422855189) (lf 3422855189)) (node (lf 8120967255) (lf 129755190755364) (lf 8120967255) (lf 8120967255)) (node (lf 2023647) (lf 882782497342259212) (lf 2023647) (lf 2023647))) (node (node (lf 3825410069) (lf 1117010368419266646) (lf 97864320352306) (lf 3825410069)) (node (lf 136351858475176) (lf 8043744292016778559552) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990887) (lf 882810542271004722) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 81367081975828) (lf 3326245) (lf 3326245))) (node (node (lf 4362346513) (lf 9298113855443775946768) (lf 909835984165224518) (lf 4362346513)) (node (lf 1613893) (lf 860285394489851912) (lf 1613893) (lf 1613893)) (node (lf 7584211051) (lf 1004418179181199434) (lf 7584211051) (lf 7584211051)) (node (lf 3277145) (lf 8707773011286746021908) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13356032135) (lf 100066497314840) (lf 846767993437683750) (lf 13356032135)) (node (lf 1433647) (lf 6862972514117985091624) (lf 1433647) (lf 1433647)) (node (lf 133605092909203) (lf 909832138022010900) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980599019) (lf 6936777487219280986120) (lf 16980599019) (lf 16980599019))) (node (node (lf 26940249612297) (lf 1116999922186387510) (lf 945864778902454320) (lf 26940249612297)) (node (lf 1499191) (lf 9150449847353957941294) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 1004423674323501094) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050873) (lf 945832893065068556) (lf 17249050873) (lf 17249050873))) (node (node (lf 10403094669) (lf 783705503086870544) (lf 909828286778523704) (lf 10403094669)) (node (lf 9224227824150620029082) (lf 9150548944137946316878) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693605) (lf 990896933730746424) (lf 7315693605) (lf 7315693605)) (node (lf 3162419) (lf 6567806583544469602324) (lf 3162419) (lf 3162419))) (node (node (lf 30239724216359) (lf 837761893560287256) (lf 1062970465587101788) (lf 30239724216359)) (node (lf 14430036103) (lf 1004423672310235144) (lf 14430036103) (lf 14430036103)) (node (lf 1974385) (lf 122609640308818) (lf 1974385) (lf 1974385)) (node (lf 3195235) (lf 91267250044964) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 909824986230177828) (lf 1335429)) (node (lf 22542605918217) (lf 1135002771930857496) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315480645) (lf 828739303625916428) (lf 7315480645) (lf 7315480645)) (node (lf 16309182643) (lf 6789032397843495747592) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033271307) (lf 864783491727163427) (lf 882796794214907942) (lf 5033271307)) (node (lf 62126769446959) (lf 8043645199630836695080) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704818709) (lf 122606955348004) (lf 5704818709) (lf 5704818709)) (node (lf 114852675792886373586534460) (lf 7453367386077380771848) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12013707411) (lf 981891934036115520) (lf 828760194950823986) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 9298140893534214635566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369941) (lf 105015306240048) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 846753702739410956) (lf 3178761) (lf 3178761))) (node (node (lf 990895282450497676) (lf 9297915697060171284496) (lf 909830485801779260) (lf 990895282450497676)) (node (lf 516151) (lf 9298140915524447191126) (lf 516151) (lf 516151)) (node (lf 13282160193960349040680) (lf 1004418178778546244) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3547567) (lf 8707664924895688933396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 945859281344233508) (lf 4630585349)) (node (lf 57727649128457) (lf 981890277923356696) (lf 57727649128457) (lf 57727649128457)) (node (lf 12322920488879339913230) (lf 122604942589964) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130803) (lf 747672307484622856) (lf 16712130803) (lf 16712130803))) (node (node (lf 1206973497100812292) (lf 837765199141748782) (lf 945853783786012720) (lf 1206973497100812292)) (node (lf 837769598262853778) (lf 9150548923247225389096) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5839151175) (lf 111063492804644) (lf 5839151175) (lf 5839151175)) (node (lf 974959) (lf 6789068428839538032652) (lf 974959) (lf 974959))) (node (node (lf 3691192343) (lf 1135020368882270286) (lf 8117459203021131530290) (lf 3691192343)) (node (lf 8120639529) (lf 9298113878533520130106) (lf 8120639529) (lf 8120639529)) (node (lf 876645) (lf 12818645040) (lf 876645) (lf 876645)) (node (lf 3277077) (lf 8707773006888699510796) (lf 3277077) (lf 3277077))) (node (node (lf 1269911) (lf 7896071233846752313360) (lf 8117513256112264724548) (lf 1269911)) (node (lf 9445602264933595545760) (lf 630578720997998600) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15772246187) (lf 1004418178912763974) (lf 15772246187) (lf 15772246187)) (node (lf 3457357) (lf 846758100785922068) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617319431) (lf 981874338628845584) (lf 1062960569982205988) (lf 2617319431)) (node (lf 15772115115) (lf 1117010363385823256) (lf 15772115115) (lf 15772115115)) (node (lf 102158438020456222141603906) (lf 801722101760671764) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 113643749955258445950943288) (lf 747672311913824264) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892722831) (lf 1135002774548742190) (lf 945859281344233520) (lf 13892722831)) (node (lf 4094107669) (lf 7822257252446690033710) (lf 4094107669) (lf 4094107669)) (node (lf 6510256153) (lf 7785406500) (lf 6510256153) (lf 6510256153)) (node (lf 9445859000902036996286) (lf 1062926485121433612) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959644179) (lf 1135026965952036954) (lf 846777891995222072) (lf 3959644179)) (node (lf 32439015923739) (lf 9298122889031309770816) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925315) (lf 909832140035276850) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 882786895388770324) (lf 3309863) (lf 3309863))) (node (node (lf 1581217) (lf 9298122862643030704144) (lf 1062958371496099910) (lf 1581217)) (node (lf 14295801989) (lf 882780300131205128) (lf 14295801989) (lf 14295801989)) (node (lf 7449960527) (lf 1062960575552520266) (lf 7449960527) (lf 7449960527)) (node (lf 3473755) (lf 990873288862040084) (lf 3473755) (lf 3473755)))) (node (node (node (lf 22541129293831) (lf 107215269134360) (lf 990883183661023270) (lf 22541129293831)) (node (lf 91277957943850287122169870) (lf 8043564134837543878696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929188018558074372242) (lf 945837291984273428) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315707) (lf 7748434226463977652232) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035244966473436872712) (lf 878307492936286266) (lf 945866977925742640) (lf 10035244966473436872712)) (node (lf 93694038668630720082395158) (lf 8855364992568851546158) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 120410684874907) (lf 122606687518758) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018049) (lf 76973598965772) (lf 17249018049) (lf 17249018049))) (node (node (lf 14832328845) (lf 927820693310210064) (lf 990893080071340088) (lf 14832328845)) (node (lf 4362575931) (lf 1117005965339394126) (lf 4362575931) (lf 4362575931)) (node (lf 15906676933) (lf 105015709433912) (lf 15906676933) (lf 15906676933)) (node (lf 3408183) (lf 828743699055116308) (lf 3408183) (lf 3408183))) (node (node (lf 100617059377319) (lf 963862685005709336) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630345) (lf 1062954524547579912) (lf 1630345) (lf 1630345)) (node (lf 13577312605488510992432) (lf 1062970465587028060) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3178857) (lf 93466273333284) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1062947375842476068) (lf 1335431)) (node (lf 57727649128487) (lf 1080963973643681816) (lf 57727649128487) (lf 57727649128487)) (node (lf 7315480589) (lf 1004410478438940684) (lf 7315480589) (lf 7315480589)) (node (lf 7852679253) (lf 630578721601978376) (lf 7852679253) (lf 7852679253))) (node (node (lf 10403029131) (lf 963862690173468712) (lf 93466273382442) (lf 10403029131)) (node (lf 62125695639569) (lf 9298023796645367906344) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327672045589) (lf 105015306240036) (lf 64327672045589) (lf 64327672045589)) (node (lf 141304224653501) (lf 909801898499457032) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12013756563) (lf 1080969474624847936) (lf 8117414167024857743410) (lf 12013756563)) (node (lf 3825655833) (lf 9150666020136072118318) (lf 3825655833) (lf 3825655833)) (node (lf 16980353243) (lf 103360468844592) (lf 16980353243) (lf 16980353243)) (node (lf 3293449) (lf 7748515293456293724172) (lf 3293449) (lf 3293449))) (node (node (lf 270351) (lf 7822203192758487072784) (lf 990895279899902012) (lf 270351)) (node (lf 1564855) (lf 9150666042126304673878) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 107759119622212) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 7305739396888977145876) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483200005) (lf 756694357259911184) (lf 103361878130724) (lf 2483200005)) (node (lf 12349415590) (lf 1135012667535654936) (lf 12349415590) (lf 12349415590)) (node (lf 16040714439) (lf 105012756643852) (lf 16040714439) (lf 16040714439)) (node (lf 16577880279) (lf 846751500763168776) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940485) (lf 954870335063883822) (lf 97864319909936) (lf 9731940485)) (node (lf 8929061901273685835922) (lf 1080956277062631464) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951430) (lf 115455096930340) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105583) (lf 666609717644263436) (lf 2105583) (lf 2105583))) (node (node (lf 12282159251) (lf 1080980471888609364) (lf 909824988243640370) (lf 12282159251)) (node (lf 66524816023577) (lf 9298276008120105762874) (lf 66524816023577) (lf 66524816023577)) (node (lf 942187) (lf 129757338239024) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 990868890815528972) (lf 3359007) (lf 3359007))) (node (node (lf 1237135) (lf 9298023783451228373008) (lf 990899677141106756) (lf 1237135)) (node (lf 565315) (lf 1004384089891045384) (lf 565315) (lf 565315)) (node (lf 13429788193594314408036) (lf 108858631249990) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490127) (lf 7748515297854340235284) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9597689991) (lf 1080971122617221136) (lf 1062970465587003428) (lf 9597689991)) (node (lf 15906349227) (lf 1135026961187029016) (lf 15906349227) (lf 15906349227)) (node (lf 120410953392339) (lf 860288693830090772) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712122552) (lf 846751500763267080) (lf 16712122552) (lf 16712122552))) (node (node (lf 13892706439) (lf 878307492667850806) (lf 103361878130736) (lf 13892706439)) (node (lf 7852204053) (lf 9150422825756193669166) (lf 7852204053) (lf 7852204053)) (node (lf 1549291054145634328) (lf 860285396503117862) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8658067553) (lf 6789149493632830849036) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269899) (lf 136352529055840) (lf 7453367412465659838520) (lf 1269899)) (node (lf 94905178124558541550600218) (lf 1080969471202164800) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8929278100447367282850) (lf 1062954527366152242) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244331) (lf 81370840072212) (lf 3244331) (lf 3244331))) (node (node (lf 319523) (lf 1080943082923098128) (lf 990902975675990090) (lf 319523)) (node (lf 12027736550504854511682) (lf 1004411577682149384) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194319) (lf 122609103437898) (lf 16175194319) (lf 16175194319)) (node (lf 3375457) (lf 1062930883705405460) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740061028098481635332) (lf 117660831105048) (lf 6936777503711955402790) (lf 9740061028098481635332)) (node (lf 131403384971431) (lf 9297942731852075089960) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241820755) (lf 1004423673115541524) (lf 6241820755) (lf 6241820755)) (node (lf 9298289549712696230074) (lf 801715508247674888) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731940489) (lf 1080966176089964602) (lf 111058459639856) (lf 9731940489)) (node (lf 101717107957927) (lf 8043735274921919152174) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 882810541734133802) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3187075) (lf 801717706465624076) (lf 3187075) (lf 3187075))) (node (node (lf 14832378005) (lf 79171279847440) (lf 101162855235640) (lf 14832378005)) (node (lf 12953559227) (lf 963886874932985940) (lf 12953559227) (lf 12953559227)) (node (lf 7047274567) (lf 122608163815484) (lf 7047274567) (lf 7047274567)) (node (lf 3522871) (lf 909808493555744788) (lf 3522871) (lf 3522871))) (node (node (lf 127005875314855) (lf 1116985074618007576) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107553867) (lf 74774576095240) (lf 6107553867) (lf 6107553867)) (node (lf 16175194349) (lf 122610311397468) (lf 16175194349) (lf 16175194349)) (node (lf 3309929) (lf 107756703318052) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 90119) (lf 3457393) (lf 6979715108) (lf 90119)) (node (lf 8486322024707362447522) (lf 927837185984806936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129207314768011) (lf 76972189581324) (lf 129207314768011) (lf 129207314768011)) (node (lf 7852679219) (lf 14966227048) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731907717) (lf 136350381572120) (lf 7305739406784581795878) (lf 9731907717)) (node (lf 1071961176664260750) (lf 7084387486198430908456) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158341) (lf 1062972117538930708) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329366077) (lf 828737106011947016) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3422724115) (lf 927847087293972544) (lf 120953259130928) (lf 3422724115)) (node (lf 135802102669463) (lf 963865984212058158) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725987057755) (lf 1004413778987139114) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293443) (lf 828739304229896204) (lf 3293443) (lf 3293443))) (node (node (lf 14832279693) (lf 6862945479326081286160) (lf 882808888037507132) (lf 14832279693)) (node (lf 16980091067) (lf 1117009263874277460) (lf 16980091067) (lf 16980091067)) (node (lf 16040911015) (lf 891820491177246788) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 6789203541226405904404) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3506557) (lf 990893079265738788) (lf 1335443)) (node (lf 26940786647049) (lf 963872580610506776) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495254456089526340) (lf 1004413776973873164) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 8389566549) (lf 666607514862911496) (lf 8389566549) (lf 8389566549))) (node (node (lf 11476885643) (lf 107213658783784) (lf 8707691958588081111082) (lf 11476885643)) (node (lf 3959873587) (lf 8043735271623384268840) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 122608163455012) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445872513899808129212) (lf 990866692597579784) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1677893637) (lf 1135014321366990912) (lf 7748515314347014651954) (lf 1677893637)) (node (lf 31339772715033) (lf 9298023804341949300790) (lf 31339772715033) (lf 31339772715033)) (node (lf 778327) (lf 108858027065392) (lf 778327) (lf 778327)) (node (lf 3375377) (lf 7453376395475658784780) (lf 3375377) (lf 3375377))) (node (node (lf 778263) (lf 9297942718657935556624) (lf 8707755023276515573828) (lf 778263)) (node (lf 96718788228421268288241696) (lf 9150666044325327929434) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846266603) (lf 107764958265412) (lf 16846266603) (lf 16846266603)) (node (lf 3293511) (lf 8707691946493453205524) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 864780748316999696) (lf 107759924707364) (lf 13221568645)) (node (lf 32438747488267) (lf 116554675683352) (lf 32438747488267) (lf 32438747488267)) (node (lf 1695889) (lf 122605478903828) (lf 1695889) (lf 1695889)) (node (lf 9150697582724241866934) (lf 990866690986508296) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1140973575) (lf 95668451147822) (lf 945857082320945200) (lf 1140973575)) (node (lf 4094058533) (lf 9298275998224501112872) (lf 4094058533) (lf 4094058533)) (node (lf 6510272597) (lf 12818645028) (lf 6510272597) (lf 6510272597)) (node (lf 2056415) (lf 801717702841630732) (lf 2056415) (lf 2056415))) (node (node (lf 963870385950048390) (lf 117660831187030) (lf 990889781536456754) (lf 963870385950048390)) (node (lf 136902151184553) (lf 8855392024062220468288) (lf 136902151184553) (lf 136902151184553)) (node (lf 1876163) (lf 846774592856358962) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 1062926485658894348) (lf 3227941) (lf 3227941))) (node (node (lf 2214797329) (lf 954842292282884112) (lf 1062957271984472132) (lf 2214797329)) (node (lf 1630403) (lf 1004396184519131144) (lf 1630403) (lf 1630403)) (node (lf 16980484325) (lf 108859436556358) (lf 16980484325) (lf 16980484325)) (node (lf 3342675) (lf 891794097059708948) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355835527) (lf 107213658325016) (lf 765703199339659302) (lf 13355835527)) (node (lf 15839084684) (lf 1135039055815114776) (lf 15839084684) (lf 15839084684)) (node (lf 133604958691475) (lf 891817739512496148) (lf 133604958691475) (lf 133604958691475)) (node (lf 8389615675) (lf 74773770403848) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143082815497) (lf 1080963977066709046) (lf 1062957271447273520) (lf 18143082815497)) (node (lf 11363716799950966112292) (lf 8043645202929371578414) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 104576584825608357357961242) (lf 1004411579695415334) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657969249) (lf 882782497342357516) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627467) (lf 1135039060579942512) (lf 882806689819557944) (lf 12550627467)) (node (lf 102816351084699) (lf 9298276011418640646208) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258149) (lf 1004411580903374904) (lf 7047258149) (lf 7047258149)) (node (lf 3506479) (lf 6936723450620822208532) (lf 3506479) (lf 3506479))) (node (node (lf 1466531) (lf 9298275985030361579536) (lf 990907374527807570) (lf 1466531)) (node (lf 15503843527) (lf 1004418174752014344) (lf 15503843527) (lf 15503843527)) (node (lf 16040911023) (lf 1062972121699680338) (lf 16040911023) (lf 16040911023)) (node (lf 3514795) (lf 882796790993436708) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3539315) (lf 846774590507466788) (lf 1106053)) (node (lf 1384489) (lf 95663954444312) (lf 1384489) (lf 1384489)) (node (lf 1053962173196812426) (lf 122604942131212) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880243) (lf 630578717038575624) (lf 16577880243) (lf 16577880243))) (node (node (lf 1138699) (lf 878297596123529256) (lf 846767996390572070) (lf 1138699)) (node (lf 26941189333009) (lf 7600923341861002149928) (lf 26941189333009) (lf 26941189333009)) (node (lf 7852499029) (lf 91265840758820) (lf 7852499029) (lf 7852499029)) (node (lf 114852675792889672658419772) (lf 846751503716155400) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 82814444134824463330082835) (lf 963875884313002048) (lf 7785480240) (lf 82814444134824463330082835)) (node (lf 9076653869361651925158) (lf 981880382721572910) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 105014769909802) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 7305757406889440149516) (lf 3482023) (lf 3482023))) (node (node (lf 990879889287708812) (lf 756683908678221840) (lf 891816088097570876) (lf 990879889287708812)) (node (lf 2072765) (lf 9298276022413756923988) (lf 2072765) (lf 2072765)) (node (lf 1108016365720617126) (lf 909834883244310596) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3473729) (lf 7748434233061047418900) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 3408255) (lf 882808885621522468) (lf 872488965)) (node (lf 57727112224777) (lf 927847081589604376) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197556295) (lf 1004423672578670604) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147447) (lf 7231790284410349322248) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 1116999921246863400) (lf 882803388063301680) (lf 1155085)) (node (lf 133603213631667) (lf 9298113868637915480104) (lf 133603213631667) (lf 133603213631667)) (node (lf 117112082825364) (lf 108864469516324) (lf 117112082825364) (lf 117112082825364)) (node (lf 1056879) (lf 666609713080860684) (lf 1056879) (lf 1056879))) (node (node (lf 14295408773) (lf 113262784675918) (lf 882803391284674610) (lf 14295408773)) (node (lf 4362543129) (lf 864793389479493690) (lf 4362543129) (lf 4362543129)) (node (lf 1827023) (lf 122609640030256) (lf 1827023) (lf 1827023)) (node (lf 3391763) (lf 7748542315054057996300) (lf 3391763) (lf 3391763))) (node (node (lf 1319055) (lf 7084387473004291375120) (lf 909834883848290372) (lf 1319055)) (node (lf 141300197728441) (lf 1135043453861691488) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943787) (lf 1004413780866187334) (lf 16040943787) (lf 16040943787)) (node (lf 3342667) (lf 7453331363877431509012) (lf 3342667) (lf 3342667)))) (node (node (node (lf 882786900221427845) (lf 954870333050617872) (lf 108859436351524) (lf 882786900221427845)) (node (lf 11745452171) (lf 981902372551442456) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 1004396185324437524) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 747672308155727880) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956875) (lf 1080971124630487086) (lf 101162854842416) (lf 9731956875)) (node (lf 7852154917) (lf 9150404811357684154414) (lf 7852154917) (lf 7852154917)) (node (lf 6510272537) (lf 129749620613156) (lf 6510272537) (lf 6510272537)) (node (lf 2023615) (lf 909804095509135372) (lf 2023615) (lf 2023615))) (node (node (lf 3825410057) (lf 1135024766928781398) (lf 1062947376379822130) (lf 3825410057)) (node (lf 1116998273120780456) (lf 963875879816708160) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1892547) (lf 1004410480989077554) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 801722100888141844) (lf 3162407) (lf 3162407))) (node (node (lf 6509830161) (lf 963849491537641488) (lf 990900776652734534) (lf 6509830161)) (node (lf 6778691653) (lf 1004400582565707784) (lf 6778691653) (lf 6778691653)) (node (lf 7584211047) (lf 1004423676739420234) (lf 7584211047) (lf 7584211047)) (node (lf 3293529) (lf 909808496374530068) (lf 3293529) (lf 3293529)))) (node (node (node (lf 7305658333200028598407) (lf 107214597963800) (lf 882796790993518630) (lf 7305658333200028598407)) (node (lf 26941189349415) (lf 7084333443002902364200) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605361344659) (lf 909808494965243924) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599003) (lf 7231925392399170682888) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035172900632860393480) (lf 1135007172595253302) (lf 990900775847247920) (lf 10035172900632860393480)) (node (lf 30239992635415) (lf 9298023799943902789678) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439131) (lf 122606687420454) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249050865) (lf 990868890009862156) (lf 17249050865) (lf 17249050865))) (node (node (lf 12684845205) (lf 819734300642705424) (lf 8707773031077955321912) (lf 12684845205)) (node (lf 9224227824150619963546) (lf 9298122896727891165262) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564549) (lf 105015709335608) (lf 7852564549) (lf 7852564549)) (node (lf 3375413) (lf 765693307493105684) (lf 3375413) (lf 3375413))) (node (node (lf 88859811120685952419553314) (lf 864783491727163416) (lf 120954064535644) (lf 88859811120685952419553314)) (node (lf 8486466157489704943750) (lf 105012488110088) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856946281) (lf 120959097700444) (lf 62129856946281) (lf 62129856946281)) (node (lf 3228003) (lf 801734195516096548) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 945853783786012708) (lf 1597573)) (node (lf 57727112241189) (lf 864791188308672536) (lf 57727112241189) (lf 57727112241189)) (node (lf 5033730061) (lf 1004406080392364044) (lf 5033730061) (lf 5033730061)) (node (lf 1126035163082014898) (lf 6936606350433440595976) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 2885902347) (lf 864783498371137576) (lf 891803993469665318) (lf 2885902347)) (node (lf 62125695688721) (lf 864783493874843688) (lf 62125695688721) (lf 62125695688721)) (node (lf 7852433429) (lf 12818186276) (lf 7852433429) (lf 7852433429)) (node (lf 139105067180253) (lf 8707745983091911983112) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14161191059) (lf 105564055797824) (lf 828760195756130354) (lf 14161191059)) (node (lf 1515577) (lf 1080959575597514798) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861204) (lf 105015708942384) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3211529) (lf 846753703544717324) (lf 3211529) (lf 3211529))) (node (node (lf 990895282853150860) (lf 6715398548333900709904) (lf 909830486607085628) (lf 990895282853150860)) (node (lf 516143) (lf 1080981565830070358) (lf 516143) (lf 516143)) (node (lf 13282196222757368004648) (lf 990899676537126980) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3178821) (lf 801722105317441556) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 107215269134371) (lf 990895278289027108) (lf 1409392645)) (node (lf 57728185999369) (lf 105559559241752) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893198023) (lf 1062954524816015372) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 74770012209160) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940491) (lf 864786796906020910) (lf 990889780730806320) (lf 9731940491)) (node (lf 1089973376620322978) (lf 9298122875837170237480) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7986667591) (lf 111057050353700) (lf 7986667591) (lf 7986667591)) (node (lf 115457138689183988937637950) (lf 6936642381429482881036) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3691175955) (lf 963886881576763476) (lf 891810589734125618) (lf 3691175955)) (node (lf 8120639513) (lf 8043744288718243676218) (lf 8120639513) (lf 8120639513)) (node (lf 876647) (lf 6980100144) (lf 876647) (lf 876647)) (node (lf 3293461) (lf 909804098328018956) (lf 3293461) (lf 3293461))) (node (node (lf 1269903) (lf 864770299735310352) (lf 945863680867319876) (lf 1269903)) (node (lf 1153027620231151776) (lf 1004379691844468744) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1941613) (lf 990900776048754758) (lf 1941613) (lf 1941613)) (node (lf 3359055) (lf 8707709960891962720276) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764803079) (lf 89619862126608) (lf 111058459639844) (lf 4764803079)) (node (lf 15771984011) (lf 1135024762163740696) (lf 15771984011) (lf 15771984011)) (node (lf 102157552558725185994768402) (lf 860285395295158292) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17181909238) (lf 747672312719130632) (lf 17181909238) (lf 17181909238))) (node (node (lf 11745222795) (lf 837769597188259894) (lf 990895278289027120) (lf 11745222795)) (node (lf 7852236857) (lf 7896044228741662457902) (lf 7852236857) (lf 7852236857)) (node (lf 8120868889) (lf 14966226980) (lf 8120868889) (lf 8120868889)) (node (lf 2105473) (lf 76973598867468) (lf 2105473) (lf 2105473))) (node (node (lf 3959644171) (lf 131952334995552) (lf 8707709980683172020280) (lf 3959644171)) (node (lf 67623924949035) (lf 981890278326222912) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925283) (lf 945860937054306354) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 891794094777729044) (lf 3326247) (lf 3326247))) (node (node (lf 12953329809) (lf 981863890047156240) (lf 945866979402203210) (lf 12953329809)) (node (lf 15369543813) (lf 1004410478170505224) (lf 15369543813) (lf 15369543813)) (node (lf 7449731119) (lf 1062972121162809418) (lf 7449731119) (lf 7449731119)) (node (lf 3490139) (lf 990873289667346452) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13745036271621) (lf 113262784528408) (lf 91266444820518) (lf 13745036271621)) (node (lf 91277957943850287122137102) (lf 783718700582027304) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206032956583854226) (lf 1004418175557320724) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846250203) (lf 8117369107938839773192) (lf 16846250203) (lf 16846250203))) (node (node (lf 10035244966473436856328) (lf 954870335869190202) (lf 990902974870536240) (lf 10035244966473436856328)) (node (lf 93696104730989123407855654) (lf 9150512897748741242926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 122606955397162) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248952513) (lf 6936777489418304241676) (lf 17248952513) (lf 17248952513))) (node (node (lf 14832607387) (lf 954842291477086224) (lf 8707854095871248138296) (lf 14832607387)) (node (lf 68723839311931) (lf 1135020364117311566) (lf 68723839311931) (lf 68723839311931)) (node (lf 15839568068) (lf 882810542942093372) (lf 15839568068) (lf 15839568068)) (node (lf 3424567) (lf 846758097833033748) (lf 3424567) (lf 3424567))) (node (node (lf 96218610196615) (lf 981877083783626776) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613961) (lf 1062924286098661384) (lf 1613961) (lf 1613961)) (node (lf 13577380161132323242032) (lf 1062972122370768988) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3211625) (lf 97859890708516) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 97864319909924) (lf 1597575)) (node (lf 31338833174537) (lf 1116992771199516696) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315628101) (lf 891817738975625228) (lf 7315628101) (lf 7315628101)) (node (lf 68727597867093) (lf 8707493781512778776584) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476770955) (lf 963877533915988008) (lf 6936777505910978658346) (lf 11476770955)) (node (lf 62126769446929) (lf 7822347321140702724136) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327135043605) (lf 122607492284452) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127525053) (lf 8707773004689676255240) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14161240211) (lf 1080971125838446656) (lf 846774593460338738) (lf 14161240211)) (node (lf 8120639543) (lf 9298239972726016966702) (lf 8120639543) (lf 8120639543)) (node (lf 16980353237) (lf 122608163455024) (lf 16980353237) (lf 16980353237)) (node (lf 3326217) (lf 8117450174931155845132) (lf 3326217) (lf 3326217))) (node (node (lf 221207) (lf 7895990169053459496976) (lf 1062952873401057340) (lf 221207)) (node (lf 1564847) (lf 9298239994716249522262) (lf 1564847) (lf 1564847)) (node (lf 7315742795) (lf 122608700686404) (lf 7315742795) (lf 7315742795)) (node (lf 3342661) (lf 7453313349478921994260) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 783715955024183312) (lf 909834881834975268) (lf 4630683653)) (node (lf 11342758024) (lf 963883575726948376) (lf 11342758024) (lf 11342758024)) (node (lf 13893165199) (lf 76973599350796) (lf 13893165199) (lf 13893165199)) (node (lf 16577880247) (lf 882780298319003656) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187981) (lf 963865988708352046) (lf 846777889042399280) (lf 1187981)) (node (lf 4094107699) (lf 1116985074618466344) (lf 4094107699) (lf 4094107699)) (node (lf 999917328870719638) (lf 122609640030244) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105567) (lf 8707529812508821061644) (lf 2105567) (lf 2105567))) (node (node (lf 14429642899) (lf 1117009268907638868) (lf 909824989048946738) (lf 14429642899)) (node (lf 66524279021593) (lf 927847082797678656) (lf 66524279021593) (lf 66524279021593)) (node (lf 106994141370981130044981282) (lf 12818743344) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 8707854071681992327180) (lf 3408159) (lf 3408159))) (node (node (lf 1564823) (lf 927820694518611984) (lf 8707854102468317904964) (lf 1564823)) (node (lf 581699) (lf 105012487553032) (lf 581699) (lf 581699)) (node (lf 16175177963) (lf 122608834904134) (lf 16175177963) (lf 16175177963)) (node (lf 3162451) (lf 8117450179329202356244) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10134560903) (lf 1116982327450206224) (lf 120954064437284) (lf 10134560903)) (node (lf 15906201741) (lf 131948912312344) (lf 15906201741) (lf 15906201741)) (node (lf 133605092925651) (lf 1004406080929234964) (lf 133605092925651) (lf 133605092925651)) (node (lf 140754200477880) (lf 891787497708060680) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 13892968591) (lf 954870335600754742) (lf 909834881834975280) (lf 13892968591)) (node (lf 4093943829) (lf 9297996778346138517550) (lf 4093943829) (lf 4093943829)) (node (lf 1549304248285167640) (lf 1004400584578973734) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8658067521) (lf 747674510937079820) (lf 8658067521) (lf 8658067521))) (node (node (lf 1532059) (lf 138549404860512) (lf 7748515317645549535288) (lf 1532059)) (node (lf 103916399648939) (lf 1116998268757999680) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 105015306780722) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 1062930883167944724) (lf 3309867) (lf 3309867))) (node (node (lf 352291) (lf 1116971880478933008) (lf 8707854105766852788298) (lf 352291)) (node (lf 12027664488512300269574) (lf 909801897895477256) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194287) (lf 1004423677276291154) (lf 16175194287) (lf 16175194287)) (node (lf 3408225) (lf 91262686642212) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740061028098951421958) (lf 119859854393368) (lf 7231925408891845099558) (lf 9740061028098951421958)) (node (lf 131403384971407) (lf 7084369471799921393704) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704933445) (lf 105013293416468) (lf 5704933445) (lf 5704933445)) (node (lf 2072701) (lf 6936804508817045258248) (lf 2072701) (lf 2072701))) (node (node (lf 10805715085) (lf 1116994973108994106) (lf 990907372917112880) (lf 10805715085)) (node (lf 101717107957911) (lf 954858784957300782) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 882798991828877354) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 801717707270930444) (lf 3195139) (lf 3195139))) (node (node (lf 12684894349) (lf 1080943082922508304) (lf 1062950674914705464) (lf 12684894349)) (node (lf 12953559227) (lf 8855401042256591503444) (lf 12953559227) (lf 12953559227)) (node (lf 7047274535) (lf 1062952873400983612) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 990873288056373268) (lf 3359035) (lf 3359035))) (node (node (lf 127004935774343) (lf 1134999473395925016) (lf 127004935774343) (lf 127004935774343)) (node (lf 7181295691) (lf 122604674252808) (lf 7181295691) (lf 7181295691)) (node (lf 17248952557) (lf 129749620686943) (lf 17248952557) (lf 17248952557)) (node (lf 3342697) (lf 108856349163556) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 129749620228132) (lf 155655)) (node (lf 8486285992611741450374) (lf 954858784151683096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398212802) (lf 122604942032908) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7718199347) (lf 129755190820972) (lf 7718199347) (lf 7718199347))) (node (node (lf 11342520453) (lf 136352529055768) (lf 828753597881057318) (lf 11342520453)) (node (lf 1071961176664227982) (lf 837761896110571560) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 105013293514772) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329235005) (lf 7231970428395444469768) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5570207763) (lf 927848738507571264) (lf 1062970465587003440) (lf 5570207763)) (node (lf 100617327796375) (lf 8855401021365870575662) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869909) (lf 945860936517435434) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 8707691942095406694412) (lf 3318163) (lf 3318163))) (node (node (lf 14832607381) (lf 7084306408210998558736) (lf 882808888842813500) (lf 14832607381)) (node (lf 1581245) (lf 1135023662652194900) (lf 1581245) (lf 1581245)) (node (lf 16577781959) (lf 891820484734795844) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 6936777493816350752788) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3539325) (lf 101162049536036) (lf 1597587)) (node (lf 57727649128485) (lf 1080966172666970136) (lf 57727649128485) (lf 57727649128485)) (node (lf 1495245658788495372) (lf 945860934504169484) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 112434676557187077582389332) (lf 6567707497755597504520) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13624369291) (lf 1080956280485314600) (lf 846770196219133994) (lf 13624369291)) (node (lf 3691405331) (lf 954855486422417448) (lf 3691405331) (lf 3691405331)) (node (lf 120960574963908) (lf 107764957872164) (lf 120960574963908) (lf 120960574963908)) (node (lf 1139548160517701820) (lf 1062924286098735112) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 5704458261) (lf 954876383787122766) (lf 8117450195821876772914) (lf 5704458261)) (node (lf 66524279136297) (lf 9298276005921082507318) (lf 66524279136297) (lf 66524279136297)) (node (lf 778319) (lf 122608834625584) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 891789699013197836) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614215221262) (lf 7084369458605781860368) (lf 891820486144081988) (lf 86441664369572614215221262)) (node (lf 96718788228421268288176160) (lf 9298239996915272777818) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906726091) (lf 107759924928580) (lf 15906726091) (lf 15906726091)) (node (lf 3342663) (lf 828743703081713684) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 878307490117713936) (lf 990900775847247908) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 1080980466318344216) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16174932113) (lf 860278798225293332) (lf 16174932113) (lf 16174932113)) (node (lf 2039929) (lf 74773770305544) (lf 2039929) (lf 2039929))) (node (node (lf 3154255887) (lf 95663954616366) (lf 990893079265738800) (lf 3154255887)) (node (lf 4094058517) (lf 7084369475098456277038) (lf 4094058517) (lf 4094058517)) (node (lf 8120885333) (lf 6980100132) (lf 8120885333) (lf 8120885333)) (node (lf 2056383) (lf 828739301008506892) (lf 2056383) (lf 2056383))) (node (node (lf 1677910037) (lf 1080981571400237142) (lf 990889782341763122) (lf 1677910037)) (node (lf 105565532897448) (lf 9150539929242110165056) (lf 105565532897448) (lf 105565532897448)) (node (lf 1876131) (lf 1004406082942500914) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 747678904554389524) (lf 3260709) (lf 3260709))) (node (node (lf 4362346521) (lf 8855391997673941401616) (lf 909835983359918150) (lf 4362346521)) (node (lf 1663171) (lf 74773166424072) (lf 1663171) (lf 1663171)) (node (lf 1135039063399416036) (lf 122608835002438) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178841) (lf 891794097865015316) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11208417415) (lf 95668450738200) (lf 801731996492890150) (lf 11208417415)) (node (lf 129754989936780) (lf 1135043453861691416) (lf 129754989936780) (lf 129754989936780)) (node (lf 133605361377491) (lf 891794096455729172) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255135803) (lf 1062924286098276360) (lf 8255135803) (lf 8255135803))) (node (node (lf 26939175837705) (lf 1080971125167358006) (lf 107759924707376) (lf 26939175837705)) (node (lf 11363716799950966112276) (lf 864786792409727022) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 104576584825608357357895706) (lf 1004413778718703654) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8657969217) (lf 891789696731316236) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111115) (lf 1135043458626453624) (lf 8707755016679445807160) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 954876377143345230) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852630117) (lf 909832140437930040) (lf 7852630117) (lf 7852630117)) (node (lf 3211569) (lf 747678908983590932) (lf 3211569) (lf 3211569))) (node (node (lf 10773348921001831055364) (lf 783718697226534936) (lf 115456506396754) (lf 10773348921001831055364)) (node (lf 13893165191) (lf 990896930509520904) (lf 13893165191) (lf 13893165191)) (node (lf 16040714415) (lf 115461539659858) (lf 16040714415) (lf 16040714415)) (node (lf 3539297) (lf 909818389160312868) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138821) (lf 3178869) (lf 882803388063301668) (lf 1138821)) (node (lf 26940786663461) (lf 1080959575597105176) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478159274122) (lf 860285394758287372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 630578717843881992) (lf 16846315731) (lf 16846315731))) (node (node (lf 1812045835) (lf 819747502097350696) (lf 846767997195878438) (lf 1812045835)) (node (lf 62125695688745) (lf 7822284270745919422504) (lf 62125695688745) (lf 62125695688745)) (node (lf 6241820693) (lf 122606686879780) (lf 6241820693) (lf 6241820693)) (node (lf 114852675792889672658288700) (lf 8707709954294892953608) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10134659219) (lf 963877535526600768) (lf 129750157590576) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 8855419035764380090414) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057749) (lf 93466273767466) (lf 68725987057749) (lf 68725987057749)) (node (lf 3383707) (lf 7748479264659274694668) (lf 3383707) (lf 3383707))) (node (node (lf 990895282853200020) (lf 8855193839290336739344) (lf 7748542341442337062972) (lf 990895282853200020)) (node (lf 532543) (lf 981902372954128470) (lf 532543) (lf 532543)) (node (lf 66528037642281) (lf 1004413780731969604) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 8117369114535909539860) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3473791) (lf 891816085010481188) (lf 1409359877)) (node (lf 31339370061833) (lf 954868679756480536) (lf 31339370061833) (lf 31339370061833)) (node (lf 12322848423038629232654) (lf 105012756545548) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7986896951) (lf 666607518621007880) (lf 7986896951) (lf 7986896951))) (node (node (lf 1140957195) (lf 1134999476013858856) (lf 891810587452260400) (lf 1140957195)) (node (lf 133602945163411) (lf 963862685677174824) (lf 133602945163411) (lf 133602945163411)) (node (lf 120960574849172) (lf 108858027065380) (lf 120960574849172) (lf 120960574849172)) (node (lf 1007735) (lf 666609713886167052) (lf 1007735) (lf 1007735))) (node (node (lf 116558232961156) (lf 1117005970372755534) (lf 7453376416366379712562) (lf 116558232961156)) (node (lf 8120705081) (lf 8855301948771138011194) (lf 8120705081) (lf 8120705081)) (node (lf 12987084341976450695200) (lf 120959097602096) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178773) (lf 8117477196528920117260) (lf 3178773) (lf 3178773))) (node (node (lf 1564833) (lf 8855274904083629555728) (lf 8707773037675025088580) (lf 1564833)) (node (lf 869299194305118368) (lf 9298276037806919712880) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16846250187) (lf 945864786217418822) (lf 16846250187) (lf 16846250187)) (node (lf 3375437) (lf 7748479269057321205780) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1105927) (lf 963859940119330832) (lf 990902974870536228) (lf 1105927)) (node (lf 15772016811) (lf 117654187327512) (lf 15772016811) (lf 15772016811)) (node (lf 50033618214931) (lf 105013292957716) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121131065) (lf 6789149491433807593480) (lf 8121131065) (lf 8121131065))) (node (node (lf 9731956871) (lf 1116988376039227438) (lf 882808885621522480) (lf 9731956871)) (node (lf 7852154901) (lf 9297978763947629002798) (lf 7852154901) (lf 7852154901)) (node (lf 8120885273) (lf 129757338239012) (lf 8120885273) (lf 8120885273)) (node (lf 1958111) (lf 990868890009763852) (lf 1958111) (lf 1958111))) (node (node (lf 84626873552489231146975240) (lf 119859854442586) (lf 7231970454783723536440) (lf 84626873552489231146975240)) (node (lf 136352328261800) (lf 8855401031261475225664) (lf 136352328261800) (lf 136352328261800)) (node (lf 1892515) (lf 891817741525762098) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 828743699055018004) (lf 3211559) (lf 3211559))) (node (node (lf 6510092321) (lf 8855401004873196158992) (lf 1062958370959196230) (lf 6510092321)) (node (lf 11953940565910645915652) (lf 860288693024784392) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584211023) (lf 111057654505546) (lf 7584211023) (lf 7584211023)) (node (lf 3359067) (lf 945837292588253204) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122313) (lf 107214866432024) (lf 891803990382477350) (lf 1122313)) (node (lf 25841409253391) (lf 7822203205952626606120) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056162730178) (lf 1004413777510744084) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980598971) (lf 7305712368694143107080) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035244958226898321416) (lf 1135014320695902262) (lf 1062958370958917680) (lf 10035244958226898321416)) (node (lf 65424633258023) (lf 7822347324439237607470) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733373595) (lf 1062972118746890278) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050817) (lf 76972793659404) (lf 17249050817) (lf 17249050817))) (node (node (lf 14832328853) (lf 837748699420622864) (lf 909828287583830072) (lf 14832328853)) (node (lf 9224227823600260169882) (lf 981897974907617358) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 101162049855544) (lf 7852564517) (lf 7852564517)) (node (lf 3424565) (lf 765693308298412052) (lf 3424565) (lf 3424565))) (node (node (lf 88859811084653856798556166) (lf 927833887449874456) (lf 1062970466124005468) (lf 88859811084653856798556166)) (node (lf 1630405) (lf 74773770788872) (lf 1630405) (lf 1630405)) (node (lf 62129856913457) (lf 120953259155548) (lf 62129856913457) (lf 62129856913457)) (node (lf 3309923) (lf 828755793682972708) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 990889780730806308) (lf 1138823)) (node (lf 31339370061863) (lf 954863182198259736) (lf 31339370061863) (lf 31339370061863)) (node (lf 7315628107) (lf 882810539720867852) (lf 7315628107) (lf 7315628107)) (node (lf 68727329415253) (lf 7231754255613330292744) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5033517067) (lf 864783491928686632) (lf 909818391173873702) (lf 5033517067)) (node (lf 35737416572945) (lf 8855301938875533361192) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327672045637) (lf 6375735332) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105067180221) (lf 882780301540491272) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12013723795) (lf 105559559266368) (lf 7231970451485188653106) (lf 12013723795)) (node (lf 4362543159) (lf 1116988373153349678) (lf 4362543159) (lf 4362543159)) (node (lf 139103053766869) (lf 101161445556272) (lf 139103053766869) (lf 139103053766869)) (node (lf 3227913) (lf 7305793435686459179020) (lf 3227913) (lf 3227913))) (node (node (lf 270363) (lf 6862972500923845558288) (lf 990895279094595644) (lf 270363)) (node (lf 1581247) (lf 1117010363385905238) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860044840) (lf 1004423676336767044) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3195205) (lf 6936804515414115024916) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 89619861536784) (lf 103361072824356) (lf 2483134469)) (node (lf 101716168335497) (lf 1080969471201902616) (lf 101716168335497) (lf 101716168335497)) (node (lf 16040714443) (lf 1062926485121916940) (lf 16040714443) (lf 16040714443)) (node (lf 16712130775) (lf 801715503818375176) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940491) (lf 878307492130979886) (lf 97863514603568) (lf 9731940491)) (node (lf 1089971177395601554) (lf 981877084186689576) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804116164807) (lf 122609103093796) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105595) (lf 7231790286609372577804) (lf 2105595) (lf 2105595))) (node (node (lf 5838659603) (lf 981901280086278228) (lf 8707755013380910923826) (lf 5838659603)) (node (lf 35737953443865) (lf 9150566947541339553850) (lf 35737953443865) (lf 35737953443865)) (node (lf 942183) (lf 14966128688) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 8707809035685718540300) (lf 3326229) (lf 3326229))) (node (node (lf 1564827) (lf 8855301925681393827856) (lf 8707809066472044118084) (lf 1564827)) (node (lf 1153027620231119008) (lf 860268901815189512) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 68727060930667) (lf 1004423676470984774) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408207) (lf 846758101591228436) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4765048839) (lf 107212048171024) (lf 115456506216484) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 119853210615832) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438002440724053245970) (lf 801722103908155412) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140754200477880) (lf 801715503818473480) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 13892706443) (lf 878304194132918326) (lf 103361072824368) (lf 13892706443)) (node (lf 3825508373) (lf 837765194645454894) (lf 3825508373) (lf 3825508373)) (node (lf 8120967193) (lf 1004396186532397094) (lf 8120967193) (lf 8120967193)) (node (lf 8658067577) (lf 747674507178983436) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107389979) (lf 131954482479200) (lf 846777892800528440) (lf 6107389979)) (node (lf 94905178124558541550665770) (lf 9150566950839874437184) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990851) (lf 105015306682418) (lf 1990851) (lf 1990851)) (node (lf 3162411) (lf 909808493555646484) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 9150566924451595370512) (lf 8707809069770579001418) (lf 1335331)) (node (lf 1026937276495052932) (lf 891817738707189768) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175194347) (lf 111063493148746) (lf 16175194347) (lf 16175194347)) (node (lf 3178845) (lf 1062930883168501780) (lf 3178845) (lf 3178845)))) (node (node (node (lf 22541666230281) (lf 116561319460888) (lf 1062940778772693030) (lf 22541666230281)) (node (lf 91277957943849737030778894) (lf 8855220874082240544808) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929206034056095482002) (lf 990896931314827284) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846250171) (lf 801715507442368520) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956877) (lf 102265520914490) (lf 111057654333488) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 9298086850338686091310) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 860285396771553322) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1157563659344281792) (lf 7231925394598193938444) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 10805747853) (lf 963849490866044944) (lf 990893080876646456) (lf 10805747853)) (node (lf 8389107771) (lf 9298239990318203011150) (lf 8389107771) (lf 8389107771)) (node (lf 1892455) (lf 882808887433527356) (lf 1892455) (lf 1892455)) (node (lf 3473719) (lf 882786895388868628) (lf 3473719) (lf 3473719))) (node (node (lf 127005338443943) (lf 92365419511832) (lf 127005338443943) (lf 127005338443943)) (node (lf 13289160840) (lf 1062972116733624328) (lf 13289160840) (lf 13289160840)) (node (lf 13577380161132323209264) (lf 120959097798748) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3228009) (lf 101158828245028) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 846777889042399268) (lf 1204363)) (node (lf 57728185999399) (lf 1135007169977434136) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241689613) (lf 891789698409218060) (lf 6241689613) (lf 6241689613)) (node (lf 8389599349) (lf 630578722407284744) (lf 8389599349) (lf 8389599349))) (node (node (lf 13624254603) (lf 92365419511843) (lf 7231925411090868355114) (lf 13624254603)) (node (lf 11216124835161333678120) (lf 927833888658145320) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 121510330785989) (lf 105015708942372) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153060609606910172) (lf 909801899304763400) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14161436819) (lf 1116998271643877440) (lf 846774594265645106) (lf 14161436819)) (node (lf 35737953558569) (lf 9298276001523035996206) (lf 35737953558569) (lf 35737953558569)) (node (lf 138553297944788) (lf 107764957872176) (lf 138553297944788) (lf 138553297944788)) (node (lf 3244301) (lf 882782499758440460) (lf 3244301) (lf 3244301))) (node (node (lf 221199) (lf 783705506442493968) (lf 103361878491196) (lf 221199)) (node (lf 1581121) (lf 9298276023513268551766) (lf 1581121) (lf 1581121)) (node (lf 7315742763) (lf 1062957277017636932) (lf 7315742763) (lf 7315742763)) (node (lf 3162439) (lf 7748461254658811691028) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 878297594512916496) (lf 990899676335603748) (lf 4630814725)) (node (lf 101166412513416) (lf 113256140750872) (lf 101166412513416) (lf 101166412513416)) (node (lf 16040714383) (lf 122604942688268) (lf 16040714383) (lf 16040714383)) (node (lf 16577781975) (lf 891787497707962376) (lf 16577781975) (lf 16577781975))) (node (node (lf 1155205) (lf 963877534318641198) (lf 882806686598234160) (lf 1155205)) (node (lf 3825623077) (lf 1134999473396383784) (lf 3825623077) (lf 3825623077)) (node (lf 1108007568553951382) (lf 120959097602084) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105535) (lf 666609718449569804) (lf 2105535) (lf 2105535))) (node (node (lf 12282159239) (lf 1135023667417153620) (lf 8117513246216660074546) (lf 12282159239)) (node (lf 106115288719529) (lf 9150512907644345892928) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892581) (lf 7785406512) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 990868891620835340) (lf 3490079) (lf 3490079))) (node (node (lf 1564815) (lf 9150512881256066826256) (lf 990899677946413124) (lf 1564815)) (node (lf 614467) (lf 122604673597448) (lf 614467) (lf 614467)) (node (lf 16980484331) (lf 1062958370959122502) (lf 16980484331) (lf 16980484331)) (node (lf 3195219) (lf 882786897804951572) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11208302727) (lf 1116999919636250640) (lf 129749620686884) (lf 11208302727)) (node (lf 15906349197) (lf 136347495694360) (lf 15906349197) (lf 15906349197)) (node (lf 118211795902611) (lf 882810540257738772) (lf 118211795902611) (lf 118211795902611)) (node (lf 17181909176) (lf 909801896485978120) (lf 17181909176) (lf 17181909176))) (node (node (lf 7600842263877932630150) (lf 963877534855512118) (lf 945863679390810160) (lf 7600842263877932630150)) (node (lf 7852236837) (lf 7600923345159537033262) (lf 7852236837) (lf 7852236837)) (node (lf 1794139) (lf 1004403883113906214) (lf 1794139) (lf 1794139)) (node (lf 8658034801) (lf 6789167508031340363788) (lf 8658034801) (lf 8658034801))) (node (node (lf 1794203) (lf 138551552344160) (lf 8117450199120411656248) (lf 1794203)) (node (lf 103916399648923) (lf 1135012667535917120) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315726437) (lf 122607492825138) (lf 7315726437) (lf 7315726437)) (node (lf 3326251) (lf 81371645378580) (lf 3326251) (lf 3326251))) (node (node (lf 417827) (lf 1134986279256850448) (lf 1062960569982451786) (lf 417827)) (node (lf 12027736546106338197510) (lf 1004413776705437704) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943823) (lf 115461539561554) (lf 16040943823) (lf 16040943823)) (node (lf 3440993) (lf 801731996492808228) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740061028098951421956) (lf 10939531288) (lf 7453286337776762372134) (lf 9740061028098951421956)) (node (lf 131403384938639) (lf 819747497601056808) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433491) (lf 81370840555540) (lf 7852433491) (lf 7852433491)) (node (lf 68727732084845) (lf 7231952413996934955016) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10805715081) (lf 1116999922454822970) (lf 115455700910128) (lf 10805715081)) (node (lf 135802102669491) (lf 8855392014166615818286) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 1004410480452206634) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 7231952416195958210572) (lf 3219847) (lf 3219847))) (node (node (lf 14832377997) (lf 1116971880478343184) (lf 7305793462074738245692) (lf 14832377997)) (node (lf 139101174472891) (lf 9150548947436481200212) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449927751) (lf 105015977869372) (lf 7449927751) (lf 7449927751)) (node (lf 3391803) (lf 81370840170516) (lf 3391803) (lf 3391803))) (node (node (lf 100617059360903) (lf 819750793317302296) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302214667) (lf 860268902083624972) (lf 5302214667) (lf 5302214667)) (node (lf 140753663541484) (lf 129757338239080) (lf 140753663541484) (lf 140753663541484)) (node (lf 3244397) (lf 111055640854564) (lf 3244397) (lf 3244397)))))))
set_option maxRecDepth 524288 in
private def p32837 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xae212bc1e304ad0fb61e283ec88170f1c205440d878e103223ac3c908e912ee29584ba897b14ac25e43b1872e0ec21d9c39707650ebe1cb83ae89fb14a427e44f98a5213e227bc52909ed13ee29484faa4230f1c90852e7878a4b9a97ec1d3254d492e295924aa4bf079492f524f8736493a97dc7df0e73206439c4285840608242c28284a5f31c9c1fb52f785020364068808a8e7b1cf40d352f5807a0f3a3bac8190ee94bce2ee85fea5e305740c552ef83a60ed2976c5890cad4bae2b983d6a5d3017c03583f6a5cf01ac2c583eca5cb036406a8028879f0eec1e7520382ca480a7ddc47f092a12447dd4473879211ca8dac49d091246d2971c167019a070a1b4c66f06d1293e26a84d1098e293a970c5d90bae156a40bc819102d2196970886506762262970c33d067221ca96fc05f0086022a79ac41308423cd296ecfc3090246e296dcfd5237e121c8f244738c2611ca96cc3c9078612b296bc15b0172062a96ac52b0c7e0fa426052d38a561c9c962863f09814b468738f83090e440a239c11f08e522b6456888700ee217a967c8ad12420cdc443436b87320daa3afc7850ebd4b3608a8474a597005400e808aa5934b0c96252c78032022a962c05f04114b0e2c485850da54b0614a8aeaa57f0f2408a8472a57b19bc1b552bb879211ca95cc57b00aa4ade2ca807b0f531fec38dc7d90e351d863d48760a56b031c13a436d87320db2959c3990cde0db2958c15d03214abe36b861f0d1d0a1e1ce8286a55b0e5c0e983ae9e7b158c2ca45e5850617862f285e10ab53cbe25984dc9e3b0fdc21d83ec9e333c647978f1d08263cf2797cf191e5e10447904f338ac60f3a797c4171e333ccc797841d1e314aae7b981491cb1488e36086b70cb946f636c868e8fdb106420a91bc8f371f643cd47358fb21cd239bc7850e6d1d6e2a4854b0cf51d462a085430cf51c9e2c592228c5f073437285210ba20e5406383510fb61f8441588070e761d844148727100a4aa413a80f101e617d42fb82430afa014c048802d0b3e157c124875d0eb61f6440987050fda1d44005853d03e204d431781a70d6a0544330836ca55317441ca8295018e09ca953c38b254b1bbc1da52a38dba0e92950c5210dca14ba94fc1d507694a7605c86a900c600a294dc6690dd61b4a94cc3c50a5a14ac1f6476b90361daa94bc28f0532266294ac1491f814a4e821856720894a4608f847685ef0e4c17b528f8cbe1e5a933c38f24cd4a361e2806501ba0fb2945c2fb24454a2626284cd14954a1e0149229055e0c3a942c09f08114a0e0af815b08114a063c3927f90561d82335c7a90f6919a633586690ab5081e0f08206a4fb027c205522383c2488a1dbc3970de60d041db527b8b5e102c20380210ce2156a93cc397076d49de336851b0d4949d62e8828f0bed49ce2e881eb04e949c604f840ca4df19c423084f8a4db146c1c686a6a4d714840e792670a5e49a63c787e38fca1f8a933c1cf07514996333815706b1498e1cc86770bae1b4a930c529073219e4369525f8c26047c15b525d81a206560ea81008327064c0d48194a4b7160402b83e0a4b3084c92bc1e70e2b01e43a1865f903a1c5232dc65f0d72196a92ac22d03cd494e37d8794a4a3089c0f347ff90261ffa927c64302860c3a926c5570a860f5a925c643028612fa399c8010e6549260d681ab050e1b2418852478bba0a1a920c3c70b6602a420541118222043c0e1474da4821d32922c39d050947e629685e708811aa60b581770172070c08791f88d4f1a9c35b86a8a3f30784014816b02ee47e23aac7f30b291c2e38587548f4b1f643d247a99056200a3cfc81b0f511bee37d879ea4871e7c920c81b0fe51ece40387b28eaf206c3ab47078f4a165438387fa8f571e843d547c1882e4382381c7030f811fd62bd83de8dff1bfc3fa523f8b2a14dc31347a18dfe1e8291ec3ef1dcd48ee3258ef28e9f20743a74281873a0a0291cc74f103a1d6291bc81b0e9948d62be8594a467072429080770a5e48c607a922f8fc248b64038726a45704f40a08028a45304fc09d8028876b0e5c1da52278cda057c27c5225818e0a44079522380d60822910c37d03a60ed2387c77d1056207a1d3c38f074d1c362e886e50a46031c0e6852f0fb61f84387870d0f9e1c9c40284e701e2106c2fa521f82260ada90ec6bf0d7609341424b2396460cbc18b832b15012c8e90e8b2306322a6290ec31d066629f290dd21924360cd418e8a14a4374864591831b147148661978317065a287290bc4d309a213145295215835606cc0c85213a426457c20a9168a427106420f915aa423056c0af840ca41f483c8b6842122b5483e20d841522c5483635f86bd02de05ec0e1520b835a06d40c851fd85f60d220f3c1d903cd216e0f0854b055a082a15ec2bd10b647f277acef51d920b3478a485b90b640ec15f911ea4071afc35b825106d90af690182d5057a0b4480e51ffa3fe0b541689008a4131afc35b815d06d5216e16182d9201920fe41f891d108e0a5445b483f907e2334148885aa40f3fe416690aaa3fb480c8fe5205822600a42ab82b8a407480c16482df2015480e81582c522294806149829d132d47fe7fb82df219947f680f9111059a455a41fc293053a20fa8fdc06323f3019c0e151f785260a744d151f580920f5a8f9c1cf0749) (ReplayFast.packedGroup 6 0x50c26053c18192031c57a53238db64c8a964d2c90a5d4efe14381f503fe0d2a9ded2e5050d4eee1e483c709ed4ee606e8286a76f18c417b5307a60e03ca59bc6650cc62cda9dac33f24f24ebe35c86bb275d4ece1269244a7631bfc29e53af83e60a1c0dd8310a75b116c925535386f64d4a981c0dd26054eae391879ca7531bfc3cb53a780924baa9b7c39926dd4e96021927b00514e8e93d808aa61b073c98653a1822604ba9cac25127294e7e0ae824306d94e763e887dca7374c5c933539980ee03ca9cbc0c901e14d5e9a383cea6a74d5c12583b5035206b49a95395855600a29c9c6f5253d4e3e0e880bd271d4e4612592b2a71f0224080482b8ba220ac3b085f4a71b05640ad8028a71707a411f53898b6a09a2952c1d525494e1e0af8190a70b0c1c15b53838fa21eda9c0c15d25654dfe0ac812b031d4df636e837526614dee7768ee508223ba29bcc6ed0b8617fa9bbc41521c94dd631d86d2a6e70fec9b8c5d508614dbe339836b26db1834369536b83a64da637a83b4a6cf175413953658b2a4d8e37f8742a6ab05749aa5361a6c2107c20c90dca6c3438420a90f48cef19dc1b6535f818e1744935535d8dda170c979535b818e0a4407853598db614ba9abc24b0d6e1aec1b681b5265949d63f08805245a1f6c93f829b018e174493a8819044203ca317c2950c5d4d561259353a65a1b0c1b653518dba4d3e1d38691269b20043c4534ba6921ae4979534983e60c440dd9246a59f1b9496792fea68f1d2c3ce5345a4fe1c929a1c66707f6139a9a0d22906214cfe0658432a67b19e427e533b8b82156a99cc0bb016e00a299bc29d26194cd62e7930aa6670a440639331874e4c5c078532f81a24cb61259244a657202c2fa532982ae139a993c25704c94c9602f8206a6474b3c297532182be13ea98fc66309cd4c760b4867909f54c6e36484c08bf30d6c12192448be717e435685f2a6331b9c1d353178e521e3a98ac52b08b6489a989c0d124894c4637483a6a61f1724220530d8dd20e9c934d2690a5d4c2e064843090171e4440553098a5e20263f18808a60f1ed439253058bba4912981c5e724894b8e2ea8274a5a33eec96852dd81e61cac2fb52d38e061e62272c66309c94b3e34892c990021f7295ad2ff245e03ca951c22120094a763cd8710a52f432c85f84211dc54a1e0e99278a4f7016c02e81c2a46348c497f5273834e1fa2935c0f10bea1cae395880aa4b3005c045525187c61302924c0c901e548fe06a8280a44b17741415205823e184c15c469390021a4a317c3990c5d47ce023929c9e670e6c94348658ac248fa386c5030e190a160f082848bcb0e742f2483383c24b22418c03124b120be0f092d2905b3eec96e482b851e49ca414c38f24d5208e0f29204904314a497147ed88361fb240ec0331e65206e43292ce90330e5495a481385364a5a408c38f254520360d792488feb0ef43fa4807878e49ea3f2c6eb0d451f662b2925087530e3c1d44273872a09ca124c1dd0491091e0ee824688030efc20047d583964892297c5210a5d0f6e1de83da87c30ef41f042f987260be20f8c1db03e107b60ed81ec83df076c0f74275872a09d217ac39305e90bce1c982f286af0e441ab4277872a09da154c1df05511e4e1c791f2874b0e3c1d243a3871e0e8a1d0c38f0741115e1e0845687bb0ef41ee43df877a0f7a229c3c108a511561e0845489cf148c27344318a4e10c2271c52309c51e463c987908f071e4c3c1477b8f261dea395c7930e55069e3f281a68f771f943dd47858fca1f52394c7e50e51002e3c2800a8e971e143a547238f0a1c8a38ec7850e391c163ec87048f9b1f643e647218fb21c823e1c7d90f8501664038058900b201c40247b9900e1ee23b1c8070ec51dbe40c876e821b208c0864801904620823e8c8230fa11ec641187b08eff208c3bf473f90561cfa384c82b0e111f3e41587ce8f6b20ac3da477d90561df23b8c82b0ee11fc640088108f9720043e5476990261da238fc8130e3d1f2640e87c88ecf20743b3473b90361cea37cc81b0df11ef640d87bc8d6b20bc35a47ef90661ad23f5c82d0d691fa641886b48e7f20a435a4609901a182229ec7eb0a791cee3f4853c8e5b1fc429e47118fde14f20d3c73f034d1c2639d81a6821b1cb408640598e220162005c70900151c16382800a8e031c0400546fd8dfa002a37cc6f900154c0602584a507ad0d661c8835886b70e441ad44e58a461392217c527085d10ce293843288b30f0422c52eb87864baa1b4c39906d14b160f092c4a3eb0f0c8fa52bd87324af2966c3c925994a2e2c5928aa5ff073495052678dd2499a941c3c725054a161e39284a523184c9485271878e49c2932c39124c949f61e3927ca4b70ef492d524d80924932937c52924dd491e1ce9246a44f146c9134283873a0a0a144c39d05111106296844089eb14a427a43d787860f5a207c3c7081d10261e38408880f0f1c203521f83ca487a186c39b06190c461cd831086270e6c189446f879211ba1b7c39906dd0d9e1cc836684130784104420583c20812105c1e104150ace0f282b2856f079415b4477879211da238c3c908e1080e0f08202898714ac26144c18a56130225fc52b097d0c2e1cd830a861f0e6c187521d81aa4872910c39924410aee0f282ba856b079415a42b983ca)) (q (ReplayFast.packedGroup 6 0x1b3432a9459037a13044e88ded1bbe12cc62586bf0d9a19541cd83971399274602a86bf0d9a19541069459037a13041cd83970af6348c6f384b307c21bec3f989cd073a0e5c2cb8b0916a20a4c4e84d238af6158432585950fe61bec3fa83e1085612cca298dc907f6341e52c8d01899a2e8a5f3c6bf036e1b1c27c86cd0caa06f42608be68e0f015403d87130df615ec38c83e10966379a022cc47008a0fd401584a3036e1b1c98084f90d7e0e6c366839d072e19543838203040a005c2a4840d16460d346b584191acd1c1e01584a326021afc3668655036e1b1c27c9459037a13043838be797ae2fb45fc8be717c2192c635c4b318972e5c2818b908e0f08343834c279ac612cc6b449d194a62e5c5a88b91029a1ba428188288e0f02b4a2c81bf035e04044e880e71a4634cc6958d3d00aa15ec25985610c961c1c1f049d18d7e1b3432a9459037a13041cd83970e6627361a494549383133c26b89cc8e6727444bf84cd13b90116623802b188e51640228c7d18ca0fd45db802d00aa1ccc6208c4f0aca039c92b473398fa08b462047198ac2192c95c404587ea311ca2c839b072e01145eb8bed0e32052c5e7834702962f3ca2c8bd70af600d41cd8397041a2ef42b281e70e861bfca2085948e3300d40568bed035e06dc38c8be1093e063238cc479020e04a439887c917f2192c7974045806a311c23c8399073601140a489c1041a309c02a807b0e321ccc6258c6b02060acc64d4c6b806a04a2625c03500f61c6439981050251309ea2c8cac93830e641cd839d072e080c10280190a960aec1a38c9b0582327a022d45907360e740228205041608340278019138205242b28035183b01ec32fc65f181f1d0c0f349c187320e6c16582b31aad01161cd83970aee01146dc89c1041a08a41a38d6c9383052402a803500f61c4c37d83e10966377ca2382cb1aad01162a580350aca08b402289c10e92079a4e0c055006a1c6c382c14900f501161cc839b05960ad46a7402ba8b206f41cc839b0d9a0e741eb800d001e0044015804b008a0124101820b041a15242a5857704ae303c205840d088a137c26092bb0e0a2ffc6138c1d17620524259848114851c1636681bd09824aec1cc839b057631ac1de89c118fa2edc6208c4b18aa31c42b2805503b20244085870503cd27061de839907360aec4e080911aa62f2c1658bbc93830ef495d8bc31a0e354c2598481015e2702635cdb918ca32b46a78daf0aca0414303848103ce11643e18748981f0e641cd82bb037a1b346078c6b077e024ca2e945b1aa636e46808cad1a9e15940ee85a103ce13043a092bb0e76181c6d7545b877e0e641cd82bb037a1b345de8bc317da2f2c0ec85a10aca13040f392bb0e82516c5f0545d877e0e641cd82bb037a1b3463e8c41189631542b281d90b4213040f392bb0e8231c4a2dc6070e75354e02a839907360aec6a98c911936077408286f902921c4c03d4d5380aa0e641cd82bb03b2354c37d86f907c2041c0828d5589624aec6aa4d538e82079c16585651aad31ae6358cb30596354a607cbff181e0b2c60147058e0a1d22a2cc39b073a515e2c5806b04155156a2a86510c9e3802a2acd6d0c9635caa29c39b073a514620384090a92005c105544f8b4e49c2a26c4352481512e2bd83daa89313a4938544787320e6ca22c11f0c260aea645c5a70b8d311e6238c8a99e3007c0974cdb8abe17c42cc4c47988e336c1668cf0a8870e6c1cb8348a86715cca1954418c8e0d22a1fc57b287b01541f0543b8af63cf2a1cc607286f042c22b5435822a04ba623c39907364f1462382e319e150ce02283d6a8630e6c1cb8346a85f1afc3668654a85b0e6c1ce942b80be080a9e9c5d127a550a61bc88108c630e44332873e82730dd409c8631054a0c5c17b8811284f1dc43c353318dce072c14e9330a68f4d1c0f3542583c60784141542388d6130aa10c6f10bfd4db6308936ca83f199434853b380524b949d9470d852a1c32a0ed245050e093c0fb855aa6e3032c9b8541b8d721b242ff54198fc61e14297819709cd505e0b4867909f1505606680cf0051504e98b83a8a8231904189540f8db61414297540d870e0ed29cbc1cd272d502e0ea9409868a5002a03c74b0e5950168858ea7044a417aa01c229200950063799278a7ff4ffca009027044a4322a00c233045a3fda9ffce591d02089c71c53fd89ae13345cf53fba45613029fcc32902664fde31682f8a7eb4fd48bc864f23e14fd6325865122f92dee26784d516f54fce2e38268a7e3050c26153ef8cc64c8a8eecf190fda46ac21091dc823b047408c81c2a7db116c25d52fba5f6053a8dec6630a1246f29f5c1c706f21b7419683a4a69f1b74331850b269d4fa61cc815d03854e160ae836c90b7216c9c253e787e208f29dbc139276d4f960bc8110a7c74f1415e53e18efe1e229c0c38527014c460e79310a653199c99452bd82ba4af29efc1cb25521b9c93f878707514e4691780f08e4b05749c8470981b207fc1434147839a14840798725028e1c229eec45b097d4f369e6816305654f6e02981f0a773179c9dc53d983760c4a9e6d25f279a0ad29ebc0ad04d14f563318690a7a70a542fa53d1859a39a29e7c5b926454f3630884f8a79710c49e4c7b90fc14f1e15292649e2b436c78a80e71d214f1608982b2a787) (q (ReplayFast.packedGroup 6 0xe1c94f4a4d8d9e1af4a388a3d8bfe14b42958a3d0a522934a309472a8e334dc29586cf03821af40d88a5128ea30cca388bf1046e0a1c5048293281a28c2a3ac52d0a5628f42948a4d250a51ce1fd8dd0a8e302b40e0852b036201bc08080e712ed51ae9a6868ea8cf00b4073865f8cbe01faa31cc330ac651aca33947128c60f3c3ce874b03ce301aa38c47908fa11c46145467a8ce30caa37c52b0a5218043018c2928db045423b546b980230fc1718c0688e314ac294811508e151a61e49290a8cf301c1138c0ca8cb30849738c08a8c700fc60354618a5214b4a2fc5a7080d51062949440a6f719e40b4836ca6c34d849bd4f7b9d5e3dec20a8f76a8bb078411d545b8de219724e0c5630ca2087c2ca424584660912399c9c10e65516602b81ee8eff1dfc1ac5453a8a60b341678e20a8a7389c1718e36a88f0d7417d82b2a8831a7428f543785be38829f8c64b09b14f6e33684f4a7631d040f3537d8a9608229abc5a708154a7631385b90b214a3e2a48206a4e316cc20645bba6c6079a29dc2332011042629d85ba811f0f04084808f0df13cbe0af851e9c0f147c6fbc15f09f937b62bd805507bd379e17d82089bbf15f49ed4dd78af6165237ec74f0df9372617d82b69b87190c9f84db9806e00c470b4da58ae200fc0f34d4b841e079a668c4e92599315662d8c0319a2315261ac4131869315662a82e31ab9334616682cb190d332e085860708b132e66018cb3858a352a62dcc0318b6327c35f839b0d9a0e5c651c6550691326e274840898b7316c64d4c4f83964df2620c70b0f39300e6278da51806511c65c8ca707320e6c1ce82b3278a0ad4081801f188218042a882571922328c12f8ccb0b3e32cc1dd802b03b61c442be8cc49967121c3e1845909be104c9388cb29947334462082e1194536be91b81ee9b4b313c6d2856d194d36966688c4f989e15c42b78da49aff12141e74c4f98e2313c63e82e31c0135ce00f82b29a1b0e6c1cb83471a2931c61cc839b2789317e10782111a29313e1cc839b278a317ca238d0d18e211f401f83cf0f3a1d2c3ec8c4e9adb154415a4d0d98be00fc015857d288e0e641cd839d05c60acc15a8103003e18042a88257187634346f384871ada1f6469e4d6d877600ac0ed87410f7a1cec22c859f0b42137c703944f1bad317e1cc839b278a36941718c5e97632ec4019802d182d2ec65e88039176135ae2bd85929ad30a5414e8a029acf0e641ce8d52976f02440498cfb176e362a6adc25f0d45355e01f935703cd355601983cf251e01e26a9c26904c216a412b4d4f8f4a1c42623c6471e792ffe38d8cf6805700ac5ff8c470aca158c6534c479b3215c46624bff80562ffc6234d438a92171a15dc3990736044c15d4761852a4f4c3b088189a670a7414a8ae09a57169c93e4cf780aa01ea613c0e700f12ffe5eb8bff17e72fcc6d24bff97ae2ffc64d8cd1059e0b246208c27194532fe25983e098b70b0c6684c27830e060c65f841f18052ffe5ff8c27058a0b2c62d4c77801a00640974c5b9afe321c0c381831bee107c61d4c2797ae35725ffc03f17ae516416682d91a86353c6ab9431041a079c3a487430f361bfc1e7862128752fe61668d5697e7329c1668d4a97db4a741e74bd787320e6c1ce8bcf856a0acc2a5801904152f2e0c4826297871944a1d4bbd8a92082a022c57b00aa00c40224bb787320e743fac5b30152095a122c5f10b2501160f387410e921d0c37d871b0dfe0f8403d84cf0b2900ae623945907320e6c1ce802b0a7e15742a085430ae60814105820d009e005c00c805f04ae0aec5db83d1008a370c7008d5d19a2381c68683bd0af6077c018859f03ce1d0437d873b07c2181c25892bb1bcd01161cc839b05760e7412b80451a9e326c6ab8cf71ab60ef42bd81d90062167c0f387410df61cec1f086031aa901161cc839b05761afc36681df0c0a19545de82450c960e641ce82570af601142ca8c910fea1fca5dec2cd19891fd62bd83bd0df61cec3fa85a10b3e10ac2058dd2976f2fe45f98bd717da2ef45e18bcb0b3e0ef42bd864b03b218145d1d3b10b2928963ec89cda6c6164a383c59f0e7501161cd839700624ae40a682cd008909166568d4f059a370a0dbc01107ad01161a48d428057311ca2c81bd07321afc1cd86cd073a0e5c01583f50982011410182052862013c00b80190a92152c2bb865d04ae0aec5918cf91a86358c5e782451ad2309c30381b6848b128c62d82cf1ae506de1de847907c21e9c3d18703036e316c25194371ad106de0ee8399073a00bc0828149001628941228a08808b311c01583f5008a11e410689cd174606dc5db8bed0e0e2fe25f0c4d7171d1c1e2bd85610c9616543f987bd059e2f2ca238be10966041c3018456836f0ef401589cd041a11e436381b700aa50bc3838c7d17fe321c2bd85610c9616543f986fb0fea0f8421584b318e2511c24f8c5518ee077c30289d10e7613ec2cd927c8e0f0e6c1cb870706920e6c1cb921b1ad91c1e106802f02921c6438394471aba0b2c6684d2387c2319622b8c4b8e061e8a5f3ca590a06297a5d1cc4728b231945d18dc28e1b055c333870c97470b8c65649cd80560fd4a2c930109462f9c4e68dc328b232b41cc839b059a4f146a749d18ac216543fc87f10c4e14442858ba2939b1afc0db86c709f2) (ReplayFast.packedGroup 6 0x4f149108348904708541168bc0890707040f6856513a2044ca3c86c50d7a06e42418047030a060c351825d017231441b68823278a0ae402782eb0aa2150c2e385eb0b261fcc91b81f118130b7c670448393a206c40e086bd0d9614a46148c6928de302424182150caa333a0f6c9d128f206c40e08c0719aa32f42b0860303d91c2e295852d1a0107b6294944f196e51e465e83c10d8a06e412f825d19320db464993c503ba168417582fb191e15f410d826d0e5a1c2c0f64c6993a206c46e58c2c98c7089c1168bc898a3089c10a8cd8989b060c1b64c498e3a1e9a5c8c4b317213006a318c1a96d703ec96f4a3d85f60ad24e8c1b1180228f464281c113a2318c622803f19124d94294944f18de15945b583cf082211e463d944105be31725b5c529289e31bc1df856503b2312462649d18362300451e8c8519124d94294944f18de31140e08c490d7a1b2c9d383f508f219545dd83ef0c9608b463489d116d631ea626c7950e76168412e8c4c947b06c460085290a5a4ea462281d9147a32249b281c1189215941df853d0dfe06c46008c51038231142b28c490a5a112c32585eb0b2151de294852d013e103a51ec59d0b3e31bc51e8c4c98a3312407d8bbb048a31429d4d28518dd4d9629585290c06181463a946918b14a763258626901f203c94e52eb8df6496a918c1cd2461372ea318d7b18351c1e0ee855f0e0d16de2db85909aff4ea479e4d1d8d06189a667c64b13a128fe295852d0afa15ec677483180a620c2227c9cd03cd06c60d89461036228f405682648363070422781b1199e159401b8d1d1afe51b46e581870d8a1af43508a3e9b971d243cd8479094a0f3c6c7841b1b4535fe22781b1199e3474694841b1a75347668e9365006e07042b2946d0e921e6c9758471082a372c6bf8ddaa6cb070423c8d7b006e15949b283cf0f3a1d2ca368d1d9a820b7c0c38d1ca8db00dc3ec5365806e15946908ccb1b52089c325936503cd4bae2388d7b1b26070435e86cb0caa36a4325847f17e32fc45244ccfa5d6333c22781b128da105465b5475a7520f3aa36cd7b19554bae20d8cb69b3b36743cb525580864b1c0974e058afa014c11081ee9beb159492a4dd18aca079a6e6c52b0a5a01540298cef9b824b9c6774471894211c26c4c5a10e7534062be857b18d7323c9738cb08363113c6378d0118d602b40e086bd0d96322420d8c85036219543258b6b893e2dac2598c749a0331a468083ef18c5340620a8c6e98d71054631444f889e3742624c52b0a5a15f42bd8c4925ce31a2227c44f1a0210640e08ddb1b12192c6354d898d7a1b2c32a4c6b9ae2372c295852907de31ac6d64d078f7610c2665c52b0a5a15f42bd8ce325ce3622380c3bf1996042c3804d01889e070435e86cb0caa34046c78da90c9614ac2948d0709c2364c1e492911a9a0b346554d078a5614a46838b909a474b9c1fb4d01883e113a675c52b0a5a33cc9738dc6990314ac294946c889f07046e68dfb012637d46918c81038237ec2b086bd0d9635c46ee86550c9637c41df852b0a5214b45b584b31b6e4b9c1f88ceb17d6076c02982210b2a1fcc3fd86f90e36113c680807a96d714ac294852d17220fec5b54d2388f237c40008003007200b46cb8beb1ae20fc46ee8db70c0612cc6914df59b9a37d46408dff80964baa6fac41b1be937c6295852d0afa15ec6f1cceb25ce36da6e8cc7b083231ba665c4e11995367637f8590990310546cb4c3382260ae25f8cbf10a562dfc2668b8497e314ac5bdc4d716f52f8602b858107bd070670281c11b3a51d46e88411082a37c4619818528f632020e0c5290a5a070461992851ba22f846ff84171be2342ca3b83f517e12f862968529038230cc9428dd1274e0fd45f88be128ee37c20e0c1c11bc6374420d84191bfe37c46bd8c8107ea05245f84de399da51846ff842307ea37c4a3b8bf08e031c0c3804be183822f840a484e1190235c46f15477838212940a48c8097c3070435e852b0d9614a432a8be11a022e425f0c52b0a52133c5f04dbd80c24a62685c6c50d7a14a4685851e836f150c0db4d7b8ae64c020d8c1b1037251040c54d71894611c26acc52b0a5214b42048407003e34de2a8847694af2d245c58293160528fe294851e947b14a429680a90b66103a0e0c1c1147a28fc6ff8d3714ae367424f8de309660fbc6de4d37947e0704294851f1bfe1b1435e8a571b3a33b46e8841b1866342e0c486a099db14a42968409080e003c664c54107ad295ea3a84131ba11ab6356852e947f51846e88a3d0d7a1b2c296865514ae0fec51f84cb1481295e2948a57147a1af436586551ae1294e9a6868c838337c47028d7b28fa3204a3b86831bfe33241668d5914a60e0412d93c505f6342c36781c119da0a24a3f85051a6e2832a3fc529141634de1368d36a8ef37c4294947728fd35ee6f894771c0a14a46bd868728ff296c2818a60a8fb3814a3dc2e3199151e6295852928d151dea3b8df10d8a1af434f825f28c230cc20c8dd0a8ef1b1435e86a29ae3132c52c4a539c0a51dc6b84a3d947a35c435e852b0d96381432b864f14a54d9e0659366a8ef0b6466454758a5214b49429461186610846ff54738dca4bfc40485f6949b1b9c1d14a3d8a561b3c35e8a4d147a2942526c52b149a27cc35e8d3705360a644bb8a3128e3)))) (q (q (ReplayFast.packedGroup 6 0x3c1c77f84131e0153060f983489d4f3a9c74d841b1c3552fe0188ddf00aa1c52a5ec143062136be6d78740a45f48bc07654598b025162a5dc1891039523e8ef8f41082a4702607c11b291d1d9e3b38c0ea96b45241658fd6a8a7514c71882cb1cf538bea5a8e2ea9731f3c91354b78076079aa5ac2cb1ced52ce973928d050152c65d48a63173713345cd42178462085c7f454af867a28daa56c067041152aea558e810436393aa55c2330432421aa54c2cf1e9141368268f55059e4042a53d2050625414e8218ed3082a414aa52c9f91552134c55d549188be00a25c4d49114c62e242698ba8a94728e45ae94a189a62d1aa4fc16906dd527626b8ac0a93701ac10354999c66086c723547780ce51daa4bc41d1d951d362be8e050e9a164aa4ad4531c954fe637181c727f1524e5ad8a37099a2d3aa48d49114ba1344523549189ae13545c1548f86be0ae2a46c9db13c2522e26b897ca913135c4da54879f7e324c7ec54858d761b2432e548387e61302a40c62d026649caa3fc05f00ba0c4aa3ec2cf1fbd51ee1a58301038548e691c81eea8ef0c041044e4188263902a13c41b0861328e35d86c919454fe69fc9427074938f60178e3ca47f10dc920923ea8df06ec08054678f5201e2a32c1d524f1518e2f3844aa883047423b54238d761b2432a541d886e4902a06c0d10501500ea01832f065a298aa01cb61066a28da9f7ca9715820cec4fc53df84f617a29e1d3c3207a106c76553c38842104c76651e3835206d40804f45a38a478c20a8f44a47f17a491f840aa77f07440c553b3886e49f29d4c1d102014dce14a8592a3e707848f9470183be1c029b2d425276517862f0941c81b303649df535f852a4d7a799c5571e65344631d8d10999f072c667535b844a519a9aac50527dd1d862e8876090b7019c42d533383964cca419d42d10654d1e2488d46972f293c5cb4bc1839a2f029a1c03703cd4bd62b192f4938315f44e05337853a4f7a948c0cb26e54a061c09354a44f055c9a14fef83964d6a6fac1cd266d37c637a927899bb04fc66e4ddf806237d26edc2211bbd36e601f8db89b9718eca11472587061c923c9c6e90f2536f629492269b6751740f081e31fee3f847f79027043609b44454d89a7fe088c1188e469acb02442cf82469aa3124c1e74d478ada0f3a68ec4e9081934462ac8557245600a41f584c09a17190c9e14d0183a65032673c51919cd33ce31682f699df0e04675c24b26f533a604e8099248910ce29793c90865339e22d8ce582be13e2671c2d705b6392a670c6c90d8618549704cdf836606ac0c6406580ca070a66ec1f9062133669ff8cd7845e08d4a01442f819210ba667c29107424a0440c4ccb83a2033c0e14c93892e12747e94c8f8afa07ba642cc85059a0b2c7e34c859f160b8c89c4c6f98de452c1718f9098df0b341658fd898bf317c0154c6ba6da0ae2634c52d01a6070a43dc1e1078a162c334487990f221ec2ad4949929213344ac4c51839e071c52f4b97a42e297c90b84c9172d313615282e6981316cc054851b08192fc61c492a48bbf177c2ad4bc1852a031c9c892fe90531ba44144b6b8192173c2194a3f814e13bc206481d8d761b0c34f47c38dd619523d2c50325fd1c462e794728bf305440da85f887fb1bec39d83fd1bd914e617182cf1939120e259943887770eec64e82dd1a8d0eee16582c7194909163d287488007000c0dcc52b0a5a31aa001cceb077606e438881ed048a1f0c16682e305b22f040018482848b00c42b282450a721ff23e1c52b0a5a33ba29cc74b1be90eee295852d1a4e4b9c66c41b98a72153c2a6854903da1af429586cb0a5a33ac2b087c3103a4b9c1f880610caa338c325849117e20eec09181b9191e0b345e043bb99d614ac29489d1095a4a441678bc083730eec0d889d10372323c021811328ee076401f802919ce0f3c04e87951b12335a3e1c52b0a52180c30287c325222f0240eccb119ca33ac29c854b147e20744e84a3f99620b8c675481d859a0b645e084830e170bec90f45399b7a32c429c8bc1147e120c16c8cea8a7336f429c8483057e32c229ccdbd19620b2c6728237036227445b581b883db15f42bd870b03da20745e041ed8aee15f42bd81ed0e2214e451fcdbd189907b60f6822d0e1520761668cea83db15ec2be81ed0a73120c6288cea83db15ec2be81ed19d60b8c38541ed8af615f40f68ceb0e1600c451f857d0af606c40dc89d1181214c429b85390c9631a440e8ccb03ce1d1c3f88d1d1be212946854c698a624d1a5e0c52b0a5a2f02628c2d90e153136672823700be379a604c57b0afa33ac2bd857d08fe123424a87c31be211c44e84bc19aa24b9c66e47c38a5614b467492e71b651c46295852d17b64b9c5e044838a5614b46b292e719bd07b600181c10afa15ec3858ceb03da0b3466e41ed838214ac29692e70af60b346a841b98a5614b4a32400383620704295852d000615f42bd94650382000c2be857b19d607b44e8825d03061b140dc836d278a0bec6044003838207b42b289d1022651e40d88529090630fc6f58047289e376c6268cf3042a04bc0c1818508f237ec270825d28f237ac1e081d90d8a06e4688836d0b420ae4300873b0e221d043e181e700061162626c6c503720bec12e8c4d2789120e35e86cb0906195417d89d10d7a) (ReplayFast.packedGroup 6 0x1aa4ad485db13ae1b0c35d80bf0172135c26584d10866170c1c686a50a3a281c1488a2e886707342e486c92a920a440638871147628b45188511086555260e685c90d92219c5098a05141214440648433a7f60f64219552d95da0ddc5684f1d8da21b0c367815f09f605fc0e146a993ae02ec36480bf0172135c26584d1107220dc4bb952d12e90abe1a4954900520abc2ad446583c202e405f86d10d9e00a4354855b02b20484232846b274e3c72ad6c0b92b5a05740b8955f04c556b611e830101721b443679569038605f413155ab82ba0e041b55589ab1226eaad4c6bb1a0256a2a96d3fb24560faca9655a993ae02ecac055a786ee2cbaad2c5c50ab5568e120823b00be54daac6c8010d152c86590829d2b1956864dc89e529eb073c37494f4a943144493449d781761aec4eb897f1a024b024ebc0bb0d861aec4eb8d010bc6175c2ed927d2792567c2e1838d0d414f260e486db29d214445758b3f0a5e1f6c3da929116ae057c27d85192941275e0e480bb0d861aec4d18d010bc626e42ed86e9137e53a44f285c3071a49dc35289d709fe4a449e4852ea45f48bc297559f963e0a445b2559d866a35a2acdc3e31a155666267957cab2f047c23a5595ab2a26e419a8970ab2b0cb4197897e96435654590558b96c60a5457649a9934e562c4d45595852a2b1a219c6db0865564e42a885725c15646439829110d1563e42c8293108956361488acaab170a4c4ca5589934a0a4c4f155878b722bb2ac2c5e323ee560626b8d68aafb5604ac2899ca3ef47dcabe5581ab0e0a541488b4ea3ef47dc14e9580ab0f2b8c14e8b06aafb55f44ed558593660a4c4e7558385222832abfcb1705222d72960ca39052228428fbcb5b05222c522f1c5e323ee2d841488b1aa3ef47dc96045e38bc627826b4d57f1ad225c4149896aab030a54573557f946e25f41488a0eaafb267c14989b48bc747dc4dc45df8d92178c2ef557baaf22c5c2668b08aaf3135cabbc4cf160955ce08a84a69e671b24799830f2ae64b8213bc0cb04ed55d6a92832310d9559e36b8b5eaaab248419088eaa98b1b443678117298902ee04480baaaa309440555179a2f23c142109160aa9308dc1a492290625551637383a4aa7f0c3c11b8312aa7b0294aaf55298dc60e9205dc0bb0bf602ec2d184452a8a17a2a58d4b12a2a54a452e40bb88921aec05d8d011735545626b84cf172902ee22295432a2a547436886c30d9e1aec364823d03c24b0c2ad85ad04ca02ec05b93fb2456559a5cdd549173654f4a94955097375524a9f8b9b2aa95526aa4953d2aa2132c5188293141154f626b84cf2a795526a9f9555099a5522ab9c027057155c62c183ecaad355a417d823caadf10547e0556da46e376a80dcf5d059e406aab5c6e10dc62d6a7c9c2cd1f2555a6361825906d6557aab3c06b03c2160c1e286d10d9e1b2422285e925ce16b425f826501ee03f408e9338aacb09b4a2c556380aa55860189256aabf16b412b555d83a202f4080546f835651baaadc0cf027e01b2aaad55514c5550e29f9542aab3006c00b800d03f248a40365557858e4452888d1571f2e0b3c888555594720a4c50855538d861aec350555194ba28d41498a0c9e67337479953fbaa0e4feaaa7c62b0fd55536490861f1249552e0f18264aa932c241498b50aa7b54f45824f1d9e3a160c1fb554786d6095aaa2c5850479550e2a085e8aa2b1534a8a55378da21b0c36786bb2a6d55062d5840aaa7f2ea45ae8293162d54f65ca8293169954ee36886cf0137026c04c81c2aa73046c1af82b2aa6f4b0c1054a438996290aa9ac4cb10f154ce9da84aca9230f24a48549f89ae54aa488c1e303ca2444a4f88f0aa6304c4189552f89ae2bf2a96d491097d54ae26a8b42aa53132c528550b8a32542aa93c31504715496439832911b5548e26b8838aa431eec3c7551f88ce1852a8ec54b0aa217a23f5c527244e199c3f5551b88324dc2a8cc30f061a04fc103551788ba12faa8ac5530bd1544e1f184baaa23022411f550f83c20794186550da40a492a3f5c7d10fd51c5601887151bbd178e1f194fa8bbf178c2ef5509828654246e1550b88c23392a84c6130625541e1e483c5097554160a1831324964ed60f283c90c26156a406c33f276a07cc406504da09a514aa81c3ed00d20c4aa80c3ed07ed53fe0f181e1281953f67a98f5708263d72a7dc45d097536262ad845d249508be6c4822f27fd53e60e786e90a2249a41959428a9ef037c0e154f58a220de49348810a9e74f2494854f189ae2b129c1d22727064a42a77cce716a953b6113820f1ca51a4e36b93eb06f2187c34954eb846608641128fe8a9d31ba40e3851124d24faaa73c51b2641539618a8240a9bb1dc4a6e54e3803e006406f52c98a224b2495754e18a5e537e3ef87db0eea53763be82f304da0d5aa6dc1430625536626b8968a9af133c4c554d580de08f2a69c1f304755256a4e8abaa09b08cc112904c98df31bc826d04d29a64182559c4cd1565312602a943f189201e2a29d4532929534e16782e32031534672382cd1ced533e0e88c68a99b04cc67944f589f613d40b192baa9971ba49348792a09b31bc7ad4c85990a4132a64c23d03e60d241204b7d899a2df2a33d4671ad5531e08881448cbf00c432f54c58236070a349c6930f11530e920920fa41e)) (q (ReplayFast.packedGroup 6 0x202c78e53c989922aba2c2c58527bd4f0672c90c9044241a29c7d4052593399c11690068877160c21d85e89fd34c64405c80b16fd3e7ea7594ed2931394e5378a8f05262aa2727c56d20c1226e431889b099a2282723cf991f4e12147cf4e338ade443a10ec21d1c9e391c719821f1c71393e727822b0422394a727ce4f1d0108769648235043a08a47f452c9a5923f841109026a59308b41099086a58315a42b1905ea54715942b58571238149a62c282069c9f0854727448989121274243917089134594244915ca42f180c3028e72a3d3439c24a8f769c9b47747328e4d1c6947768ee92a31fb94776116821320e946be732822b1c69393611682151c9939468d78e8d1c76085472851afa35e40dc1108fe2a35f084c116908c919b0a3c50148a996b60a3c573489995760a4c53a488d911a226448e828f116d226614c828b11992236454888d052622628a8d151238a11fc8db515188fa12448f44f338c26565a683c03b1c592deea51949f16f51fbe68387ee9e3b1b9c1d44f19969a133c51a4b7b96f628d2683d575067654925bfc6e70be9202640485f296f713445174b5596fe13345244a4f90164c62521cb7b149e290c5224a33823e12b2505c24b02ba0e041b649dd81a24e3a3d8c7b10fb926fe1b98b3a8fdf555444347edaa86275a3c1c5110a5d1dfe3c3877d08c25372371c5ab086e101a354c77f19e51a4e36886cf0b5a095ca9e80a1038517661c8862d063a0a943f7877b0f06175e6798461833a0d62157d5af053a562a156cf1923ba1fb4211841f235d02ee35d8d011e66176c2ec85d70d861aa42e185c1055e02ec78e92c12b3e564436b82ad10e2280c51a855b039a144429787db0f6a4a449b88a3307f237dc2308467242e28ba156c6bb1a02567c06492c10dae564436185c90522072c4338a0d0ab6144429787db0f6a10c41fc83fb141637dc2308467242e281a05dc2af1e661aa42e085c30b6a1aec68085db0bb2175c05d86c3137e1a4c4ee95b92b6645443718ae7167a156c156861f099e2cb45a683770cca1a3441287bb25224dc45aa83f908ce37da4dfc2af1e661aa42e186bb1a02176c05d85c90d262774adc91510dc60ab49e04693855e3ccc35485c3137d0abe79986a90b82170c35d8d010bb617642eb80bb0d860abc4c0897112f620e44b5897f12e620dc28886d7039e156c29787db0f6a4dc494883f912f237dca858467242e25d2157c6bb1a0202ec157950913690abe79986a90b82170c2da86bb1a0202ec36195952b420abc4ef95930d26135428589c52a162752157c0bb1e661aec68086a90b86565426b95a0855b3ccc2e086bb1a0217642eb82af0d8605741c0836b2b02156c15695a28d530abc354838d04d126f690d920e8d531aec68080bb2b4e1aa44de8f1d2582560c1bb86650dae341c51a81cd2591341e36b832f0522072ca9494a1141926f64c0959512e225ec4bf86d706f214440e792692a511aa635489bd0d76340468391510c3e1b8c79995a70bb61b0c2e493c1165a2b9c1bb8665099e2d349e487b710021a3c289850b29de2d0a9e4c5db0d76340459e86c325222d54673952aa783187cabf829127d60de456b8af10f1e1e2433287bb10024abc34684170861341e35489bf89ae26f60e286bb1a023ccc2ed80bb0d8617244ee9569137e4f049e486db0a220fe49e5852e8d531aec6808f330bb602ecaca95a129121b0c2e484d713be267c4de86a927d6032c1fc8d070f1d5686ad089dcab4f0abc1c08268a79327749e49568ab3f28141488a2cab0728841488a00ab03078c13049bf937e2bd41488b3eaad3567c4f2556786f609a2aa7d2051b8554ee02b81f0aa13135c4dc515196be0a4458c514f86f2569a799c0bb0d7634042f191f70d763404ac0477f8efe1dca590c5b9283d26a659089a89e3b284c1488a3a88cb453c8aa841322a110ce1bc837716610abe35d8d01086602ec1578a352b0625ea157c0bb08661aec68095b32b7202e405f95a90bb61b0cab39229055e170c1c695690d4a05fc0b980832a750abe05d84330d763404adc9567017202fcad9922913ba56a42eb85db24fa176436185c90d9256ecad6825f04ba17049c292e11e661194157823700c2016ca848f1d2a9d119605f80b9017610cc35d8d012b7256ccad485c12452097c361825d270a3ccc2ed85d90bae08f40fc82fb01be1192ad6c0bb08661aec68095672b52175c2ed927d0d8655a41f98d0b2b5956ee21986bb1a0202ec4ee95a90bae176c93e86c30d5156ceadd8854ab5b277435495ad2b6555a6ab395bd071a55a2aded5a9017e02e405d84330d763404adc956713ba175c2ed927d0d861aa4add92292b7a05c40be823d03f254eaaded5692acd553e37195ad167a2b9c5af8b55169a2cb41ca850b2a9d56b61489578aad30904ad681b52ad11aa64da899f137a277c9f584d50f1e27143dd92910d522752addc91505222312adcc85711920a4448c55b78e6e1ff2ab3c6bb1a02568a371c6e32acd55fe06480c715e12776abf89dcab6b0cfc12055b3899e2d32ad8c241060208f2a9dc6d10d9e54eca7b55698482098c04e9568ab5310cc05d86bb1a0247daad1c3492b4534ce69995a9168956beac58291163956a61488afeaa9326c44e382931335275e2d185c688671aec68084328d53057c28c84fa8867) (q (ReplayFast.packedGroup 6 0x4661444f81ce519a000c44f038200042998d970a5a0fd42258beb01c2136c38a40018a6a17ac22781c10a66365c0f685930fe61ff437d874b03ce377c000803b17d631ec1f88d711b6e32fc6ee45338bae17ac2998beb0ae2070422781ed139a377a2ebc53317d6136c2b8803f0a5a112c0708d31044a495a299c571007e14cc0e0844f03da079c3a186ff0b2617ac2bcc52d01f6112a29ac565038114ce61681b105c637ea26dc52b0a5a014c02a8de288c312cca1f444f8382089c69842e58ae6322a0d2c0910343068429985312472091a0d0c1e702a61d0429a81998eae091a0aac565045a377c9b18dd682a736bc0f34059863a0a9431686650dae187c23085d703321db440a881f1022313417286530d1e1a34091803b03b2123c2af84ff034a1e04932835906ae067c0ce81a102a2054c0aa859f19e617643bb877b0bda15e4227822d042a1cb4094872f0e621f2428884db122e1cec37c860909660162396c4d7099e245c39687a30f421c0cb05853c922f245c0e995b7870e063a396d5b70f8a1cb4b05c4550c1156de3af800b048e01642ea83da889f00ec22741a58c3e199436b82a5063a175c40f868d0d1e18b440a86530abe1db462682e500761dd417a94cd19e608542be81a5026a17642f6848f025256dc2c947718dea17fa0ccc31d054a06622ebc7710efa175a958d07502ba4ac40c78047274158260d59278abe718dc25d4e1f83a202f40c84e0d9c22387c1668e0c82cf059caf955d78082575ab03c6370de61972b02c38726d1580e9278f33249558060ea83aeabff0d041d855fd835a37c2afdc1690cf20daaafcc63724a157de24a8c7eabeb012c1eb55f382c600a2af0c48d2bc157c6248848d08fe36542748d90880b116ca7d93ed097a1b0431f81b32456156c20284fcabdf19b427e533d82d24cf233ac6710cea156aaf6cc4b07b94b4e2b692d2abd718745ba55e998c2579e1718ca8abcb12346ca55d1a8962f625b4c5270a4a14845b453f1a89657449f855d3aba65762af1c4951771578624a8c789af30b7c6bc4d779aee32a2200c5270a46025c2d08400abbf1bc4ad753f18a4a14849f84d7785be35daaeec7990f96573a966c4a12599576e2508cd0a5a712141e792d32bb3148c292860308a5575e04f8028abab4b4c22955d38f7a1f1aae8c7cb0f45573e0a484daa897149c292944aab9b1f2c26d55cb822a00a2ae4c05507b902563ab80950492054c37c55c78dde0ec2ae2c01903f20aca6a5c5711a95570e3a08ddea9971e9c13ac74b1bbd032e0658274a677073ca654803873618e436942f98c521b2417c81e9050d1a062de933a8beb1b94290876524fe1d8c3f188030d6a4bfc34085f4a4e302a493851fba3f6082aadfd5bf05c60b347c44ef99d9e0b3477c55c18c7e1302adfcf53059e403a3b3d36d056918863b3893f0c42259a3b3c6250c3e24f2305c60f0c161b4a261c63b0da6183c26140d581aa491214fc767053d56f6095812d25c956ee18b82a50f264f841ab52e381964b8aadcc5d503d62062ad9c6350c66156aad2c5bf2b49504e0e59412a94f190ca5355af8c6e1952a09d41301e50a9e15382f6ab5b0a7478e54a98dd61a7a762cead059e3b127f6d4a91fd956a60e893bf0d3a0632ad0c39b069a2c8c62f8c9eaa9318dc260407f88da13f203ec07f000201f253bd5a114ee263c1488a96aa13442424590e69a6734ccaa44211aa120844115821f1fb9569e2e783a2ab47161c36955a1ab420a741498982ab4329b414a8986ab3f509401492e500be0a1aacbca9913220a745605087841e088c843428983c20a22ac9c1cb1fd12ca61bb8379165156460e583a684eb17549b8932b04e9562ea0980f0890f121c8e15583839603b498b83a4a947528c8709109093a3df2a84d0c92a123fdaa35c3790dba51ac9f546a98b5e101a0ccc199032e1aa2230c78b0f0e1dd43be846105ed55fe28e86a6aaeb398c20b8e5eaad7543492754a78286342c92593b3294d55a60568266aaab1adc3608654aa871b043e1553d8d861adc2ff5367a6ce4dc4995c7bb0ec90e8e373932b074554d611294e6a8cf01542f8855f0466519aa95c19f086154a62b985c691531b9436d8b62913322a444c5525a1c63bbc20a90f69aa329e41498a9890b700bc6a845ad822e216a2c2c5ad0b094b062b892c0aa2f18eca8b550b8dbe55aaa66c329299953ee31d94faa67f175499f534780664d1aa73c56b268552f633694e6a937190ca5e53b38b16526a95ec5ab2765372e09e8dcaa0eb0e1495e482b872a20aa108d07504224012a84c21520d153be27486e2970b193c328910c96ab12e423b494996aa2e1243fc87f1292221243fd4ef10fe133c4a154ef89ae54d28f4d1e90922124c7c14fd18b56101a7ddcabd155e133c4fb482d905a3eec249847d1fa12df65be8b82a9db442485a82cf1ef949a602f9268a9bb06cc27c52eba5d61e52243d1e7090e3f6276bceef042a3b5aa4fd49f21ad528ea518f83092e3ddaa51c49b0932439aa50c28b05322bfaa4fcff9042a41aaa4cc33914bd5226068810096fb2df45239309898a29425bec4d316f922a6454828b05322c5278ccf1916b93e7e37293090be939367cf8e4ca7bf29b49b88a8c9133226454a53cb93f227b414989e695672acc4fd84cb13e52ace26b8ab29017) (ReplayFast.packedGroup 6 0x404a65fc459145200d420d84230292120452c92bb096232cc50e8cb9a0260fbc89d8bff97fe44ba659d01707de4514628d13317ff532ca1f4a59a02a0fbc8a091311bbe08b45ff874888b328a420d84230aa2150c1eb800f08b2125424083ef227a103452c914509d2450252cc551081610342158a5909d2451a52cd01522621cd6a658dec88b3150c1eb800f0aa21804514841b08461cd41f79145227644d468e840b081a01548a0842b09be041c25995ed08b11cd651481490a860f5c00785510c02106c211807b202e404c20683ef09be404439a8d1d20291cd608384591896118203dc0351bbe08b43a487350e3601ec00381289453048c1fa9452943b13a423a4885859a0b7c1718f86903f207c16582dd223d207e7db82c51f29207698b80ee8fa70c84149880a8d5f553c92745f9845a52fa1c5c38b13260a7454d438b85320a6c4dd435984da35921abc26d1c090bd62fc86af07160d645318357254a28e49978a2901a24914143829913f6090c17a46af86b2298c1ab897f053a32e22fcc38d06ad0d6e295937486b34d741abc35914720d5c4bf829713f60e2c2fc81ad06b517e61ac8a3906ae25fc14b89fb053a298c6288a6714be1b6c2fc81bb0fa6207429787e70f221abc0f98c7a903b06d4443888509fe143c0c695bd14911abe1bc838b110e22141418243049628a433286af2b76287418893af0c7a190440e47d386ae25fc52f80c106b228e414b89fb18a2299c36d80ad0a2214bc91787e700de1e4463d942903e6549a2fcc38b06b70a1c922932d04860bd4514435794ce297c288835914720d6c62886db0a5e4cec3ed87dd0efa20041c580d1248a090c9978a290cca0d5c161868e86b70e2c1ba932f14510d66533835912fe17e41ad866519650d6e5338a5f071603449228243050e0e749978a2906ee075436d8ca7070e51c405e955d14c60ebc35e82370a220d2c9508301032e070c1ad815f0efa296440f938927a917e61ac897f0716034414381d514ce0e743ed877d0fa64cbc1c394712aba28a41d786bd06ee17e411b947a8fa7198433287d299674d4c514435994ce0d649a98a290cca0e2c6538387255a298c18a829b06ee27ec4068a1d033b0a940ce435994ce297c6538a6305e7144497f419d8fbe1f6c3ba877d06b20d5c0ce824305e607a4141481d8d0217fa1c5c38b14bd139e2a185c687170e2c533881d0a22139a40eccb30d760dc440e8d011471139e2ee8a630dca1aec273852f0fce1e4465f87b9147132fe1c58a671966177453186c326320dd43e9ca0b14511ee635d8d0089cf073c9778a38871732cc2ee8a630b920e2c65f84e70b6a3e7c0e681cf12fe4a9451c44e7997e0e2c2ee8a630bce290437286bb0b9249dc52c819b0e4a28a20cdc3fb0cce055c91384e70fa6066c3dc8430997f0e2c36186bb09fe1a8a1c5ccb306e20e2c40e8a3899734bf451c4cb38d76340451c85dd14c60a744bf829913ba27ea40eca5f0bba298c2e48c51261a3fa42da85dd14c616e453384ff10390bd652f81e903e60bd450e46af86e60c5499d851126ba299a1d2c6ed0bfd0bd6152837318a21ba490c95bb074a1abc3c5877505e9329e0e9960498f70e7c90d9428989b12bc68e84ac985b07cc1a740f58086572a077c0ef033603d2613c48f091a3e0a60bc50307f6139a5f9c0c9260e2daa273c52f273a139a3e0c4130f812fae25b83f697a31bd41d84bb78712571a590c2cf2011291636c8b209447014c2b18d548beb17d45248a178de63402404c80925fd17d60e9838726d24bf452585f512ea4a7c05e86b7075e291419f8a1700b2288c0ae9209270a062c129921f0a864fca522c1d3070e4da452385f512ea291450392fd13e20a3c52389f10b1e292c30f910c948b074c1c383af253e1aec05e9369148e4bf452580d129124d4c143861f144608dc1bb89f10b1e467a2fac1d3070e4da452392fd149617d49a98a23148a27c414d861f06ee436a522c80d142e01661bb80588beb291468086b703a60e1c1d79369148e4bf45258a07072a174414a8bb7067e187c50b90db0c5a0ddc2fa8a23273e4aa25dbc1d3070e4da45238a07052a174452292fd149627c42c7851128e52ec637995fe8cd719ac9484917853607ac06385d110324d140794815868218e432e44898912391a3e4c5a708191e06a6381c28ef71cbcaa54777ab7e44b41658fc28edb15c42b291608ebb15bc2b291c28eb3158c727474f88fa124479c4339867252ba398ca63066e2d82397c5550a8e171a396c5530a8a171a144c1e305111bf692587268c13342c9d9949a8bdb18e418745d9a71a062a2ebd2e10bfd07be37e81ee834306846018bf28343347c01586090bda33ec0d08d9f1a3e175c6b2875d0e3602b401585d917a22ec40298c268bb317b467d81a11b3e347c2eb8d650eb21d3c01594590bb117b60d08d9f07320e743fa8d8b0bda106c60b4609843636622f6c0ad04b2300c6ba8cb3194d068665381a107320e742f68cfb0b52095c00f8cb307320e6c15945ed994e0dc41218261015a32e20d0cd1f005635d412d8cfb0bae06845e880530432097c60b8bb1034a329a0d0cd1f1aea096c015825f182e329c5db80370342015c2ecc3f31b09068667d802b0bae083c0d045d7805609b467d4535822214ce021812e89b7071c0e5897a8003))))) (q (q (q (ReplayFast.packedGroup 6 0x9a240ac6f31029288651d8377144133ce2f195991ad133468fb8d69099a55f265cd59719720a6c14c89b89973278414b8b60938f271c65c8aa89987330c7d484911f6d330e2498495230d32fe9dc924099730a5c5a24c9b85360a745474ab395663eea647ca79052a264262bc6370c860d2a629d15d08fe45922cfcfc3091a3ef22c3c49309223f6a123c5870c6e0fb2002c26d0b3e323c002824698a304542994bff8c96424a5aad4a115c20a3c5a24ab189d212b252cca03099a2b8a517ca2f1fca086c8204a2f844e083c8484a299452089c10790969453414410d8fe680f7154403d498f84363b42432c3c507d23622409c81310ca0a3414589b690cb268414b8ae8901f522c4ed47c581a603342054777a8be02aa235c3c507d204f425f846b0ab51d7ea6c898c8eab1cf47f0821b204d1cf611390868e47409c325902a8e43177405d470784d2027413145e58bea28ba2dbc5c304c513769d987272606493c97344558bb655c2228c6370cb9113e37595430d410f86068828687b718dc25f43598c86536a0a3d0bb05963e0a065c7772089028e2748f3280f7093c2f2400780f6108480790ad000e0834a7387490e421c6c03d8421014639b401680e700f2001405940a3800e0834210807b07e64484894857b01461ff43a594e7201d028e2af820d0b2617c48564007889e108403d81a11a9a106c891912908a239b41f991210af6051c89284b309ba1c8c051870707c20f6c003842b080e137c06587c508aa11e424085351f11032e03d842108a239b41f99121225215ec0a3912509661c1c1ed83590ebe1d2c2db80ca8e0f01ec21087068e4701ec21084511cda0fcc89091290af6051c89284b30836448c26e840b08560f6c383d0ad0f4e1d2c03d8421225216dea36900e89bb01ec21084511cda44a420d91230a9216cc84f835920fa4c941358d650eae1d04807946d21590d66210807b0b6e44a20a3c42100f644a42288e6d07e644842bd844f1a9206846a68423224e106c89184e924e2038c84f811d012244b4325870702a206cc0538a3f0812154421592cd08ea11dc7c484790962342c01a83db105e1e9c3d1907d0ebe1c8c3e583591aca136426e826f028e02ca383c07b0842106c8918423224e35340d0844f09d21144736927b0e0e1034203800f088a022a383c42100f6068422784511cda353420d91230846449c27480e3023a0fcc89485490aa211dc68592c520fa16de1ac90ac88a3113c210807b0342353421191270836448c03785b7224a13a4071811d07ee10d42048407014e15445aa81c2878301541e086fb0df21144a1f45b780f6108489683c1089a108403d91290abe106c89186030b6e4484a268435213e192c37e907d0afa088438387548dfb1bf497345b7884201ec2db91288a6f120429b444f80f6108420d91230b6a02b422784430c4f4904132444f80f61084856912906b241f42f8855f0846449c20d9123089e083431383f3289a39b484f80e70e7a1664325912c8e7b024401687fb0e4202ca313c20d225244846b587fd201e1d2ca36435980f610842f8855f0846449c20d9123043615f42c987f30eae1bec1ac909f015251343139120889f42b40d592e90e7a0fcc07f9121089e13a489284bd0966273c558829703a62d3a227c44f001e022a39ed129215a39b41fb92f901ce08cca26843525ce4ecc4c7924b29de4c4a313d25b17c212cc2158c9b224916de09b90ac88b31ea42ca444f881a04349474137805a113a065c41b084201ec891842b019649046b2909e821b49c4981840881cb57343d140e3814610e4204407b88b2106c1fa807b227639c489e9013012b192c0aa407b87ea116403d85b71f22389c04a8f8d08c2532c7a6409588b20154016807b08463e3c62b8c53077a113427492711e9a3dac0ec80910b3e17e4ae194cb0df203940718095287e04dc086873c8b6f0fd422c83d90836108c02585b7228e39d48a28567001244fc251811507ae150c5ff45b7a60212942ae854319a216dc80c914b05be061c88e45b787ea11644328009203a39eca658460801312cc2bd83bd0c9611fc301880f0012001c1f087a30df61e843f887f30a7a16dc3134865a02a39cc0aa864b2285116603d841b084611642af83f507de39bc7c59133225e4c04252854322724044325822d1bbe1d1c3a187f10dfe16642dc886508fe3344898407b945201ec22cc3ef226901ee211845914522964226847907ea0fbc03d8e6e94b3296424f8c5094b30fbc8984a2988b211e401a8a59093e32e465f8cc307ea28a47394cc3820e203e301857b0ace12cc32584570f7e1ef437f880e997f450429b83f51ced32e622c8a59093e11e48a1853719670fd473d4a598846451c21182e3202d28a622790b28a6f0524083803500aa12cc514853719720f82514c149020e00d4259845719661f12005c3c100aa12cc00587c508ad116620d842308b2004400f83d70a8228a452c82e3227a34748a34a59a02e34748094a2994520fbc01a8149197e120452c4cbf8246330a22cccbf08b228a409183ef198731bc03dc035029201ec8089015096650fc0838cb98f4e32ce39b812888b332cc22c8a2908364aec50e84b1197132ce22c8a290846330c89f92bb096232ca661ccb3096631461f7913297ff4aec2588bff143a314480b4bff97fe) (ReplayFast.packedGroup 6 0x329c17585d309fe23d41e383c926a6347c97e8d01062a1adc35d86f31bee05443d7896312b623fc59b92ff06ee06723d7c0590f5e21ba456c37d224d221668f885f9a021bcc1a5481f910a207a41ac38725fa1cb413446218dbe18821dbc29f076e0052310c0c90b9e0a6c2c792dc876f174c27f83b725fa0e1c31047b386060822310c1d326a60ed43798ca711021ecc31088e68f674bfc3ee88010c4223bc46b88eb0cca0ddc95746218aae15142a9854d078a0f246e188790996221a1dbd2fd076d18760e99408876f155c0139353057218741db862111fe1ebe26b88f88c43155c0139353057218741db880d259618844b388ad070e0ddc7488e6b059a38ea310c557004e4d4c15c85d30c3a203496583c50792370c31084cf129918861bb861f070e40ec78a8185103d187668088e30de6135c47546178a4e21d22edd05d0596451a2e9ca1710be548c42b4015853e00542c8c3c30792129a0abc1d3280105464b289031266254c4b3888911de173c36f839102ae149c0648667038a520200ac84d004e0f0c00a83c9070e34040a892fd0de604bc31085db25b515fe82e901705864092218cef91e7d10b685a9109059a400a214c3c707924f6a1e6c6f525e50ee679f8ea501ce442214fc919108e23d448383c3078a0f1c1e481cd053e13fc2148913267a23cc1dc8431124a1b6c332852f0fba20042bf842d079a248428c89090c3a1a2c20991a6879b3c4414f84ff108e073421889250db614bc3ee880107920f1c2148913267a0f34479457f853e13fc42388f5120e073421889250db614bc3ee88010fb60f241e3842912264cf44798f110a4e18c42b68921079b1bc41e6866506ee1a422b6c3c5079218b431588db1b86243a218c3c9085210be6de8912877323d448388470192073414f84ff0d5a10a44898f11106a0f1c1e494bd0a3237dc49289090cc21adc36d852f0fb61f743da8801085e10c42bf85d307720f362da92f2877317ac1dc83c70792109434583cd090a187430b873b0fe616448ea4429853e13fc42381cd11ea241c78880c9106a0ee426f83fb226a16d43568429084a02c42e189250a3e1b6ca07866308f21f6c3ee87b50f9e2004217843109c61a2c2bf85d30c0615b45f646ad8f5e1ecc3da87e10d5a10c289ac847039a44d4788429f91ea241c788826b07860f1c42689130a060fec87a829f235544d6979850311ea241c36a86b70a5e282c3ed94b911e50a7e2f591db209e158c113803f053d44ce42689129e2323d42254c1791ea241c1e48dbd0e4a244c4798503033524fe25e890e926f22ec48748f58bce23d2493c8f30cc64cf448948f5878a0f1c06e844091bb06cc0d5818e917718dca83484d82be4eea2edc5130a0e254a0a8c9390bb623740af893702ba23d40a8890925fa24fc1bb8f1082a323740da88bb109a176c49d815f126e057447a866702a244d4493893e92770f0c1e382ac924f16d437481cd078a0f1c2e1893b0a060a7460b8f9f261e249a45dc5db11ba057c49b815d11ea199c0da815107860f141e38503055a16d48998909039e1ba489a893f0b8624ec60b8927088217242f38f9f052622ea89ac3751e2144ce9c98bf10e59448e149930c8bb723740af893702ba23d40da81511272448c48485db017a21322edc6e9039e199c2ed8c17124d176e1e283c70882179c2ed88bb0e1a24ea891d36b127623740da80bd109a24e40ae88f502be24dc1e283c708961c34891513189ae1334898893d0c6e24d2898c4cd2a0e24d2897c0dd23f1449e90492ee9e230f0c1e385051e22460c20a9190a24747e445d48dd91ba24fc013801522460de448481d3025e063a891c93911ba24fc9dd89370a0a466c2828027002a0f1c1e4903505c604bc89148dda77624dc2ab8027002a449c46e82b720ea23d41528877025e0c6c0c781d3121224e41b9879327c24992893c3c50792370c49a912590ee133449c51239f5a3ec42708fae876f0d0431c830f03560eda890c5b91f3d414e9e19052a23b41148b282d71f8542ce4c6909f853a2a5284bcfb520720b8c8d05087a10e0b7c40f5087a10e3d7c1648f4ca10f0b1c170901c9f231a6434a86d29dbb07541db4ec18c1611d26e9c38125e135467c88aba82cb0594aa8475586ea507a39ecd51158116c621084151ba50d8e2d8836304ad085e39e82170ea919ee275867a945328bc5148415131f3b04107898e9d833b741138ec0a08314442868aac819756fc0654fe7914e222c14988949fcb06d47ebc1ad03153ef6196831b14f93eee0689423050d3e561b58d529f23263414a8a749f1f1bcc32a4f8d8de656ba7c5c5a30b4a1b4a7c4c89510760a444454f39813653da73bca7909ae279a73ac9e7052a25a2739cac5157e135c4fe4d438a7e350a6abc5711aad39c61f486432a0939b6a4a89f89acb359414d829912e1393ea6b896896c7278c14b8b6293630a644d84e4793b6389e14b8b5a9b5f13446d74d759aea27e25a9cb5f147613345a94dfb8c72378e375865c9bbb168c2d493129b6f27dc55e84d5154d36be4f884d71555367ea7889fc9b134ee4aa08d889b33124c7eb4d9786b2362e08f924a9b1349041414d8589a62e526bac97d052e28da6b2c96913da0a744fc4d5588be353609e83da9a9335a426991f69a634a8c96092929a3f0e1c9564cfb870e)) (q (ReplayFast.packedGroup 6 0x104c00e402787860f141e491b70966469200ec3c5078e0f2479284b31e59005600e8027117600543b9888105f313444434015878a541c36483c7079212f40dd844103661b0427e87af072604c431488bb09fe0ecc4408877110e21f443a86170dc214741fd88890cc650643bc87e90baa21a400a832305f10ece1e283c9097a06cca8386c10f5e0a8c1e183b309ae24e425682a5030e0dac47c43b3878a541c36483c7079212f40dd844103661b0427e88bb1b8624f44ad8951125e072428e87d107f6259c3ed87e70f6a1e449b888d118f60052013c945004e24d42ab85450aa6153441f40278b02007427f868f0a3225344a28941004e211c1e38379088e24a41fd933b057e40c2013c9450aae15142a9854d004d00762ab85450aa615342b684270cae251400e80278fde252a00ec84d128a1a3c4a685570a8a154c1e1854d079212b40bd887929d2155c013801d078615341e38015004622fc5d886f30766237c15b820b068a22740f5907d20fe105476c484780461bcc977468f8aae15142a9854d0a3a211a32bc56d0f6e21cc4288857099a221c439856d0f6e155c0138657056e2ec401183791111195e32b82df0d1d215e4ad895f06f2005401188c917620edc0e9940926d2238c4408857114a255c0e28077122d21ce28e870c90df0f141e383c923ae12cc8e448518996206e26788808fdf135c43c47b78f6e206c3f7470d90a21c32436d13110ed214626284c9110121362ab85450aa61534423c935128a20fe2698878906b46a425991a2903710541e183c507924604259917e888f23d445f881b10a2111c8918946903723d445f829126191fbe1e283c91e1a12cc78747b7878a0f1c1e491890966463a213c56d078a0f246e19507097a22ec35c81ab084e1edc45d83c5079212f41e3950703661b0427e8951110e18a409887af05ee1de43f1895b0fa3134c0e491310a3a503c4b347b78ada0f141e48dc32a0e12f40dd83c70d9211040d986c109fa155c01387d109ae21f43db88748fa315b4a8383c50792370c25e81bb078e1b2422081b30d8213f44a7892d0aae009c1e387b7856e0fec89e911905be404a3d7c3c5079222ec6e1886d11d6135c4714427862a109a3b9c8bb09aa134c4ad472d90021dca2b6c56d0b021c3643b86ada26224e2355c87d099a253a347c3c50792450c25991388caf0f141e49015096640422c0c18725b115b61e183c9030e20b228bd4752875141e31c830c885f48dc108442982ba0d9a213c3b30fdd07c617581f0876f1bcc94f41a5806e069214fc6f3076108462c0953a833b195c0cdc6c10d41054610b82108047008c222819b12260544492819d036610a428b890912320f141e484c5127d066e4838919004605444928015116e0f141e4850307f64e0c4799381070a05741218e1f26ce02f428e89090892223404484c528de24fa011c91902a2249414f84291226066c05680150046247445b88470a062f0214fc19b015a008c48e8847002a22dc27f8bc11231066e48c819b02a224941e4842f002a22dc011891d108e13fc97f87db24fe4aa41218151124a1c349c088f28337008c48e8151124a0f0c1e484291276244c2da819b0a02129c484402380460a7a0cec3c7079257ba011c3b709fe06740a889250dda005445b85c30046244c9c188f30cde0e0c350402382a224942e180150046154c1e383c9267a4c9a1dbc19d02a224942e1893a833b05444928847071a170c0ce957f121106761e38151124a52f448980ad002a22dc0638919039a0a7c283929107f61edc3da86ad0fa21f6c213852f08fa1aac2714151876e05442b6819d0a321894484419d833a1a3c3968907088e206a396c19d1036244c00a8835116d1a3e48983b712321b6c00a88b7108e073429787db0f6a1a3c94889068d1f110c40d819c8ba7061c256456d833a1ebc1dbc91909fe14148994151833a16d448c86db002a22dc39685d312321b6c0a8867d078e0f242b68847039a14bc3ee88010d1e0edc28f456d833a15b440dc5b9123915b605e85d3033a16d448c86db02a219f400a80230aa60f1c1e4851f267a15b412b87dd04ce20041b8868e8ba7067400a88b71036146448985b9123a174c4238447120e20d6a79856c8ba7067440d85b9123a146448989190db6005445b81cd0ba614ba40dc19d0f5f16d448c86db002a22dc396c84d1276244c05680bd108e07345e0852f123a174e3ed87b525220a7e2218906833b19f448c8511033a247436d81510ada1f74400868b10e60a7caa6456d9232144436d852f039a112442343b7a67a0ddc479419d9232067427f8015116e174436d852102a20e5443981c925421f6c39f856d12420a7e2668936833b17ac48c867d109a244c282819b0e5a02f449d419b802a22dc2e885eb108e20fc0e68f9e82a30f1c1e48665124d005600a80d111ea0f1c0a88907017a4a04479819b297a244c0ce893b09fe489c48c87cf0fb6112448e887303924a820cec01502a2246447a801502a2241c0cd85c3123a173c3728c1683370674396801502a20a7c4898925033a247436c88f5120e173c068928111e602f449d84ff0336246214fc01502a206740e880bd01a20e741e1854d078e0f242948df702be070c36189dd0e5a0a1ca3b92231036483a0cec4490029054605e8ca71069005614f8015076e) (q (ReplayFast.packedGroup 6 0x78484c906b04e209bc42c88451fd2073c42a426f84de07340e5891484df0784335906b03c6426442b8d1b015a09bc17686e50dce2452176c91b0dd22552137c28904de0da41aa827106a619ac1ca82ed24d6246c472886d12a90da60f1826303ca078c28683690b6e210c33582890b6a170c47d92fd0ba20a54ac988f08cd716dc33547558a36387a335c3230a1a4bf433583730eaa19ac0f281e30a1a0da4144884311f60a440e585d1106a3c741978317107d1d5633581e503c614341b4828904d61bbc437884311f6072c2e88755106a3c72437c3730cd7078c14488451236560413180ad0b6a2454372866a8ec7245443886a509ae247c35ac6370f850bc6144828b051e246a0d3c7650ec6069c17886b486470c8c286486d8a420a241ca81e503c21ba4988878f0f0e069c437873e907f235443a88fc906b1e34402878f0e520a240f18b7f107e3fba413c6610cc6199448846918a2221ca286c6910a1a51744139581015a206c480837310ce2572413c3792b021b7418a81e304c616d443688770cca1a344138791106a204243bd581017a206c05682892666210a436c857051207940f081e3240e0b347f8826d1fc520d60e581c7017a20da348c50d106a1a44436881b11e121d60f281e110ed21b641a81e503c221b446c887510ef0d0c2834875906a248c14481e103c6247c30f90db211e09b4853486d854a215e14481e503c2078c84e90ab04da41ea348c8351246206c1bb88f08a1b20d442b850d124623c41bb8835112a0784348886d1fc6089c846486d8512078c136820f1fe11a4641a886d112914362db850d0d2121b60f0949e8d23215c41a8289072a09ac0f281e103c622bc448886d0dba16dc7c4883b20d6346c84c90ab018e072c348827106a61e3c3c381a70c6204c417886290626223a439c28911ee21540638c4e8a1b07842868e4c90df18a4a98486d915e0dd44484869a72214ba433c6e9051202f4999886090af07940f18428907b07940f0883c90a3135c4aa483583c6329c41a429f868a0a7a423c1d3270d20fe2da9568907b0d04283450d8036004c045430b815a1432144c30b03c2078ca0682888eab0cac1b98890896b078472642ef896a213a144c30b05121d5422542ed86aa0bb417792728eab07840f192248d4b245443884cd12191a461ba9590851303742f382888cdb078c5e5450d8b6a552a185c8c5061613fc28686910a22140c46988c10dda170c33686a48d230c2c1c6851111a50c2e3488371107e0c2c42888b48d23206c459850d061622d40f185b7107a072c46286e90a5e1f7440082630b6a170c3aa88d28a1b1a4442388b30a1a20fc18588b506e6214699d88c4909b466c81a82cd223514364628691071a143445c84ff0a06230433693150fca22f426588ce8a1b1434462484783ca078c1c183688d231a4441fc30b116a0cb4433469191a6206c4598665061622d41ba88cb0dce1a4441f878910021dec12f8183017a20f42dc829d0d1a401c1718f80907f234c18588b52852072c41e80bd0ef51a4618588b503c61a4441f94288d2316e440d88b30cca0c2c45a83750dce1e2440086910a22231241fc1cb107a20e605e8260903707940f18381085116de05e95808647078c2db430b861622c441c881b064622cc0f28387054a447a185c86703ca07841ac88bd06160d0426788ce861707940f0830d06161ae4b04481b903620e619188b306ee4bf446948358e5e098a40dc3231166079400d801325fa234c30f88cf06de20f440d8341068a22c4433808b11160a9403b83871cd5206e0f2838705790dbe3799470864707940f1832282d305a41b747ef8b02196c3f5c639068d16562be8565042a16523f4c5710ac640123e8cc271ef91ede45385b9115d1ebe31a858c8ef3481c86d4773a42e39ec3038ea08e1b124423f91b28cf31234245847b23710dbe0f281e30cf20dba377c81314ed1ab677490dd084243e2355c9c7193626c44c4468f9aca35d2335c1cd26bd195e1a28bb68c2f1bc497945918a1a20a22c0c6f10ca915b62e8866b16fd155e2e382628aa71f549a288188a9b1b0c35143b186fa0ec21c2c38503a24ac22a2d2131e05111e88387c121e9109e36086a287933d1479a91b108363c8a1c8c3910dbe173c3f543c7a486375a1e2c1bb08810f0e37794648767074405e948887273d247b582cd1edd0c8e1be8428804f1eec3c283fb2a564c7a00ed58d0fb9005600a8323003a1644436401d8646007445d802686470f2400e801511760f0c440895b09aa129c356401d803a251438680150b21007600a83c30792129c00e401587260c8c3868015030a4b621c9c3c5079212f4a8386b9002a1b241e381bb0d8206cc27e83c5078e110405e844b0bfe06142e192d90a3d0c8e00a818525b2213217ccc53092211f48b8402789a60be200ec5570a8a154c2a6870d107e24d200ac0150e1a007400a80271036256a013c51d0c8e0f241e184ad003a00540c388570f6d008e36e9412803b0054262801d0a8a154c01180270b8d008e00a8449099a20e400a84c50046009e28e91248047073400a801d0bfa13342da8d0100461c3444485190d560de49aa401d87860f141e48027003a0c8c20d83931e35009e1e283c9004e21bc20a8f3709663ca21c9c4b31e2d0c8e1e183c5078e0f2441a401d8842) (ReplayFast.packedGroup 6 0x21e241bd01b05c63e4a413c00f24b11d8e02093a28e03144499d46d98db2281c26b8b008db313442698a108d2336dc6d78aab09a627ea2a3c291052e29d2286d3b31a15141e2518dfe896b238c09e84bc8743497c99e43238ba2236a176c387069d05a621190e4803705a4221801a84e30b8c7c241d78db216e49e941a7ab5e1adc673401b8036069c42e883709ae21520d3c01b10b20a240f281e1106e069c283884106361a44138828f0a8e20ea0d3c01b106e216414481e503c2069c41d828f03ae07ac4208359109e133442a41a7868a09c417681a6803707840f2801b06460e8443f88e887430e8400d81e503c2220425a850d06b20d22286c01b0a9d12d6348832f066a21c21d0c01b05120a544b0885111050c8e44082eb003609c490d83490d210c2e7618ee1059a3bca0ebc1e503c20c2a00dc32304e20a2406381690036078400981d700de022c11d83150742220c43886e728250e860f0801b002605a4191827103ae022c11d831500de0a24063826f06e20714079922d0f1a0e843b181a683af078428684b503ae08f443141d784de079401281d703c2078c009870120123fd41678f4b0306061c76190030846401c40d841f1ff5206e1378555071a54a2380c07500e210ac40d90bb2136051c0978183030e11e477991090122355c87384a32206042c3808607001643ec21a90f0903701d416682e30ade419c7b8812f08f2079c6ab8741215a1bec5f0877f87de42ba286c1e50d490c8e1378389107a0a240f281e106460a34286877e8647151c14488a7052a0c8a348c1e5219a3fdc336c2cd2151151e1a2945c864720ec14488a70ba209bc1b887b72b260e1c44a41a783c208ec1a2826f06e2151c2aa881b034e171c3bd80ad030619b441383230d22219a0d3c95510aa069c48a482783ca53b23eac1cd01e11e4e37285f68eff0a24472884111c221ac47685d1038a236a3a9c5b910151a9671a93d11cad14360f5830ba0ce222c7ee41a78512031c14a85d104de0dc40d342ef9f063dc41668f4a834f564c185933082d309bc1c3877f04de0dc414481a71092215442285270baa1ba4988930d0f1e1e1c27f87bb26e24cfc1fc82ed10c2143c282884b10a6057c0b484f71086116c1778630834f09bc0d3850d0d4a0e344ae46a584de1a941c689308d4b0a2413783710dd24ccc988878f0f76546c986450d84de0e3449141a7834e14343a988d903c207941ac86a48ea709bc1b883528a1b09bc1b8828903c2245449586dd266656443c787870e521eec93f87d5267e4b8c016850d03c2079447083591286228410888750ea6256438d8395899e33da0d3c26f06e20a240d3891512561b74ac8878f0f0e1ca493f87d510de01bc45081e10479069e1378371034e0d4e288930c834f09bc48281a7070223c20d3c2890baa209c36d81cd0a42031c1ca81e503c2078c3c9889503d621bc832906706a6069a3c9c6db039a19f43c983230a5d1e4e0f087e1245a5354924477f84de0dc414481e111021dfc14888ff122a0e041c681cd11e2248c33286db0f262364152823b062a21c4099832329c11e4e0f281e106b221d448684cb123d1dfe137828903ca078442a884505160e041c6883b10862184332877f10820d6443a884f099621723bfc26f06e20a2418b82a50efe1e4a47fc28904d60a347c448fd84de0e343bd446d8ce211b4672446388c604ac254406994862e5c4a4406580d20192346c6d90c3e0cbc346934d149923ee28892a091f3464c20b919691ef22e40c648f5919e0632479d03b059e4032477c0db00511f96aa187e491d702fc05c88a891cf073495a48e38976342c31d82b687bf353c1ef42778baa09da46fc6d90b724f5246dc511224116661c681928b2f012c08a84a3025d14c62cc85310b2d1c1601787048b07160cad14015802a569246bc015277901ee00a807a81eb005407a48d5802a575a33ac0150ce9101600a84048baf00542eb4167802a059a2ecc0150bb1234e00a959e91a30054ade48cf802a4e32465c0152b65232600a93408d03005434048c5802a4e522efc0150bbd230600a9558917f005467048bd802a4d9245dc0152829178600a85e0917300549d248b7802a4ce245ac01525c122ce00a91f29163005494d4669802a19a2457c015245122a600a922a80530054014455b802a156a013c50b0b9e16e436c8663004e209434548a586ee4f1a06ad241021a3f4406a489d9d8a3b52446c60f09d611da43ec26f10fa22347a581870306400c761841f1ff607841fa8e4c911b07944468215112342dc166910c911b07840f2906711170b3483c487d8246079443e8c6f042a22265908ff490ff0d642a7c5590a8e15542a7887e910f0b2c85b4881870e09ba43ec1e503c221f47f582cb210121f60f281e105c651f243cc02b198a087c64f48778c6e516a38ac5430e291c36246870c85e30bc47f3487386e2421a153c03f1a9504d609a82a690df0a34adc486d80de33623acc5710eb1136e0e784da82c7072cad6407f82c601fa42bc6330f8520fe37488a8906b0054135828925c920ae0e6922e8e2b152ca99466b851e20aa2dbc22d0e291436a7591dc86d30c849fc4355a60652ca191c51112450bb61c6826f864616dc28692fd04de09c6144827105220a5448d4271ab1e0a22137c1e304c616d4130866b0512)))) (q (q (ReplayFast.packedGroup 6 0x4ec23b4763897e04f4097474d814a070a39dd009221a08b47344737881610242d784f88e3b09ecaaf4713919e070a032c065029a05247a740659c72052c71040018002019237cc00127451b4e00087628b0700042c146cf800223da365c0010ecd1b160008f388d7b00047c5469f80023b0232cc0011f21182e00087808a6b000429a44c38002130a302c00118d5026e000809a8c03000430545d7800247ea2d0c001100515e60008cca8aef00049b6455580024f9229cc00127d10476000811c8a57000445c44e180024dba262c00124f511c600092c288b3000441943bf800222ca1abc001116107b600092628223000408841dd80021b4a0e1c0010385070618a8cd7045e46ba0dcc28b051a26ca0d8c0010c165102094ca35098a28c2082c10502522a9c2668aa28253134c9e4410593e227cc26289f6812f232c32c40098ac20022001c7430dfe35aa000c53900021384001804f012e33545df81b9188a00bc0a481c103da212c110864b256d000e27080010a72000c04bc4e1000211c435e852b0d9619544e8806905c612b41f78dc6800733546588bbf0372311494c85770382212c110864b08b2000a000c4710362000408281dd03060d5a000c539077e04a42aa809700021af429586cb03821954230806917fa2f5417184a5177515561ec83cb07ed04a60d880970002061c3d38737077e14e42aa8c8917fa041c2408149005e04a22aac2e313a10efe23881b1012e000466a83bf197a12cc23f85550f461c0c22b8107030e31122aac539177e11c465e84610381138627081b08a7306c404b8001030e11c41fa86bd0d96195429583bb895a01a2001c3bb177e000c38241b18a7233540d88d828a7b11f46ab41b185ba322404b80010362061461f45398a7232941718c5d012e00040d88185182914e604b800105be0b8462281b1030a301a296c039079d11c604b8001089a11c4082452992f625dc265897e89c3025c0c3800087ff12cc1e08c4b28710ff617d834a878312cc92d41058a5214ac082946903ba31d21dfc6030c0a32f4a3c8c9c877707a44118221177d0d5e0d88c288493270c28789d883bb37ac1718cbc820b04146448c45059a3162082c5391abe0b2c66a409786ae025c2968249083210441dd81051802112c2bc80e117aa0704690825d19fe0774655410587760d5c1248419012e04140e0852d08960fbc1fa80e117b63084693825d1a060774658410586ae092408283f503821af43658bfd0caa192c1df8be51ae251e44e882cf17990efe2958529078104161dd83570492070404b86bd0d9614b408289d10a0e212c32a844b01c20efc295852919aa32f432583c189c22e421dfc05500de318c018807918921c7425987fd1bd6192c6eb410586ae092404b802f0246070402a83bf09fe1af429586cb0a52052432a806929622f9c255864b0b1e51e43828d5f0e26077c08286fb0df20ffc6f643bb86ae092420884170382025c27f86c50d7a21146d1857907de2fdc6e08dcd1a7608cc34f8e0b109e15843258de51bae35c43fd89d10e361c121abc5290a5a518442184068493025c29682491092363c6ea841f184a112c2bc80e117be34a41ab825d1a090d5e0e081dd196d09260e080970a5a112c1f783f51b5a2f7c07085f9196d025e04b852d0a52155420385eb1a5209246c783f517be070411981ed0a5a14a42038cb70aca00c45124249812e1554124400380a6015400142498382158c2968529080e34a40f685eb196e089c01f8a2483bb00c43ec85f90e820d5c001409783ba112404b41dd8d9e1af42ff4097882210641df85eb038207b40ee854b012e0fd460d8d21195609744258da903b2089c67f85930b421fcc39d860305c6364c64089d0812f070429e809718c632641198bbe812f07040f682491a422f2464c83ef03b21594018825d1a4e164c67a83bb0fe6025c6a083c105c60ff4696424983821b3c3658249000607a42c683ef04ba2f546558cff0aca09b43a642498a9607040f683bf1096164c3f987570bae2efc5fe81d904ba2f142d080970e760924171860506a227446198bcc8baf07040f6884b0b261fec38d87f30df601540e084610e0a27446408deb012a32f229ec1c103da30346008bb507de08cc6108055187e15842c987f30ff61bec38d84610e0a30a41fecd7113a107760e081ed003610642aa85eb03ba3034600857307ea0fbc2ad8bb5184218041198c0707770efc0ec85650b260ff43f941dd838207b400d8411077e17ac0ee83f51a4232ac12e81d90aca089c67f85930b421bfc29e86010d0107760e081dd000607a4726823d0a561b2c2c08ab283bb006c2aa83d907ee15cc2ad825d0c020f640e085c304be0eec42781dc877735c4a3c83bb13a107760f683bf10a22f9465e81dd0b421594a038dde8aab15242a885550d02175a429cabf0c3e2af2427c52b0a52213a428c52b0a52340c684884f89c212cc5c98511171d0d5e91b8356909715842b28cd48baf1af42eb4849883a105c6c745d78a8215542a885d6908b211461c84191ba9211621184171849210e2a485290a5a356494284091086005c6769299108a108c6108c3f1852159c00481c0908b13fc61c81b1024612aa421c8431b46108c60d4843883a107c61c46358c6a18cc3648681284121062888828907b140c950483b98be) (ReplayFast.packedGroup 6 0x774685888c9a9f430c7718415217d223644680689a97209c021834f119134a60d5818a8fa7071c3e945d984de176262cc6b918b126c60de89b091bf142c46f44638a32118a46bd42511ad01ee2a0807a944f083469447158aa21c5236fcd411b6517866a085e08ce31b7c513407f8ce201fa6a0d4ff003534ee274849f0a82103400f854308e911c604380830112006c01441ef83d211c20edc1db03dd15b6149856c9a73169c62647d38ba21f4a2a9c2910aa534b67388d0a9a530e5cad048c583ca2312693cf731fee0b8c86646d382fe05cc36948b58b82112400d8681116a1632624c2e318923dfa690c57d2109342616e82df1f4d27ce06f81c2856306ac9b4416182c20ac22cfc48b13e5123e247859e93e712444f947b1956614a414b828d0f61341625684af0a3211da681d0e71ff60b8c7bb4cffa8fe308267bc2df0592405a67ac32b066228ea676c22320a53386187950f115d2f265e4833a8f63280cabc8aea884b10943d8852e99b3099412b835d84ca0d741344cd79a162aca5e4cbc9066e0cf45ae433b952a2af419d89f699ab133c5cc48c9aa1e2322427c4fd093e213a5a3c335168d332e197832d14910db62099168856309bc158836c997b2acc34893fb097e0faca484cb78236070a605cd390842302a261c4c30d0132c654c8a7d150a016454d4cab89822aca652ce7f08423a0a64ed4ab2781306e60d8a3a929f253c4fe4c9b94fe2afc55e8059150d294e36e8a531021326658c8ac9162e016456b46538dae187c32942b184a60ac41b54c89915212fa640c5c30dda31eea1185fe98eb31d470c84131c3931d621084151d39223644684ae98d7089482c436386c6099200ec6db003a14ba631c9ed09a62a3a62fc0ff01f2070a1adc35b03b9051e091814698bb53141594c5983c21b04493845898a7232c3e14c4f814e1022625c803040d312610a8f60988b08341a7436186c218121d3c4eb0a3d08d652983a684573114115903704523a32115c22b046a38ea622d153203e08b473e4471805611c261fc3592766370a61cc50d06b130b625e8ab2985309bc0c881930086233a612c1b3015622ba610c39b115e00a40e1811b0625306e54d832516491fae3f58654982f293454a4ab5956a27f42668abe982b05d425748e5898a23920e0c1c127fd303626195c10ab5301e01e8eac86670cc41958333147118fe31f858c94ef04f453b4c01a9f6156c4a1c63f1285174e2e9851e97fb17749344bf79dae3b0a5f6cffb21ce0b348564be78732070a5f2c11117c304742564bdf8a920fb25edc8af06992f561f58028979b11fc0054bc9a93228d25e2c9ed065e27ea5dfcff921ae08b472d488d911a12b25ddcff921b60b8c7ba4bb591764ea25c9c03d1e952e462b58e32971f3b8400390b896ff107c8634b41829605347124b37a7b2491a590c92706252a8e0e98df0950712dc0ee4a7788be12f2538c8af068d11ae688846b1b9529364f684cd1521290e5069579162d289e37086d71755289650d8a6514c6016451349f3891e3f524eec09f08811b6636c8afd13a3283426a8b169393180425646739b16493a0f6c39903ba07b433949c78d9a06f426049c3919619524d8c11710a12626465858092ef134c4f34145802e05124b3c6d915f925960d781bf02010d5e1ab834892c714fc2eb49619006080a4afc905047925760e8818c92b703f407b81c292b3249c0ee48f7802e23da4abd02b20160b3c7a74955a772112a4a9c6eb0b4125463218ab2929f0c84541420988e208224a6d25f0969252e090802892931694339c6730ab5251e253806891ef003447b435b86b618fc2ad4945825225024a1c3e90b1925065a08b43099a1792094c12909a613245a6450187ee110c97342498492140428289ca927f07244b8493da6261aeca32493b87c60fda2c1c39d0b064a3249cc0e700f924de33a951e926b047495d4933aade3f2a498ceb71d7a104c75c492f925e126424d9164925f457c24e9176925b125c7d049299392135c4e2448f8926125424791be924f190431e855a8a531ccc294492582da182a27dc16709f5248e2d781dc924316a42ad4145803e051248fcf050c963c2248ec55502f205b4472491b81ba112a48cc6970d36077248bc0a101bd244e48986510c9e467a48ac6bf0da217fa486c90d0769244e8ab864b22a524468f193be921f154415b490d8d6e0daa484d48528411ece2c487b2920f07a4015857706121af42ad4905a8ae0fda481c1e90056070c45785d68d431bac35049018412233c47fc8af038523de00c88d291e705fc0b981c291e31e6c42d48eda606112a474cc2d069123960a281c291c74a341fb48e1a2ae0b8c7cb42b18562156a46cc227044a3a321abc8cb06ad22e6220844a916708dc99248b18c9640ea453c2fb28ad222e16d903a911311c41054883822600a243fc6830d12436a0a3c147111121e687990e920e20ffc858487585ae0b6c804487182ce13e2437c0ab005121ae08b814490cf267c14589b4828f0b8c0a34861a82e1fd242ec8a9097921663e584d890ab0a4453848518aee0ada427c67509f5212e146829715c52126902931d28d1211616e82df1f0504ee09d81209087207c4798f5090671cec11282271d51208e1ae92049007019c03181c28fb3047c3098dc88f03158491a4767a822)) (q (ReplayFast.packedGroup 6 0x444014887d113508261fa8209080609942228d4e8a5734742a88a1c84132504295840301fe03e4186808501021114a1195550cb64d5c4a98347072e1bcc7c782090c6e3734082495392a61cbc0ac8028942b3de470590f0938712b42578c4d09d234da0acc39b115e05640e149418a56100c07c80ff010a0204256865b2862047401481e505dd14ae1fa852a8f93342c034452b87e614ac8f480691a1625343e4411b8236045c5f382b48a570fd429584ad24be0bba295c39b080603fc07c84ad023a14aa367cc590c965492295c08501020fcc0148d0b0a9d100e00d85d307ea100c1cb86cf00864b7c92a808b03a6017402d852b0a7205b40b792ad076a1ae4379834b06264814253492386620c6c54047c986962e145558dc71c8d1b3e1fa86cf0f92100c00d86ad0aea248c3798e6b1385248e1a5887590ea349a367c7c908060e5c1f983f50ba61b3c37989228d9f1b3c4a682ee8f930fcc6858403102a01a43e483f31a160fd42e9830d0896285435647c987e6342c201881507ea1b3e0348d391b663dea0b4c6cf1dca05a487046cf8d9e107420f8ef08d9f441c2108eec88070c3436787c91282112c1f983f50cb6010c045805b00ba174c92a92df068e18e4a3f95490aea508c32a87af08824834253861308ee100c9da4d8984ca353e92086ac92831b3c3e489410cb52fde2108eae92831b3c1a3894105de09942d982fb1b12336250acc4d095a1544201847692831b3c1fa86ad9b461ab23e4c3f5069e0ccc94b431986620cac18c8a148d9f0fcc1fa8d4f1cfa196c4a083f507e6353c3e493571cfa169c2e9801b068e0e6cacd86390f862fdc92a84790a32484436781791c3b335c6bacab506f2305a66bcff91aae433a5fbcab10209250618683f507e6353c3e48e7d17ee196c4a0834697ef0fd496f925519ae2fdc28c841f1ae925069ab959b062a1f242da8ab11c3a25045be84db101617447418d8915f2281c2668afc9d070bec1774e7d8f92137c2d3834f066642fc77190c11ab21fa420f90c71a3a0be486290cd079e12cc30195d49a9f0fd49b08d4f1cfa3dec021816f02f650bc37c4e7d87ea36ce6d982e318b1353e1a783331a9d37365fb8cd72a4a36cc20a8dcc9ceb52744fc4e718cb60cca649ce7513f1126ea438c93093539ae2d982649ca742fc2498f729c8f3fdc7b982cb21512ac655884ae9c67566c0344923a846214417745ab8b56248a70ece1d294511a623483da9c3b13a49684e199ef243c417090d09abf357c01e80391d5d21d643a8f4b05b23e0a705c2e31ff937de17090088b7707446e945958b2a15942dd4bc59b864012199c333178a37c61968335153137ae4a983469bcb1bac2df89c29bab305c55a94e9279508262d082089b9b08548384dcb9ffe42c416690fa9467044c5194c49842a312483c4dc786560cc42f24dc39efe0b8c88642ef828e0bba606d31b181937069098efe9b3b00fc6ce4c93a90e324c24c91ec9b6f1ac49a84a1f97122dec14c8690938f271c1ad49598736256218fc337063e287a6d9cec31ff610547ff40978dd6025a6d7c6c91b1535066c48d409b47368c9bb8ef090af215c00a4dad8b8a314a6d1c41308363b924a7c94f1835356601f8d588e634fbc19c87308e670fcc413868f19724fec39941299b4611e40948105053236166c2930914b936162648d849b531a3c23c84d31b5242cc6c1c29b1b0536a672394a49b472df44a0829902092d565aa8e52980f00e46034d9d806e00ec75b4d93859a42da6a0d2712bf61fd2178cd4105e1363e897844a984f309ca844d8b904e174c46986ee9b070a644da4c278922123487047d1984e1f4424a91089aeb41cc8828215200535c6921943a9acf0f8c0824cd799ae438a647c9e1191d2e165c290c90c9643324f0c9e1051e0a6c4d149e196360a344f04d65853652c2647cc8f1581357e77280351eed356601c8ec29a971c2445e449ba386126c8dd442f9ffa3f74217879499af41b410a8ffa850b50b402f942b01a20a1263dc92711911ccea8a873305362aca446c5a904c1139e2a884e68ba700449634355a766162c1aa430d8892209c2e9830d111a1bd43b892f32ace557a446c30d0886174c92083f507e622344a3c6f118f522361a7920f16460ccc66b430d8892174c00d85fd0b5217044e1830c910f403c7a982c7205915de7bf888720090c362e9825b1ab211241f983f50bfa17ec4138d67061a251c02f92c50116152c00882b705790c3612d8bd10b8216a4224801b1a16249c0ee888d116a15dc186488d8892006c4938d4b00be22340454d4ba5be352a6acc5d30892209c12d8d670b8216a42fd85fd07ea0fcc00d834f06964da4685892703560774688947f0626022c96f888d80222232688c2fb0aee22d262cd0e721f6105477945d384ca174c3788449003616f42e089c29803158c6ce83ce97fb2ff4600903f08323b2a600c411082a3b3a5fececd207a107c827482f8892006c4a18d110d0118f6224801b119218f432086812835174e41783f304c209942fd85d3128f05445598449003616f42e08c010d21174e2e085fb0bfa16f422485c307ea0fcc00d834b0736342c49381dd0b1a22d433a86010ba6251a417c44907ea0fcc96f942d17fa017c045801104ca16f42fe85c118b207746ac8285037620bc4464d598bfa) (q (ReplayFast.packedGroup 6 0x3e6010804102a2022c02d805f00ba491c163941b01f10b1e0a880210082022c02d805f248e174c41385fb105e1ec20a8c333004202941a590c902a242f485f80210082022c02f906900c2430468a80ff1ee6394c97a87950df60f04862925f058d054685f825f219610740c490c6814b008407d81510042010400d88270ba6022c45780a5062e05441c380a5869e02920a8c151061b02f401042c7858e42a20a8c15100420104045801b104e22bc2e9830d062d0f865e28c49078737dc7a5431780b601040e992fd194e340429c86b90d7651fc46982b90aa2150c12b8556861b0e1c0a8c39b069e0ccc85f80210082022c02f80ff0da63dcc863849902a2355c7fb4129a79604a4507828b146d09560148217822e32da0acc68920b903fe020816b02ee1be207cd4830f61029601080410116017c02e8827062218f46d7402187ea085c1cb80a5008609540ac802101f203fc182c111025d095610b86f31a02085a010c2171a3e085c1cb80a502b203fc07c808100420fcc44d83c305fa0c1402182f11a164bf408880e108f20c343bd9471070e00a435b86bb18520984046858d0942185412a855b0aba0c5c55943c381fe03e4021871318be05b413742f183c20c043894159842e0e5c05280430036209c96f808b00ba016c0e98d1f1a020e1c0e1834b0d721aec67f88f702b1085e1fa8216850b150412b4217850a196c10b8081050a03fc07c830d00420bc4052804307e60c54a1883470e2618e468583010f863eec44c83c31aea305c3808ab487870f0c145829929f22c721e1d493051e296218bca2f131e00e405993ab079d0a16010830d143e00841a7821701020c3417880a500860fcc1428151156629dc014842d11324f2c26b873c850b00841a78333042e020407f80f9061a0bc4052804307e650b4088871300520a14685830715660af40c38317044e45ec1669112862f3b1c810841f0afd085e186802105e202940218d8b0d92508c39940a587ea0292094c299119902960948317014a085c07f80f900420c3432d955528460d1c1cb86f30caa1164319863707c224d4416810512820a3c2fa8afd099a2be2094c317014a085c01083f3061a3b746858128862f085c18b830d0042029450f80850696519435c83c3061a0fcc03486910ef605449fd8285a85609341424317814a0fcc3e4415b93d20c5c4f640a582b6029432d436582be153a0d8cfed1fe505666a9836504c1029610b80a501fe0e5c07c8be1042e056c05280ff0de63b747c6839701f22394a1184af095a13b40d840a5842e0214040830d00420bc407c80ff068e056c31c87c302b200a422283f31a161a74052826112660e6c17e871508a1029644c8347073649040528c5f060228a46ea49338c7209946a1932506263094558945e8d3b508c45e4159803e05622a2d2130a8a37042088f008a9f14644ae442d849a4bda0adc42d1a3e056c10b842d010a020434e8445061a03fc07c802105e22acc5cd8a2702a24b1414285492482153c4a9415b885a347c0ad482184ca4904156415b8042085c2168445061a03e417883331042020404283f314ee00a4256845b28be056c9df825b01551a7610b844501020214216830d01fe03e401083f31a1624ccb00946507860dec35c869d04ca49044a9cab319da483a34ec77b1a861a7425692052a3124ce178833317361a74410d4c304c91a761cd8ddd0a9f12b4257811d00520934130869d0b8e150c6824451981e317a216c34f072e085c07f80f9095a047410b8081010a0d2c1f98d0b069e153c014815b070e4efa10bc021061a10b441089332446254c40a86f308a2116410b810492a736a43554933904210b4010830d1a3e1a3c65c84d50d552086410842d0cb520862168d1f00420c341998cb91042008423c842d0ba60fcca7d8d0b056e032c63784030e4524c61988fbc910324c4499841b08423ee2216c42d142e22024a0cd8516f910b64a0842d00420c34094494191020fcc6858637124b3e3c1a348fd955a134c4fe442d9102508ca1884790ba6209c01088fd102a1bcc42895af138631bc0658403113a105421648fd8ba6209c01083f3061a1bbc1a38d0b1386363a440c30d069600841f98d0b104314a46b28ab2885b3d5c82a82cf2025100e1138d5684133b8c5bf90be804308242168021104e03fc00b865b10420ccc8ff8402904358040c3892488073b8c85e8403030e431a216c875004310b41048827019a03fc00b83f31042226c00f800f025e50c401088cf03860c04685844507ea3b7449288fd110124961c38c2891fb490428c945f04c922066e68ab2885b082441380cd01fe005c1f988211136003ca188021119e070c180830505fa342c22283f5069e36243e1888106162fb420f842c9103007c007812f08f2061c28c945f1b9a3872410c8fd072e082441380ff019a007c410834b0de6195431b815b11c9208610483f511fa0e5c41383f31a163b7444083bb01fe2084a3482ee91fb082400b882701fe0334010800f068e0e6c46781c311030bf4177487d8aa2101a201c41f07ea42fa104c2090086100c07f80f9010221f444d88fd1ce20e5c0888881005123f620180f901fe0824040887d1136010c1868d15022223f4014489b86960d1c1cb86f3076a56bc492487d88060fcc0408209008603fc07c839b1a16) (ReplayFast.packedGroup 6 0x349c6a1820a90df0984100823d03d200ac5f0872f069256c40bc812b025a05b40e188bb10dd08061008be104c22ed41a78d65009a1cbc1a386390702529c526946f06ca0c4ca3484ac949b0d1ca53863928620fdc25784ad02ea060428c844b09ce000423b843d003e3082471c89926762932100cbb5009a50c41308be1068e0d3c180820111c6018c61348e381fe12ba100d4230402349c9228d5511c52ed65f0872f069e0d1c31c8d391b0a51bc1898113176936165f0872f10dd3596a1182829a8304ac5dac12d176934e6095812d1a4e34de9d983f6984f350c10343179c9a0dc40c38c27062d1ec63d882069a5320cc725823320c1349ea118cff906a4912620d003220a08b47314be78cf604bc4578113062521be22583f707ce21ba5f0c38d04c12ce61cd801b124e296621d83f691db522447641f183e20b7c6ab91c283e336e416f82dd1aae374424c8e971f86424c3a0921f0afa014c91b81f09457296459982c917c23f7c1109018916322c481b475d97ce1d7481b8fe3205a38ec6ed8c410a591d766dc875d16712886510837306f228aa67bc37706e62d4a678c72719db2194973486f825a04ac467886e99ab23bc22046138c26129a65bc49917f919c633886db0dca2eba2f4c5e903b923be06b88ee88771af421d81dc9673079c6ab8741230a422cab68e868933355c24c8b388a9b1aec2a644999aae12625f3cec91aae3c2a213c6b9084d29667288b3317cd28fe51f8a58965b2ac425f474f8e9e11f4248841523b101fe03f82b282df05ec0b781c295072cb4925469585ba0b7c7e1467b801e33c22f4c1ef0bd1180634a860f0cf513ae96684eb15061802305c44b1e5e0f9c1f1843d0c15317e05588a890df0f9c21e843510dd2ffe5ff9090989b38cc2254b39a05a445c16691868c234f1490f861127091d763ac875c96670b1416f8e7b045a452a386c0191bcd180630092be8cf319e43864b2996522d241b98b328da71b4c1bc8373167131261bc83e09853492c034470d8e1a46fc23e91e487cb0f941fb4c258d821b241ad43e587ca112a596cb2d1e65306eacd844a965b4dec902484d965a21325f3ce4b20c208847f54be19c960b2471b4b999e6633ac9024b879eb60b848304b81856a5474365452d8eb214b25bfd08b22fe445c1ff918096fb12b45a0d25f08592cb667b905d058a451a558c6c10d921b341ad411b82360ada428c85108592ab620a842123bd16be2d7927c866b2bac19a8a028cef05fc0b986c4890f121c8da8fcf090a3efa27ec67509f9138627082db05863e1a270cfb70582447a129c4e104a619da555c001038602840144a81964634523a6c0a10e9919de27086768c0b044c3024a5f94920cbc2f24a598872070a52aca9506f22afa11ac6dd046928c686d90d90d0643524eec09913b928be0548d40925f0b7c8b2492d925e3e644968fa69453144400e4a1d837630921b6ca1d06da28d250ec335065a2d7250cca19143a107c2109174943b3c1c20e8f028d534e149bd86a892874acc9bd8c4e91c30b241708f8486db0cbc52f431d863a287420e836c88bb04ac0b5800100510c768b19175082245b210eca8506ee2a6a0f6c65b03da08fc10e831c83db2384224801b047e32742fe85fb15661a442e0894329361a0431d845d03da12b4253818727c5238611f88e0944f295453084cb14cd238647083f70a024ecc43b92f30dea0ccc51348e1a836516c0e08a27063b2acc470831c944f0704a0d945b15660fdc224801b144e23ac05c80bf1979289e907944d04c9287e05f80b9119128768af841722b528668b1915f08463bfa4e1c9c312d1215642a8a9093d33a141718e288ab7393c4c8425384a6156a4e1c9ed0522279a4c7ca99052229e24a9c12b1179253e2ee88d686331174256415b8632056a499d16b0c9645ba18fcc1b063e253a498cb412555248e20890f891ef07bc62547339c7e12cc7214715a3fe1c5439990da8cef19dc2ad48e58afa2732470d49b248e57f459148d3a5122952466c033007a38a244dc803116d209e68588268c4301dc0e2862090b31e64325885890e70c9c50c484399aa2eb2417c1c71e390c765598609105e27ec18e89e8905f0cd4491415b9262056a413c727295a55223d8c16d10051dee9258727097612f42c494ac8407182410193b3040a0504ae0473d91c2407a399c2d91ff11c568ff90bc8df30adc92f8d4c8b3f505c92f95fa87273c741d4950b175106c61c981b105960b8c850448f8b3e123a369cb2d06ee2d7a34ecebb05963bea344c47f092a3d622bfc57f23ce12047ec457f88fe12547e7455797321324530454f808605ec0b786f889db0b34895435f85fa0d7c0e1449985be0b1489644598b7e36b2228c1c925f64a82216c87310850f865c3928917010c5e5568a8f06a62a9a186c6f70d790b1e51884cb147105460d98d2881ff06040ba81c2814b2174034408b868e196a030c63918410086186802080bf19d427c40218042285c0524021814a196c010805f01fe0e6c1a3405f868e029431c805f014a008402094230b02362a02fc0a500420104045806100ba55241fa80ad18aa1b4c02f84af00b605440568c5501f105465dd83e1020903e60be81710385017e010804100be02f404540a587ea008405e80a50696347c0a88021008203e46c594630ddd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8dc13080a10cde094423881610b1a19041a440898112008234bc5bf0b8a0e2434b869b1011290e11b802094130fcc030495f875a1bda4a9c26d02a524ee1a78349047a0c0c0f980bb1231240e681921f17d90abe157958891fb355c1e792eb1ff923b65f3834888bb05dc22e48e9870e387a3b3ca432af61d9c50843a187420ad242fd573095d215e5cd9360901325641a4475d89b6202a050d3b904c2354c29d80a08e9f1474034453b997e1fd2263c4c705dd14269dc8b9a8143028422043fd9c9a0bec1fe427f9066418429d8e4a832b2f3c365827f18b901860ca838700c10ff682682ee876f1ac47cf4281906a0a0213dc27b11790d564e289df0a1227520f8c233044e39120cac06106aa0edc0f883fd069602f4130804d24ba06543a785a90142033c462825687fb01841aa8bf1253e1aec6a1833f047a0ff412e931310ad0ff60ea839724ba478c2eb41f186aa02f40308355076e2fc42738809253e1ae413081950e9e16a406780d307fa1f14726946f06960bac2738bb5097e1a4423c84a10eba07c45fe4809867e487c05e874fa4ba4a7c35b8261032a478c2d480a12a8d191614d880886ab217c225959b00c2074c42f83410c8a1d3c1cb8355114f393455943558896350ca3b826f07ee2934974835503860974467804d025a01a242fc64510be0182322c44b127601841a2833f08961d3c2738d43072e191445386bb0d86179c52c48a780c2215c3a78061068a139c06c844b01ba0e5c0e980690c1621ee5f28d0490af0cfc4af47678996135c504475185360a3458a474fa5fa0182263c5e32afa131c69945858e9e316423f90de89d7433c86d849119ad10ee9819271225d07de2a594690ecd05be019803d1c410186030816f03ee096c12e81e306ad07de27581f700c209740b791e304b6078c2da8315088a0fdc9d98e4d0876387c27f834705d61d443ae94a50b0a226454f95a71529161699d85848ea3393452a88fd06f2318a2c2c4d313d910ee22c834e86af478c6a093be83ef13ac48281f70dee13ac0b7806104ba111492085a90b8e0d5c23c823d041a259412d81e307ee4ba45da88a728ae492c9d684b708be10ec3a88251005201342508cb689d70ecc0b7435786ae05bc1fb83b307c90d5e030825b04ba05bc0fb83b3088a08f42c284e70dee478c4b283f725d22ed4a2b924b1c3e13ac9df41f780c205bc11e84450b0a07dc2e285a903c60d5c1fb877999da515a1abc06102de08f412e84450b0a07dc8f1825b0b8a08f41fb887b114e0dac6a9867b085907de12e85c5047a25942d481e303e607dc1ab46698ef22ccc7fa846f859240220b7c16f0d921aec36186d114b2518c0b743e5847a0d0ca2b416f80c205bc0bdd44d07ed05be0bd816f08de018412d83f727663934377847919ae0f9422583e31ae911be0bd816f07ee4ecc23744f59a5a0412237ce4d07ee359c225416f92aa0fdc0bd806125d24a2c0b7825b0c1610b20b7c95500c20e741fb817b0e4e4a2c13c830107ee0f94030825d04b6139c22583e3069e55540b784f508de19e4355936082df05bc216417b82f611e4030823d03d200ac106825d04b60fdc33488a728ae0c04225843d085a05bc65b466980c208f4974817b04b607cc5be860b825a254a0bdc061047a08341f2825d04b60fdc305834328ae092c1fb81e90056139c2258a3d2aaa0f8c0bd84f508de19e465b417b87ee05ec216460b847a0fdca608c4d28ad05ee0bd860a87cb112c33483f707ca0f8c03081e310ae01a212ac1e90056078c13c81f5049a0952334c06103c6171412e825b07ee0f9433481e30b52314c437944d03c616a4629847911d20d3c1a491fd1672083434c8cb687cf02e405f802882770bec5e74061827602f405f80b904be09bc481823d07ee112c5f0843d07ce0f8c014834f068e0e6c457863900c223cc4768177095e0aac6134903827602fc05c825f04de0fdc05e844b07ce233c98183e5087a229c481817f02ee12bc60a4be1a606503422548e998a623a239acff921ae396c39a90d095a70dcc56949f390060c044f94b21941a01dc53a48ed868e0d541894615802a19a430a45999d86355c772447b83e608f2234c51d0b310c5e1058343040d0606590834882772f84397826103020e0409d8317009a11ec476896523c651bc2bc93a903a2257463488bb0a3e11a45da48ed982a23b42a58c27047a0d0cae2820a984f0d1ca5382fb1c9a0412476d205147a0ad4726823d2496041223dcbe104c2060409d9423248a06b4476431797c209840c0813b070205e40b6847b062e2594a37857918d2309c482c23d06862412613c347294e2ed66a195008f6307a40154317a85e350c2f486ef062d17a611e83430bad0c5e6a187b1062d11ee130817911d90e9e23d90de82771cbc37b834f069208f41cd95b1060607e40f982fb0d7a2ed402688cf182a4ea40e8895d18d222ec2f483a70275305610082ee976b0d3c11e834903e607e4ad8839b030e05e40b6867b03862ed43e293610db32dec5c482930db12ed606f8a4d887a0fda437c23d069d08066a48d32830309845f08201047a21bc526834304c207a40158d43095e30540c088ed0bad29361c0823d06920c0c37b81e900561af40f984af095a180452c486f840208f40f4802b04c22f84437834302f204ac096816d1006) (ReplayFast.packedGroup 6 0x6c2b98459111a171a0fac1f5069d0eee901802883eb07d41dd438b9ec20b8c7ee41f583d200ac11b800b00c215cc1a482fb060607d4186435587162d8c561430d861a171a0fac1f505dd0bc61f78d0a83eb24ec216400b80c207d4005834f068e18e43e182e5284604ac025827b80360fbc66a844a849348ec7774201885e44120facdff00c1077e0fa827a80f709241aa400b8402096c12f807b00c2141c025857307ae35ec1c682e51a86139c00580d787ea08f2005c70b03d200ac11b8479003604ac0b681790852200c1a4802924960bc404680d707da10dc85d9103201243c473481df0c0e042c018800a886f372c18584371b26401221bc64b083210be731900302aa43b2100c06107ea01842b982010b8e16a402583d7050208f2100c01b00c215cc2df8c531af6141c10083bb877608f2213c3ef11710eee1fa8060815722f4105407b8156096c0308507009615cc1eb801b071a171c6a1842700f60eea213c1e9046e00ac2138429825605b40bc8d270bd1109e1a4924b03e633ca055c0610ae602ac2e3801b00960f5c2d4828100f6141c1ddc3bb27ce57cc66843bb9ad20d242f1924b2b310a060f4802b04c204ac1df40ab80360184025857307ae16fc6298d7b0a9a141c1a4924b040202ac08988d7173502ae1cd842700360c4c05581b3035611b40c84201869247f40fd84270c2906c6868906b21a60ffc85540ab8a9a02aa098c11510b902ae213858d0c29028648c8d4280c302843dc84371a86018409888b3014202ac18a80210b46350c2e480890b6a508c91f80bb0c82217c23880b926c104c605080610112518a055c0a1284601840108237041a13fc21b80a10b46350c3618089141248fc05580ad04ba097c09880bb09d60d2468585290ece52c45e093850da504c60448954815716d40308437014206c412d81310042021c11b84e70d92022400d8349143a54fc6078a3308e20934055843f0fd904c60108089062a04c20d8ca0900c2008427f80a1011201bc18a82610486507422585e701760d2468585290ece52c436780c7266e239c5ae41318b92112c2f380bb0c8102860308281086e139c50485b5014204c41b8825f04b6285c1c0802101120c54106823706860a0c15a81b1095e146427f82ef055e47dc6b4933b03924d549918665165506c60d882ef190a31bc0658d330af61d641dd413180c2008421b8a0900c2022414080a1041a08dc1a18131142e191c2738d432aaa10b492f82b7056a12b44168161270a34cc2ae825d1a0638645e28d5f0a2d04c61418697050d02860308089141210dc00d828100420d1427383430142096c0c3844b02f2010c04188cf046e0a0c12f820d024601bc18a942f2aaa177c100812b11de110448e81c3191612c4ad781310aba1b5421489031aae356447e8fdc88530abc8fb8d690392053c39c87df0f0508060219435040214d467280e326c1028621b84e7050201840108343243e0d140418237041a022400d80a104c20a0c2148185017211c407a812b0cf214ca050c0610112006c0218021010610dc5048281046e139c1a1921f119e0974aaa836b0142112a1d1cfa905c6461a140ca0900c2022403785b50042083411b8281085e0dc412f825b05060e8c1cb833f075a0dec365847305de11e40d88c8518de032c2bd8d57113a14b43ca8797246e1bfc79e864b2aca3faa239c2ef0362321463780cb0af61d641dd85f51aae227429687950f2e1bec37f8f3d099e192c92d8fea8777124c2488ebf1ed23d7c01c805712a50e8e18a83491a160eec23984af09fe56143b385292962031c2e888e707463c62239c473098d10be140806100422824217833f168212b421684b500d110be21b828100c2008411b8a0901120d2468583bb12aa561437b82ef05fe51a49309204850301840108087010608dc1068a09086e139c044801b050203d408a94350172182c23c84a10b0a0e1c1c0850906920ae42cc82eb17da355c217852c8e9f438c6ab90048b0b02242c2920b11710a060308021010e022400d8a09050202e40c2847110ba217c03445339a662ca4275428180c2008411b808905021614225838706920e6c21c8533030e129a299c5550a65161613088090152044c2384281850201840108087010608dc1068a09086e139c2c2818726c116161308585243e231461945858b0a21e42cc841517d90a060308021046e282421b84e701121d74140874f101328bc130475d8042021c04184b5243e044c19f88bd17350a060308021046e282404482810e9f096c14183870a130d242f18d691a165662140c061004208dc50480890502112c22080a1036a06b448642818692342c284844a82cf059c27e424d810e11c412682808d371ae459645df88f250d433d8533119e19e408985de8d2f09747f245df830e06147ca446d803602e422e443780c2022400d845900c20224236844b0bce0c5401080bb25fa171422584370d861aec2e485b50bbe190428e8d5a8bbf179c00d85c90c82177c28e88568c832e243ae8b7a88db01840448a090896008497e820d0112006c34b85bf0b8a1904056846d18b61afc36381a11aae271c5cb446d8b8a022400d86970c82020c04382370b7e1a6c2c68659002a1d3c22088d508da513a3a7c01b036a06b4477885f11da063a34dc01b0d72109c612874e8c83)) (q (ReplayFast.packedGroup 6 0x94e06b8387003611bc30681c1070216f42e185c106e2094c1998cb119364cec2888d9e8b0b31ac751446f88de15b606b8387001513d611382330e65126600d864088df006c32082ed01ad11662088f9c8877011c0974429848208ec04181ef041510969d3826081db071407643ff87ea09021f5c6d70d150fa6467894a87bf0fcc11e43198a062d62172c379163105862668b0a81af0b9406b85c302c10ac60dc899c85034414325820084a72acc34888651a1506a62e085bd0a5a06a40d581ad25aa494434089370eee0f7a0fec49913aa142c4ef40d788b24dac0fe825d08b20ac406b85bd0b820b9400d834f05a602e405f853318f6184415e41fd81ae008406b82e5069e0b4c06b82e5056211642de85c1069e006c0e0844303fa0fbc67881ec83fb0fdc25184a5242a30b20c0c1cd0849059e0ee858d0ce9035e06b818108b216f42e082e5003617f42fd83f507de09041a4839b124e3444216416583f613d206bc2b103020f4c22c82e508860fd41f785fb0bfa129425185bd0b82006c06b9215165a059206bc53301ad059609584a50b82006c90a920b02ce18040ae825302ca07f40144167894a482c90a84a30b7a170400d824106920e6c49388c11a2214d4189828103f602a40b3884d06323bd420c842886331b4c5108cf70a06133459a418188b217ec2fe82b10b7a170400d8181015a02fc05c81af095e31544e48681063214b41f493fa863314642569469085906be05c812b0a6610ea0c0c2b108b216f42e0801b07d605440c0852d063213041f48680830311642de84430562170417283eb095e14640a884ad0bf617f400d94690302020c04385d9035e272434082d3046e50441a441818a0206042c243eb88b20ac42de85c105ca006c095812d07d6020c1f9847107fe14b4a7d84bb080a1304966921487ff17ec30585fd041a11e42de85c1003615b411b834904c20e6c493895904a2344445a860f07fe1b4c2378a210a521d9c67b84d705222cc22b6c23b04c207a4128802b0c0a0af21f5c2b1025a04ac22c85fb0b7a1704172801b07ee15b443283e907d60d24055823e8adb1164280823c8a6704ac1df44f58bfa17ec22189590b42201c29944998a22140c4ec446f89323fd42378cd6856315b4172865908b2006c1a582b105e201a2158c34b004216f42e082b11c9a13d232cc45900360b9432c856c8d1347f421646598b7a17042fe8689046e0fcc346839726d206ac32c468d8b7a17041a48d2d00d11a262fd85fd0b8208f40f4802b05624e9c6ff83d7001e0044428823d0bf617f42de85c103f611ec4ac89491aa50ac60f4802b0bf617f42de85c107ee14042c5835b0d02183c9258b2d05620d22261c1e9005607ec18084c28adb0b942b6802103821a4232ccc0d00d115b612080870ad911660b082e58036190422c865b2846018400582e50de60ed40d684268c8317042de89888c2b183c340460d8b8216f4465945a87ff2dfc6ab900d1fc640bc1ff903285a30b44497400584360012303d3e305a5180692086a88beb49044a145df82be1d52198c3311be10d8635b83608b4b169430045bb817a16ea2edc1e51105174e0f189208b930784480446b8c062f321efc54308d50ef61de83de8b4719d442745a183ca241a2ccc3790d190d8636183608b0b348c11f456d85a64e8415e454d836606ec62f4533924e14ca0c8c8cf032114d6096812b005114ce50e830e86532af453f832913ed14265378aa515522a742b68a8e87170e2c83c443b88e208f215dc1f329350ae638481ff0d9223220b0c2bb04f610b415d8061087615cc2e385a90b4a4e1400584e71a8628f40b0920505720cfc92585d3114d131e14a89ac877f07a401583be85770b4c21d84e7057a30cc089921f05764ab438a850904a2131c23882408a1309849c283bf0d82287a275c1e904750b562818a5a85a7142427582d311163d42169c2d505a63d7a284c73d1a1240ac1708f4e887710ec97e800a887714cc5db85090a6a1c941ce82bd240a30cc3068dbd0896179c981843b0cb2097493883ef0a8914d619994d3243514ce2848725057a112c9028dbd260610ec12e83e308d201a2296c6b9156114265db85088a2f00840e04509ab0a1c52283cc8911521a6a275c2d705a20b647db44e18ece52c43b0852883fb07f403642b789c244420b0c2b702c20ad2263c24b0ddd12d68bb864b22e51206541924e88e756742f1446d842e0aca13dc00b00c215cc02595f502564bf417289d704f510de5158e50885344648ca82cd20610eee344905709023d7a090c2e31c6904162ed8fd4801701840fa800b04b610a41b882e5003615cc2da831507ea112c1f789d71a864c0caaa942f088210dc0da81ad0376036c2f49549040e393455a8105182e213c26d934f10822ada005c0610ae611b42e385a90b4a275c172812103ea002c00d8261274e0124255842d24be2124902811f0b42342c1f583ba88db04843f281f4885301842b9847303e9048603084ff03ea002c2b983f508da12d417289d70b8e350c27385a50b5210a49d38049093e50bc1f783150896109c13d842b260606d40d681bb02c21cd409085e90da628f44148e4d043912d62b9847380363792236c06107ea07d400d842904ba508ca17845905ca350c21bc44b084e4c0c0da81ad0bd21bba214c06103ea) (q (ReplayFast.packedGroup 6 0x8ec0104517841a145a327c7230ca2193c83046598c8202843f5834e8c830e6ca1783488c7f112400546158a8614fc3868dc88c1f497ca0b93cc814b11240524359aa1a0d62306c3fb266918162e787528223202c3c787290f76509c07840b5870e18140ea83970c1a044405a812e8c1b09bc30281d5019a033c06888bb0bb604541da86f3069630fc55940b584de008430281d5016a04ac1a588bb0de604040c183b48c0b011c02584490bf518061cb940b060517ee0308cfa8027004c012812e816b04ac09681d5072e22ec080816b016a23fa2d8cd9d180d156e2d88c35184512c6224855b096226422adc4490ebd12c622484b12bbe262a258c947089212c42ad458980623072279cec31c1e08b477744e790061eca1b1ca87153e29d49c18ab6823711245598767051e52c2050c30302360d8c050826f09e61124030830d04c216a427385c689e703dc07e816b0222226c11e40a182360d8c0c183030686096c8f1946f047a17ec05044efaaaa52a21b1c0bd23c6046c0e8954b28de13cc1d98303068613bc4824303817a046c224830300c237fca3791e3023608f40f084f2860702f413480bd023611242c4867b18ee0e34aae83b30702257c11e826506c61c741814589817a552ca3791e3023613ce2bc955d019a14d2181c1dd060622221d1c3a320590c362b9806082370c34279844900c208f408d8bf10d12139e2df857304de314a08dc23d08920184a9484e70b52098407b80fd023610b2186c4f30892097c030825b047a478ca3785730bf6028419f8343060656a418640a1889215e4a9b820b0b1202822fdc47b24ba328c989411b85f6046a279c0bd09e609a22dec5f1054113ce132946f23c608f422481d127520e341d985bb019a0d8c34984f30a92175c2f4830312be07722d5c4492925034e06780d317be1f122d2c4af11e622a443d45a18d0e21fc8874585a20e1a14884458383f60524440456d888a54022a6ce11000e39e22a2cd9700d114062d587c489e716ec99344f186b250441f64363819a0d8a277d5f512c608f20fdcc7503f5138633786a0898720dc8a6906305963f6a035c1e100d600a225cce411c9112862778c4e89332ab420d91ac88ef0184132446f88de3c7c7a0841d1e7511be23791c1083e47aa237c423084246ea22fc56f2ac111562b0929c83e307c42c2406d85f601b2218c43120be159c83044318aca15842af906287730ee471f4429a3e20b348a44409a9a23aa21dcce6f059a3a6218cd05923da0b348a24287872e478c92e896085030d746b68cd884a722dc08040e989b603a20fbc4db04a607144da41af957616e455f40a5835e0a040528187094e0e0490240a5850206bc0528443030e217c253800b128e006c1a48183050e04b40b6817903ee0fcc68584770aa2101c15641f7a8360e6c1fb81f709722aac1324287801654f414081af0306110c0c38627264102960d7800b128e0a04052877103061c840b4801b094215d445f40a58016251c1a580210dea0fdc3b88287060202920d7d36b06320a040d7835a850f0a1c9798c3886b7002c13443198fde0d3a143d41b0a020c4a140c00b128e329c221953d2836245414380b9017e0c641a784ad05020d2218cc4af02fe05cc28c84ad00360d2445783190cee51a40008d0a8633006c45789f306250a1e00584430c4e09ea140ca0b03e6481459b427b91020f24171905283d726ac0f589a284a7136c0748a3483ef0fdca34850103ee540a0f5c1eb13210826279840883f73a54749841b1c2d07bea1a867883531fa47fd856521c5059e00f845f19110596685894c824338940908e68827f14145d240eb8a220c62074c1cd127d035e2c18286814b1b241ac8313027e1152005c0d7071a03a4052825300360ffc1a28641001503a605280e900c2196a074c499014b02946a184e701ae094c074827b047607a401583ff04be096c2da844b26060e1cac28381030e05e40b682091866175c1b6924f0ce21382074c0a501ae03a412d838708964c0cac2887481d302942b640ab85221d9a052c25301ae03a4120808700360fcc05580eb0cf650d405240eb8b8208ec120808704b616f412f816507e607a42fd85fd0056020c075838111ea1b2c0d4806881d70e04034852d06b6169425d40ab8036170412980d701d208ec120808704b616f412f81650bf617f41ff808301d6061c253885f19fe02ac1c383810852486c3ad84f10a8903ae0f4802b095e12b44e4868103de0e042d240e981d2094c2de85c101ae097c12d801b088617f42fd80eb010e08dc1f980690c7e14b4a4189c7100e1532075c5fb0bfa03a412985bd0b82035c00d823d03d200ac034835b070e0d240fd8615249503a612985bd0b82035c12f825b0036110c2fe85fb070e0d241cd892701d2021c11b83f302ce3444a2f8a1d2a7d03a600d85fd0b8216f42fd80d7070e0d244ac866108860c54129825f06e216d423d823d03d20bec3bc81fb098619d440380eb01d207f43b382810522372c20c830a85033c642888b5281d310c43b3852908de0ee4074828081d70dc427f818728a60bbc3b3852901d611be23782912676333c9a885d516e911be5a993231e31094e2d0846f01ae0e1c1c6838104a6096c273833308964c0c3778875219a3fdc619866c8b4311bc32d42538042094a2c6c28d15d5) (ReplayFast.packedGroup 6 0x16222d8c2df2325168611290f68a030b8c8f044e78d9a139a0dfc1bf0a01059e00881668ab315642d04209868600820fbc3cb0b6103a607481f6814f029c10445c1871a177a1b0c6c706c10c362e0830c83c711240f145d38bd209022e3c39b13e50e4e933839288bb011c22e401380262f9a1f2c3e5048106461378190832b2f5c0ca45a18a9616822e2c6630a0a138a2dec8eb19bd0986224826903c609822d4ce1b09e608947684357869211ec1a7425b81420d1a0f1c0e10b52096c12e85c50b8e54a418685170cb6580404489650ada0fdc0f18b230e4e16f423c869083c725942b6865b03c60ecc1ab860900d11716044825d0b8a25942b645c58b8a16a40f18c5300422fc42e9834f0381174e2e2825d004251bc559869125aa545c2e946a1861a171a34fc7951a8d1a6e0ea83970042393492e91e318951a66079872b0f251a5e17191c285431a347e182a11fb61a5c2108ebe8d2f3f647c182a11fb61a347e18c871ebe100c24784131f9a11e44168475a89213a42a880e308ea05fc08e42a185421a340308fa70d2e3f0c7af8571001603840448e31029a197a34bcf5f1f06089c7ec469388560f72346c68907ea38c2344cf831fb21a247ed85f107de3f1c2ec8f5e8d1319dc34985f91ebd0a863468e310c7e3f6c7c182a11d7e3f6409b8fc708421a2234ac05502a50a867af82a11f861a3471885eb1fb21764349c3ef1f8d0a867c1863f1fb61a34718822508263f3495e83cb1aae10747ea84790c7e17fc37682a10a3d1a361f98fc707ea3d7c7e18fd90bd63e0c001c03f0aca089c0018dd0808b08b40224229829a08a42c4468b841a0082344c3ef1f850afe15f8004874310d4695407fa4be0e8499e807e8bfb169c2748d1d0dc6007c23a869f0a861a642fe8c8a80cf07a4015806300ce23ca2b0c5610a62164c6b5864d1a4118ee6b590228b4318ec49b4585946216842c24687883a248a320cad715b6135c50042d58a220b521d3c48b074d07ae0c286a6816f061405680b71806316c0f58d3d059a344a0f5c18303d602dc0568c03109907ae1cb839d03d61afc36386a3017a47dc28882ae816f19040238687005607a40de839b0d9a0e5c010942f069a2c8c64e9455016e22ac65e46878c8207ac36386bf07360e741cb86ef1a7a06140c18d2f1a321a8c343831f1a191906a17944307ea4e2c01541eb872e07ac32084eb005507aea18883b0d7e1124015839b0d9a0e741cb865528aa07ac4c78a8084af2ef412b46118a06142c55f436782ba18441b346819d8e384c1128ee28b7b16f471c90272042288c7f045bd8eda355c73f883121051656050834e8adb02841204303847a1ec41814509811219621e1c037042b08542ca43959b06276a0a9c2252ac1013e07088b7009e558203ecdd7072a50fa002d0bb00fa420480e820f02a645342b580050e821fcc153912d07de14248a540058ada44f41e1901d02a6453403e9081041e1d5c91b945922725134850800522950f0e0a9914d078601f4840826d214215b489e8259145d15b60a9914d229617c403e90810afa40742b5820f082644b44e6901d1bbe32ca0a9d01d00fa42040a9912d229615b42dbc57d054e1d0c37f8741246e15c41078e0526e620c20a9c07d2102407410783f5229639ec1f785650afa00c402991391062054c14a85d88adb0adc73d407da176452c2b685f100f915b62b6807da29a19dc03e456d8ada40748a585b72272176465945b787de15b680e90bb2296089c2b2912d1b4a1d0c37f84131ad644f489c84030842107477e9147086a061494282a189d220b203ed01d2176452c1138681225a36943a2876900fa1a2473d85f90b6e44e4027858b27661c9c13582a10b7a17ac8a6800b0ada01849274689a03a42ec8a582270d0244b46d287430dfe15941f980892272002c6b585f1229901f6340912d00fa39ec11b9115203a42ec8a582271b4a1d0c37f83f3178644e203ed01d2176452c1138681225a36943a186ff0e921c6c2018d5d00de01f412080a1001645342f884d50a611a06659901d229617e41f791388cf30964922467781c2002a2ecc565045a000c6ef45c38aca000ca5b45bf8aca08b402a85888a1317c46b59138890318fc03043c3800e3bf215dc4e924e10ade044800a84cf2eec42283c2833b0a7440e8162833706740428469071a55fc353926d0336378c03482bb04ce09bc05f80b9030a322492f82b711c2555c7d3436da9364ecc35742bbac0601a20cecbb7010a0e3415d921b0dd6067219ac43507ed0aee042838d2afe0aea197c335065e0cb450842bb9bf62edc1c6833306da142403484d109a6566c24082bb2936342c5208a11048607a41ec827726564cfa284ca5f19962d1a133d20f1812099a25fc4bf05f309bc4758150812f1c1c2384085871a020600580bd012e24440e880850102176204bc00b011219dc0058445071a02f433d826f0b8a16fc2e1846900c2025c1d985df176e16d46a98517048241d428483331e660be233bc00b017a0e3433ac26f06ad11a61c68675001602f42348d7b1c3e0fd48f144698cea002c05e838d1fca11a4a19955c8ceb0e34134838d0d4e0614abf819b24da09bc3e1806911d612fc799842c874b554c1d240f181e21f540fb466fa7f6059c5ea44db89b60ea20cdc6b903350e8e34a83a28cdb)))) (q (q (ReplayFast.packedGroup 6 0x4062ef8a170bbe03440ea82890112040408e893d04b2580208ec1d501a20404300834b03fe22dc08e8c288bd32fc422481e31bba1a8449e45df95c211d604483b284e3255c13882a105970b2c0024271859a09c2015c02b08e9096e015825a842700ac10940e38056038a081c02b0205175e01585fc8ba700aca67430580560c122b6c02b0ad9165601585948b9300ac3a640a180560282236c02b08d916f60158c4a88bb00ac22e45b1805628fa2d4c02b0ba5169601588f68a9f00ac2a742178056085a07fc02b01fd1686015893481f300ac07c459d805624722c4c02b12b515fe01589608af300ac401456f80561722000c02b0001156e01586ca8aab00ac362455180561af204dc02b013514de01585d68a5700ac2bc45018056155208ec02b0239131601584c483bb00ac0ee41c38056070a27cd3dd08b6537226fc387017a580401080b5122112ce16c82a08223072c14e85cf019204440b140df805631dc06f830488d700ac044825a88bf002c13241ff83aa03640ff86bb281a09641da44578892002c97944538c6e4f721dfc00b0c2d0e76224839b8016114a1ccc3f7098212ec24f84a30b790e5e224800b28350aae224800b128d024600882ab19c1005e00b81231789005e802839721c60fd4732800b22163dfc39d8017220a06140488d92802f0e5c87183f50016442c802821f0846005c1df8183022619a21cbc3970016442a1cbd005084210747779105030a370a051cf7f01460a82153c49109260a8210fc20d004239320ded45724964b9a0a6cfb3029a3ed410f82a71c563d440de8fa907de17647d542a7837a0fd47d4421f8be23dd20decf511eea3ecc0de8e2b029a3ed42f8800307e63eaa0decf511eea0894015814d1f6a14f46ab8421083a104c7d784791d6a3ec423a8fac829b002c130800b011238ac0f1844901c23dd41378f51044a05347d493a70ae60a84042845f0ade275c0298055009e11149898f651f564b9ca2b864302cd05367ba8f51044a0f2c2b884810cbe05347cb41a59eba3d2c2f88f5a83430a5406387d4820f1774a3140578c06041c25984568057015c01581e903420fd411e9430834320ec02b802b03d206f435f86cd04760fbc32e8caa816f1124280405780ae069468a80b7034200e426f802b00ae069468a821f192a37443a186ff1381086e32583c2834b086c224806108d6069210dc46b0016069602b8c0b0341015e23581a501120e741cc80570fea0684005855a834b259401581e9047a1b4435f839d072e14043774057805607a41cd839700ae069411e8346834b137c015821b034a324413682a70fe648dca2c83f319590a9e015805709be086c2be81a107360e5c6238348834b015c1cd8397069200ac26f857d03420a9c3a186ff0436311a02bc1a509be00ac10d84f919f2304464f83f304da015a0d2c3150a55015e0d280571ac514ae01581e90cda13e2280c00b0bfd13e601581e9073a0e5c11f81ed12ca1bba235c0ad08d5137e6628e0109be31c45fc44df9c0233141718c7c816f315405b8c5b05b230ea235c0b718a9115e632943c88a71c843b8442b80a61c1432587a907a91036653834e87ab08843c043c1814a112a071c17f013e13a4a24847501c615442d241db8afa076a1decaed15360a344dd43618ce214ba114c59d0779084e18089608207112415995391702045c63440a381463d2c2ba82d9061a3dca051c2a10c963d2c1f783f51ef2055471240918932028c11482130206044c048422981463f3c025822884270d841ea821304521a32109c36106be079424c83d5042608a625293a0842711fc2b5805504523e8c1e09343041a084c30a8f6686c31264051835f00aa07942b5930108ae040c206868d1f9e15fc1148fa306c20f0625986030e821bec3de83c107ba114c7b3842b09be0bec4878406881b041c2064457a60202461af805503ca00dc0ec849909f21a347e7857f0c0611ac259809108ae3db43df92410f421a4a051c49f014513e629b840d85c6479a1b0d5351efd0d7e0f283ef081a0d841af90490846473416f8187231510361f791d086c30b8c2d0435f87de3f120f2c0171da101b669d849f07ae003c008852a802f30bc24c83ef0a023aec0258f43059a0b6416f8efb1e0a3c4c0f2811302ca0d842c484a509460d7c2a883f5002e49bc3078871036606d4036401783ca038c206801702f2247417e871286bf044c1b0921f181e30cc27c80e302f20d7a2c4cf43059a3bec089804b025d14061718f4289331264209841b0b623c7c2ef85010ad6162475d8f4305be061c789458987ea0fbc70d8f27029201542d485888b63126420985e90b62470a2f4c5df0a0215ac2d883f51d5217a41f791d100aa20cc2c445e98292061434445b18b62177c280818503120b7c7d945df8932105c280841b1e76177c8f6818305be23e208ac115077d177e24c841723da126420b8fd30b630b8c280c499082e140482c451b8a3a146c79945018932106c7688185093214047ad45a187de4122280c41b1da241841708189206d12662808f310846476c24c818723c216c482844998b6a1404798849920a215ac7e4905107ea3a6c0a4935b21ed14062d091ad083a476c0c28fc90a0241422d0c5a11f9241448f081830b61168682885a107ea3a6a2d0c56b07de471c0a480550b42) (ReplayFast.packedGroup 6 0x38c11184d901f60f74118841d002a09140c182df1af908c6071822309b203ec1ee853d048903ee071822301f60914200823087bb0054660841d199908c600a8c79083a320a111c0e3002a091429185211b42365434182230fae1452111c2450072306411181831aed088e37d80151b42038c6ca84171b1a03ec29385210cbe361c21a84af16cd03ee07d801b01c600e400a8245044630646d08d9517a61a0c1ee95e90a4614840b581770a2a13143eb879f0f7a08c4aec80f51b210f7611180e3092d088e12284910446038c12283dd17d2127463c8cc10a7b060c6bc449d81c6091401e83f31b6a17a46f743dd802a091420e8ccd007e1272111c0e309b103ee071822307ba14f400a80fa8a7b00e40448bb28447038c01c806f0446306407b955c892f57941224223892e09142488033048a088c20e8dee892f00cc00a82451be6125c24ec2231bf903ee07d849c89b300e400a8c37083a30aa24ecbe9083a2fd21eec039183203ec5e94231813e027411840e387ba038c24e818518c1127607195e70489038e07183dd030a1274019803d1771127612284910446351c3cc87cb0a9e2ee41228491007a088c5f740e387ba0614071824509220fcc63393f118fd038e122849107ba03ec00d8041002a048c01e92d3044637f46f0841301c6373a1eec03907ba3062200c49d0a4a1484aee934687bb00e46028039048a00fc2488223186100e600a83dd09b2368401c8015048a10046fe44d9802a09141f783f51b7e37f45fa864b02aa33321eec2450a4a148429e83ef07ea168c1d083dd0c9613643e386fb2896106c211857287bb149c2928dbb17de01541ee87a70e96106c21185468743149c29285f90f4619341d08dba8c9b1494290864b28961364ae98db08bf3149429087030f96576426c864b1bc1168e23f85a31b622f8c6f0864b02aa32ea2d1c48d0b462fa4036841b17b9168e246841b0a4e14942a387410df657242b9cdab00da36d22a3c5471bde377c660454780da373c6ef8cb48a7b14f42108d9a8a7b091429e8039080114f612285670a4a14842a38bd307e602246c3944b0c961e8c37d87cb0fe613646eb8495091a083429e4547848a151c6ef8ca88a8f149429087410e921bec3e6944b0836361c6c6864b09b2125423f848d18c236442a38d948a9f14942908c7f2bee573a2a3c4352be221f4aed453d98c2153c6ca446789220912200c49104450e861ee805517dd08c667e84011b19088e29285210a8d00561d08223002a169c1f7857307ea149c290800b088a51bc4958b690a5a130200ac223048a0e842b983f50a4e148c290800b088a0fbca3791e312562dbc5b492d509fa168caa48467002a2d9caf58b72844717e424086690a7a088c65084031add088e2fc853d0cd208c466382231aad08c62fc86930a7a105424082450a4e1484118864d0cda0b6465a8caf086a1a322fcc4810bf20912349c3a10902304c12285270a4230c4326800b088a1a3632d8b728cdb35c4a2546698902091424885f99ac20b64654453d8a7a002a2f4cd4724a6512a2a3c8591a8d14f61228449192e14f403082d91a2d14f607083f507de2f1c69285f91a690e86122825f0742325c16f8d1a8743002c31f85270a4203ec2b6844516e22a7c147829915e217a459e42758a8e2a541468ae6848b09147048275056e2fea13ace0304ea376466982451c1208b43348dc507420fbc61e8da71aae14f420f84791bd2175c6fc46699c0619a466942759c0619b461e82451c1209d45fd83f304ba3714687944b0f56100213accd30d1a343c20082750f591a363368c3d048a0974704466d99a610546d383f507de2fec6e28e030cd3532ca25424599a6091461e86690cd909161228d3e8cbf149c29295c8848b19a46d384131bb2197c2b58225048a371421a9285083a37e4274853d1bd11a2611281e68cd3197c018856b1c0608b49d88e030a4e1bec6f683ef1b89197e5fd865f187a19a4336c4211b4d19a632f8c3d1c060fbc6e28d3f28da1d0437d944a8cbf197c1fa8da68cbf10746fc8189030a360416e82a0848b00fc2938525044a01540f3824507b9000e2f880028c6b111400545ed82b617b41994615a52e185477f8ec71aae12447844615994a185c07386150ae21084ab191668c2f408421090288c2b458c8ac856b0d2906de15981b70569183e0b1952116d513860e5958a88eb2d5423a86aa820313844b381010c1e34cc6408afd1606259c14484e10202183c699863528b6183c570831529e9183e50b896689c3281c270860f065a2b82307c9670de6138418a928689c31384570860f25fa2c0a307cafd09c22b84080899b140e07144b386db0a2214bc3ef87e10e7248b43078a6f00ee48cc266924901e602b457c8aef034657e40a7838702460542307c61d12cd13860808afd12ce002c2708b030c130e3422744e186a6259c1b88ad306f22c0c04284e08bfb018413445dfa3ea0fda080c4750201170609e88b6870b0344010955c83ff0224050411d811215b2080cafd070a04041cf844903fe281c0e38aff065a55143c787e311f620f408e8a56870b0dc405e826083ff2bf40ff8a0702022b4c196837910522c0c27f838483ff040450381c708922bfc98c878f0fc62bf447d883d160604762e08afa820304042f2811d2a5e2c0208ec36f0bbd)) (q (ReplayFast.packedGroup 6 0x3b2c01a8f5282071c9c6a593b281a3040c068846c871707641c543d7a48216cc2d843c7825611c21b7c0d528a100e601c864b1afd0d8e03583f6863b4a5c907944d0c2a1a0465282250c2d0c5e93c83af0d7619e2189c16d02f2070a0b7c03f02dd00ee01e803b1c790c3690d834914324a1418e430385c639520a2c09b2b62051202ec61100ba2ae215fc49923d50ade8208abf0a262a9a12fc2e11eb907ae16e82df0541078e6f5834e83230b6415f4085810a064432d40858016078c005808903d602140c882b704be0dc40e0856d06660c0c48f84191266169c3e2955c86072b1455e870115310ade1b881eb03220214005808902ea07042b6833322ee12d4429933b153107ae68f8191801606441b7800b032202143508d43011207ac12f895f0aa2028462b869b156507ae00581e383c620e20c8c08503221bdc284800a8323002c04280610e5e02240ba819104be07aca37852b2752257406685351bfd0646030800b0112021418689d70a420fbc6a1817504b6064418b800d07ae02f433a41918016078c044955b032210920f5c25f23c505d60f581750cb507ae00580bd03d6002c04481751a3e0ecc120833310ea000c0948149043105d600584450112018405e83ef103605d418182ed04c105d604480611af6074405e8dd3061a0c54050836f04b618e46858261010a350c6458089076602f40e884ff06e205d4a3785bd0626087c90284fd156a305c380836284bb4b9c25b81bc81c308c4a58829d0a51019e0338de6812b011c0bb85330609013e4fe85b913f100ae0e68698800700ac7d28f4f0ad6000c7cc83f5012a38a2015cf4f056e38a425480039f463dcc0278eb3082a3e7400184031e9d000e001802b1f4a0f2c23c85d70911013e7a7802b1f4a0adc7148fa3045a15c412f826f1ee609042db8f6304ba002c07080fd01ee013cab1821709ba3e6a015c569078e38a4466802b0f3a1d2c7a786891ee50f1e2da83c68007000c7148f4f08b23acc7d0841f09533e6404a85651f45000e7a782b707ea0fcc7d28f991f36000c7d144599f4212a47cc852509523e647d086351a561162292c41d1f4912a67d182a10c960fbc7cd83f51c523e8c0aa8f4e878f0fcc7cd83f51f323e947d18f4f0007000c7b9402b8ad20f3c01582a0812b0fbc7cd80451f4500ae0158f4f07ea0fbc7d18e29012a3e6a015c4791f321224496842108263acc0158f9c865f0f1c2304219843210044f442199c72338c71041f9843238841078e2281cb112418a8aa30a4a149c22183970a7a4d24aca832f001608ec12083ff010e0fcc68580e5070207e413287f50d5a0a4411841f982fa07e2072ccdd003609a438381f907ce0394670817f023e12a4614453d862a2a8c90d85278c7e0c544844525862a12cc0c9cca7066506460e8937f04de22dc0c9812d03210efe22483be8a4743943e090dc84eb09d4433898c8a43078c989442b8226511a110c2210855146ea3781410b8101762888ab680b7017402d44b38c7e2422220cc49128907b6941873681bf12cc2204099809207b2035c2ab01be329c622844901be002c05f80b907e6329c04c84430556006c28d823d28364b9c0358c89023e0d240fc817d0859146e1a68bdb1566190c65e40df88860fbc1f981ed25d24b9c224801b07ce19cc12087268133110c1f783f30892006c02380df03da4ba497380990a6a0454005941b0ec502669738099013a4c14120820281bf110c1f783f3055605dc0238449014a19ec653835701bd145637880b689b309a41328381030e1fd415644b3945e098a24ed24104c5125e0188d0688cf02fc026405b80b603e2200c2d7096507e60f980bf0172006c0fc88af119e15521eed24b1046493a1eac98f052e163210cc22504323d1a1d0c6ef0613092c13142c7a3fa21ba123c2ff061208e2122c001048d08c678c82c7099a135c5a84015802a18c20fac0150e7d03ee07d8b931ff503ee01f803b1eed03962ed8ce0810302040cd40d7a5ce035a040c38d01ca020413440e5871a03ec353957f0452039497e8349085a146c61440fb845203ec0fa80fb00161bb41d294bb0bfd07d697e81f48453021430440e5810a0e340728268844709e42b741d985de0bec43a40fb817a03ec0ec81eb830e09820ecc08927520e3490540fb81120e3448840e5830607aa071c57b20dd00e62b183ce802b038c01c80e5180a00541fa8bb2802b00e40728c31045a00e407280e31862091400a8c370ace0fbc3258c1f1bae490c32f40e581c600541228527009203ec072847907ea0f5c1f7855d2bc2578cafb8231092a320c6398c4318ce00ac0ec857b00aa31b430d822881cb038c07280fb048a4fc411183ef18cd088e07183ef048a0b8c9f88cae81cb03ec0718c7f07de36ec07283f517dd039629285210292039432f40fb81c60fd407d8245044608c6226847f0741088e1f780e281f7038c1fa82230df60fbc07d95d117dd03ee07182230df608c4251804907ae150c95f82f107de091432f8dbb289603ec657423181c60fd42928be31bc250fc1f78db08447038c1fa874104462f8c6f08ddf1975088e3f980e307ea012412284a307ae0fbc2a192bf05e2088c07d8245198e192c1ea81151919088e5f78bd927e212340c28be881f70b7c0c1921f059a3512071c24501c603ecaf2846701f7) (q (ReplayFast.packedGroup 6 0xb741708e4a8583185c763402b8ba2031c015403b80763d4a15bc44b09421622031c063062509be5238b8304de285c5c4426f84de2d12142c6db0a2221a2137d4e904dd09c61a2960684df02045c54023818e008a0f8c1f11881095e0fa927d02d1091610f829283eb07d4223422b8192173c01541f58d0e148a0f2d4a5157639d450b8a971576079456194e913f107961c6851d0fca39b20eec4d50525070e27f8371261906c69008ad9052226ba0bbc57d0af642520b5d06307ea47c48e28177084a05aa0bbd1c523e205ac23c8c5122a105ae201910e828b196c1158913052504c60f28f40820f09c416082d9058502ee08380ba81b71c849bc405d81020adc04e84ff00ba057c0e995b701b604ae00981832559036e1c38846813b13fc04e80db0a2201740958a950dba295409886610d624c8467383f915662a544c6816b2b221e3c3dd844326162a7a098c0db0a22295404e812b152a1b741c7898d028a05dc0b595910f1e1e1c39487bb03ea18a40d88a751fde10649b8813083631bc42ee955503b905de06d809d0a2201740a28a55152a1b741c7898d03960a4c19d88110f0e07d4316862b14fe4eb4557414581b6144452a809d00ba04ac54a898d03960514429833b14a616d4a9e8ce715650516288814482d70efc13a4145828a0efc53a41458baa04c62218a9e82572a5436e898d0396228c44f81af15760a7452a95911fd21e3435885cb0b9a20142cc82350be6037e30c86231745036e02e84ff013a036c06f838701eb074c0af88470026063a06fcd1f01b7036c56189fd157e2ad426b93ad05260d1c43b40db932639cc54d8ab508b64eb431b831f2a260444550409d856e017404e8abf13fa135c55a81a70525027602e84ff0a22057c474808908922aec4fb81af02be2a5404e81c7088a2a7c2e78fe90766226204ec3711c3d026e26b8292810b4f1c38788de808f4b2411982271c91007e430927080270214009801f02ee05ac2bc8237017a060c1378047013614d4182809d01b60d2448d83e5041614fc2ef40db82ee05ac00f8579030609bc04d80470a6a004c1a180da813b05dc0b5801f0af2060c137809b008e14d404282ab0255026e0428013003e05dc0b58579046e02f404d81452b6202741558348813b0274225930307c654dc1eb4085817a007c009818326d60cfc0bb816b0af2060c02380b9012a176c22580dd115a021412b8262803f004c00f80df0479007e00983df017202f4009816b02ee03d4155844b2772007ca1183c70f5e16a200fc185030603d405e82ab0102112c9dc826f02ee011c9d08305087650d421f801f0f5e33440988301088206c2098c01302d605dc1fa85a881eb03d4023812b81b60d2207ac0b901ea004a087c433137e2d9207ac3c70479037e009816b02ee131405e804707e6060c137936b068a0ed435c86bb07ae14d407a8c8900d1036ea1a8c28802702f406f840d017205dc010818304de011c225801307ee293422e83048027112c05c804701be05dc0b58021030609bc1f780db069622bc0e188ef01ba04ac2ef80130a7e16f206dc0df069605ac0bb84e70d8202e402384690896060c13788af05fe036c0e140df82ee05ac0c182ab021e112c09880850d821b2404086330c72139c90f80df01b700840c1826f030a011c06d843909f610dc02e884c826305dc0b582ab021e112c05c818304de011caaa86550de604c453881c28263011c0b58021010a060c13788ef01ba04ac089840b0bbe0dac142410f8172060c137816b02ee011c22e8001274210ec1829435021e10f46a683ed0dfa0914a088924803f007c098440b84c6060c13242b987ee33242054213839e07344dc400d801a0ae20fbc1b3042500d60fb803487fb00c43444167807e125a048c01f01210096012816687270ff40e0428783aa0a1a16dc39f07250ac642582b085870b0c16d8f4c85830a8400282c104e11166050834c86633d040f2846e85270a4c55e43239b6e3fa2149c081158a0a4c1918a9913f60cc44204323852611645608081158a137c4c881cd08be0c8c53c429388b20a4c26f8c8f08bf0204562935315160ddc3328459158227ec0e483858a224f3a149cac1153232e4149838514f111660408ac5194e2a6422c80e50e01116654c837915890f7636d878287af277422543a79aae0e6e249800286030e9c87e847d21c105d631792fe801f0c040b4400b808e003c00582650086012c0bd8047001e002c008804b0d59002e005844902e9003e008804b008e003c0b493610c6a4d5a1adc823094d0c061eb86ac82db09841ad415b930a2a1414e8a888023012c0ad848102b60044025804704d2099426c838102da061c0bc82ad0a760c0413c81c282b711c40ad431d889202120adc0470086004418e865b045e099413483dd156500460ad801108b21224254839b06911166023804b0022122422c8348881f2e0c14e8b4280231224254804708be010c0ad804b002201861f283f68023004412582b30086056c11e8279049e12241df815b0086012c023800f001a01842fe8575030e16742f082ad0ab20cd420744a982b6010c050448982b60c76021824082b7056c68f804b0902011c67d815b868e056c0258471008e0994021831c88e318fc04244598bf6347a0dec445037a0fda212c5871f8212548e240359b3a) (ReplayFast.packedGroup 6 0xfd4221819b194e11c4224806f0042020c043808d046201a40f1802306f2177445e92f3243a4d2c231810d061a483c0c48464804708c429487670522008a046c021072e021c10680e507ea0fcc2218449003611c42f58d0b27f612ec04680b9241e45e41709297015213a4698830106de101c17f80cf0b3609b40cc87f281a707349cd9248804714a411881e300461d9a068c2a71aad033e2c9856102ed03360d4874f0b261fec3fe879b0e960f3c6e88ffa817b1cb41f540b5850209941288d728143092c1c0815d25020d9c7eb40898b860532026c3b70039011e044856d016a028436486c10d720c74023808903a202f4aae83b328de478caa5826104ca033406785a507021fd410f811d030e01341f4855b0c72254205ac0bd01120ecc050804701122fac06880b501a60ccc18e80890b2a028436486c10d72011c06b929681a7022405a80d10b2a03dc05040d18112028405a863904b6196a050c0a1010202d422480d10cb61bda068c0a10112557405e946f016a0c7402381bf01a2034c08d85ed241d046e050951081a7022405e946f01420344187955d037e0ecc0e891e3016a0c74023853725da26f2068c0892aba028406680bd23c651bc29581d107be062c2dd80d1240a0c4404483b3008e06f2050c0a1011202d432c40a1811202d4050846b2aba033405e91e328de14ac2e983b30236020402386b707ee4ecc27883df0b764814a5384ad01a6381a08ec31d008e0ab208dc31d017a0224023811b0766136208dc0890319035e222804701120fdc06b811a81ef08fc222825d008e02241fb40d59692134c51d40b59a3e022430084df017a087c10680470112497469b40a7949e17ca032d05b1d9e108481f4047811215b4053806507de0c7405a80d52a9206ac0dd8141027a03dc0448047112a094a07bc31d00ca035417883ef2a9206ac07b813d028206ec044804704a60a2444787d310c503de0448449008e079206ac31d00ca035432d80b5062a022402384450892079460b8ab501ee017441489f7084a2a7a07bc05d011202f41308371076610da05ac65b0112075440a86f3008e0ed405a837b01a2130a06ac0a70cb6508caaa81b4814f029c1498065063a022402340a780ca0fbc18e80890c8e4fd41a58d0b008e2aca032c3ef088a02242248065014e03dc178811d0d220a4c0f283d307a201740f080d50652228454f8a7f17e210143168459156e0fec1c88933150e0e0c2fa40d580ba0a4c34884450112112426b886313de10145f889f508b22c8c4f683fb105224cc06a812883c311240d784d7009d03de0538065011215b455940a780ca112432d94232aaa07fc0f280a70b7206d455a40a78cb607fc03283ef01121124aa486b5035606ec0a0813d0f6e094a032c21f07de03dc03295490112078428d406581ee0bc4053820d07de0224224806517120f4c53b81f108b22c8c36f88bb2ab907c61f78a7707a60bc4106808903aa087c20c828706960c5c101406581ee0bc4053820d011207c410f877b0696165c03241f18b7211140f881f70b1e1264920831d056d07de5338bf1147107c62dc80f705e202241cf829908b22e142348a6681ef112407b94b10b7211a40f1ca2727fa210a07bc20d0892196ca11955501ee25042dc81b501fb0f842ab84d311a503de50b820d0cb6508caaa81b501fa0c54044844903c6299452e85ab0a2203da0f1c20d0cb6508caaa81b501fa0c542dc8b5314c20a6441484ff05aa02f4672859706c906d65f881e281fb083432d95552846285c0f1865b142e0c54222808901fa16e45a98299038e1b9c78e878f0f1a1f8c3dd8805036a13349508b6d082e4dc41d98b0a836b16e405383ef088a02245ba85cf0bee09fc7fe8e350012052480085971e9503f6106865b07de022422480fd099a2eac0fb8d29043e1a0c0da81f1093e13d20fbc44901fa13345d58a17063a07dc15c84a50b090ae615c865a83ef029c32d8a170b56071c22480fd099a2eac36e8315075211145b8955507de07dc15cc089072611aa0fbc3710f1e1e143c5876f08922eac18a81230946129467282e9174219fc34183fb09c64164004904681fb196c18a808908922e745ca851101ee285c5a740f790524cec3428d28814f0ae4113822d0112145c13f80a701ee02241f78e5d001203f473040f7841a03da07ec08900d2128c09040f785e20d2a053d423014e0ae41138089045a09fc1f78e5d0012398410f820d2aea397c24f841b09e603dc07e91f5249a168429f8826814f0ae41138089045a09fc1f78e5d00123984325821f0a2e08342229241014e01b4989842f084613cc07e81f70b110ae61068517036a087a15bc517041a02241a5826304ca060c1c941b589320fbc222831d01121124920826504c603dc07e8049257a027c93e8183248a0ae42a481f70b7a0adc05384aa831b0744aae80bd036a063221bc44911c5011e0239404883f416c769841f208510ce24c948e884b071c30243dba8ee165c1ed4419836a20d42bf440d84820a4a1f6c47104c90f7e00585da87af004c134409788e2025a1e3c37913f90e3e1538f53092a411219dcee51e3e17c4790431f801650d2182d4451a9a0aca0d8c1b115a2131c0d88b2e8603428c76f842121490bfe76d90890842420a170c47114310b7615380ca85870b0ca1b82a08587))))) (q (q (q (ReplayFast.packedGroup 6 0x41405c829b141e022c26b83b4820b022c1da84d7037902e60458e7714e9016604580b9023e329c040838102ce0a2c14683bd04c2047402c8177294e02e40b3828b023e329c045828d023a06e4267810482cf0e04040811f194e02e40b3811f194e02e41c082750102022c1228289036a132c02c82b1294e094a0b3c08b069e0a5c1ea83bd15a2041402c8ac7099e0db4158415b81160d3a05cc0b9023f0e1c18740b981020e040458ca707f60d3c07c80e50cca022c149861f00ba51ac658836d099e02e207cca9b14f60a440c640e5950a29ac148825c81732154143408b8556022c50b830e8117039423882ab01160e041d0408b85560394040835501f202e4010865b01160fdc155800108ee0394238944d06ca0ab40c3858281f3453c1bb837902b60a6c13040b9804202e2072c08b00420fdc32d83410e4e4ee4072408b8cb6022c1a080f90556079409d82ab03ca196c045834106ca508c2698475099a059c1e98d551a9503e632d808b06820aac1b2820901f205bc10f858b0726087c15583db023d05be32d808b06820aac07c83651a16047a045ca170115047e266811e82cf2a4414e828681cb0aac06740b98172039200cc2b3056a00649be413d88da09f42ad413ba13e075208fc11f027a0a640f8411f852e0a6c5a7410582820a3450140e588e2079404685f104d201748cc8185212d02e604482330119028e22382b6813b103c0df403b82de059c01d405b884a135c20c4001820a028c1c3817102fa0004020c0b90139000605182ab0002041405d844308e2506c1c3804100b608dc1a4817d01720f9c072843f0765041622c80a3870e00040518259089503e61ca83e91c4d039612c94c10505028e1c3800101020dc418a82590702028c1a1844903620abc178830d0cca04cc15280e905d2144438083dd2646537c07240a381460e04902838700020d2492580e0814709641c380010102062400980cf26060ba415782cf0a220412000c0010026017c0c484ae800311c40c4805f002607d404f817102fa028c39b82570a8203e408f85df00020f9a08fc05b063903e608f82ee814711c402f818903ea004c0be8439066a016c18e821705dd017e1fa817d02e2017c1c380b9047a02741c082590892004c09d82ee813b08f4155844306ae101c1a4405f80be028c1f7808103120e1c1768647013a0802051c013070e0e4c1a3405f87de062400987d123ea028c29f845902e205f423880cf00be012404f8439070e03e415c834680bf44bc02f85bd0292087c4f8445985560bb2126c2370499041630f810488970c3c224d303019d017eaba8e66808f011ca46401b8036017a223c0471251111600d866e8363011c0d840e1808e0382109c047042502ee02380ba8883011c60d415b808e056a21fc04729c50e8602383a087cf006c1f34275808e09d200bc047002d0e6600d8398877b011c1de43c1808e0f0221ec01b0a0d0d560238354872b011c1ca40f1808e03c221dc04709b503a602380e8886f011cac241fd808e07f2158c047056101ee023807a884f011c213442f808e11ca157c047055d10960238c928833011c6a84417803614b2203c0470b8d1016023891687f7011c4e143e9808e360a1f0c01b19110ede02389e0876b011c64743b3803630821d4c0470a5106e602381b88723011c407436f808e32e21b3c04710250d96023868e863b006c46a431780362342188c01b119d0c3e02386ee861b011c4d44301808e34ca17fc0472b290bc60238d6885d3011c8fb42e180364fea167c0470bc50ae600d88ae856f011c4ba42a7808e25f2144c047132d00a600d8028850f011c4c54281808e260a136c047130d098602389ac84bb011c4c2425b808e25ba129c0471329091602389a4847f011c4cc4221808e267a101c04712e507fe023898083ef011c4e541f1808e273a0f0c047136d0756023898c83a3011c4b441bf808e27120dec04712d506d602389a28357011c4bd41a9808e25b20ccc04712fd063602389928317011c4f24177808e269a0a9c04713c5051602389a08283011c4b8413d808e26ca094c0471369047602389b88237011c4ef410d808e274a07ec047137503de02389788037011c00d40f58a3203d2072d58715d102a65c2865b04890226054808d0abe039474380891c2a396c2f88e3b044e51b43a186ff07de35ac74440e58112385421080a8811302247458e3b030a3a44171814c811311c4747808d1cb617c471d822701ca3a1c02e824107de004c0448e8881cb11c420e8e8e819f011c22540a988e23a3a033c4710961015e02b84712071015e9c4808d0abe16d41f7902f00ae40d4033903b11621a9c2468683171a196c00988dd2a9203f2033c08d00ce128c81d80092065019e81d808d07ea38ec0a6802f02921c641198bbe80af02342bd83f51c7640ec0338479094a127c0a680572065019e458903b011a0fd471d91f50a7e06140a682d3005e052411082cf25723f8c806820d00cd0236238919d011a033c1fa8e8d011a02b4238919d233e159c1af8055206e435c0738152811b02348a98f13002602a2046c0e5011a5392072c08d062a0512067c421230902361fa9185019e023478940cf87ea033c8c2408d8842023206bc1490299033e046841d232e0614054c14d233e0b8c81b408d88e24672011c4b301ca) (ReplayFast.packedGroup 6 0x2972019c00d019d00b60069402804b0b14002401b804a439400d83f51ccd00968879007007e006c7338491004a41dc010820d221615f401c4025a00e006c7338a4305b2432a00dc01b221e401c885864b07de0554877401ba1ca401c2b8801b1f02216c3ce874b200e15c4019806f271e079a00dd10f21ca401c9a387950df60b6486580130d5a05a4012801b2201009615d82648037442c006846121de10d4067400f89fe01ec0af801a801b0e5c2c08025001a11c4134800f05d90096030806b001a11c49078025001e0e5c05180590116019c1f7802d073208bc348406b8966003c0c940618886490400683ec80ab0e6c0844041818a03ca006c00d004b003c010400d8556003c006834f001a00049b5400d85560032011c09f022a07b421c8094801b0d8c006800f0092008c02c85dd00ce33a41cb802d004a0b84081894e805b08c41d482971565008e0e0800f170a0a4a006c00f00fe003c02c8471001a0e04184400d801e01642ee8ce9001a060c12c8107244a006403587c8801b003415e400f84ae003c03580130002008c1558397005a23742608068805b003c020800f0002008c040813d088604bc02a8e07005a046404b402d80460aac1cb802c80ab003c000802300260aac1cb88dd005b520c0344023801e00b401180130481008e007802d0026008a016c05500c211e4007802d041a17ac03583f501f6008c066823701650186007805500c2020c1cb8237062a0aac39080b70daa0e740378081015a0f9c0128079248e030411883a903c60de4ac1407985560e740494061804601561208061001e0904000806b00aa0e5c46e84c105560e74a64809280ab01541ff8061001e01ac00783970002237426082ab010211c42c281e280c3003c020c00126d605fc0b9804080ab0d8c007c05500ce003c1df94c8801f008c2388055077e003c1348371046e491c0dd80c127724894030831500de115c36a8067072e00b410685eb248220841f9948320a6061c5cb83a90462220420195830b86469420d91a2801f01540118237248e06ec0d6922500c211c4007406187fe01541df83f508f6019c1a44055805a11c42f5807900c2029402a8e6707de43bc2ec900680ab02ac0528061005a01542bd923d005a15ec1f7841b21d10156106802d0abe17ac2c987fb0e361fcc37d80a507de018403c80bb1c1e3b9c23080551dd61c142cb8eae81770834016855f0bd6164c3fe874b01560184a73841b1ffd02ce2be80e2814b0294055c44308e2189a052c06108e21ab2051d0cb1dc6106c861406180f2090405580a5014601e40558061073a024c1a4924b0e424de40168471063e09844408583079212543258a48814701e40558061073a024c1a4924b07ee11c4156843507822dec18f848f02020a44051406180f20184055c3ef05560e740558d0b012502ae03c824105560e741a4407988e2099403c844307ea353a03cc02308e201e413282690a2a056c22183f50106208420280ff0692050c049c23101560ea203cc3f500f2508c05d407988e20994a0e86ac805b0aac22184710466189c06d825d08e208cc09883ef041a12640b391df239e00b40738055012601e438b871f016508ce06d83f507de08cc12b40db841a11c413a91c104ee036c8ef8411057e417c0c28d991aad09de23884430c4e10ca13ac44308e2126492080db04c9098627480a50a3d036e221924104ba0e7406d825700024a14009808d26f60294594849b09d2121a12ec44308e20974885862709310976238910b0886095c000812f0931095e01182408467000404683f700920aac0408471072e1c1c9b582e104620de40f142098042014a084c20900a642fc8109161044e11c48b185f10eda45841f991591ad6170c3fe87f90fee000c3a587f10ffe539c77f818522be4594246868302121152111c2e3000508261fa805383823a041208e5901160a4c3258e8480a3014402993f6840f412c166913683e30f8c9f641d587b22fca0dfc3812bf506e632d959b068d0636238844e83130cb4414417d81164e640f2408586ee02120bbcb21044104ee1f4813a80570a54015417188e233ea0b7c08b06dd056e2388770827f05ac755413d88e254f2097cd2b0939047e111820681f3099409e80b481cb16e451b40b9975e04fc5d44099801604ba03fcb8503820a4a033c4710799016e8048ef3221e539c01b84210e821d243a190e70df61c6c37f83ef07ea43c403e8e68801b0b4c3038011001a176a02cc059194e022c1da80b900b60a3c146839080b3056c05c8067051a0a540f2829100b22f44045829308862a3413a805d0dc201fc23881cd0a5e1f6c93f80c704c61c1c1348243015a09dc41581e900de026431e407f8172019c146829503ca11c402c83a5011602e4033828d05260a4402c829503ca2f4453e862d08862a3402e8275039a1b8429787db0f6a4a4454993df07f2175407c801501ca01fcafd406780b2022c08f806705260edc5e8811c80cf05bc033805a82df02e402c828f02de2f441c8416f86ce008c117411f81720e7c1458067061d02e605c8221011604160de84d7036902e60828ca701720a5c08f80771405047e05c8297020a110c56f80c9023e022c1ea86e108e2016404083bd0a224f5c41541679d4e0fd4219411f820a329c13a4105817204143a88220820b)) (q (ReplayFast.packedGroup 6 0x1b9408e87a50a061f6c93a923111ce1f3c57580ad0182067c0648b3f02820fe498f932916ca1c9459841418bce11c4897823307e607ea071c0e301ca03dc0d680a500ee0d3c029413d811601aa07bca9500ba020454d813d1526198c0f2826d039a03dc2dc861f003904f654d81e504da4bfc3f08805027a0dc40eb8a6d19d6087209ec14108e2079413681cd04c6057409e8a8482bb224c44b826d03ca092c536805d02e905061c08a8503ca09b40e6813d8102062454d40f784da27b40e281e5152a020454d80f7150a199410e838481ef0a4c07b8a9b0706063207bc47102de02e40f2408586fe0632013c13d0356009c04081ff032e05040748379010a33bc0c4825a810b02040ff81970315009e0d0813d0b7203dc01394230cc606ac2828199004e20540d486f3027a1b94042825b02ba0df41d883452aaa07441b589b1033906660d5814101d20de49914197942e009e09e81ab0dca066404081ff0c3e16e428881b301ee198c0138a2907d6080c0cb88250f0a506427283f9075211341f19513097a1b241e241b3835602040ff8511027a16e40cc861f09a20adc238851923dd06961bc8352834302040ff419d83a604f49a98539037a0304335418b827a06f42e88153035603a446d41898cca0e120c2c0590171059614a85d10eca13ac40c4073866620a2020c0730081052e31b93dd08b613e40a592152a2616ba086c3350219014e00180528297116c22981b309ed043e1c4818c80d716e4035410d80121ab2066c08b001101e6238827a80cb0194211949680ab038c08e808116ca2d7410988fb0fc220140eb8aeb0fba20042888cef1662043c522403590ea196c0018471007a193c01a81a502960bd40cc8295142100d61f983f500aa00f4327865b000611c413784ad095e04347a98f5b1eba3d54209857b1eae300403c803480ab00f41fa838e807b1004001c003019a01bc084868b074d000e0b2820d00de04240668003007a015423890290ad20f3c3cb86ff1fee409c1f985f10c7505960378208819b0084037810900aa08346ab806f0212033423883cb058210740c29024819b0154037810908e240a4010820d1aad0156037810908e20154248848b22fa45dc0378109030a1084784402b819a06a401589fe824b191c194833d10e5046e34b8fbe821b052c08a407989d25124a2785b3179501460288040806f067403784ff08e200dc00481f4806f00cc00483348047046c08681c508e2006c0408037175a06240f1807916ca0784414878f09fe1ca41a48423272e06840ce8ee316f22c7c03783e3277244bc011893080f302040f1807901022eb42698b8d03c60624593811b08e22cec152816521520d2c0928f7100262e3a092c149024a395c11b90b71fea08548334165a88a05949e283ef095901e64568079006506260868081175a046c0e2818b03aa2d94406829300ee13345cf80372b3606220eac03703c6566c685827f16f1062e0868081175a07b408d847100362c7c06381d503162d94414842309c1075614984cd173e143410f418b83a6020419f83af06fa55ac0f1411b81020c5408d832d1a3e2d920c4cb7903aa342a08dc31502ae0204196811b04fa2d4a08dc32d01020c540ab831b16490436040811b0316043426981f6821b020450b80fd02360624266810d0c6e00cc0f881fc84ff0f643074169801205a205cc5b90035003600680b882fb00340be4047801a011a0d8c00d0361038600680e084df003413741e5801a079213ec00d08810276006809c84ef00342fe4275801a1b62130c00d1449013e006804e84bb003423b4259801a0d8212bc00d06a906be00681ae8493003421b4233801a109a117c00d085d080600682ae83db003433841e1801a0b6a0ddc00d0e6106b60068338832700341c8416f801a05ba0b9c00d06c9059e006883e82bf0034186415b801a0c020aac00d2961054e00682f0828b00341744143801a0b3a09ec00d054d04c60068ae8825f00345074119801a2bca08ac00d14c5041e0068a5c8207003458340e5801a0782071c00d16c1036e0068b5a819f003452840cd801a286a062c00d163502ee0068152816f00340a240b3801a2c52055c00d159502960068a36814700345a7409f801a299204ac00d174d01fe0068b9c80db00345bb4067801a2c7201bc00d175d005e0068b0e801301ac03f808300123b0c0418ef305c63abc02584a527420c2a004c07f0106005c2af841b012a00dc004822d1bbe1d043a487470e861bec38d87f10dfe01f4033806d07de43ac878864b0c0611fc29885b908a9019e1f790e88013106c03f8009013e0fd40368e5e801300241fa83ef1cb9002604180170abe16d40048066813f0fd4730409580fe106c04f9001012a0fbc7fe409f80da3ffa04ac083002e002480440179dde401400b94e70e821ef403f835f093201b487f910d05c611fc7bf8483009612949d090b680ff020c03f83ef1dce16d419883f51c1e09240aa8ec280ff108c88283ef00fe192c1fa8200810701ec041405f85c6017a041c3f50cb62e140e0840c80ff3bcc211910880f70004009826680f30f8c0b2406b88e2006a02fc87504ce017c8738471003610840008ef280bf099c43a900908e22e4402f8067a21a016c1fa827e80c30d7400cc2fb003100fe00680e5147500e60068a610b72) (q (ReplayFast.packedGroup 6 0x72c033818d010a023c0b188290f1e13fc3f180290b3e005c420883d162500a60478067031a0214006801d009a18e41a18cdd0cba0244001920300520f4c0968466811f021c00b8067031a0a7419681a51425013600b808702020134047850f06f237d2047c067031a013408084d3142501365068101002e021c033818d001a007419681270992058c3c587890ede200458c8b0506f2189417391bd05462c340df806b009a0a9456440878442073c033818d048a005c01393eb0f1e1f8c47d406780ce08a4043406780ce04041b88471002e023c6fa84ff0a1e134c2778a12811f019c08084d3004d019e033808f012b0e04042408f80ce021e3238371002e0e7c0068b19028a088446388c30b72072c0538fe90d62172c2e680df0469019e238851d09dd005e00b808100cd005e09780b3002e134c080401786f20054006801d002e02ac1a1865a802f005433e8085070204bc05b81cb064220443c787e3099a040c9ac940f09fe052c00b408580ee01ac0428aed06e6021403b820115da019c122802b26221e3c3f18a1302c2134c08087a5034e2c4a042c06b0cca01dc04280b7047e00dc1ba8384810b01dc0e6808502620f743f3879127d604ba042c1cd00d6199403b80852a5a0e12042c375053a0d4a026c3432ad500ae015804c80ff008c506407780ee01fc0408b1880ff01fc011c0230102013203fc00d0c3a007203bc67d001a00740e9807f1a3e502403b407f83a6003400e9409002901de006801d067e3262035c64100d62b74006801d0cae06c4568808515ad01ae56b806b15a206c40d2406b95ae2804006801d099a09c456a404d802a2c7a015c0150129008e00a808101290056082800d003a073400a80c50046284468f8d01070e0c5419f86b9159a134c08080f51622503c3ef87db0eea1df43da88a515b622b4151925f276e1834584951315e9008e00a8143034a2baa00ac01500d6008a00ac02305e61f7c3ed8817005617bc36d800d003a135c26886490492040400a8a010ece0df491092030d7211141e98011010e119a015c00d003a135c1248d1f062a0cfc329862d13fd008e26b812e801b08340068059009a008c087802b00ce023c58c8a130dca055c1c38315068213345678b0b0266134c08080f51626140c228923311ce048c05680c902a257e457b402b805604bc2dc8471041a016400d402b841a01640118471009a01dc05c81c5001a016405983dd0fbe1f840ab83870e7248b418a817d249213340d181190206053cafc812305f1008e106802b00fe284402c802280ff11c401580c5041a0612026c027044200dc01581b5041a00340878245044202dc02c85b911b623ec288804d0d661ac43ef83850eea20541298133064a01fa015c02b041a028c01384d702ed028e10680590056028c33b801b0b720204047402b8c8e083405d80a50b1e1d9cacd802b0696014a05dc0a50b1e083402c80bb09ae009c1158a0481772834110862115e100ae1068125067a0c9c01540a5825e135c05940a3816e01dc097408f848a01dc5094037839a0724013400d807e00741958037016600fc02c8591001900de02c8471003616e4040803f00b2023c00e8037066e284a01bcb1908e2006c4148423006d025626b8a12811f016405b8471003616e40408244803b29d44f389770202026c047838702ae279c07a801c811f0164238801b007e023c0f2401d88e2079402c801d007e006c047c0850b7229ea042c471031a070c277401d94e60a040e2801d14d602140878a7a810b199c07e81e4803b29cc14081c5010a29ec331940f0a0a1f7c3ba808514f61bcc14081e5038a01641be83b117620c54534813311b616e41c286b3003a01fe16482f680db11c4619801306b9015616c9186808f47c402291d2808307ac5c3400d84de079401f800d0326009c023816f066e08a442080ba801b01540f2803f052e003402081bb00da066c420809e80db00fc1a693ad01020b54414400d807e079414b80550dd2073c26b833700ee10ec029878f0fc601b41a693ad01020034297406d807e079414b833700ee08a4414884101a6140c0368129012901560f2803f02aa022c1148041099a0cdc420807e808308a4a7c809e807f00fc06d811d01b600fc04080e301a900fe040813d16a600fc06d80e5039a059c02a808b01ee03ac01983dd0fc248b402080a500ee133491980f31696028c48580ad0162023c06080c70b72060457183f90281029602a808b010204f45a984710172029209ec055037200ca094c63703e100fe02a808b0102036c07281cd02ce03dc09483dd0a2204f4052803f11b649d43588a03259e33bc510413d81b60394094851101ee0154045808108e214640b39233015a05a2094c0e5010203dc5a98a3b19ea4eb403b834700a5039604080e4823b09bc26980a4811f503c3ed87cf0cc6105421085c5263e28a404784850d3d03f61bb838481cb03f407280e3827a015206dc05504522d7c09e80da80ab038c07b80550b1e04740948175004e05cc516815d0e2105d607b80e300aa047426b8129825228d43108b3c823b015407b811d02522f2451a8077099e014c5a6959b0699047602a84d700aa038c07b858f004e057408e864482bb14440408a3a823b00fc118959b069a066a02ac0e901c603dc0b7811d147201dc02a8b5716ba) (ReplayFast.packedGroup 6 0x7c1f78f2b0836472a018c56500b5001623880270062012c011823d00560012018c01d00461532015c47104ca09e428081de800b0834238802b1bbe1d0c37f87490e361d0437d8031003a001401185650c9601f40a1853107ca17c4103402b9bbe1d0c37f87490e361d0437d8031003a159403e877e804f11c4000801d004e130c15082cd000e3ac2014c01d004638ba012c01d05be009200ec02b004600f4015803700520074041801980b24d4c00c8016803b0074015c0370046090411e95b5008600fc015404382da00dc01182412b6a08f401fc3ad07560dec0ca4037806e00fc0218346803b007400b4037806e008c120804f0057004c014802303d60224046814d00560b8c2df83ef2319013e01b816c8077099c2f89096806f008c120803b000200da01dc0290046090411e82fb0096044c21580511a4e0b1a01bc0290046090411e87d905f611c405a826506ba09e4159811701fe12ac0db4029806e00a401d804f004607ac46c82668077005401b84710052083401d804f802609da01dcd31004600ec0f583a303ce02240a688f10e9101362f881e48053013c014804d278a060c0504051a43e152c9e2820b0b5a018a027c04f009a11c400080b4809f00a4026921f004609042a5820500b202a2026c0290226013c17e804d06260c5c04c404d805211c402680590306061c0b4404f807e01360148187009a044c03686130131013601481790046091c238823919ba0c1c1ef85c90815010e17d8016806f00dc01fc023007b070400a403780460902014c037000200a201bc029006e0344106803f044a007401e403f88e2006c02f8bf6807b008c090820f060607e201bc02908e234c401b8d0307fa1d2438d8225023600f43ec84ad105a09bc19d85f1252a24e201ec0371a060894011823d002900de0118e2d05c63a5a014c0290046034410c822510e900a620082232239008e0148037007a008c00982bc807b1a2c0148043274211e46ab83f5005200dc009802300de04241688054806f11c401182688053008c34581eb07ea0e8c6618d56804f0b8c165402387ea1a2c0118043004e355c23c818703dd009e2388027004600dc01e8d31148600fc000868b00522ffc02682cd1e46470c9a185f111c90136002864b225100fe276816a805300a41668f2323860f0c849403d8036004c01ccbed08420c2a01bc02700de06440294023804e1a2c011402788e2009c02193a10306061c1ad8264804f1a2c0688027000200f2013c02708e200da013c03908e21a2c037805305ae3f0475b856b26861d0c37f8fbf004e336a01cc68b00de00e402193a108f2355c87382d900a6290c009906d0e9e086c772403988e2006c2b5868b01f6079c3a4879b006500de1ae825d00f214ec11b801c806703ec68191e9079d00a68948ef7078641f2013c6511f7d008e16e8d57019500762388060802f087c00ac017002a026c50b801c802f007450b801d070e008c0408015052607745538027002e2a1c0148d1f00424bbc35d80d906ee182c015c0d7011100a626794a7155d009e442801c802f11c49a98059002d008e040801d157e005450b809a803b005401f81c70102079402e801d035e2afc52a813b0645007601f832d105253a412b4015803a00540f289f7006e4d4c04089eb13fa199407e401d804e008c1b8818d0039009e0b9803f13ee0174039402382e600fc4fb805d261900760b9803f078e009c0e589fd03ca013c02e8322802f06bc00d40158102005402c81e513ee00dc00685d111b627f200ac00d0102009c0638471002a041c04f8017070e098c68f839f053e045426885e5067e132c13080cf04a2340445686b924be111400884be802f009c083803707ba1f84916847100120a1407980ad006601bc0864015804e031c23885d1052a006c01c85b9006e187468f838714ce098c2688243149609cc07a876505aa1f8c12c400d8052003400a838d005500561148029012a0036014800d003a008c00a829f02da00a401180171406005c11f81cd0cfa021400a800d003a013431c834319ba02441f3404d809a2b9400b823f0262503c3ed87b5002a134c080867d010a183456f84cd2aaa2b8cad583e329f61be2026c4d3020219f404285190b3d008e00b802301022bb2011c00d003a0a7c0118029809a00a4080801715ce003400e829f13a1013600b8ae706f601da014c01715ce01dc059800d003a0dec506829f00d600a419f8ac9009a4a9c58c861f115a03d41518b0d0b725334331850b0179013600b81d315cd00a600b8d1f15cd005e00b839f0052008c0a2401780520134011801700d60884196882f0f1e1ca43c58775038e01c405880af00ce01d4564805100fd01d6014804d0046088400b832d0222021c578406780520de40334071805201340118221002e0cb40888af1073e20bc3c787290f1603bc078807500e2030c043834900fe066c172408780520134011806b2b3655da03fc39f0052013401188c700d6205c3ba832d001a0d24564819b0c5a04d41b48b1903b6194a035c023162d019e040802b1631013603f802980ce06340148b19009a00a400b8087053a072c1bc93190f12200446f8b0c809b00a4006801d009a021c0e58067031a11c400b8519141a2c640a5832d06f216e4582915506862b242cf813900d500a600b8087053a)))) (q (q (ReplayFast.packedGroup 5 0x140f4833304820154037865105fe00b406385d102ca154c1fa87291472011c21080ec8023000c18a80050666009c90d40058476005a001c471000600141a783490062023c04280270a8a0262002c471000a0f5c0008471000a0044012c1870049004600283490062165c92580e0800b00c401b801108e2098c1a78349000a290c04b8d9701c10016163808702f601b402f800502920222008c4710e0e11a402b83d104c6004401140398196001c21084c2806f00c41a48381006e290c1ac80e0806f01f4043401d812609ba008c3d30022007424f80e100fa012c21e401180ee078c0258010806300f41a78349001211c400d80471a6200c40098033884200da018c055041a0bac0ec838b007208f432587810fe61fec91b879b042200cc1f88a148007014c001803d008a01444368241009900ae1f780310e3200e2006c02b001901661358058813309340064005800a53f202bc00500ad0256002838e812700141dd409184d606c2047c26b04e9022600284b8810f0d5c0064085a992003203fc005086101f6135824880f309ac117407784d6080203acb99001901ce12a800c80e309ac1f2406d800a221a035c00520a5019e1358bce80cb282c006406384d6057a030c26b02b5017e135815280bb09ac0a2405b81b2003202ac005200901460029026809f09e4006404b849e0032023c0051ff501160029028808700147a5403f800a38d201ec0051fed00e60029008806f00147614031800a3ff2014c0dd0019009e0f9800c804b0014032841e8047001412f9062803f00140a48f59065e3d5200ec0050d0a0562008c4170889001e44e8005800a0054003801d004608941138408800f001c00e80230d4a08b400f4007802a00160118241000a001c012808c800f00042388007000a083469880231b72079c3a4879b003a10240088027268e10847a14027803a44a416691c2800f00042388005000e004600e8428800f00440c38005003a0c6400382cd08463d0a003c01d000e3bea00fc01d112100460008471000a007c2b5801d005215dc00880e70d2a0d7a00fc01d2969004600e869c800b00140088471003e04ac1344011800a00040b840058022004c002801f803a207a008c16d000b00040138471000a007c0088023047a00ac26c401f803a00e400d40058002009c2cb804b004608f42b28471041a007400282cd003e39a47068773027e3a84a3685f102161d043a1826500561dac37f841b1d3e1fd41a882a905d6515c6b583b8803f009c2b28005059a01142cb804b004608f4238820d04ca00ac0188037030e007a01bc023047a1594238804728ae0f949258092803f) (ReplayFast.packedGroup 4 0x43838d01142e1ae422280570106008c02085f102a9001623880030012001413483ad07560dec07c833f0031001617783f50009000e001865b0016001c0098471004a09da005c0030cb600340058007000611c404a955504de018404080651652003c000803b0119003e0058007012a0034238826f01020184001955500ca2ca42ba808b06860c5412e82770072208c18282b5128a152c04e829d001e4cea006c00700f60032005c0030016001c238808b068612b45be800124be00e2005c0070015003602384710066006a005c04308e212b40a3826700020d7490240078006196c0018007001211c41fa801301160d0c18a800b04d208f4006801100c5001e003865b0005004602f813306e202041c08077012203a402e8511054a1994a6f9358800f0fd4238800704d2015c00180cd047a00440418023008210b42f887d90039004600180cd08e2001c134804900ae002411e847104d2098c10680030c8e01fc1618041085a1f64255817f00e601c400f805e800f0fd40008003019a08340088007068611c4002835d036d004601f8055008600bc0a4802a800f0fd40048003019a08f4238800104ca0d0c1c080050fb2019cae283050956013c43580fe800b31bc2619453000e04dc1f78c848007000c008807908e2006c0018011062a)) (q (ReplayFast.packedGroup 2 0x16c2388263009602040b6842d017e0f9c03a8311042e063c014927d1c0d00060048003000e001419f800116f900262388015043e001c010800500060fdc974858b0002098c383846703a6047a003c471000a000c134837b04ca001c521853b00d5001e238800504ca0fdca26806a800b11c400183d3000a) (q (ReplayFast.packedGroup 1 0x52000c003000a0e1c0008a17000e016419f81d325ae340435c816d085a02fc92f83e100d1001e1c38266800b00040018a171a021aec35b81d3070e) (ReplayFast.packedGroup 0 0x31a3e000c0008471070e0f5a000c001006a000412080010a2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32837 : (runProg 6 (evenMask 217) (s32837,get4 s32837 0) p32837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h44 h76 h78 h82 h86 h88 h90 h100 h102 h104 h108 h112 h116 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32837 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R (R Z7209 u82 82) u88 88),(R u1 Z3 1)⟩,⟨Z961,(R Z4954 u76 76),Z961,Z961⟩,⟨Z1897,Z6032,Z1897,Z1897⟩,⟨Z2912,(R (R Z6706 u116 116) u122 122),Z2912,Z2912⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z4108 u76 76) u112 112),(R Z7331 u122 122),(R u100 Z174 100)⟩,⟨(R Z1176 u88 88),Z5245,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2140 44),(R Z6160 u116 116),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3185,(R Z6826 u116 116),Z3185,Z3185⟩⟩,⟨⟨(R Z400 u88 88),Z4510,(R Z7555 u88 88),(R Z400 u88 88)⟩,⟨Z1375,Z5492,Z1375,Z1375⟩,⟨Z2349,Z6314,Z2349,Z2349⟩,⟨Z3323,Z6974,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z713 78),(R Z4750 u76 76),Z7691,(R u78 Z713 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5842,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u49 Z2610 49),(R Z6531 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3593,(R Z7093 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R Z7228 u82 82),(R u65 Z29 65)⟩,⟨Z980,(R Z4991 u76 76),Z980,Z980⟩,⟨(R u38 Z1943 38),Z6068,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u26 Z2981 26),(R Z6731 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4238 u112 112),(R Z7422 u122 122),(R u65 Z232 65)⟩,⟨(R Z1205 u22 22),Z5291,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2169,(R Z6187 u82 82),Z2169,Z2169⟩,⟨(R Z3225 u122 122),(R Z6873 u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z455,Z4548,Z7588,Z455⟩,⟨Z1400,Z5605,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6364 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3378,Z6999,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z734 15),Z4810,(R Z7732 u122 122),(R u15 Z734 15)⟩,⟨Z1627,(R Z5863 u112 112),Z1627,Z1627⟩,⟨(R u49 Z2719 49),Z6563,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,Z7114,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3998,(R (R Z7254 u82 82) u116 116),(R u65 Z62 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z5034 u76 76),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2029,(R Z6102 u82 82),Z2029,Z2029⟩,⟨(R u127 Z3062 127),(R Z6756 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z300,Z4350,(R Z7503 u88 88),Z300⟩,⟨(R u26 Z1291 26),Z5310,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2240 u108 108),(R Z6219 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3253 127),(R Z6901 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4676,(R Z7620 u116 116),(R u79 Z556 79)⟩,⟨Z1427,Z5732,Z1427,Z1427⟩,⟨(R u113 Z2526 113),(R (R Z6400 u88 88) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3488,(R Z7034 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z755 79),Z4883,(R Z7766 u116 116),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5968,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u86 Z2792 86),Z6596,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3703,Z7135,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4046,(R (R (R Z7291 u82 82) u116 116) u122 122),(R u65 Z118 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z5053 u76 76) u112 112),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2115,Z6131,Z2115,Z2115⟩,⟨Z3124,(R Z6800 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z353,(R Z4454 u112 112),(R Z7527 u88 88),Z353⟩,⟨(R u26 Z1307 26),Z5457,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2300,Z6252,Z2300,Z2300⟩,⟨(R u63 Z3270 63),(R Z6946 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4722,(R Z7649 u116 116),(R u79 Z656 79)⟩,⟨Z1480,Z5750,Z1480,Z1480⟩,⟨(R u49 Z2543 49),Z6455,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3536,(R Z7054 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4901,(R (R Z7816 u116 116) u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1789 u36 36),Z6006,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2847 127),(R Z6663 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3761,(R Z7176 u82 82),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3831,(R (R (R Z7214 u82 82) u88 88) u122 122),(R u1 Z15 1)⟩,⟨Z967,(R Z4960 u76 76),Z967,Z967⟩,⟨(R Z1919 u102 102),Z6040,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2935,(R Z6711 u122 122),Z2935,Z2935⟩⟩,⟨⟨(R u100 Z186 100),(R Z4120 u76 76),Z7341,(R u100 Z186 100)⟩,⟨Z1181,Z5255,Z1181,Z1181⟩,⟨Z2146,(R Z6168 u122 122),Z2146,Z2146⟩,⟨Z3197,Z6830,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z424 1),Z4528,(R (R Z7563 u88 88) u122 122),(R u1 Z424 1)⟩,⟨Z1382,Z5497,Z1382,Z1382⟩,⟨Z2354,Z6328,Z2354,Z2354⟩,⟨Z3327,(R Z6981 u122 122),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z717 78),Z4777,Z7697,(R u78 Z717 78)⟩,⟨(R u86 Z1541 86),Z5850,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2635 113),Z6536,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,Z7097,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R Z7236 u82 82),(R u65 Z34 65)⟩,⟨Z984,(R Z5000 u76 76),Z984,Z984⟩,⟨(R (R u38 Z1948 38) u40 40),Z6080,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z3018,Z6736,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z239 65),Z4244,(R Z7489 u88 88),(R u65 Z239 65)⟩,⟨Z1261,Z5295,Z1261,Z1261⟩,⟨(R Z2184 u108 108),(R Z6195 u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3229 u122 122),(R (R Z6882 u116 116) u122 122),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R Z481 u14 14),Z4628,(R Z7594 u116 116),(R Z481 u14 14)⟩,⟨Z1404,Z5656,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6372 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3397,Z7007,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z742 79),Z4835,Z7742,(R u79 Z742 79)⟩,⟨Z1631,(R Z5869 u112 112),Z1631,Z1631⟩,⟨(R u113 Z2733 113),(R Z6568 u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3661,Z7118,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4018,(R (R Z7262 u82 82) u116 116),(R u65 Z68 65)⟩,⟨(R Z1048 u22 22),(R Z5040 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6108,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u44 Z3079 44),(R Z6762 u82 82),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4356 u112 112),(R (R Z7509 u88 88) u116 116),(R u15 Z309 15)⟩,⟨(R u26 Z1295 26),(R Z5439 u112 112),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u44 Z2246 44),(R (R Z6224 u82 82) u116 116),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3257 127),(R Z6906 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4686,(R Z7630 u116 116),(R u44 Z580 44)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5737,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2530 113),Z6409,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3495,(R Z7038 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z765 15),Z4887,Z7774,(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5976 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2806,Z6606,Z2806,Z2806⟩,⟨Z3726,(R Z7149 u116 116),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4064 u76 76),(R Z7308 u88 88),(R u65 Z129 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z5209,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2122,Z6136,Z2122,Z2122⟩,⟨(R u127 Z3151 127),(R (R Z6805 u88 88) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z367,Z4462,(R Z7531 u88 88),Z367⟩,⟨(R u26 Z1314 26),Z5461,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2326,Z6272,Z2326,Z2326⟩,⟨(R u63 Z3274 63),(R Z6951 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4734 u76 76),Z7663,(R u79 Z660 79)⟩,⟨Z1495,(R Z5824 u112 112),Z1495,Z1495⟩,⟨(R u49 Z2547 49),Z6470,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3547,(R Z7067 u122 122),Z3547,Z3547⟩⟩,⟨⟨Z917,(R Z4924 u76 76),(R Z7842 u122 122),Z917⟩,⟨(R u100 Z1799 100),Z6015,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2855,(R Z6671 u122 122),Z2855,Z2855⟩,⟨Z3765,(R (R Z7185 u82 82) u116 116),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R Z7218 u82 82),(R u65 Z21 65)⟩,⟨Z972,(R Z4964 u76 76),Z972,Z972⟩,⟨(R u38 Z1929 38),Z6054,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2956 113),Z6718,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4206,(R Z7359 u116 116),(R u1 Z200 1)⟩,⟨Z1190,Z5262,Z1190,Z1190⟩,⟨(R u44 Z2150 44),(R Z6174 u82 82),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3201,(R Z6838 u122 122),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z437 65),Z4534,Z7567,(R u65 Z437 65)⟩,⟨Z1392,Z5501,Z1392,Z1392⟩,⟨(R u38 Z2362 38),(R Z6348 u122 122),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3345,Z6988,Z3345,Z3345⟩⟩,⟨⟨(R u78 Z721 78),Z4782,Z7708,(R u78 Z721 78)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5855,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2668 u36 36),Z6547,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3619,(R Z7104 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R Z7240 u82 82),(R u1 Z38 1)⟩,⟨Z988,(R Z5006 u76 76),Z988,Z988⟩,⟨(R Z2001 u40 40),(R Z6091 u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3037 63),(R Z6747 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u38 Z260 38),Z4318,(R Z7493 u88 88),(R u38 Z260 38)⟩,⟨Z1280,Z5300,Z1280,Z1280⟩,⟨Z2189,(R Z6200 u82 82),Z2189,Z2189⟩,⟨(R u63 Z3238 63),Z6888,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z512,Z4646,Z7599,Z512⟩,⟨(R u26 Z1408 26),Z5661,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2509 49),(R Z6388 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3413,(R Z7013 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z746 79),Z4852,(R Z7747 u122 122),(R u79 Z746 79)⟩,⟨(R Z1654 u88 88),Z5954,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2744 113),Z6579,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3672,Z7124,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4028,(R (R Z7269 u82 82) u116 116),(R u1 Z90 1)⟩,⟨(R u86 Z1057 86),(R Z5044 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2099,(R Z6116 u88 88),Z2099,Z2099⟩,⟨(R u44 Z3091 44),Z6768,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z334 79),Z4364,(R Z7513 u88 88),(R u79 Z334 79)⟩,⟨(R u26 Z1299 26),Z5443,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u44 Z2254 44),(R (R Z6230 u82 82) u122 122),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3261 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z618,Z4704,Z7635,Z618⟩,⟨Z1447,Z5741,Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z6416,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3501,(R Z7042 u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4892,(R (R Z7795 u116 116) u122 122),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u100 Z1752 100),Z5990,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u63 Z2815 63),(R Z6620 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3735,(R Z7162 u122 122),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z146,(R Z4078 u76 76),(R Z7312 u88 88),Z146⟩,⟨Z1142,Z5216,Z1142,Z1142⟩,⟨Z2131,Z6146,Z2131,Z2131⟩,⟨(R u127 Z3162 127),Z6810,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z377 u40 40),Z4470,(R (R Z7538 u88 88) u122 122),(R Z377 u40 40)⟩,⟨Z1357,(R Z5484 u112 112),Z1357,Z1357⟩,⟨Z2338,(R Z6290 u122 122),Z2338,Z2338⟩,⟨(R u127 Z3295 127),(R Z6957 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u78 Z705 78),(R Z4740 u76 76),(R Z7677 u122 122),(R u78 Z705 78)⟩,⟨Z1500,(R Z5832 u112 112),Z1500,Z1500⟩,⟨(R u49 Z2551 49),(R Z6484 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3572,(R Z7082 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z941,(R Z4930 u76 76),(R (R Z7852 u116 116) u122 122),Z941⟩,⟨(R u100 Z1848 100),(R Z6020 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2872,(R Z6692 u116 116),Z2872,Z2872⟩,⟨Z3774,(R Z7191 u82 82),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R (R Z7224 u82 82) u116 116),(R u65 Z25 65)⟩,⟨Z976,(R (R Z4987 u76 76) u112 112),Z976,Z976⟩,⟨(R u38 Z1933 38),Z6063,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u26 Z2972 26),Z6723,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u65 Z221 65),Z4212,(R Z7400 u88 88),(R u65 Z221 65)⟩,⟨Z1200,Z5266,Z1200,Z1200⟩,⟨Z2154,(R (R Z6180 u82 82) u88 88),Z2154,Z2154⟩,⟨Z3217,(R Z6855 u122 122),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z447 65),(R Z4540 u112 112),Z7580,(R u65 Z447 65)⟩,⟨(R u26 Z1396 26),(R Z5505 u112 112),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u78 Z2381 78),(R Z6358 u88 88),(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3355,Z6993,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z727 15),Z4802,Z7728,(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5859 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2673 u36 36),(R Z6558 u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3637,Z7108,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3976 u76 76),(R Z7246 u82 82),(R u1 Z42 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5010 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 Z2007 104),Z6096,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3051 127),(R Z6752 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u86 (R u78 Z281 78) 86),Z4342,(R Z7499 u88 88),(R u86 (R u78 Z281 78) 86)⟩,⟨(R Z1286 u90 90),Z5306,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2230,(R Z6210 u82 82),Z2230,Z2230⟩,⟨(R u127 Z3249 127),Z6893,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4660 u112 112),(R Z7604 u122 122),(R u15 Z531 15)⟩,⟨Z1412,(R Z5704 u112 112),Z1412,Z1412⟩,⟨(R u49 Z2516 49),(R Z6394 u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3434,(R Z7026 u122 122),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z750 79),Z4857,(R Z7758 u122 122),(R u79 Z750 79)⟩,⟨Z1659,Z5959,Z1659,Z1659⟩,⟨(R u38 Z2767 38),(R Z6590 u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3684,Z7129,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z113,Z4038,(R (R Z7287 u82 82) u116 116),Z113⟩,⟨(R u86 Z1110 86),(R Z5049 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2108,Z6120,Z2108,Z2108⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6794 u88 88),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z343 79),Z4426,(R Z7520 u88 88),(R u79 Z343 79)⟩,⟨(R u26 Z1303 26),Z5451,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6240 u88 88),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3266 63),Z6919,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4714 u112 112),Z7643,(R u79 (R u78 Z645 78) 79)⟩,⟨Z1470,Z5746,Z1470,Z1470⟩,⟨(R u113 Z2538 113),(R Z6440 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3519,(R Z7047 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4897,(R Z7807 u122 122),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,Z5995,Z1765,Z1765⟩,⟨(R u127 Z2837 127),(R Z6627 u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3756,(R (R Z7171 u116 116) u122 122),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4098 u76 76),(R (R Z7319 u88 88) u122 122),(R Z164 u36 36)⟩,⟨Z1167,Z5220,Z1167,Z1167⟩,⟨Z2136,Z6155,Z2136,Z2136⟩,⟨(R u127 Z3166 127),Z6816,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4500 u112 112),(R Z7544 u88 88),(R u104 Z386 104)⟩,⟨Z1366,Z5488,Z1366,Z1366⟩,⟨Z2344,Z6302,Z2344,Z2344⟩,⟨Z3317,Z6967,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z709 78),(R Z4746 u76 76),(R Z7685 u116 116),(R u78 Z709 78)⟩,⟨(R u26 Z1513 26),Z5837,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2595 49),Z6519,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3578,(R Z7086 u88 88),Z3578,Z3578⟩⟩,⟨⟨Z951,(R Z4934 u76 76),Z951,Z951⟩,⟨Z1871,(R Z6026 u122 122),Z1871,Z1871⟩,⟨(R Z2885 u40 40),(R Z6699 u122 122),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3797,(R (R Z7204 u82 82) u88 88),Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R (R Z7211 u82 82) u88 88),(R u1 Z5 1)⟩,⟨Z964,(R Z4955 u76 76),Z964,Z964⟩,⟨Z1911,(R Z6034 u82 82),Z1911,Z1911⟩,⟨(R u49 Z2920 49),(R (R Z6707 u116 116) u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u100 Z177 100),(R Z4110 u76 76),Z7333,(R u100 Z177 100)⟩,⟨(R Z1177 u88 88),Z5246,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2142,Z6163,Z2142,Z2142⟩,⟨Z3194,Z6827,Z3194,Z3194⟩⟩,⟨⟨Z406,Z4512,(R (R Z7556 u88 88) u122 122),Z406⟩,⟨Z1376,Z5493,Z1376,Z1376⟩,⟨(R u38 Z2350 38),Z6316,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3324,Z6978,Z3324,Z3324⟩⟩,⟨⟨(R u78 Z714 78),Z4769,Z7693,(R u78 Z714 78)⟩,⟨(R u86 Z1535 86),(R Z5847 u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2632 113),(R Z6532 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3596,(R (R Z7094 u88 88) u122 122),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R Z7229 u82 82),(R u65 Z30 65)⟩,⟨Z981,(R Z4995 u76 76),Z981,Z981⟩,⟨(R u38 Z1944 38),Z6070,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u26 Z2983 26),Z6732,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4239 u112 112),Z7424,(R u65 Z233 65)⟩,⟨Z1235,Z5292,Z1235,Z1235⟩,⟨Z2171,(R Z6190 u82 82),Z2171,Z2171⟩,⟨(R Z3226 u122 122),(R Z6878 u116 116),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z459,Z4550,Z7589,Z459⟩,⟨Z1401,Z5606,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6366 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3380,(R Z7000 u122 122),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z735 15),Z4811,Z7733,(R u15 Z735 15)⟩,⟨Z1628,(R Z5864 u112 112),Z1628,Z1628⟩,⟨(R u113 Z2727 113),Z6564,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3647,(R Z7115 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4002,(R Z7255 u82 82),(R u65 Z63 65)⟩,⟨Z1023,(R Z5036 u76 76),Z1023,Z1023⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6103 u82 82),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z3063 127),(R Z6758 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4353 u112 112),(R Z7504 u88 88),(R u15 Z302 15)⟩,⟨(R u26 Z1292 26),Z5311,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2241,(R Z6220 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3254 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4678 u112 112),(R Z7622 u122 122),(R u79 Z557 79)⟩,⟨Z1429,(R Z5734 u112 112),Z1429,Z1429⟩,⟨(R u113 Z2527 113),Z6402,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3489,(R (R Z7035 u116 116) u122 122),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z757 79),Z4884,(R (R Z7767 u116 116) u122 122),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5970,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u86 Z2794 86),(R Z6598 u122 122),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3704,(R Z7136 u122 122),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4054 u76 76),(R (R Z7292 u82 82) u122 122),(R u65 Z126 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5054 u76 76),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2116,Z6132,Z2116,Z2116⟩,⟨(R u63 Z3127 63),(R Z6802 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z354,(R Z4456 u112 112),(R (R Z7528 u88 88) u116 116),Z354⟩,⟨(R u26 Z1308 26),Z5458,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2316,Z6256,Z2316,Z2316⟩,⟨(R u63 Z3271 63),(R Z6947 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4724,Z7650,(R u79 Z657 79)⟩,⟨Z1482,Z5751,Z1482,Z1482⟩,⟨(R u49 Z2544 49),Z6458,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3540,Z7056,Z3540,Z3540⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4902,(R Z7817 u122 122),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1796 100),Z6007,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2849 127),(R Z6664 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3762,(R Z7177 u82 82),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R Z7215 u82 82),(R u1 Z18 1)⟩,⟨Z969,(R Z4961 u76 76),Z969,Z969⟩,⟨(R Z1920 u102 102),(R Z6046 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2952 113),(R Z6712 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z188 u76 76),Z4194,Z7343,(R Z188 u76 76)⟩,⟨Z1187,Z5256,Z1187,Z1187⟩,⟨(R u44 Z2147 44),(R Z6170 u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3198,Z6835,Z3198,Z3198⟩⟩,⟨⟨(R u1 Z426 1),Z4529,(R (R Z7564 u88 88) u116 116),(R u1 Z426 1)⟩,⟨Z1388,Z5498,Z1388,Z1388⟩,⟨(R u38 Z2356 38),(R Z6340 u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3328,Z6982,Z3328,Z3328⟩⟩,⟨⟨(R u78 Z718 78),Z4778,(R Z7702 u116 116),(R u78 Z718 78)⟩,⟨(R u78 Z1542 78),Z5851,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u113 Z2636 113),Z6538,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,Z7098,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3881,(R (R Z7237 u82 82) u122 122),Z35⟩,⟨Z985,(R Z5001 u76 76),Z985,Z985⟩,⟨Z1977,Z6087,Z1977,Z1977⟩,⟨(R u63 Z3024 63),Z6737,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z244,Z4246,(R Z7490 u88 88),Z244⟩,⟨Z1273,Z5296,Z1273,Z1273⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6196 u82 82),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u63 Z3232 63),(R Z6883 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4634 u112 112),Z7595,(R u78 Z492 78)⟩,⟨(R u26 Z1405 26),Z5658,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6378 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3399,(R Z7008 u122 122),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z743 79),Z4836,Z7744,(R u79 Z743 79)⟩,⟨Z1644,(R Z5870 u112 112),Z1644,Z1644⟩,⟨(R u113 Z2738 113),Z6571,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3663,Z7119,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4022,(R Z7263 u82 82),(R u65 Z70 65)⟩,⟨(R u86 Z1051 86),(R Z5041 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6110,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u44 Z3085 44),(R (R Z6763 u82 82) u122 122),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z320 15),Z4358,(R Z7510 u88 88),(R u15 Z320 15)⟩,⟨(R u26 Z1296 26),Z5440,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u44 Z2248 44),(R Z6226 u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3258 127),(R Z6907 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4688,(R (R Z7631 u116 116) u122 122),(R u44 Z581 44)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5738,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2531 113),Z6410,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3496,(R (R Z7039 u82 82) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z766 15),Z4888,(R Z7775 u122 122),(R u15 Z766 15)⟩,⟨Z1712,Z5978,Z1712,Z1712⟩,⟨(R u63 Z2808 63),Z6608,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3729,Z7150,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4070 u76 76),(R Z7309 u88 88),(R u65 Z130 65)⟩,⟨Z1129,Z5210,Z1129,Z1129⟩,⟨Z2125,Z6138,Z2125,Z2125⟩,⟨(R u127 Z3152 127),Z6807,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z370,Z4464,(R Z7533 u88 88),Z370⟩,⟨Z1341,Z5462,Z1341,Z1341⟩,⟨Z2327,Z6280,Z2327,Z2327⟩,⟨(R u127 Z3291 127),(R Z6953 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4736 u76 76),(R Z7664 u116 116),(R u78 Z702 78)⟩,⟨Z1496,Z5826,Z1496,Z1496⟩,⟨(R u49 Z2548 49),Z6478,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3553,Z7069,Z3553,Z3553⟩⟩,⟨⟨Z922,(R Z4925 u76 76),(R Z7849 u116 116),Z922⟩,⟨(R u100 Z1800 100),Z6016,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2859,(R Z6672 u122 122),Z2859,Z2859⟩,⟨Z3767,(R (R Z7187 u82 82) u122 122),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R Z7219 u82 82),(R u65 Z22 65)⟩,⟨Z973,(R Z4965 u76 76),Z973,Z973⟩,⟨(R u38 Z1930 38),Z6055,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2958 113),Z6719,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4209,(R Z7361 u122 122),(R u1 Z201 1)⟩,⟨Z1191,Z5263,Z1191,Z1191⟩,⟨(R u44 Z2151 44),(R Z6176 u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3203,Z6840,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z440 65),Z4536,(R Z7575 u116 116),(R u65 Z440 65)⟩,⟨Z1393,Z5502,Z1393,Z1393⟩,⟨(R u38 Z2365 38),(R Z6350 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3351,(R Z6989 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z722 78),Z4783,(R Z7709 u116 116),(R u78 Z722 78)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5856,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2670 u36 36),Z6548,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3620,Z7105,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R Z7242 u82 82),(R u1 Z39 1)⟩,⟨Z989,(R Z5007 u76 76),Z989,Z989⟩,⟨(R Z2002 u40 40),(R Z6092 u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3045 127),(R Z6748 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4322,(R Z7495 u88 88),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1282 u90 90),Z5301,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2191 44),(R Z6202 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3241 63),Z6889,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4648,Z7601,(R u15 Z518 15)⟩,⟨(R u26 Z1409 26),Z5692,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2510 49),(R (R Z6390 u88 88) u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3417,Z7014,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z747 79),Z4853,Z7755,(R u79 Z747 79)⟩,⟨Z1655,Z5955,Z1655,Z1655⟩,⟨(R u113 Z2745 113),Z6580,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3675,(R Z7125 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4030,(R Z7270 u82 82),(R u1 Z91 1)⟩,⟨(R u86 Z1058 86),(R Z5045 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2104,Z6117,Z2104,Z2104⟩,⟨Z3093,(R Z6776 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z335 79),Z4366,(R Z7516 u88 88),(R u79 Z335 79)⟩,⟨(R u26 Z1300 26),Z5447,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u44 Z2255 44),(R (R Z6231 u82 82) u122 122),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3263 127),(R Z6915 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4708,(R Z7640 u116 116),(R u15 Z630 15)⟩,⟨Z1464,Z5742,Z1464,Z1464⟩,⟨(R u113 Z2535 113),Z6418,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3505,(R Z7043 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z4893,(R Z7796 u122 122),(R u79 (R u78 Z787 78) 79)⟩,⟨(R u100 Z1753 100),Z5991,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u63 Z2820 63),Z6622,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3738,(R Z7167 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z147,(R Z4080 u76 76),(R Z7316 u88 88),Z147⟩,⟨Z1153,Z5217,Z1153,Z1153⟩,⟨Z2133,Z6147,Z2133,Z2133⟩,⟨(R u127 Z3163 127),Z6812,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z378 u40 40),Z4472,(R Z7540 u88 88),(R Z378 u40 40)⟩,⟨Z1362,Z5485,Z1362,Z1362⟩,⟨Z2339,(R Z6292 u122 122),Z2339,Z2339⟩,⟨(R u127 Z3297 127),(R (R Z6958 u88 88) u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u78 Z706 78),(R Z4743 u76 76),(R Z7682 u116 116),(R u78 Z706 78)⟩,⟨(R u26 Z1501 26),(R Z5833 u112 112),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2573 113),(R Z6490 u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3574,(R Z7083 u88 88),Z3574,Z3574⟩⟩,⟨⟨Z948,(R Z4931 u76 76),Z948,Z948⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6022,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z2882 u40 40),Z6695,(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3793,(R (R Z7201 u82 82) u122 122),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R Z7225 u82 82),(R u65 Z26 65)⟩,⟨Z977,(R Z4988 u76 76),Z977,Z977⟩,⟨(R u38 Z1934 38),Z6064,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u26 Z2975 26),(R Z6728 u116 116),(R u26 Z2975 26),(R u26 Z2975 26)⟩⟩,⟨⟨(R u65 Z225 65),Z4230,(R (R Z7410 u88 88) u122 122),(R u65 Z225 65)⟩,⟨Z1201,Z5267,Z1201,Z1201⟩,⟨Z2155,(R Z6182 u82 82),Z2155,Z2155⟩,⟨Z3218,(R Z6860 u116 116),Z3218,Z3218⟩⟩,⟨⟨(R u65 Z449 65),Z4542,Z7584,(R u65 Z449 65)⟩,⟨(R u26 Z1397 26),Z5506,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u78 Z2384 78),(R Z6359 u88 88),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3357,Z6995,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z728 15),Z4806,(R Z7729 u122 122),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5860,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,(R Z6559 u116 116),Z2700,Z2700⟩,⟨Z3639,Z7109,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3982,(R (R Z7247 u82 82) u122 122),(R u1 Z43 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5011 u76 76),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u104 Z2009 104),(R Z6098 u122 122),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3056 127),(R Z6753 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4344,(R (R Z7500 u88 88) u122 122),(R u86 Z285 86)⟩,⟨Z1287,(R Z5307 u112 112),Z1287,Z1287⟩,⟨(R Z2236 u108 108),(R Z6211 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3250 127),(R Z6898 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4664,(R Z7609 u116 116),(R u79 Z550 79)⟩,⟨Z1413,Z5707,Z1413,Z1413⟩,⟨(R u49 Z2518 49),(R Z6396 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3460,(R Z7031 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z751 79),Z4858,(R Z7763 u116 116),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5960,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2775 u22 22),(R Z6591 u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3686,Z7131,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4040,(R Z7288 u82 82),(R u65 Z115 65)⟩,⟨(R u86 Z1111 86),(R Z5050 u76 76),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2110,Z6122,Z2110,Z2110⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z6795 u88 88),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z344 79),Z4428,(R (R Z7521 u88 88) u122 122),(R u79 Z344 79)⟩,⟨(R u26 Z1304 26),Z5452,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6242,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3267 63),Z6920,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4716 u112 112),Z7644,(R u79 (R u78 Z646 78) 79)⟩,⟨Z1471,(R Z5747 u112 112),Z1471,Z1471⟩,⟨(R u113 Z2540 113),Z6442,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3521,(R (R Z7050 u82 82) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4898 u112 112),(R Z7812 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1786 u36 36),Z5996,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2840 127),(R Z6628 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3758,(R Z7172 u122 122),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4100 u76 76),Z7321,(R Z165 u36 36)⟩,⟨Z1168,Z5221,Z1168,Z1168⟩,⟨(R u44 Z2137 44),Z6156,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3175,(R Z6817 u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u104 Z392 104),Z4502,(R (R Z7545 u88 88) u122 122),(R u104 Z392 104)⟩,⟨Z1369,Z5489,Z1369,Z1369⟩,⟨Z2345,Z6310,Z2345,Z2345⟩,⟨Z3318,(R Z6968 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z710 78),(R (R Z4747 u76 76) u112 112),(R (R Z7686 u116 116) u122 122),(R u78 Z710 78)⟩,⟨(R u86 Z1528 86),(R Z5839 u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2597 49),(R Z6524 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3579,(R Z7087 u88 88),Z3579,Z3579⟩⟩,⟨⟨Z952,(R Z4935 u76 76),Z952,Z952⟩,⟨(R u38 Z1873 38),(R Z6027 u122 122),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u104 Z2888 104),(R Z6700 u122 122),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3799,(R (R Z7205 u82 82) u88 88),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R (R (R Z7212 u82 82) u88 88) u116 116),(R u1 Z8 1)⟩,⟨Z965,(R Z4958 u76 76),Z965,Z965⟩,⟨Z1917,(R Z6035 u82 82),Z1917,Z1917⟩,⟨(R u49 Z2921 49),(R (R Z6708 u116 116) u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4114 u76 76),Z7334,(R u100 Z180 100)⟩,⟨(R Z1179 u88 88),Z5247,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2144,Z6164,Z2144,Z2144⟩,⟨Z3195,(R Z6828 u122 122),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z414 1),Z4522,(R (R Z7561 u88 88) u116 116),(R u1 Z414 1)⟩,⟨Z1377,(R Z5495 u112 112),Z1377,Z1377⟩,⟨Z2351,Z6320,Z2351,Z2351⟩,⟨Z3325,(R Z6979 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z715 78),Z4772,(R Z7694 u116 116),(R u78 Z715 78)⟩,⟨(R u78 Z1536 78),(R Z5848 u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u113 Z2633 113),Z6534,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,Z7095,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R Z7234 u82 82),(R u65 Z31 65)⟩,⟨Z982,(R Z4996 u76 76),Z982,Z982⟩,⟨(R (R u38 Z1945 38) u40 40),Z6072,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u26 Z2984 26),(R Z6734 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4240 u112 112),Z7432,(R u65 Z237 65)⟩,⟨(R u26 Z1236 26),Z5293,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2180,(R Z6192 u82 82),Z2180,Z2180⟩,⟨Z3227,(R Z6880 u122 122),Z3227,Z3227⟩⟩,⟨⟨(R u26 Z473 26),Z4552,Z7591,(R u26 Z473 26)⟩,⟨Z1402,Z5607,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6367 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3392,Z7001,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z737 15),Z4812,Z7739,(R u15 Z737 15)⟩,⟨Z1629,Z5866,Z1629,Z1629⟩,⟨(R u113 Z2731 113),(R Z6566 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3649,Z7116,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4006,(R (R Z7256 u82 82) u122 122),(R u65 Z65 65)⟩,⟨Z1037,(R (R Z5038 u76 76) u112 112),Z1037,Z1037⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6104 u82 82),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z3068,(R Z6760 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z305 15),(R Z4354 u112 112),(R Z7506 u88 88),(R u15 Z305 15)⟩,⟨(R u26 Z1293 26),Z5312,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u44 Z2243 44),(R (R Z6222 u82 82) u116 116),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3255 127),(R Z6904 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4680 u112 112),(R Z7627 u116 116),(R Z562 u76 76)⟩,⟨Z1438,Z5735,Z1438,Z1438⟩,⟨(R u113 Z2528 113),Z6407,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3491,(R Z7036 u122 122),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z763 15),(R Z4885 u112 112),(R Z7768 u122 122),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5972,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u86 Z2797 86),(R Z6599 u122 122),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3706,(R Z7142 u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4056 u76 76),(R Z7293 u88 88),(R u65 Z127 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5055 u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2119,Z6134,Z2119,Z2119⟩,⟨(R u63 Z3128 63),(R (R Z6803 u88 88) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z364,Z4458,(R Z7529 u88 88),Z364⟩,⟨(R u26 Z1310 26),Z5459,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2318,Z6260,Z2318,Z2318⟩,⟨(R u63 Z3272 63),(R Z6949 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4728,(R Z7651 u122 122),(R u79 Z658 79)⟩,⟨Z1490,Z5752,Z1490,Z1490⟩,⟨(R u49 Z2545 49),Z6460,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3542,Z7057,Z3542,Z3542⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4903,(R Z7839 u122 122),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1797 100),Z6008,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2850 127),Z6668,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3763,(R Z7178 u82 82),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3841,(R Z7216 u82 82),(R u65 Z19 65)⟩,⟨Z970,(R (R Z4962 u76 76) u112 112),Z970,Z970⟩,⟨(R Z1922 u102 102),(R Z6048 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2953 113),(R Z6714 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z194,Z4196,(R Z7350 u116 116),Z194⟩,⟨Z1188,Z5260,Z1188,Z1188⟩,⟨(R u44 Z2148 44),(R Z6171 u82 82),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3199,(R Z6836 u116 116),Z3199,Z3199⟩⟩,⟨⟨Z429,Z4530,(R (R (R Z7565 u88 88) u116 116) u122 122),Z429⟩,⟨Z1389,(R Z5499 u112 112),Z1389,Z1389⟩,⟨(R u38 Z2359 38),(R Z6346 u122 122),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3335,Z6983,Z3335,Z3335⟩⟩,⟨⟨(R u78 Z719 78),(R Z4780 u112 112),(R Z7704 u122 122),(R u78 Z719 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5852,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R Z2645 u116 116),Z6539,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3617,Z7101,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R Z7238 u82 82),(R u1 Z36 1)⟩,⟨Z986,(R Z5004 u76 76),Z986,Z986⟩,⟨Z1989,Z6088,Z1989,Z1989⟩,⟨(R u63 Z3025 63),Z6738,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z247,Z4248,(R Z7491 u88 88),Z247⟩,⟨Z1274,Z5297,Z1274,Z1274⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6198 u82 82),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u63 Z3234 63),(R Z6884 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4636 u112 112),(R Z7596 u122 122),(R u78 Z503 78)⟩,⟨(R u26 Z1406 26),(R Z5659 u112 112),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6380 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3403,Z7010,Z3403,Z3403⟩⟩,⟨⟨(R u79 Z744 79),Z4838,(R Z7745 u116 116),(R u79 Z744 79)⟩,⟨Z1645,(R Z5871 u112 112),Z1645,Z1645⟩,⟨(R u113 Z2739 113),Z6572,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3670,Z7120,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4024,(R (R Z7264 u82 82) u122 122),(R Z87 u82 82)⟩,⟨(R u86 Z1052 86),(R Z5042 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2083,Z6112,Z2083,Z2083⟩,⟨Z3086,(R Z6765 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z328 79),Z4360,(R (R Z7511 u88 88) u122 122),(R u79 Z328 79)⟩,⟨(R u26 Z1297 26),Z5441,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u44 Z2249 44),(R Z6227 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3259 127),(R Z6909 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4692,(R Z7632 u122 122),(R u44 Z585 44)⟩,⟨(R Z1445 u76 76),(R Z5739 u112 112),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2532 113),Z6412,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3498,(R Z7040 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z767 15),(R Z4890 u112 112),(R Z7791 u116 116),(R u15 Z767 15)⟩,⟨(R u38 Z1729 38),Z5980,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u63 Z2811 63),Z6616,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3730,(R Z7151 u122 122),Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z139,(R Z4072 u76 76),(R Z7310 u88 88),Z139⟩,⟨Z1130,Z5211,Z1130,Z1130⟩,⟨Z2128,Z6139,Z2128,Z2128⟩,⟨(R u127 Z3153 127),Z6808,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4466,(R Z7535 u88 88),(R Z375 u40 40)⟩,⟨Z1355,Z5463,Z1355,Z1355⟩,⟨Z2328,(R Z6284 u116 116),Z2328,Z2328⟩,⟨(R u127 Z3292 127),(R Z6955 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4738 u76 76),Z7665,(R u78 Z703 78)⟩,⟨Z1497,Z5827,Z1497,Z1497⟩,⟨(R u49 Z2549 49),(R Z6482 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3563,(R Z7079 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z939,(R Z4926 u76 76),(R (R Z7850 u116 116) u122 122),Z939⟩,⟨Z1817,(R Z6018 u116 116),Z1817,Z1817⟩,⟨Z2860,(R Z6690 u116 116),Z2860,Z2860⟩,⟨Z3769,(R Z7189 u82 82),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R Z7221 u82 82),(R u65 Z23 65)⟩,⟨Z974,(R Z4980 u76 76),Z974,Z974⟩,⟨(R u38 Z1931 38),Z6060,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2961 u122 122),Z6720,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z211 1),Z4210,(R Z7369 u122 122),(R u1 Z211 1)⟩,⟨Z1192,(R Z5264 u112 112),Z1192,Z1192⟩,⟨(R u44 Z2152 44),(R (R Z6178 u82 82) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3211,Z6846,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z441 65),(R Z4538 u112 112),(R Z7577 u122 122),(R u65 Z441 65)⟩,⟨Z1394,(R Z5503 u112 112),Z1394,Z1394⟩,⟨(R Z2371 u14 14),(R Z6354 u88 88),(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨Z3352,(R Z6991 u122 122),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z723 78),Z4800,(R Z7711 u122 122),(R u78 Z723 78)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5857 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2671 u36 36),Z6555,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3632,(R Z7106 u122 122),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3930,(R Z7244 u82 82),(R u1 Z40 1)⟩,⟨Z990,(R (R Z5008 u76 76) u112 112),Z990,Z990⟩,⟨(R u104 Z2004 104),Z6094,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3049 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u78 Z275 78),Z4326,(R Z7497 u88 88),(R u78 Z275 78)⟩,⟨(R Z1283 u90 90),Z5302,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2197 44),(R Z6203 u82 82),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3247 63),Z6890,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4652,(R Z7602 u116 116),(R u15 Z524 15)⟩,⟨(R u26 Z1410 26),Z5693,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2514 49),(R (R Z6391 u88 88) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3418,(R Z7015 u122 122),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z748 79),(R Z4855 u112 112),(R Z7756 u116 116),(R u79 Z748 79)⟩,⟨(R Z1656 u88 88),Z5956,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2753,Z6587,Z2753,Z2753⟩,⟨Z3680,Z7126,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4034 u112 112),(R (R Z7271 u82 82) u122 122),(R u1 Z92 1)⟩,⟨(R u86 Z1059 86),(R Z5046 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2105,Z6118,Z2105,Z2105⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z6778 u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z340 79),Z4422,(R Z7518 u88 88),(R u79 Z340 79)⟩,⟨(R u26 Z1301 26),Z5448,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u44 Z2258 44),(R (R Z6232 u82 82) u122 122),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3264,(R (R Z6916 u82 82) u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z632 15),(R Z4710 u112 112),Z7641,(R u15 Z632 15)⟩,⟨Z1465,(R Z5743 u112 112),Z1465,Z1465⟩,⟨(R u113 Z2536 113),Z6426,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3506,(R Z7044 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z792 79),(R Z4894 u112 112),(R Z7805 u116 116),(R u79 Z792 79)⟩,⟨(R u100 Z1754 100),Z5992,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u63 Z2826 63),Z6624,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3739,(R Z7169 u122 122),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z152,(R Z4092 u76 76),(R (R Z7317 u88 88) u116 116),Z152⟩,⟨Z1154,(R Z5218 u112 112),Z1154,Z1154⟩,⟨Z2134,Z6148,Z2134,Z2134⟩,⟨(R u127 Z3164 127),Z6814,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z379 u40 40),Z4488,(R Z7542 u88 88),(R Z379 u40 40)⟩,⟨Z1363,Z5486,Z1363,Z1363⟩,⟨Z2342,(R Z6296 u88 88),Z2342,Z2342⟩,⟨(R u127 Z3299 127),Z6960,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u78 Z707 78),(R Z4744 u76 76),Z7683,(R u78 Z707 78)⟩,⟨Z1504,(R Z5834 u112 112),Z1504,Z1504⟩,⟨(R (R (R Z2593 u82 82) u116 116) u122 122),Z6494,(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,⟨Z3575,(R Z7084 u88 88),Z3575,Z3575⟩⟩,⟨⟨Z949,(R Z4932 u76 76),Z949,Z949⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6023,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2883 u40 40),Z6696,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3794,(R (R Z7202 u82 82) u88 88),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R (R Z7226 u82 82) u122 122),(R u65 Z27 65)⟩,⟨Z978,(R Z4989 u76 76),Z978,Z978⟩,⟨(R u38 Z1941 38),Z6066,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2977,Z6729,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z226 65),Z4232,Z7412,(R u65 Z226 65)⟩,⟨Z1202,Z5285,Z1202,Z1202⟩,⟨Z2156,(R Z6184 u82 82),Z2156,Z2156⟩,⟨Z3223,Z6861,Z3223,Z3223⟩⟩,⟨⟨(R u65 Z450 65),Z4544,(R Z7585 u116 116),(R u65 Z450 65)⟩,⟨(R u26 Z1398 26),Z5507,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u78 Z2393 78),(R Z6360 u88 88),(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3359,Z6997,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z731 15),Z4807,(R Z7730 u116 116),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5861,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2706 49),(R Z6560 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3641,Z7110,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3990,(R Z7249 u82 82),(R u1 Z44 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5030 u76 76),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u104 Z2010 104),(R Z6099 u122 122),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3057 127),(R Z6754 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),Z4346,(R Z7501 u88 88),(R u86 (R u78 Z287 78) 86)⟩,⟨(R u26 Z1289 26),(R Z5308 u112 112),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2237 u108 108),(R Z6212 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3251 127),Z6899,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4668,(R Z7611 u122 122),(R u79 Z551 79)⟩,⟨Z1414,(R Z5728 u112 112),Z1414,Z1414⟩,⟨(R u49 Z2524 49),(R (R Z6398 u88 88) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3462,Z7032,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z752 79),(R Z4879 u112 112),Z7764,(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5962 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u86 Z2783 86),(R Z6592 u116 116),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3697,Z7133,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4042,(R (R Z7289 u82 82) u122 122),(R u65 Z116 65)⟩,⟨(R u86 Z1112 86),(R (R Z5051 u76 76) u112 112),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2112,Z6128,Z2112,Z2112⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6797 u88 88),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z346 79),Z4444,(R Z7523 u88 88),(R u79 Z346 79)⟩,⟨(R u26 Z1305 26),Z5453,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6244,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u63 Z3268 63),(R Z6929 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4718 u112 112),Z7646,(R u79 (R u78 Z647 78) 79)⟩,⟨Z1478,(R Z5748 u112 112),Z1478,Z1478⟩,⟨Z2541,(R Z6446 u122 122),Z2541,Z2541⟩,⟨Z3524,(R Z7051 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4899 u112 112),Z7813,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1787 u36 36),Z5999,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2841 127),Z6660,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3759,(R (R Z7174 u82 82) u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4104 u76 76),Z7322,(R Z166 u36 36)⟩,⟨Z1171,Z5236,Z1171,Z1171⟩,⟨(R u44 Z2138 44),(R Z6158 u116 116),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3177,Z6818,Z3177,Z3177⟩⟩,⟨⟨(R u104 Z394 104),Z4506,(R Z7553 u88 88),(R u104 Z394 104)⟩,⟨Z1370,(R Z5490 u112 112),Z1370,Z1370⟩,⟨Z2347,Z6311,Z2347,Z2347⟩,⟨Z3319,(R Z6970 u122 122),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z711 78),(R Z4748 u76 76),(R Z7687 u122 122),(R u78 Z711 78)⟩,⟨(R u78 Z1529 78),Z5840,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u49 Z2598 49),Z6527,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3589,(R Z7091 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z953,(R Z4936 u76 76),Z953,Z953⟩,⟨(R u38 Z1874 38),(R Z6028 u122 122),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u104 Z2899 104),(R Z6703 u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3800,(R (R Z7206 u82 82) u88 88),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R (R Z7213 u82 82) u88 88),(R u1 Z9 1)⟩,⟨Z966,(R Z4959 u76 76),Z966,Z966⟩,⟨(R Z1918 u102 102),(R Z6036 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2932 49),(R Z6710 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4116 u76 76),(R Z7340 u116 116),(R u100 Z183 100)⟩,⟨(R Z1180 u88 88),(R Z5254 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2145,(R Z6166 u122 122),Z2145,Z2145⟩,⟨Z3196,Z6829,Z3196,Z3196⟩⟩,⟨⟨(R u1 Z415 1),Z4524,(R Z7562 u88 88),(R u1 Z415 1)⟩,⟨Z1381,Z5496,Z1381,Z1381⟩,⟨(R u38 Z2353 38),Z6326,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3326,Z6980,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z716 78),Z4773,(R Z7696 u122 122),(R u78 Z716 78)⟩,⟨(R u86 (R u78 Z1540 78) 86),(R Z5849 u112 112),(R u86 (R u78 Z1540 78) 86),(R u86 (R u78 Z1540 78) 86)⟩,⟨(R u113 Z2634 113),Z6535,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,Z7096,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R (R Z7235 u82 82) u116 116),(R u65 Z32 65)⟩,⟨Z983,(R Z4999 u76 76),Z983,Z983⟩,⟨(R (R u38 Z1946 38) u40 40),Z6078,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨Z2986,Z6735,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z238 65),Z4242,(R Z7443 u122 122),(R u65 Z238 65)⟩,⟨(R u26 Z1238 26),(R Z5294 u112 112),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6194 u82 82),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R Z3228 u122 122),(R Z6881 u116 116),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u26 Z475 26),Z4624,Z7593,(R u26 Z475 26)⟩,⟨Z1403,Z5652,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6368 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3395,(R Z7006 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z741 15),Z4827,(R Z7740 u122 122),(R u15 Z741 15)⟩,⟨Z1630,Z5867,Z1630,Z1630⟩,⟨(R u113 Z2732 113),(R Z6567 u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3651,(R Z7117 u122 122),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4008,(R Z7261 u82 82),(R u65 Z66 65)⟩,⟨(R Z1046 u22 22),(R Z5039 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2066 104),Z6106,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z3071,(R (R Z6761 u82 82) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z308 15),(R Z4355 u112 112),(R Z7508 u88 88),(R u15 Z308 15)⟩,⟨(R u26 Z1294 26),Z5432,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u44 Z2245 44),(R (R Z6223 u82 82) u116 116),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3256 127),(R Z6905 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u44 Z569 44),Z4684,(R Z7629 u122 122),(R u44 Z569 44)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5736,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2529 113),Z6408,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3493,(R Z7037 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z764 15),Z4886,(R Z7773 u116 116),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5975 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2800 u102 102),(R Z6600 u122 122),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3725,(R Z7144 u122 122),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4062 u76 76),(R Z7307 u88 88),(R u65 Z128 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5056 u76 76),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2121,Z6135,Z2121,Z2121⟩,⟨(R u63 Z3140 63),(R Z6804 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z365,Z4460,(R (R Z7530 u88 88) u122 122),Z365⟩,⟨(R u26 Z1311 26),(R Z5460 u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2319,Z6264,Z2319,Z2319⟩,⟨(R u63 Z3273 63),(R Z6950 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4732,Z7658,(R u79 Z659 79)⟩,⟨Z1494,(R Z5819 u112 112),Z1494,Z1494⟩,⟨(R u49 Z2546 49),Z6462,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3546,(R Z7065 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R Z887 u22 22),(R Z4922 u76 76),(R (R Z7841 u116 116) u122 122),(R Z887 u22 22)⟩,⟨(R u100 Z1798 100),Z6014,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2852 127),(R Z6670 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3764,(R Z7180 u82 82),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3842,(R Z7217 u82 82),(R u65 Z20 65)⟩,⟨Z971,(R Z4963 u76 76),Z971,Z971⟩,⟨Z1923,Z6050,Z1923,Z1923⟩,⟨(R u113 Z2955 113),(R Z6717 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z199 1),Z4202,(R Z7352 u122 122),(R u1 Z199 1)⟩,⟨Z1189,Z5261,Z1189,Z1189⟩,⟨(R u44 Z2149 44),(R Z6172 u82 82),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3200,Z6837,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z434 65),Z4532,(R (R Z7566 u88 88) u122 122),(R u65 Z434 65)⟩,⟨Z1390,Z5500,Z1390,Z1390⟩,⟨Z2360,(R Z6347 u122 122),Z2360,Z2360⟩,⟨Z3341,Z6986,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z720 78),Z4781,Z7706,(R u78 Z720 78)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5853 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2665,Z6540,Z2665,Z2665⟩,⟨Z3618,Z7103,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R Z7239 u82 82),(R u1 Z37 1)⟩,⟨Z987,(R Z5005 u76 76),Z987,Z987⟩,⟨(R Z1999 u40 40),(R Z6090 u116 116),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z3031 63),(R Z6745 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u38 Z251 38),Z4250,(R Z7492 u88 88),(R u38 Z251 38)⟩,⟨Z1277,(R Z5299 u112 112),Z1277,Z1277⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6199 u82 82),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u63 Z3237 63),(R Z6887 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4644,Z7597,(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1407 26),Z5660,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R Z2478 u40 40),(R Z6386 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3412,Z7012,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z745 79),Z4846,Z7746,(R u79 Z745 79)⟩,⟨(R Z1653 u88 88),Z5872,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2743 113),Z6578,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3671,Z7122,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z88,Z4026,(R Z7268 u82 82),Z88⟩,⟨(R u86 Z1053 86),(R (R Z5043 u76 76) u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2096,(R Z6114 u88 88),Z2096,Z2096⟩,⟨(R u44 Z3087 44),Z6767,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z331 79),Z4362,(R Z7512 u88 88),(R u79 Z331 79)⟩,⟨(R u26 Z1298 26),Z5442,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u44 Z2252 44),(R Z6228 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3260 127),(R Z6913 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z586,(R Z4696 u112 112),Z7633,Z586⟩,⟨(R (R Z1446 u76 76) u90 90),Z5740,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2533 113),Z6414,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3500,(R Z7041 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z768 15),Z4891,(R Z7794 u116 116),(R u15 Z768 15)⟩,⟨(R Z1736 u36 36),Z5982,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2814 63),(R Z6619 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3733,(R Z7160 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z141,(R Z4076 u76 76),(R Z7311 u88 88),Z141⟩,⟨Z1141,Z5215,Z1141,Z1141⟩,⟨Z2130,Z6140,Z2130,Z2130⟩,⟨(R u127 Z3154 127),Z6809,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z376 u40 40),Z4468,(R Z7537 u88 88),(R Z376 u40 40)⟩,⟨Z1356,Z5481,Z1356,Z1356⟩,⟨Z2330,Z6288,Z2330,Z2330⟩,⟨(R u127 Z3294 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4739 u76 76),(R Z7666 u122 122),(R u78 Z704 78)⟩,⟨Z1499,(R Z5828 u112 112),Z1499,Z1499⟩,⟨(R u49 Z2550 49),(R Z6483 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3566,(R Z7081 u122 122),Z3566,Z3566⟩⟩,⟨⟨Z940,(R Z4929 u76 76),(R Z7851 u122 122),Z940⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6019 u116 116),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2866,(R Z6691 u116 116),Z2866,Z2866⟩,⟨Z3773,(R Z7190 u82 82),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R Z7223 u82 82),(R u65 Z24 65)⟩,⟨Z975,(R Z4984 u76 76),Z975,Z975⟩,⟨(R u38 Z1932 38),Z6062,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2971,Z6721,Z2971,Z2971⟩⟩,⟨⟨(R u1 Z213 1),Z4211,(R Z7374 u116 116),(R u1 Z213 1)⟩,⟨Z1199,Z5265,Z1199,Z1199⟩,⟨Z2153,(R (R Z6179 u82 82) u88 88),Z2153,Z2153⟩,⟨Z3212,(R Z6847 u122 122),Z3212,Z3212⟩⟩,⟨⟨(R u65 Z446 65),(R Z4539 u112 112),Z7578,(R u65 Z446 65)⟩,⟨(R u26 Z1395 26),(R Z5504 u112 112),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2380,(R Z6355 u88 88),Z2380,Z2380⟩,⟨Z3353,Z6992,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z726 15),Z4801,(R Z7727 u116 116),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5858 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2672 u36 36),Z6556,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3633,Z7107,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3974 u76 76),(R (R Z7245 u82 82) u116 116),(R u1 Z41 1)⟩,⟨Z1004,(R Z5009 u76 76),Z1004,Z1004⟩,⟨(R u104 Z2006 104),Z6095,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3050 127),(R Z6751 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4328,(R (R Z7498 u88 88) u116 116),(R u86 Z276 86)⟩,⟨(R Z1285 u90 90),(R Z5303 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2229,(R Z6204 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3248 127),Z6891,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4656,Z7603,(R u15 Z525 15)⟩,⟨Z1411,Z5700,Z1411,Z1411⟩,⟨(R u49 Z2515 49),(R (R Z6392 u88 88) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,Z7025,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z749 79),Z4856,Z7757,(R u79 Z749 79)⟩,⟨(R Z1657 u88 88),Z5958,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2755,Z6588,Z2755,Z2755⟩,⟨Z3682,(R Z7127 u122 122),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4036 u112 112),(R (R Z7282 u82 82) u122 122),(R u1 Z104 1)⟩,⟨Z1075,(R (R Z5047 u76 76) u112 112),Z1075,Z1075⟩,⟨Z2107,Z6119,Z2107,Z2107⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6793 u88 88),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z341 79),Z4424,(R (R Z7519 u88 88) u116 116),(R u79 Z341 79)⟩,⟨(R u26 Z1302 26),(R Z5450 u112 112),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u44 Z2261 44),Z6236,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3265 63),(R Z6918 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4712 u112 112),(R Z7642 u122 122),(R u15 Z634 15)⟩,⟨Z1469,Z5745,Z1469,Z1469⟩,⟨(R u113 Z2537 113),(R Z6438 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3517,(R Z7045 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z811,Z4896,Z7806,Z811⟩,⟨(R Z1763 u102 102),Z5994,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u127 Z2834 127),(R Z6626 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3742,(R Z7170 u116 116),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z158,(R Z4096 u76 76),(R Z7318 u88 88),Z158⟩,⟨Z1155,Z5219,Z1155,Z1155⟩,⟨Z2135,Z6154,Z2135,Z2135⟩,⟨(R u127 Z3165 127),(R Z6815 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4498 u112 112),(R (R Z7543 u88 88) u116 116),(R u104 Z383 104)⟩,⟨Z1364,Z5487,Z1364,Z1364⟩,⟨Z2343,Z6298,Z2343,Z2343⟩,⟨(R Z3316 u112 112),Z6961,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4745 u76 76),(R Z7684 u122 122),(R u78 Z708 78)⟩,⟨(R u26 Z1507 26),Z5836,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2594,Z6495,Z2594,Z2594⟩,⟨Z3577,(R Z7085 u88 88),Z3577,Z3577⟩⟩,⟨⟨Z950,(R (R Z4933 u76 76) u112 112),Z950,Z950⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6024,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R Z2884 u40 40),(R Z6698 u122 122),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3795,(R (R Z7203 u82 82) u88 88),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R Z7227 u82 82),(R u65 Z28 65)⟩,⟨Z979,(R Z4990 u76 76),Z979,Z979⟩,⟨(R u38 Z1942 38),Z6067,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u26 Z2978 26),(R Z6730 u122 122),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4237 u112 112),Z7413,(R u65 Z227 65)⟩,⟨(R Z1204 u22 22),(R Z5288 u112 112),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2167,(R Z6186 u82 82),Z2167,Z2167⟩,⟨(R Z3224 u122 122),(R Z6862 u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4546,(R Z7587 u122 122),(R u65 Z452 65)⟩,⟨Z1399,Z5508,Z1399,Z1399⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6362 u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3375,(R Z6998 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z732 15),(R Z4809 u112 112),(R (R Z7731 u116 116) u122 122),(R u15 Z732 15)⟩,⟨Z1606,Z5862,Z1606,Z1606⟩,⟨(R u49 Z2707 49),Z6562,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3642,Z7112,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3992,(R Z7253 u82 82),(R u1 Z45 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5032 u76 76) u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u104 Z2013 104),(R Z6100 u122 122),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3061 127),(R Z6755 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),Z4348,(R Z7502 u88 88),(R u86 (R u78 Z290 78) 86)⟩,⟨(R u26 Z1290 26),(R Z5309 u112 112),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2238 u108 108),(R Z6218 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3252 127),(R Z6900 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4672,Z7619,(R u79 Z555 79)⟩,⟨Z1425,Z5730,Z1425,Z1425⟩,⟨(R u113 Z2525 113),(R (R Z6399 u88 88) u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3465,(R Z7033 u122 122),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z754 79),Z4881,(R Z7765 u122 122),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5964 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u86 Z2788 86),Z6595,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3699,(R Z7134 u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4044,(R (R Z7290 u82 82) u116 116),(R u65 Z117 65)⟩,⟨(R u86 Z1122 86),(R (R Z5052 u76 76) u112 112),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2113,Z6130,Z2113,Z2113⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z6798 u88 88),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z349,Z4448,(R Z7525 u88 88),Z349⟩,⟨(R u26 Z1306 26),Z5456,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2295,Z6248,Z2295,Z2295⟩,⟨(R u63 Z3269 63),Z6934,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4720 u112 112),Z7648,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1479,(R Z5749 u112 112),Z1479,Z1479⟩,⟨(R u49 Z2542 49),(R Z6448 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3525,(R (R Z7052 u82 82) u122 122),Z3525,Z3525⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4900 u112 112),(R Z7815 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1788 u36 36),Z6000,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2846 127),(R Z6662 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3760,(R Z7175 u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4106 u76 76) u112 112),Z7324,(R Z167 u36 36)⟩,⟨Z1174,(R Z5243 u112 112),Z1174,Z1174⟩,⟨(R u44 Z2139 44),(R Z6159 u116 116),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3182,Z6819,Z3182,Z3182⟩⟩,⟨⟨(R u104 Z397 104),Z4508,(R (R Z7554 u88 88) u116 116),(R u104 Z397 104)⟩,⟨Z1371,Z5491,Z1371,Z1371⟩,⟨Z2348,Z6312,Z2348,Z2348⟩,⟨Z3320,Z6972,Z3320,Z3320⟩⟩,⟨⟨(R u78 Z712 78),(R Z4749 u76 76),Z7688,(R u78 Z712 78)⟩,⟨Z1530,Z5841,Z1530,Z1530⟩,⟨(R u49 Z2606 49),(R Z6530 u122 122),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3591,(R (R Z7092 u88 88) u116 116),Z3591,Z3591⟩⟩,⟨⟨Z960,(R Z4953 u76 76),Z960,Z960⟩,⟨(R u38 Z1875 38),Z6030,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6704 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3813,(R (R Z7207 u82 82) u88 88),Z3813,Z3813⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32837 ok32837)
