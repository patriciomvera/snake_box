import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s27842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 303139) (lf 123158187999256) (lf 303139) (lf 303139)) (node (lf 12322920488879339945998) (lf 882780300131205128) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 7231952416195958210572) (lf 16577880243) (lf 16577880243))) (node (node (lf 92918464454791) (lf 89620667236380) (lf 92918464454791) (lf 92918464454791)) (node (lf 32438747488267) (lf 8264925063722461151272) (lf 32438747488267) (lf 32438747488267)) (node (lf 47834326425623) (lf 101161445556260) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846119099) (lf 990889780730806308) (lf 16846119099) (lf 16846119099))) (node (node (lf 79724190736521) (lf 113262785462350) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107859607) (lf 1135012670891589678) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218653) (lf 891817741928415288) (lf 139103322218653) (lf 139103322218653)) (node (lf 3457291) (lf 990900775847247920) (lf 3457291) (lf 3457291))) (node (node (lf 14698111123) (lf 6420223621556246741008) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 1135024766727454806) (lf 1614019) (lf 1614019)) (node (lf 62129453998121) (lf 882780298319003656) (lf 62129453998121) (lf 62129453998121)) (lf 3178821))) (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 6715371533333206204444) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131956429406352) (lf 747674510333100044) (lf 131956429406352) (lf 131956429406352)) (node (lf 8121147447) (lf 81367081975828) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624254603) (lf 107215269986344) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349415) (lf 954868685393788968) (lf 26941189349415) (lf 26941189349415)) (node (lf 16644833494) (lf 860288695038050342) (lf 16644833494) (lf 16644833494)) (node (lf 1056887) (lf 990907372917112868) (lf 1056887) (lf 1056887))) (node (node (lf 12013723795) (lf 116559171977288) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 105565330669622) (lf 16711622839) (lf 16711622839)) (node (lf 1585337444088922204) (lf 891820484734795844) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3522841) (lf 8560172056890246201400) (lf 3522841) (lf 3522841))) (node (node (lf 85837127663781805736280076) (lf 9297942718657935556624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630687899719) (lf 981901273039798344) (lf 56630687899719) (lf 56630687899719)) (node (lf 13355992209000575352874) (lf 828737101985349640) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3195211))) (node (node (node (lf 4630814725) (lf 963877532305375248) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 864791194482688028) (lf 1384489) (lf 1384489)) (node (lf 120410819158163) (lf 990896930777956364) (lf 120410819158163) (lf 120410819158163)) (node (lf 1693423836756623416) (lf 8117396136133673811988) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10537279629) (lf 107215270035502) (lf 10537279629) (lf 10537279629)) (node (lf 62125695688721) (lf 9298086847040151207976) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956933029675210) (lf 891817740988891178) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958111) (lf 8117450189224807006246) (lf 1958111) (lf 1958111))) (node (node (lf 14295474325) (lf 1117009268907638868) (lf 14295474325) (lf 14295474325)) (node (lf 94905178124557991190806554) (lf 105565599105082) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925351) (lf 1044943972181205062) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 8560235113882099269700) (lf 3309861) (lf 3309861))) (node (node (lf 221207) (lf 1008885487811231760) (lf 221207) (lf 221207)) (node (lf 40136939708425) (lf 8265123242996786741326) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211023) (lf 891787497708158984) (lf 7584211023) (lf 7584211023)) (lf 3424597))) (node (node (node (lf 11208351879) (lf 113262784528408) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 1080949679992668188) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916741) (lf 882786897200971796) (lf 14295916741) (lf 14295916741)) (node (lf 141303956185273) (lf 882796790993436708) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13892706443) (lf 1080971125167358006) (lf 13892706443) (lf 13892706443)) (node (lf 12550824083) (lf 864791195690647598) (lf 12550824083) (lf 12550824083)) (node (lf 68725987057749) (lf 120952655151152) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249018049) (lf 882803388063301680) (lf 17249018049) (lf 17249018049))) (node (node (lf 31337759285257) (lf 1117024662070427760) (lf 31337759285257) (lf 31337759285257)) (node (lf 516151) (lf 123158187999304) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 7231754255613330292744) (lf 7047274535) (lf 7047274535)) (lf 3162419)) (node (node (lf 1564815) (lf 1116985074618007576) (lf 1564815) (lf 1564815)) (node (lf 129206509461643) (lf 127556167467103) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657386792662138928) (lf 7231790286609372577804) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3539297)))) (node (node (node (node (lf 90119) (lf 3449251) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 117653516124184) (lf 1368227) (lf 1368227)) (node (lf 13893197967) (lf 909801897895477256) (lf 13893197967) (lf 13893197967)) (node (lf 16980582643) (lf 8560117989505461846028) (lf 16980582643) (lf 16980582643))) (node (node (lf 756683911430455428) (lf 981891931620196380) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994736874783047434250) (lf 864791195287994408) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16577650899) (lf 108864469516324) (lf 16577650899) (lf 16577650899)) (node (lf 1711438235534573628) (lf 1044936275599491108) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 9731940489) (lf 119859653664858) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 1135002771931070510) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520860) (lf 990893079467360312) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3408145) (lf 1044956066809086000) (lf 3408145) (lf 3408145))) (node (node (lf 8043618171440365453450) (lf 756683907067609104) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 1135026965750710362) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 747672308155727880) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342661))) (node (node (node (lf 1335443) (lf 107212047581200) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 7822176177757792567324) (lf 127005338443943) (lf 127005338443943)) (node (lf 50033618231379) (lf 801717705861644300) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130775) (lf 990873288056274964) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624369291) (lf 1008898686447255592) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 1080969474960392232) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 67626206978123) (lf 891803992060379174) (lf 67626206978123) (lf 67626206978123)) (node (lf 974959) (lf 801731996492890150) (lf 974959) (lf 974959))) (node (node (lf 14161436819) (lf 123158389325896) (lf 14161436819) (lf 14161436819)) (node (lf 12953526441) (lf 1008911881861857334) (lf 12953526441) (lf 12953526441)) (node (lf 1585337444088922144) (lf 945863680263340100) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3473693) (lf 8117513249515194957880) (lf 3473693) (lf 3473693))) (node (node (lf 121506572230797) (lf 864793392700669968) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217785703672605851654) (lf 981902372551442504) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925291) (lf 909801896485978120) (lf 1925291) (lf 1925291)) (lf 3359055))) (node (node (node (lf 10000375941) (lf 1080971122617221136) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 927847086824210460) (lf 57727112241189) (lf 57727112241189)) (node (lf 8043744303020015894674) (lf 105013292859412) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040055) (lf 945837291111677972) (lf 2040055) (lf 2040055))) (node (node (lf 1140973579) (lf 1080959579020197934) (lf 1140973579) (lf 1140973579)) (node (lf 11216124826914795094032) (lf 9150539916047970631720) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9224371956382669815962) (lf 990896932791222314) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067577) (lf 8560280133385698639910) (lf 8658067577) (lf 8658067577))) (node (node (lf 3691192343) (lf 1080981571400237142) (lf 3691192343) (lf 3691192343)) (node (lf 855786745484361882) (lf 1008911882130292794) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990891) (lf 1044946177043005514) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 8560280153176907939914) (lf 3227943) (lf 3227943))) (node (node (lf 86441664369572614215221262) (lf 8855391997673941401616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1477237857281687560) (lf 8265123246295321624660) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16175194347) (lf 7453367386077380771848) (lf 16175194347) (lf 16175194347)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 123156241842200) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999369) (lf 8855392004271011168284) (lf 57728185999369) (lf 57728185999369)) (node (lf 14295916693) (lf 909808494965243924) (lf 14295916693) (lf 14295916693)) (node (lf 8389615707) (lf 93461709930532) (lf 8389615707) (lf 8389615707))) (node (node (lf 7600842263877932630150) (lf 107215270133818) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466517) (lf 864793394713935918) (lf 1466517) (lf 1466517)) (node (lf 68725987057693) (lf 882810542271004722) (lf 68725987057693) (lf 68725987057693)) (node (lf 9482761497348356702400) (lf 891813885987192880) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10330428900450345598996) (lf 756683904919994384) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564855) (lf 954876383585796174) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 666607514057605128) (lf 15638257863) (lf 15638257863)) (lf 3424567)) (node (node (lf 2214830097) (lf 1008901980485435416) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173196812426) (lf 666607518017028104) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194345) (lf 909804095509135372) (lf 16175194345) (lf 16175194345)) (lf 3178857)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 1315106069458231330) (lf 1135020364117164056) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8781650092016033906830) (lf 990866691188293640) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990869) (lf 8117450174931155845132) (lf 1990869) (lf 1990869))) (node (node (lf 1138699) (lf 1116999920441557020) (lf 1138699) (lf 1138699)) (node (lf 15772016811) (lf 9150404808059149271080) (lf 15772016811) (lf 15772016811)) (node (lf 16577650839) (lf 115455096930340) (lf 16577650839) (lf 16577650839)) (node (lf 2072827) (lf 909834881834975268) (lf 2072827) (lf 2072827))) (node (node (lf 1204243) (lf 131954281570416) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 9150539919346505515054) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 107758515421244) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 882806686598266936) (lf 3277077) (lf 3277077))) (node (node (lf 33537319477269) (lf 6715398548333900709904) (lf 33537319477269) (lf 33537319477269)) (node (lf 5704818693) (lf 1117024661869101168) (lf 5704818693) (lf 5704818693)) (node (lf 136905372803241) (lf 8117315064743311228936) (lf 136905372803241) (lf 136905372803241)) (lf 3260743))) (node (node (node (lf 1409359877) (lf 783715955024183312) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 8855193845887406506012) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020456222141603906) (lf 882810539720867852) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 891794094777827348) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140957195) (lf 1116999921246863400) (lf 1140957195) (lf 1140957195)) (node (lf 131403384938639) (lf 954855485617012776) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825608357357895706) (lf 990883183862710310) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105583) (lf 909818389160394790) (lf 2105583) (lf 2105583))) (node (node (lf 46731190542357) (lf 963883583041880142) (lf 46731190542357) (lf 46731190542357)) (node (lf 1116998273120780456) (lf 963870381587365942) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1843361) (lf 1044942872669577284) (lf 1843361) (lf 1843361)) (node (lf 3440927) (lf 1044942872669356092) (lf 3440927) (lf 3440927))) (node (node (lf 720662262378037388) (lf 927847086018904080) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 118211393151111) (lf 1117015860944044104) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 8560090965708674318344) (lf 16846250155) (lf 16846250155)) (lf 3490127))) (node (node (node (lf 1105927) (lf 107213658325016) (lf 1105927) (lf 1105927)) (node (lf 31338833174537) (lf 1008911880117026844) (lf 31338833174537) (lf 31338833174537)) (node (lf 1744981) (lf 860280997248581652) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 8560172037099036901396) (lf 16712130745) (lf 16712130745))) (node (node (lf 3154239499) (lf 1135014320159031342) (lf 3154239499) (lf 3154239499)) (node (lf 63225878470707) (lf 9298140890235679752232) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332555816989) (lf 105015708942384) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034785) (lf 828755793951522858) (lf 8658034785) (lf 8658034785))) (node (node (lf 12282159251) (lf 1117012567442522202) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 1008908577555415098) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 1044950575089516626) (lf 1990819) (lf 1990819)) (lf 3195179)) (node (node (lf 1564833) (lf 756690501989793816) (lf 1564833) (lf 1564833)) (node (lf 5302214667) (lf 9298239993616737894484) (lf 5302214667) (lf 5302214667)) (node (lf 16040943823) (lf 8117459179931387346952) (lf 16040943823) (lf 16040943823)) (lf 3539291))) (node (node (node (lf 40133852209157) (lf 138551552344088) (lf 40133852209157) (lf 40133852209157)) (node (lf 128105521160329) (lf 9298167905236374257692) (lf 128105521160329) (lf 128105521160329)) (node (lf 1745093) (lf 1044940126843371540) (lf 1745093) (lf 1745093)) (node (lf 16980599027) (lf 101158828245028) (lf 16980599027) (lf 16980599027))) (node (node (lf 26939175837705) (lf 1008913531397734458) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772796967) (lf 105564793798702) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369885) (lf 945860937054306354) (lf 8389369885) (lf 8389369885)) (node (lf 3285391) (lf 107756703416368) (lf 3285391) (lf 3285391))) (node (node (lf 3959660571) (lf 1080943082922508304) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231119008) (lf 1117005970171428942) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781959) (lf 7305577260705321746440) (lf 16577781959) (lf 16577781959)) (lf 3359035)) (node (node (lf 6509830161) (lf 1135007169977434136) (lf 6509830161) (lf 6509830161)) (node (lf 6241738765) (lf 860280996443275272) (lf 6241738765) (lf 6241738765)) (node (lf 2105585) (lf 828739301008605196) (lf 2105585) (lf 2105585)) (lf 3539307)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1135024762163740696) (lf 1368103) (lf 1368103)) (node (lf 16175079569) (lf 666609717040283660) (lf 16175079569) (lf 16175079569)) (node (lf 2072789) (lf 8560181039900245147660) (lf 2072789) (lf 2072789))) (node (node (lf 80396297311661228071944203) (lf 878301994170105896) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8633913991695749628042) (lf 8855274917277769089064) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16711950551) (lf 127550328922148) (lf 16711950551) (lf 16711950551)) (node (lf 17249050845) (lf 990900775847247908) (lf 17249050845) (lf 17249050845))) (node (node (lf 10134659219) (lf 138551351337084) (lf 10134659219) (lf 10134659219)) (node (lf 66524279021593) (lf 9150666020136072118318) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827035) (lf 120959097602108) (lf 1827035) (lf 1827035)) (node (lf 3408153) (lf 7305793459875714990136) (lf 3408153) (lf 3408153))) (node (node (lf 51131384569869) (lf 7895990169053459496976) (lf 51131384569869) (lf 51131384569869)) (node (lf 116561454579844) (lf 963883575726948424) (lf 116561454579844) (lf 116561454579844)) (node (lf 136355080093864) (lf 7305676339897124077576) (lf 136355080093864) (lf 136355080093864)) (lf 3424585))) (node (node (node (lf 2483134469) (lf 105564056190992) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707362447522) (lf 864786796436111388) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438020456222074355730) (lf 909832137485139980) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 828743699323617300) (lf 2039929) (lf 2039929))) (node (node (lf 9731940491) (lf 878301994572759086) (lf 9731940491) (lf 9731940491)) (node (lf 1071961176664227982) (lf 1116985074618269736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003407855819) (lf 860285396771553322) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056431) (lf 828753594928267302) (lf 2056431) (lf 2056431))) (node (node (lf 117108525670547) (lf 1117005970372755534) (lf 117108525670547) (lf 117108525670547)) (node (lf 67624059232307) (lf 7896161326730020814902) (lf 67624059232307) (lf 67624059232307)) (node (lf 876647) (lf 945864779774967878) (lf 876647) (lf 876647)) (node (lf 3178789) (lf 8117459212916736180292) (lf 3178789) (lf 3178789))) (node (node (lf 990878240020267148) (lf 1080969473349779472) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035941177349128326) (lf 1135043453861691464) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2072811) (lf 7453313342881852227592) (lf 2072811) (lf 2072811)) (lf 3293523))) (node (node (node (lf 9597689991) (lf 107214866432024) (lf 9597689991) (lf 9597689991)) (node (lf 26940786647049) (lf 927827290380369948) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132995510293) (lf 860288693830090772) (lf 51132995510293) (lf 51132995510293)) (node (lf 2040041) (lf 8560280123490093989908) (lf 2040041) (lf 2040041))) (node (node (lf 9731956871) (lf 107214598111286) (lf 9731956871) (lf 9731956871)) (node (lf 11289920815357025861650) (lf 9150666016837537234984) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8389369947) (lf 108864469516336) (lf 8389369947) (lf 8389369947)) (node (lf 17249050849) (lf 7305793452179133595690) (lf 17249050849) (lf 17249050849))) (node (node (lf 14429905047) (lf 1117015863829921888) (lf 14429905047) (lf 14429905047)) (node (lf 1423205656064114716) (lf 113262583201864) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7047258149) (lf 5460866824533992112136) (lf 7047258149) (lf 7047258149)) (lf 3408175)) (node (node (lf 1564827) (lf 819747494782369816) (lf 1564827) (lf 1564827)) (node (lf 58829174300683) (lf 9298240000213807661152) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040714415) (lf 8560280116893024223240) (lf 16040714415) (lf 16040714415)) (lf 3440993))) (node (node (node (lf 40134926082057) (lf 878297595318222876) (lf 40134926082057) (lf 40134926082057)) (node (lf 1044936279962468488) (lf 864786797241417768) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121510330671253) (lf 12818186276) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315739) (lf 111055640854564) (lf 16846315739) (lf 16846315739))) (node (node (lf 10035244958226898321416) (lf 12886237256) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93696104730989123407855638) (lf 981890283560714286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733455517) (lf 1044932977064927282) (lf 121510733455517) (lf 121510733455517)) (node (lf 3178761) (lf 945863679390810160) (lf 3178761) (lf 3178761))) (node (node (lf 10537361547) (lf 702640711539064848) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 1117009268706312276) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 765686706262540296) (lf 1908841) (lf 1908841)) (lf 3522875)) (node (node (lf 12953329809) (lf 113262583201816) (lf 12953329809) (lf 12953329809)) (node (lf 182525104783372) (lf 860288693024784392) (lf 182525104783372) (lf 182525104783372)) (node (lf 2056435) (lf 945832893065068556) (lf 2056435) (lf 2056435)) (lf 3457393))))) (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 319523) (lf 131954281152536) (lf 319523) (lf 319523)) (node (lf 12322920488879339913230) (lf 891817738707189768) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 7305739392490930634764) (lf 16846315731) (lf 16846315731))) (node (node (lf 92918464454789) (lf 107212853280796) (lf 92918464454789) (lf 92918464454789)) (node (lf 58827831861259) (lf 8855220874082240544808) (lf 58827831861259) (lf 58827831861259)) (node (lf 12618104422856248672278) (lf 12818284580) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298289549712696230074) (lf 101159096746020) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956877) (lf 116561118134339) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669479) (lf 1008901980485648430) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053717661) (lf 891813887665029176) (lf 139103053717661) (lf 139103053717661)) (node (lf 3522827) (lf 1044943972181000240) (lf 3522827) (lf 3522827))) (node (node (lf 12550627467) (lf 6715371526736136437776) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 1008926176184107098) (lf 1630403) (lf 1630403)) (node (lf 66527500509225) (lf 891787497707962376) (lf 66527500509225) (lf 66527500509225)) (lf 3195205))) (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 864783497901178908) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131956429406352) (lf 860280996711710732) (lf 131956429406352) (lf 131956429406352)) (node (lf 7986667575) (lf 828743699055018004) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476787339) (lf 927848736896958504) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 963875884648546344) (lf 26941189316623) (lf 26941189316623)) (node (lf 16644833492) (lf 105014501015590) (lf 16644833492) (lf 16644833492)) (node (lf 1056879) (lf 1044956066809085988) (lf 1056879) (lf 1056879))) (node (node (lf 14161207443) (lf 116561319460936) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719529) (lf 954868686333313078) (lf 106115288719529) (lf 106115288719529)) (node (lf 1585320401457348640) (lf 909834889686761540) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3375389) (lf 8117459206319666413624) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663780156267462668) (lf 864791193677381648) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 47833655336967) (lf 1008922871206674504) (lf 47833655336967) (lf 47833655336967)) (node (lf 1958123) (lf 74770817613832) (lf 1958123) (lf 1958123)) (lf 3244363))) (node (node (node (lf 9463472261) (lf 981891930814890000) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 819740898920677404) (lf 26940786663461) (lf 26940786663461)) (node (lf 133605361377491) (lf 990868890211549196) (lf 133605361377491) (lf 133605361377491)) (node (lf 1693419988264484920) (lf 8560117993903508357140) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10537246853) (lf 954858789453594670) (lf 10537246853) (lf 10537246853)) (node (lf 62125695639569) (lf 8043735271623384268840) (lf 62125695639569) (lf 62125695639569)) (node (lf 8191345281055680184474) (lf 909832139498405930) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958079) (lf 8560172046994641551398) (lf 1958079) (lf 1958079))) (node (node (lf 14295408773) (lf 981902379597906006) (lf 14295408773) (lf 14295408773)) (node (lf 138001260109995) (lf 927847088837476410) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 945866978798223434) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 8560280149878373056580) (lf 3326245) (lf 3326245))) (node (node (lf 221199) (lf 1080943082922901520) (lf 221199) (lf 221199)) (node (lf 57729259986953) (lf 8855446074954330406990) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584210991) (lf 990866690986704904) (lf 7584210991) (lf 7584210991)) (lf 3359063))) (node (node (node (lf 13355835527) (lf 117658683621400) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061833) (lf 1116978477548503068) (lf 31339370061833) (lf 31339370061833)) (node (lf 1745107) (lf 891817739512496148) (lf 1745107) (lf 1745107)) (node (lf 17249018041) (lf 909818389160312868) (lf 17249018041) (lf 17249018041))) (node (node (lf 11745222791) (lf 1116999922186387510) (lf 11745222791) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 819750794525327406) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555767837) (lf 127556167467056) (lf 53332555767837) (lf 53332555767837)) (node (lf 17248952545) (lf 909824986230177840) (lf 17248952545) (lf 17248952545))) (node (node (lf 31338296188937) (lf 1135039060579942512) (lf 31338296188937) (lf 31338296188937)) (node (lf 516143) (lf 131954281152584) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 7305541231908302716936) (lf 6912794663) (lf 6912794663)) (lf 3227955)) (node (node (lf 8191210140627507527822) (lf 1134999473395925016) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173398212802) (lf 860264503768612872) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657395039200722992) (lf 747674506507878412) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3162467)))) (node (node (node (node (lf 155655) (lf 3473785) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 123151745351704) (lf 1400995) (lf 1400995)) (node (lf 16040714439) (lf 945860934235734024) (lf 16040714439) (lf 16040714439)) (node (lf 2040051) (lf 1044912086343712780) (lf 2040051) (lf 2040051))) (node (node (lf 92368171745412) (lf 1008895937198424092) (lf 92368171745412) (lf 92368171745412)) (node (lf 10994736881380117200906) (lf 819747495990444072) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14430134423) (lf 108858027065380) (lf 14430134423) (lf 14430134423)) (node (lf 14020102025499227422780) (lf 120952453562404) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10805715085) (lf 119859855229018) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925142) (lf 8265069182209072152622) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135028616763703452) (lf 1044940129259290680) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3457297) (lf 7748515314347014651954) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 8264898028930557345808) (lf 1286173) (lf 1286173)) (node (lf 5704851525) (lf 1080987068757049440) (lf 5704851525) (lf 5704851525)) (node (lf 136905372803303) (lf 6789149491433807593480) (lf 136905372803303) (lf 136905372803303)) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 878287698908119056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 7895963154052764991516) (lf 100616656707719) (lf 100616656707719)) (node (lf 47834460741651) (lf 860288693293219852) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712130743) (lf 6789149498030877360148) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624500363) (lf 1008913530189774888) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943849737030778894) (lf 1116998271979421736) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51133398212635) (lf 909832139229970470) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457138689183988937637950) (lf 828753594659766310) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 7748434236364146507923) (lf 136352529055816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 1080969475899916342) (lf 16711688377) (lf 16711688377)) (node (lf 1843421) (lf 990899682979577924) (lf 1843421) (lf 1843421)) (node (lf 3490077) (lf 8560280143281303289912) (lf 3490077) (lf 3490077))) (node (node (lf 88521223348365) (lf 837748700360425488) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821732469624815622) (lf 1008923970718318664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 990866690986606600) (lf 16040943819) (lf 16040943819)) (lf 3408207))) (node (node (node (lf 13221601413) (lf 1116999919636250640) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061863) (lf 954868684588482588) (lf 31339370061863) (lf 31339370061863)) (node (lf 8929188018558074372242) (lf 81370236092436) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130745) (lf 990873288056471572) (lf 16712130745) (lf 16712130745))) (node (node (lf 1140973575) (lf 1116988376039227438) (lf 1140973575) (lf 1140973575)) (node (lf 1369155862660448272) (lf 9298113868637915480104) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1810525) (lf 1044940128319766570) (lf 1810525) (lf 1810525)) (node (lf 8658067569) (lf 801734195516145706) (lf 8658067569) (lf 8658067569))) (node (node (lf 5838675991) (lf 1135024766928781398) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998078634) (lf 1080969476168351802) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925315) (lf 1044946171204460618) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 8560280157574954451026) (lf 3309863) (lf 3309863))) (node (node (lf 1319067) (lf 8855446040869469945872) (lf 1319067) (lf 1319067)) (node (lf 1477237857281671176) (lf 8855446078252865290324) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16175194343) (lf 8117450172732132589576) (lf 16175194343) (lf 16175194343)) (lf 3391835))) (node (node (node (lf 7305658333200028598407) (lf 123158389325848) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 9298113862040845713436) (lf 101716168335497) (lf 101716168335497)) (node (lf 14832804037) (lf 945837291984273428) (lf 14832804037) (lf 14832804037)) (node (lf 8389615675) (lf 93462515236900) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187857) (lf 927848738104918074) (lf 1187857) (lf 1187857)) (node (lf 1515669) (lf 837765193034842158) (lf 1515669) (lf 1515669)) (node (lf 8389369941) (lf 882803389875388466) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 909828284765110320) (lf 3162371) (lf 3162371))) (node (node (lf 10330428900450345598984) (lf 783705503086870544) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564847) (lf 963883582840553550) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 6789068426640514777096) (lf 15638257831) (lf 15638257831)) (lf 3506487)) (node (node (lf 6509830173) (lf 1080959575597105176) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 105012487553032) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974511) (lf 990868890009763852) (lf 1974511) (lf 1974511)) (lf 3211625)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 10773348921001831055364) (lf 1008922871206674456) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16175079631) (lf 1044940126038065160) (lf 16175079631) (lf 16175079631)) (node (lf 16980582613) (lf 8560172032700990390284) (lf 16980582613) (lf 16980582613))) (node (node (lf 2885787659) (lf 1135014318951071772) (lf 2885787659) (lf 2885787659)) (node (lf 12550758539) (lf 9297978760649094119464) (lf 12550758539) (lf 12550758539)) (node (lf 9076798001593970114710) (lf 120959097602084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599005) (lf 945863679390810148) (lf 16980599005) (lf 16980599005))) (node (node (lf 3422724115) (lf 131954483134576) (lf 3422724115) (lf 3422724115)) (node (lf 31339772715033) (lf 9298113871936450363438) (lf 31339772715033) (lf 31339772715033)) (node (lf 778327) (lf 108864469516348) (lf 778327) (lf 778327)) (node (lf 3293461) (lf 891813885987225656) (lf 3293461) (lf 3293461))) (node (node (lf 33537050976269) (lf 6862972500923845558288) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681115941660810297348) (lf 1135039060378615920) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136355549880550) (lf 8560036922513145774088) (lf 136355549880550) (lf 136355549880550)) (lf 3293511))) (node (node (node (lf 2483101701) (lf 878297594512916496) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 9150341751067296202780) (lf 127005875364007) (lf 127005875364007)) (node (lf 102157552558725185994768402) (lf 882782499154460684) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781943) (lf 945837291111579668) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946296333) (lf 1134999476013858856) (lf 1946296333) (lf 1946296333)) (node (lf 855780147877691534) (lf 963862685005971496) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733439179) (lf 1044940128051331110) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105567) (lf 990883183661023270) (lf 2105567) (lf 2105567))) (node (node (lf 10182981044251920580612) (lf 981897981551394894) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1531963) (lf 1008906378532159542) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 909835989198389318) (lf 843877) (lf 843877)) (node (lf 3473695) (lf 990900775847247932) (lf 3473695) (lf 3473695))) (node (node (lf 8117288054694580748428) (lf 954868683783176208) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023044231) (lf 1135030259721961544) (lf 127008023044231) (lf 127008023044231)) (node (lf 15772246187) (lf 828737102253850632) (lf 15772246187) (lf 15772246187)) (lf 3162451))) (node (node (node (lf 2617319431) (lf 95668450738200) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 1080969474155085852) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132995625029) (lf 105013292957716) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018089) (lf 8117459186528457113620) (lf 17249018089) (lf 17249018089))) (node (node (lf 3154239495) (lf 878304194132918326) (lf 3154239495) (lf 3154239495)) (node (lf 11289668611578869858322) (lf 8855446054063609479208) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6241869909) (lf 12818284592) (lf 6241869909) (lf 6241869909)) (node (lf 8657969249) (lf 7231952432688632627242) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429642899) (lf 1135026965952036954) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 1080966172667084858) (lf 68723570860061) (lf 68723570860061)) (node (lf 1597603) (lf 1044950569250971730) (lf 1597603) (lf 1597603)) (lf 3244331)) (node (node (lf 1826977) (lf 105563585478680) (lf 1826977) (lf 1826977)) (node (lf 7181393995) (lf 8265123247394833252438) (lf 7181393995) (lf 7181393995)) (node (lf 16040943791) (lf 8117477194329896861704) (lf 16040943791) (lf 16040943791)) (lf 3318163))) (node (node (node (lf 22541666230281) (lf 756694358065217564) (lf 22541666230281) (lf 22541666230281)) (node (lf 101166412513416) (lf 9150666010240467468316) (lf 101166412513416) (lf 101166412513416)) (node (lf 14295802005) (lf 1044916484390510612) (lf 14295802005) (lf 14295802005)) (node (lf 16980599019) (lf 4026925092) (lf 16980599019) (lf 16980599019))) (node (node (lf 26940249612297) (lf 1080971125435793466) (lf 26940249612297) (lf 26940249612297)) (node (lf 30239992635415) (lf 927847088032170030) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709890978005) (lf 990896933328093234) (lf 123709890978005) (lf 123709890978005)) (node (lf 3293443) (lf 127550328635440) (lf 3293443) (lf 3293443))) (node (node (lf 6107144219) (lf 6198808649475800924176) (lf 6107144219) (lf 6107144219)) (node (lf 140750441922720) (lf 1135020368680943694) (lf 140750441922720) (lf 140750441922720)) (node (lf 16577781927) (lf 8117233999950018412552) (lf 16577781927) (lf 16577781927)) (lf 3391803)) (node (node (lf 10805813393) (lf 105565598990360) (lf 10805813393) (lf 10805813393)) (node (lf 6241689613) (lf 105012487651336) (lf 6241689613) (lf 6241689613)) (node (lf 1990771) (lf 882782497342357516) (lf 1990771) (lf 1990771)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 1008926169741606936) (lf 30239724216359) (lf 30239724216359)) (node (lf 16107962574) (lf 105012755988492) (lf 16107962574) (lf 16107962574)) (node (lf 138555110080724) (lf 8117477196528920117260) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 9597722763) (lf 837761900606865448) (lf 9597722763) (lf 9597722763)) (node (lf 1400973) (lf 9150422822457658785832) (lf 1400973) (lf 1400973)) (node (lf 16711950549) (lf 860280998456541222) (lf 16711950549) (lf 16711950549)) (node (lf 17249050845) (lf 1044943972181000228) (lf 17249050845) (lf 17249050845))) (node (node (lf 10403094675) (lf 138551351017539) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289750265880) (lf 9298239972726016966702) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1827031) (lf 120952655151164) (lf 1827031) (lf 1827031)) (node (lf 3424537) (lf 7453367412465659838520) (lf 3424537) (lf 3424537))) (node (node (lf 85835946946058649289785356) (lf 8264925050528321617936) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 116561454579844) (lf 981897974504865864) (lf 116561454579844) (lf 116561454579844)) (node (lf 136355549880488) (lf 8117333079141820743688) (lf 136355549880488) (lf 136355549880488)) (lf 3457353))) (node (node (node (lf 4630618117) (lf 107215269789712) (lf 4630618117) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 783712101901647900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410953392339) (lf 909804096918732812) (lf 120410953392339) (lf 120410953392339)) (node (lf 70926621024313) (lf 7231952420594004721684) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10537246859) (lf 837765199141748782) (lf 10537246859) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 1134999473396187176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410684874907) (lf 105014769451050) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056383) (lf 7231952430489609371686) (lf 2056383) (lf 2056383))) (node (node (lf 14295408787) (lf 1135020368882270286) (lf 14295408787) (lf 14295408787)) (node (lf 33539064422427) (lf 8855392018564662329398) (lf 33539064422427) (lf 33539064422427)) (node (lf 942183) (lf 990900782491205702) (lf 942183) (lf 942183)) (node (lf 3195173) (lf 8117477227315245695044) (lf 3195173) (lf 3195173))) (node (node (lf 990879889489035404) (lf 1116998270368808976) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1035945575395639430) (lf 8043735292514105196622) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2072817) (lf 8117396129536604045320) (lf 2072817) (lf 2072817)) (lf 3342675))) (node (node (node (lf 10134560903) (lf 12886237208) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128485) (lf 963856087936204828) (lf 57727649128485) (lf 57727649128485)) (node (lf 1531274456545771540) (lf 81368088805396) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16712016057) (lf 91262686642212) (lf 16712016057) (lf 16712016057))) (node (node (lf 11745239183) (lf 927848737836482614) (lf 11745239183) (lf 11745239183)) (node (lf 12550856883) (lf 9298239969427482083368) (lf 12550856883) (lf 12550856883)) (node (lf 6241869853) (lf 108858027065392) (lf 6241869853) (lf 6241869853)) (node (lf 17249050817) (lf 8117450191423830261802) (lf 17249050817) (lf 17249050817))) (node (node (lf 963870385950048390) (lf 1117015865977405536) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 173731159187484) (lf 116561118134344) (lf 173731159187484) (lf 173731159187484)) (node (lf 6778560549) (lf 630578717038575624) (lf 6778560549) (lf 6778560549)) (lf 3506479)) (node (node (lf 1826971) (lf 105564390883352) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 9298276037806919712880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855513644349823500462) (lf 666609713080860684) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473761))) (node (node (node (lf 79790579942186610048679940) (lf 878301993364799516) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1044936279962468488) (lf 783718698971414568) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14832803989) (lf 105015306240036) (lf 14832803989) (lf 14832803989)) (node (lf 16846315707) (lf 115454224236580) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035244966473436872716) (lf 12885491779) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 93696104730989123407757334) (lf 1008911881324986414) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766813) (lf 105015708975160) (lf 139103053766813) (lf 139103053766813)) (node (lf 3211529) (lf 990899676335603760) (lf 3211529) (lf 3211529))) (node (node (lf 12550643867) (lf 8043483056850111528976) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 1135023667215827028) (lf 581699) (lf 581699)) (node (lf 62129454243913) (lf 74770012209160) (lf 62129454243913) (lf 62129454243913)) (lf 3277117)) (node (node (lf 15100813457) (lf 116561118134296) (lf 15100813457) (lf 15100813457)) (node (lf 1695823) (lf 828737104602660872) (lf 1695823) (lf 1695823)) (node (lf 1990867) (lf 990868890009862156) (lf 1990867) (lf 1990867)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (node (lf 352291) (lf 136352327729176) (lf 352291) (lf 352291)) (node (lf 13893198023) (lf 891787499385962504) (lf 13893198023) (lf 13893198023)) (node (lf 16846315699) (lf 7453313345080875483148) (lf 16846315699) (lf 16846315699))) (node (node (lf 756683911430455428) (lf 927848736091652124) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994520702000933650442) (lf 9150368779262130241576) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12618104422856248573974) (lf 107764957872164) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 882806686598234148) (lf 2072701) (lf 2072701))) (node (node (lf 9731956873) (lf 116561320345684) (lf 9731956873) (lf 9731956873)) (node (lf 135801968418983) (lf 1080959575597318190) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232520916) (lf 945860937456959544) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3293453) (lf 990902974870536240) (lf 3293453) (lf 3293453))) (node (node (lf 14698111115) (lf 6862945479326081286160) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 1080983770222166106) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820840) (lf 990866690986508296) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3260741))) (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 100617059377319) (lf 756690504137375772) (lf 100617059377319) (lf 100617059377319)) (node (lf 16107962512) (lf 76972189679628) (lf 16107962512) (lf 16107962512)) (node (lf 16712130803) (lf 882786895388770324) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624270987) (lf 963877533915988008) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060967) (lf 981890283158061096) (lf 61026184060967) (lf 61026184060967)) (node (lf 1794139) (lf 882810541465698342) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 765703199339659302) (lf 1007735) (lf 1007735))) (node (node (lf 12013756563) (lf 119859854393416) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 963875885588070454) (lf 136902151184567) (lf 136902151184567)) (node (lf 12987084341976450695200) (lf 909834883244310596) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3391773) (lf 8560181064089500958776) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736230924) (lf 819734301850910736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217821735768226848834) (lf 1080980466318344264) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2056427) (lf 882780298319101960) (lf 2056427) (lf 2056427)) (lf 3391821))) (node (node (node (lf 10000343173) (lf 1008895936393117712) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174565) (lf 864793393505976348) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410953375891) (lf 1044940126306500620) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259417144) (lf 891794094777925652) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 702640716170477700) (lf 1008901984982138926) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1369121227842846736) (lf 8265096200508301541416) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9224371956933029675162) (lf 945860936517435434) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445859000902036996286) (lf 8117477210822571278374) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 954848892909928580) (lf 1008923975214694486) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001260109979) (lf 954868686601748538) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892547) (lf 990902981514461258) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 8117477228414757322822) (lf 3162407) (lf 3162407))) (node (node (lf 188431) (lf 1116971880478736400) (lf 188431) (lf 188431)) (node (lf 57729259970569) (lf 8265105231896812109908) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960527) (lf 1044909887320457224) (lf 7449960527) (lf 7449960527)) (lf 3424599))) (node (node (node (lf 11208417415) (lf 117660831105048) (lf 11208417415) (lf 11208417415)) (node (lf 57728186064937) (lf 1134992876326420508) (lf 57728186064937) (lf 57728186064937)) (node (lf 14295916693) (lf 891794096455729172) (lf 14295916693) (lf 14295916693)) (node (lf 16712016057) (lf 990883183660941348) (lf 16712016057) (lf 16712016057))) (node (node (lf 13892706439) (lf 1135014320695902262) (lf 13892706439) (lf 13892706439)) (node (lf 12416606357) (lf 8264961095818015064110) (lf 12416606357) (lf 12416606357)) (node (lf 8389402717) (lf 127550328922160) (lf 8389402717) (lf 8389402717)) (node (lf 17248952513) (lf 101159096746032) (lf 17248952513) (lf 17248952513))) (node (node (lf 84626873552489231146975240) (lf 1135043458626453624) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1581247) (lf 136352327729224) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 8117197971152999383048) (lf 16040927463) (lf 16040927463)) (lf 3277107)) (node (node (lf 1318945) (lf 105564793585688) (lf 1318945) (lf 1318945)) (node (lf 981897982089117834) (lf 630578720997998600) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323209264) (lf 828739301008506892) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3309923)))) (node (node (node (node (lf 155659) (lf 3506553) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 131948912115736) (lf 1466531) (lf 1466531)) (node (lf 13893165199) (lf 945830694914506760) (lf 13893165199) (lf 13893165199)) (node (lf 16980533461) (lf 7305793435686459179020) (lf 16980533461) (lf 16980533461))) (node (node (lf 92368641532038) (lf 1008913529384468508) (lf 92368641532038) (lf 92368641532038)) (node (lf 12550791339) (lf 7896026211044618059816) (lf 12550791339) (lf 12550791339)) (node (lf 16577650887) (lf 111063492804644) (lf 16577650887) (lf 16577650887)) (node (lf 1711436586065559612) (lf 127550328635428) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 10805715081) (lf 123158188548192) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 8265096203806836424750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232471708) (lf 1044936275599810616) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3490065) (lf 8117450195821876772914) (lf 3490065) (lf 3490065))) (node (node (lf 33537051025429) (lf 9150341744470226436112) (lf 33537051025429) (lf 33537051025429)) (node (lf 6778593349) (lf 1117015865776078944) (lf 6778593349) (lf 6778593349)) (node (lf 132506789404841) (lf 747672308961034248) (lf 132506789404841) (lf 132506789404841)) (lf 3211591))) (node (node (node (lf 1089541) (lf 756694357259911184) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 8043537106642709839900) (lf 127005875314855) (lf 127005875314855)) (node (lf 63228026216531) (lf 828739303625916428) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880279) (lf 828743699055116308) (lf 16577880279) (lf 16577880279))) (node (node (lf 7453250302387237781643) (lf 1080956280485314600) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 1135012670488936488) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033349713947) (lf 945860936248999974) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105595) (lf 91263492030502) (lf 2105595) (lf 2105595))) (node (node (lf 1220629) (lf 138551552344136) (lf 1220629) (lf 1220629)) (node (lf 16711622825) (lf 1116998272918945846) (lf 16711622825) (lf 16711622825)) (node (lf 17248821469) (lf 990899676537126980) (lf 17248821469) (lf 17248821469)) (node (lf 3522845) (lf 891820483057057852) (lf 3522845) (lf 3522845))) (node (node (lf 121506840682637) (lf 8855274904083629555728) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821735768159698950) (lf 1008926169741606984) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 1044909887320358920) (lf 16040943787) (lf 16040943787)) (lf 3440975))) (node (node (node (lf 13221666949) (lf 1135014318145765392) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 963875883843239964) (lf 26940786663433) (lf 26940786663433)) (node (lf 8929206032956583854226) (lf 860278798225293332) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130793) (lf 7305793440084505690132) (lf 16712130793) (lf 16712130793))) (node (node (lf 3154255887) (lf 1116999921649516590) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 9298122875837170237480) (lf 1466419) (lf 1466419)) (node (lf 6510321755) (lf 105015306240048) (lf 6510321755) (lf 6510321755)) (node (lf 8658067553) (lf 882798990016774186) (lf 8658067553) (lf 8658067553))) (node (node (lf 5838659603) (lf 1008926176385433690) (lf 5838659603) (lf 5838659603)) (node (lf 1126004372998078618) (lf 1116998273187381306) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925283) (lf 990907379560972370) (lf 1925283) (lf 1925283)) (lf 3326247)) (node (node (lf 1319063) (lf 9150666003643397701648) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 9298167936022699835476) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 8560172030501967134728) (lf 16175194319) (lf 16175194319)) (lf 3473755))) (node (node (node (lf 1122313) (lf 131954482479128) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 8265105201110486532124) (lf 128105521160359) (lf 128105521160359)) (node (lf 1810645) (lf 990896931314827284) (lf 1810645) (lf 1810645)) (node (lf 8255266875) (lf 990885382684229668) (lf 8255266875) (lf 8255266875))) (node (node (lf 26939175854093) (lf 963877535123947578) (lf 26939175854093) (lf 26939175854093)) (node (lf 12349489300) (lf 7822257252446690033710) (lf 12349489300) (lf 12349489300)) (node (lf 6241820701) (lf 891817741525762098) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 990893079265738800) (lf 3187075) (lf 3187075))) (node (node (lf 10330428900450345582600) (lf 105562780139536) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 106115624272032) (lf 1008919579114340430) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040911047) (lf 666607515668217864) (lf 16040911047) (lf 16040911047)) (lf 3522871)) (node (node (lf 2214797329) (lf 105565330522136) (lf 2214797329) (lf 2214797329)) (node (lf 6241738821) (lf 74773166325768) (lf 6241738821) (lf 6241738821)) (node (lf 17248952553) (lf 1044912086343516172) (lf 17248952553) (lf 17248952553)) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 10773348921001831055364) (lf 1080980466318344216) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15101190289) (lf 1044909887320743944) (lf 15101190289) (lf 15101190289)) (node (lf 2072825) (lf 7453376395475658784780) (lf 2072825) (lf 2072825))) (node (node (lf 5033271307) (lf 783718705078321192) (lf 5033271307) (lf 5033271307)) (node (lf 15772115115) (lf 864793394311282728) (lf 15772115115) (lf 15772115115)) (node (lf 15101255893) (lf 120952655151140) (lf 15101255893) (lf 15101255893)) (node (lf 16980599005) (lf 990899676335603748) (lf 16980599005) (lf 16980599005))) (node (node (lf 5570207763) (lf 136352328081528) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 8855446057362144362542) (lf 66524279136297) (lf 66524279136297)) (node (lf 778319) (lf 111063492804668) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 990893079265771576) (lf 3326229) (lf 3326229))) (node (node (lf 51129237020685) (lf 864786795630805008) (lf 51129237020685) (lf 51129237020685)) (node (lf 14228693186) (lf 1135043458425127032) (lf 14228693186) (lf 14228693186)) (node (lf 1117024664621465768) (lf 765686706665242632) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3342663))) (node (node (node (lf 4630585349) (lf 878301992559493136) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298439) (lf 9297915703657241051164) (lf 127005875298439) (lf 127005875298439)) (node (lf 102158438002440724053245970) (lf 891817738975625228) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 990873288056373268) (lf 16577650871) (lf 16577650871))) (node (node (lf 9887580933094851559428) (lf 1135014319756378152) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1071961176664260774) (lf 1008898681950765096) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003542139091) (lf 1044926379995160614) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105535) (lf 1044926379994775590) (lf 2105535) (lf 2105535))) (node (node (lf 10182981046450943836164) (lf 1008919579315667022) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 33539064487979) (lf 1080963973643829302) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 909835982755938374) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 1044943972181000252) (lf 3490079) (lf 3490079))) (node (node (lf 990879889489084564) (lf 981890281547448336) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1035945575865442498) (lf 1117024657037197384) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980517099) (lf 7231952413996934955016) (lf 16980517099) (lf 16980517099)) (lf 3195219))) (node (node (node (lf 4764803079) (lf 107214061027352) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241161) (lf 1116998271174115356) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995624981) (lf 860285395295158292) (lf 51132995624981) (lf 51132995624981)) (node (lf 2105593) (lf 8560181044298291658772) (lf 2105593) (lf 2105593))) (node (node (lf 5301985295) (lf 105565331415094) (lf 5301985295) (lf 5301985295)) (node (lf 11289920815357227327522) (lf 9150593959243499175976) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 68725718605909) (lf 107764957872176) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050873) (lf 7453313361573549899818) (lf 17249050873) (lf 17249050873))) (node (node (lf 12282159239) (lf 1080987066810892384) (lf 12282159239) (lf 12282159239)) (node (lf 173726931304476) (lf 1116994970222919738) (lf 173726931304476) (lf 173726931304476)) (node (lf 1089999768120737954) (lf 1044956072647655516) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3260715)) (node (node (lf 1269911) (lf 85766739034136) (lf 1269911) (lf 1269911)) (node (lf 6107521035) (lf 9150593986731289870426) (lf 6107521035) (lf 6107521035)) (node (lf 16040911055) (lf 8560199052099731406856) (lf 16040911055) (lf 16040911055)) (lf 3375457))) (node (node (node (lf 40133852274697) (lf 878294296783290396) (lf 40133852274697) (lf 40133852274697)) (node (lf 127555698237606) (lf 6715398561528040243240) (lf 127555698237606) (lf 127555698237606)) (node (lf 1745045) (lf 105014500835364) (lf 1745045) (lf 1745045)) (node (lf 16980599003) (lf 107756703318052) (lf 16980599003) (lf 16980599003))) (node (node (lf 82208726765350394861289480) (lf 1116999922454822970) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 65424633258023) (lf 954868685796442158) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218715) (lf 990889780932476978) (lf 139103322218715) (lf 139103322218715)) (node (lf 3350935) (lf 891820483057057840) (lf 3350935) (lf 3350935))) (node (node (lf 6107389979) (lf 6420169578360718196752) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231119008) (lf 1008922877649223764) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15503777959) (lf 8559955857719852957704) (lf 15503777959) (lf 15503777959)) (lf 3440955)) (node (node (lf 12953329821) (lf 102259413696536) (lf 12953329821) (lf 12953329821)) (node (lf 182525104832580) (lf 860285394489851912) (lf 182525104832580) (lf 182525104832580)) (node (lf 7718199347) (lf 891789696731316236) (lf 7718199347) (lf 7718199347)) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 30239724199943) (lf 1135030259721961496) (lf 30239724199943) (lf 30239724199943)) (node (lf 15034073232) (lf 76972189581324) (lf 15034073232) (lf 15034073232)) (node (lf 2023543) (lf 8560199054298754662412) (lf 2023543) (lf 2023543))) (node (node (lf 10403029131) (lf 878304193193394216) (lf 10403029131) (lf 10403029131)) (node (lf 1392780) (lf 105564391145512) (lf 1392780) (lf 1392780)) (node (lf 15034138836) (lf 105014500917286) (lf 15034138836) (lf 15034138836)) (node (lf 2072797) (lf 990902974870536228) (lf 2072797) (lf 2072797))) (node (node (lf 12013707411) (lf 138551552901244) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 864793395250806838) (lf 12953526455) (lf 12953526455)) (node (lf 1827023) (lf 127556167467068) (lf 1827023) (lf 1827023)) (node (lf 3473689) (lf 7748515317645549535288) (lf 3473689) (lf 3473689))) (node (node (lf 85837127537679366701088780) (lf 8855220860888101011472) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 1008919572671742024) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 8560054936911655288840) (lf 1925227) (lf 1925227)) (lf 3490121))) (node (node (node (lf 2483200005) (lf 107212047974416) (lf 2483200005) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 7822203199355556839452) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605092925651) (lf 945860934504169484) (lf 133605092925651) (lf 133605092925651)) (node (lf 1693423836756623464) (lf 7305739396888977145876) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 86321394720901) (lf 878304193596047406) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189333009) (lf 7822347321140702724136) (lf 26941189333009) (lf 26941189333009)) (node (lf 138003407855771) (lf 882810541734133802) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023663) (lf 8560118003799113007142) (lf 2023663) (lf 2023663))) (node (node (lf 10537312389) (lf 1008922875703066708) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550665754) (lf 8265123229802647207990) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 990900776048754758) (lf 942187) (lf 942187)) (node (lf 3227941) (lf 8560199085085080240196) (lf 3227941) (lf 3227941))) (node (node (lf 270363) (lf 1135012668878323728) (lf 270363) (lf 270363)) (node (lf 8486466157489704943750) (lf 8265096221399022469198) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16913400042) (lf 8560117987306438590472) (lf 16913400042) (lf 16913400042)) (lf 3375445))) (node (node (node (lf 11208302727) (lf 13087801368) (lf 11208302727) (lf 11208302727)) (node (lf 31338833158153) (lf 981870486714122268) (lf 31338833158153) (lf 31338833158153)) (node (lf 1531274456545656852) (lf 105013293056020) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 2039993) (lf 828753594659684388) (lf 2039993) (lf 2039993))) (node (node (lf 13892722831) (lf 1008906383028650038) (lf 13892722831) (lf 13892722831)) (node (lf 12282388627) (lf 9298275998224501112872) (lf 12282388627) (lf 12282388627)) (node (lf 68725718605853) (lf 115455096930352) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018097) (lf 8560172049193664806954) (lf 17249018097) (lf 17249018097))) (node (node (lf 13745439023113) (lf 1135030262339436640) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 117660629778504) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 6789032397843495747592) (lf 1892455) (lf 1892455)) (lf 3211569)) (node (node (lf 1237135) (lf 92363808899096) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 105014501302310) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 666609713886167052) (lf 1974385) (lf 1974385)) (lf 3490145))) (node (node (node (lf 79791760605864921497911300) (lf 105564056289308) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127555698237576) (lf 7600842277067709333544) (lf 127555698237576) (lf 127555698237576)) (node (lf 1761367) (lf 97862910623780) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 120952453464100) (lf 16846250203) (lf 16846250203))) (node (node (lf 10035244966473436872712) (lf 13087801416) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 101717107957927) (lf 1080969475363045422) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218709) (lf 882810542673657912) (lf 139103322218709) (lf 139103322218709)) (node (lf 3293449) (lf 1044942872669356080) (lf 3293449) (lf 3293449))) (node (node (lf 14698127515) (lf 8855139796094808195088) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 981902379396579414) (lf 614467) (lf 614467)) (node (lf 66528037642313) (lf 828737101985251336) (lf 66528037642313) (lf 66528037642313)) (lf 3350935)) (node (node (lf 15101075617) (lf 117660629778456) (lf 15101075617) (lf 15101075617)) (node (lf 61028197556295) (lf 105012487749640) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990835) (lf 1044912086343614476) (lf 1990835) (lf 1990835)) (lf 3506545))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 548869) (lf 548869)) (node (lf 417827) (lf 138551351017496) (lf 417827) (lf 417827)) (node (lf 16040714443) (lf 909832137216704520) (lf 16040714443) (lf 16040714443)) (node (lf 16309182643) (lf 8117396131735627300876) (lf 16309182643) (lf 16309182643))) (node (node (lf 79174032212100) (lf 963877533110681628) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994736881380318601250) (lf 9297942731852075089960) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14430134471) (lf 107758515421220) (lf 14430134471) (lf 14430134471)) (node (lf 1711438235534573660) (lf 990893079265738788) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 88520417976457) (lf 117660831973462) (lf 88520417976457) (lf 88520417976457)) (node (lf 7010591510958326464662) (lf 1116988373153153070) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008927827197329564) (lf 990896933730746424) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3375377) (lf 990907372917112880) (lf 3375377) (lf 3375377))) (node (node (lf 14698373275) (lf 864783497095872528) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 1117012567241195610) (lf 1728707) (lf 1728707)) (node (lf 108807456308923179341512744) (lf 1044909887320260616) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293509))) (node (node (node (lf 1597579) (lf 113262784528419) (lf 1597579) (lf 1597579)) (node (lf 96218610196615) (lf 7600815248872875294748) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728595) (lf 860285394758287372) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 945837291111481364) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476885643) (lf 981891932425502760) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 1008911880922333224) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133398278219) (lf 882796792805621798) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007727) (lf 8117333095634495160358) (lf 1007727) (lf 1007727))) (node (node (lf 14161240211) (lf 123156241842248) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297257) (lf 981890284097585206) (lf 136901614297257) (lf 136901614297257)) (node (lf 12987084341976450695200) (lf 945863686705791044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3440925) (lf 8117477220718175928376) (lf 3440925) (lf 3440925))) (node (node (lf 86322065875085) (lf 8855256889685120040976) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 1117009263874179144) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925323) (lf 891787497708060680) (lf 1925323) (lf 1925323)) (lf 3457357))) (node (node (node (lf 13221568645) (lf 1008913528579162128) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 105563585839132) (lf 22542605918217) (lf 22542605918217)) (node (lf 8929206034056162730178) (lf 1044912086343999500) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1693423836756508728) (lf 909808493555843092) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 1171471) (lf 1008913530592428078) (lf 1171471) (lf 1171471)) (node (lf 1369155862660497448) (lf 8855392010868080934952) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 9224371956933029609626) (lf 945849386612178986) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105473) (lf 8560199068592405823526) (lf 2105473) (lf 2105473))) (node (node (lf 1237015) (lf 1008923977362178134) (lf 1237015) (lf 1237015)) (node (lf 138001260044443) (lf 963875885856505914) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892515) (lf 990902975072010314) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 8560280150977884684358) (lf 3211559) (lf 3211559))) (node (node (lf 778255) (lf 1134986279256653840) (lf 778255) (lf 778255)) (node (lf 1477220814650114056) (lf 8855401042256591503444) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7449731119) (lf 7305793433487435923464) (lf 7449731119) (lf 7449731119)) (lf 3490135))) (node (node (node (lf 13355901063) (lf 119859854393368) (lf 13355901063) (lf 13355901063)) (node (lf 57727649128457) (lf 8265096193911231774748) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832804051) (lf 909832138022010900) (lf 14832804051) (lf 14832804051)) (node (lf 2056315) (lf 1044926379994693668) (lf 2056315) (lf 2056315))) (node (node (lf 13892968591) (lf 105565599850554) (lf 13892968591) (lf 13892968591)) (node (lf 1515699) (lf 8855256906177794457646) (lf 1515699) (lf 1515699)) (node (lf 6510321693) (lf 105015306321970) (lf 6510321693) (lf 6510321693)) (node (lf 17248821441) (lf 882806686598234160) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330320810210796666888) (lf 702640708586242064) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564859) (lf 138551351017544) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 8559919828922833928200) (lf 16577798375) (lf 16577798375)) (lf 3359031)) (node (node (lf 2214830105) (lf 95662343831576) (lf 2214830105) (lf 2214830105)) (node (lf 1053955576127045770) (lf 860268901815189512) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200673840) (lf 882782497342259212) (lf 1657395039200673840) (lf 1657395039200673840)) (lf 3342691)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315073083908046852) (lf 138546787188760) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 16040714383) (lf 990896930509520904) (lf 16040714383) (lf 16040714383)) (node (lf 2072819) (lf 7453367388276404027404) (lf 2072819) (lf 2072819))) (node (node (lf 92368641532036) (lf 1080971123422527516) (lf 92368641532036) (lf 92368641532036)) (node (lf 11745452171) (lf 8855256902879259574312) (lf 11745452171) (lf 11745452171)) (node (lf 14430036119) (lf 115461539381284) (lf 14430036119) (lf 14430036119)) (node (lf 1711438235534327868) (lf 891820483057057828) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 720655664502898824) (lf 123158390112352) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653868811560468630) (lf 8855392014166615818286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 107764957872188) (lf 794719) (lf 794719)) (node (lf 3522833) (lf 8560280139982768406578) (lf 3522833) (lf 3522833))) (node (node (lf 33537051025421) (lf 9297915697060171284496) (lf 33537051025421) (lf 33537051025421)) (node (lf 4899512325) (lf 1135030264285593696) (lf 4899512325) (lf 4899512325)) (node (lf 136904835915945) (lf 7231871349203642138632) (lf 136904835915945) (lf 136904835915945)) (lf 3227975))) (node (node (node (lf 872488965) (lf 878294295977984016) (lf 872488965) (lf 872488965)) (node (lf 127004935774343) (lf 8264898035527627112476) (lf 127004935774343) (lf 127004935774343)) (node (lf 50033618214931) (lf 105012756185100) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880247) (lf 882786895388868628) (lf 16577880247) (lf 16577880247))) (node (node (lf 1155085) (lf 1080971124227833896) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 927833887450136616) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357961242) (lf 990896932522786854) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105591) (lf 882796790993518630) (lf 2105591) (lf 2105591))) (node (node (lf 15944596496389) (lf 954876383787122766) (lf 15944596496389) (lf 15944596496389)) (node (lf 136902151184553) (lf 1135012671428460598) (lf 136902151184553) (lf 136902151184553)) (node (lf 2105569) (lf 1044942878508122180) (lf 2105569) (lf 2105569)) (node (lf 3359007) (lf 990899676335603772) (lf 3359007) (lf 3359007))) (node (node (lf 121506572181645) (lf 105562780532752) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023109831) (lf 1080987063388209224) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 8117369107938839773192) (lf 16846250187) (lf 16846250187)) (lf 3457359))) (node (node (node (lf 882786900221427845) (lf 107212852920344) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57727649128487) (lf 981890282352754716) (lf 57727649128487) (lf 57727649128487)) (node (lf 8929206034056095482002) (lf 747678908379611156) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456441) (lf 8117450179329202356244) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5301739535) (lf 1135002774548742190) (lf 5301739535) (lf 5301739535)) (node (lf 32439284424723) (lf 8265123222106065813544) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725987057755) (lf 97862910623792) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034801) (lf 8117369126630537445418) (lf 8658034801) (lf 8658034801))) (node (node (lf 5838921751) (lf 1080983770423492698) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998013082) (lf 1135012671696896058) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990851) (lf 990907373118521426) (lf 1990851) (lf 1990851)) (lf 3162411)) (node (node (lf 1319055) (lf 9298239956233342550032) (lf 1319055) (lf 1319055)) (node (lf 6107553867) (lf 9150666041026793046100) (lf 6107553867) (lf 6107553867)) (node (lf 16175194287) (lf 7453376393276635529224) (lf 16175194287) (lf 16175194287)) (lf 3490139))) (node (node (node (lf 40133852209159) (lf 136352529055768) (lf 40133852209159) (lf 40133852209159)) (node (lf 128104447402121) (lf 9298140883638609985564) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832803989) (lf 990873288258060308) (lf 14832803989) (lf 14832803989)) (node (lf 8255135803) (lf 97859890708516) (lf 8255135803) (lf 8255135803))) (node (node (lf 26939175854089) (lf 981891933633462330) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499191) (lf 8855274920576303972398) (lf 1499191) (lf 1499191)) (node (lf 68725718556701) (lf 909832140035276850) (lf 68725718556701) (lf 68725718556701)) (node (lf 3219847) (lf 1044936275599491120) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 79169669234704) (lf 1269787) (lf 1269787)) (node (lf 140750441922744) (lf 1080977173152399438) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040911015) (lf 7231790284410349322248) (lf 16040911015) (lf 16040911015)) (lf 3277113)) (node (node (lf 6509830169) (lf 100060390408216) (lf 6509830169) (lf 6509830169)) (node (lf 5033730061) (lf 860278797419986952) (lf 5033730061) (lf 5033730061)) (node (lf 1974505) (lf 8560036924712169029644) (lf 1974505) (lf 1974505)) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 1315106069256880132) (lf 1117009263874179096) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16174932113) (lf 860268902083624972) (lf 16174932113) (lf 16174932113)) (node (lf 2040021) (lf 8117459182130410602508) (lf 2040021) (lf 2040021))) (node (node (lf 5033517067) (lf 878297596123529256) (lf 5033517067) (lf 5033517067)) (node (lf 15771984011) (lf 837761894499958824) (lf 15771984011) (lf 15771984011)) (node (lf 16711868629) (lf 127556167467044) (lf 16711868629) (lf 16711868629)) (node (lf 2105597) (lf 1044942872669356068) (lf 2105597) (lf 2105597))) (node (node (lf 5570453523) (lf 136352529645688) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 9150593962542034059310) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 115461539381308) (lf 1843423) (lf 1843423)) (node (lf 3375385) (lf 1044936275599523896) (lf 3375385) (lf 3375385))) (node (node (lf 51131384569877) (lf 783705504831881232) (lf 51131384569877) (lf 51131384569877)) (node (lf 13222035588) (lf 954876376337989704) (lf 13222035588) (lf 13222035588)) (node (lf 131957033582760) (lf 7231889363602151653384) (lf 131957033582760) (lf 131957033582760)) (lf 3375433))) (node (node (node (lf 1409392645) (lf 878304191582781456) (lf 1409392645) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 6862972507520915324956) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102158438020455122562727954) (lf 891789698409218060) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 1044916484390125588) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86321394720907) (lf 819750800632234030) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 1080956277062434856) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003542139083) (lf 93464864096298) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056439) (lf 8117369124431514189862) (lf 2056439) (lf 2056439))) (node (node (lf 10537312403) (lf 1080977173353726030) (lf 10537312403) (lf 10537312403)) (node (lf 33539064487963) (lf 1135007169977581622) (lf 33539064487963) (lf 33539064487963)) (node (lf 942181) (lf 945864786217418822) (lf 942181) (lf 942181)) (node (lf 3522847) (lf 1044956066809086012) (lf 3522847) (lf 3522847))) (node (node (lf 990879889489084556) (lf 1008911879311720464) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 963883583311200390) (lf 1135039055815114824) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974507) (lf 7305739390291907379208) (lf 1974507) (lf 1974507)) (lf 3277139))) (node (node (node (lf 4765048839) (lf 107214597963800) (lf 4765048839) (lf 4765048839)) (node (lf 31339370061861) (lf 1135012669683630108) (lf 31339370061861) (lf 31339370061861)) (node (lf 46734814781461) (lf 801722103908155412) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018041) (lf 8560235087493820203028) (lf 17249018041) (lf 17249018041))) (node (node (lf 9731956875) (lf 107215270101046) (lf 9731956875) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 9298167911833444024360) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398294557) (lf 107758515421232) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050865) (lf 8117396148228301717546) (lf 17249050865) (lf 17249050865))) (node (node (lf 14429642887) (lf 1080987068958376032) (lf 14429642887) (lf 14429642887)) (node (lf 173731159187514) (lf 8855392020763685584954) (lf 173731159187514) (lf 173731159187514)) (node (lf 7047258181) (lf 1044956066809110620) (lf 7047258181) (lf 7047258181)) (lf 3359023)) (node (node (lf 1269903) (lf 783718697226534936) (lf 1269903) (lf 1269903)) (node (lf 7181262859) (lf 9150666047623862812768) (lf 7181262859) (lf 7181262859)) (node (lf 16040911023) (lf 8117513223126915891208) (lf 16040911023) (lf 16040911023)) (lf 3408225))) (node (node (node (lf 40134926016521) (lf 783715955829489692) (lf 40134926016521) (lf 40134926016521)) (node (lf 127554691580040) (lf 6862972514117985091624) (lf 127554691580040) (lf 127554691580040)) (node (lf 14832804037) (lf 105014769303588) (lf 14832804037) (lf 14832804037)) (node (lf 16980598971) (lf 108856349163556) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035172900632860393480) (lf 1135014320964337722) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93694038668630720082395158) (lf 963875885051199534) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709890977949) (lf 1044940128856637490) (lf 123709890977949) (lf 123709890977949)) (node (lf 3482023) (lf 909834881834975280) (lf 3482023) (lf 3482023))) (node (node (lf 10537361555) (lf 864776900026007568) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 1080980471687282772) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 747672307484622856) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506491)) (node (node (lf 15100813469) (lf 12885491736) (lf 15100813469) (lf 15100813469)) (node (lf 182525104832524) (lf 801715506838388744) (lf 182525104832524) (lf 182525104832524)) (node (lf 2023667) (lf 909804095509233676) (lf 2023667) (lf 2023667)) (lf 3441009)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 6420223628153316507676) (lf 56628540203047) (lf 56628540203047)) (node (lf 16107815056) (lf 860278797688422412) (lf 16107815056) (lf 16107815056)) (node (lf 8121147479) (lf 8560280119092047478796) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476770955) (lf 105564391890984) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 927847087629516840) (lf 1433647) (lf 1433647)) (node (lf 16644751572) (lf 860285396503117862) (lf 16644751572) (lf 16644751572)) (node (lf 1056891) (lf 1044946171204288548) (lf 1056891) (lf 1056891))) (node (node (lf 14161191059) (lf 113262784528456) (lf 14161191059) (lf 14161191059)) (node (lf 12416639145) (lf 837769591081353270) (lf 12416639145) (lf 12416639145)) (node (lf 1843297) (lf 891820491177246788) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 8117450199120411656248) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280084) (lf 9150368766067990708240) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834058006599) (lf 963886874261880904) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181262891) (lf 801715503818473480) (lf 7181262891) (lf 7181262891)) (lf 3162443))) (node (node (node (lf 4630683653) (lf 927848735286345744) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 8855220867485170778140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211795902611) (lf 945832893937762316) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872528070710259417144) (lf 7453313349478921994260) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9731940485) (lf 105564794544174) (lf 9731940485) (lf 9731940485)) (node (lf 62125695688745) (lf 8265069178910537269288) (lf 62125695688745) (lf 62125695688745)) (node (lf 138003407790235) (lf 882798991828877354) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023615) (lf 1044926379994873894) (lf 2023615) (lf 2023615))) (node (node (lf 117108525670533) (lf 1080980471888609364) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124558541550600218) (lf 9298167919530025418806) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 1044943978019749958) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 8117513256112264724548) (lf 3260709) (lf 3260709))) (node (node (lf 270351) (lf 963849490866438160) (lf 270351) (lf 270351)) (node (lf 57729259987013) (lf 8265105228598277226574) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 882780298319200264) (lf 1957999) (lf 1957999)) (lf 3391829))) (node (node (node (lf 13355786375) (lf 13086818328) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999397) (lf 1008892084880998428) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832804051) (lf 882810540257738772) (lf 14832804051) (lf 14832804051)) (node (lf 17249018089) (lf 91263491948580) (lf 17249018089) (lf 17249018089))) (node (node (lf 11745222795) (lf 1008913531129298998) (lf 11745222795) (lf 11745222795)) (node (lf 16308953267) (lf 6863008546213539004462) (lf 16308953267) (lf 16308953267)) (node (lf 6510321749) (lf 120959097602096) (lf 6510321749) (lf 6510321749)) (node (lf 17249018081) (lf 8560181056392919564330) (lf 17249018081) (lf 17249018081))) (node (node (lf 31337759301653) (lf 1135030264486920288) (lf 31337759301653) (lf 31337759301653)) (node (lf 516155) (lf 119859653066824) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 630578718649188360) (lf 7047274567) (lf 7047274567)) (lf 3244337)) (node (node (lf 1564823) (lf 1080956277062172696) (lf 1564823) (lf 1564823)) (node (lf 120410416439435) (lf 105014769737770) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723048) (lf 6789068428839538032652) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3514795))) (node (node (node (lf 79791760605869319544422404) (lf 107215269888028) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 7822203205952626606120) (lf 1400875) (lf 1400875)) (node (lf 65426781003847) (lf 105015708942372) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846250171) (lf 127550328537124) (lf 16846250171) (lf 16846250171))) (node (node (lf 10035244966473436856328) (lf 113262583898190) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 101717107957911) (lf 1116998272382074926) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890928797) (lf 882806688410271800) (lf 123709890928797) (lf 123709890928797)) (node (lf 3326217) (lf 945864778902454320) (lf 3326217) (lf 3326217))) (node (node (lf 12550627475) (lf 9297861653864642740240) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 1080981571198910550) (lf 680003) (lf 680003)) (node (lf 66528037642281) (lf 74770817515528) (lf 66528037642281) (lf 66528037642281)) (lf 3547567)) (node (node (lf 1008911880453062800) (lf 119859653066776) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 43435743043599) (lf 882810539452432392) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 828739301277106188) (lf 16577880275) (lf 16577880275)) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p27842 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dbe3f9876e8f4720043d1475f90021d7a3aec8110eb914fe407853e8dd7203c37547b3901e1eca355c8250d551f9641086aa8fc7208c3554737903a1aaa2d0c7f10b4114fe3f1853e8e6b1f9c29f47338fca14fa0e4c73503911cc639981c88e5f1cdc0e447038e620722380c72f0391026638180988de71c0404c400f8de6003a375c6eb001d11e602684791ec90d061af8340867b0d7c19e433f86be0cfa257c511095d120e2898482890b144c24244038a2a100a21bc37f086d149628785248a43143c29045238a1e148a80ec51920393a4e1b38e9287330e041cc408f8a32023a1b8c36506e13fde1048ff687370e041cd4fed86ce3fb27fec3871ff940060f885269fa7167c7e94fa7870a3e9a7d7c3851f5d3dce1b58f729ed70d9c7b54f5d89f63d7215ac36b05690aee1b582ba8823147420844c18a3213021cac38107290fae1c283ea87cb0e141f243e3870a0f8a184c36906110c361b4830c861f0da41874447870e111a1a8c36706a10d2e1b3834a86930d9c1a4423d841208f211cc209047108fe104823e889f0e1c2274449870e112211bc209046d0eee1c183ba8927146c249430786d20c1a185c36906150b8e10682e28533082c14c43b987060ee21dac38307690ede1c183b687cf0e141f343e9870a0fa2226c38708990dbe1b2836e86db0d941b644c98a321322262c5190989130e28c84c2898f14642634f55870a3d521dec3830779154e2a99000a05307d47e14f8986d23e22813c04b072d11ce0268472a04b05a4811c7d90e37202438d5021807e0e4a3e3c7df0f8d1da64048768a03f07d41b9501d830a023a1dec0690aea0ef280dc0e301be00aa1c9c379072540664fb8b2106262a72225c3870895405e1b580db1ee5405606b81e28e5b1dfc396501382ea19bc21484ae9d2719dc1a54e279c4e3a4c71284551d2914a628785288733011c1cc50118ad61662807c5cb0b921552806c7d9100f2024403500b8a1e07ac2718524a01340244ed83171511402618c831513d9401e06081b8a00b2ddc5bf8429170935b66b68d59a00a065c0cc8d58a00b35cc0c98d649adb35b46af81951b85112e303844a9fff3ffc502500382f202ec0d8444b8252112a800c545004208f21a6c36706993ffe555831316593ff608f844c9ff7006401080849ff33fd47fbc05d04793fd62b9856f0d893fce146834a85af081c16b4ff185822bfa7f7c387023e112a7f6c6770699389e7f68e2708a638a27f6c45908ae3a821b8c6db06e13fae1c3844a9fd3157c02a858900fe1fb437ec7d30df93f9e2d185549fcb01140454fe3870615a41dc479f841215ac11c47578f3e1d5a7f0c0cd05510d3e1b3834e9fbf0d9c33b834e9fbb05ec0db42b986d60ae27edc36503ea0db27ecc5570b113f5e15a85d38bae174c2aa4fd5878a155c1c94fd3840a025c14547878fa61e1a389c7d30e251c563be87149fa315042a186829eb715d47ad4fcf8ad619ca7e6c6bb0d721adc119830f03ba0aea7e5c3650dce07f41b84fc98da6170c37b4fc78dce07f41b94fc58b860d8c16080cd054d3f0e36d83728a4f143c36985269f8307e41b9474d818202ec3a6806100553efe3a787388dab19cc36a86c49f7b193c33086c49f77025c1444761901e1d827dcc2bf13293ede2aa86090b790be61b082f89f6b207c3ab4fb38a1e149c0ce8fb18fae1c9640a87248ce719cc33885548477082411d4faf81420f9a7adc2091eb50dd61b283749f5b196c2ca4fab82e612c27d4c5c3057e17927d3c0a107d11f763ef87dc9f4b0d9c33f85c90d893e8e28c83670d021b127d0c0db037707e408741b98372072c0dd42158ab208527cfc0a70a8e15142a0829902fe00aa7cec2471f37084c7ccc07d0df71cec40886fa9f2f04240444f95821203127c9c6770d893e463e1881f0e2d3e3e37687809f1b096c1094217840200e410b4f8b8402085a7c4c63502b20c2a7c3c5dd083d3e1608480869f0717b42f486c49f0307ac0e485250e5e207c3ea4f7f826a1c4639f87f30e213df60a5861f1ef705ac7bcc6451eef1c7c3ef880c9eeb073c0e682b90d7a0c327b9c5cf0571200e1b081490c420bec3228767103e200a047c67509890236047801101193dc62c98f6f8c9a197c3624f6d870a16cc05583e69ed719fc1a54f698aaa176c2fc86c49ad3046c08c81e2856f0dac15b47eb8a3a1764208474d834e06ac05d81e302320824062802b034e06ac6b446f58dea1d323a5c74b0f271f4c3c9479f903e1fd23c5c80f0f3d1bb6376878a8f6f1e2c40787e88f4f1fec3d3474f901e1d3a3d0c7510f411bc637887b6800f001c000878d8abe0ea2377c6ef0fd51d9637887648ea31bbc3c642b386d60aca3a3c74710221d427b3c6cf0c8111ce2398f6587020e623a2c80f0e890e5e1c083969ec71d8c3a9c8010ea53d863ed870b8ff61c2a0a9c15302ae00aa7afc15502a200aa1b9c36506e53d7633a817d09893d6e034823c8def1f6c37b87f90bc53d66040808300553d5e0e681d5036d3c9e7ab8f1f07de3c9a7abc3f107e63c6a7aac17902fa0fa2359c6b30d620e0c1c284109ea708240108545047d3d460e781d7036d084e10082129e9f244c41d82c111813d360308d6980ca078a1cdc04b0735356e6ad8d69005e00cc6ed4d699ab635a401c8d589ab700c401b803d1ab5) (q (ReplayFast.packedGroup 6 0xb042f251278b5216f2848c0d521211bee03f86fb0425449606b80d90055448e0b8866b0679445e319830ea21707e419791169f4307e406d8fa122160ada890c14b0c3e120a839c35320e6441c3bac7690ee91dce3b987e4a23f13c48264f039e060f0477e4fa185363e8288ec1f906d9446e12e8e7ea2330cac88bc6e106e9445688a91171d120964777511784ce098473851159b4236f412d8d7ca09b0d4c82651138fb21f6c40387f10c8a1aa42ef5111824600aa887c529220e1db63b687e0a21b3d7c01582dd0615442e3588372a2130b841a6510388c6124a31fc621062e18fa59fc1f906520db250ecbd9143a2cfc8818bb2a1db0c5c8765107862e44160a4862105f5440e2be8802a203056424950ff86a63ffa87ec1ef02d543ee30f8640a1db05248774fa19f423f0437280db03f243b485282910b79048e093812303c543e621d84a094df139427384cd14dd43de023808aa1eb104420d50f3828206c2535c4e509ce137c53550f18026006c04550ef8da241a60f79068a1db0adc15986b10bae0dd4194831d1fed43ae0bd81b0a1d30d9c0bd81e2a1cf05ec1a750a780ea429a872c50121c707dc7ee50e183d21b2c05990809f2f02cc0f48f9721bf3d8407d50ab82f642aa86ec0e304620ae27ead0a101f51c9e287814b1faa14a20cdc17106be07a4393819b01da03c4381871b02c91c9e39387230e361c040778164a18f176486350db83ba0c3a86cc07502d5435e0f58f96a1ab19a434550d38582178a868c045010d433e0a88306a19b1ebc3ed46ab8eda1aaa7ffc6cd1ffd432e80d82b8a1930e1c1c284c2a18f039c15c506da0da1eb2862c18103c542e619183750d5e1ac485c50c38e5a0682395c72b0eed41360b8866b209a0682860c71b0e0542fe16180731fe542f61af87710e020cf40a390bb859a0c2a85cc2250572077418650b7851a40b6073902ca16b01b410c857904f5423e1b3908e9ff33fe4292416d83d604c40b6900aa16705f427b81b6a16304c40ce50798f961f5a832d065072541d683c828d06e6072c0e79074a09f1ae482750af8f861f5429450ad8dca3f020bcc17702f23d62855c28d1fbd41c60b89070a15305dc0bc802aa0e30d4c83850a7829205aa852c1f91f85428e0be81b6a1431c2c398509f84320c3284ec7cb0f55426e2c08077205542660bb8139036905b6811816ca12f37ec6f983ed1bed425631686c4a1270f3c848c5c70801423e33d834d0c031804362508d83ea422e3728372a1131624843c6ef0e75421635882b8a0ef05ec83b5083a1060fcc1f88ef6a1073bec1f78f04a10303342e187fea0ff1e641e4507d83d23e5c82bc35320ad41ee38587db0a4541e614686ad0d620d3c0eb904e9f930b047e45077851a41d682786b9069d41ce0b890718cd60cfa837c79b0fb541b63e28484a0d707c403a90698a52408c0b5506780da086413b50658e861e22831c66f079e12c2830cf5f0619417e06a8402a0bb1a04264505b817e02e401550598c46053c242505782e213a40f587d70e4a02cc0d0505580920312829c51501aa1c02828c0db209f0a3415b504d8d161cb6396881aa09705d4258504980ba08ea823c56b047541160be84c6a087170420050418aea0eea81fc66909611f4681c85e28e43061c34084c68d47059c39087d08bcf0cfc13f82b68bc3179c35185e0a07b036c15b475b8fba1d6a817c0db205d3ec60d08fb10a4940ee3758780a07340cc2945037873e0f2281ac1730cd212be21484aea0671f743fe503181b60a34817c5cf056d40b62ec82b6a05703f438785e48f0b1bc43c250138cd212ba7ffc5250d163fe63f387d69fe73d8407e4fe984aa39fa7f0c0151fd53f5e39b87d49fab1c043ea4fcf83ea0dd27ddc05900b6078a399c00f0e653ee60e487e28fff03ec2f1870f8e1e1ffa7d9c01b01093eae33487de9f3b033c07e4f978d9a3e3627485249f031ddc36684e90fba14927bac5cf05691d36024874c904b143c7c0482386d63f5a410c3c31fd1207e1048ff8903b07ac7d9481580663e72401c3171005204e2889012902300d47ea480f86c63f82404c36b1fe520068048ffe8ff70b0c7dc47f984123f3a3f9c59f1f751f7e2888faa8fa707447ba478d86f61e3210ac20104291f3e0218f968eff15647c642d3840e0b4a107c201041d0a9e1b182a6850f0814143428b840a0a2a144c20505110f6e1be83da874b0dec1d243ab86f60eaa17dc36105f5088e10182228443080c11042a986c60aa217bc36105ed0aae1b182aa842308041084285840a0a1216cc20705b10b5610382d4886b0dfc21a43a786f60e9a1d4c37b07510eb61bd83ac88630dfc218443986fe10e2219c37f086512c628884b088031454200472f8efe1cba04cc77f01311de63bf87788edb1dfc3b647218efe1c82387c77f0e1d07263ef81c88e571f7c39547b18fbe1ec23cec7df0f9d1c363ef870c8efb1f7c3ce471f8fbe1c7a3a1c77d0e851bfe3be86fe801f1f4c00747058fa61c123dcc7d30f711bce3fd86f28fe31fec3fc47af8ff61eba3cdc7fb0f351f0640487c08f8b20243e2479990121e623f3c81510251f2e40a87ca8f7f20543df47a5902a1e923b9c8150ee51cde40f87368e03207c38047c9903e1f223e1c81f0f851ea640f87a88ee3207c3b84767903e1d9a3bdc7f30ef5) (ReplayFast.packedGroup 6 0xdac63f86170c2a182c04c8beb22760174120823f228615043f487ed0b7a1bb43828787016200b401d80870212306a058c3930162127423e83ab074a00241fd841d01d6042460d83f3016a324c0c5850c816314ac20c8c93010e11640228c4881330efc2af8379006a01541348821228605843f487ed18921bb43b086fd05d20ea41d5807d18f6320c067847d040e3fbc64785f5022e14fc16c86eb0b8a0a0c1ec866d066e02c404c85a0a2cf01048aa8212a2cb015403f51638d0a1a746898d3b032e0d6a8b0c03d02c2097437d515f8536422461a83ef1a6545762fd811f08d23faa8acc26b2275455e8438584a2ab1cec3779142a2a741941094caf86ce0da41b5823704720074657409f813e0a628a2c5410aba3ebc1fd83a8980f14ac212478d995a0da41b58237047244ec028801b0a82300c60383e7077e0fec3c6513f995a0da41b5855d0abe08fc02e8c02a1130d9c1b58fa78b6602ac14c4f8780660852677d0870b0d330e2a083e6995f150c171404b81a60e54025839688d7156484482148127145406a81c880971144656836706d20dac0088013002a00b40268047009608dc11f82410a82150c2ae856b05c633bc0498d3f18c6322467685590226084c3a08713026a06542358d3a8127024c6388be7189215641e1805504261ce43a0873b0dda1bf437783a900fa161c1fd8bf581d63e1a049c36706d20b8c228809317d62fd4089820f0e821c4c09a819508d6303a049c36706d20b8c1b58299195e0fa404983f1012a3e9c66183c308d63552661c20100aa0dec1b3836905c6330c37686eb07560454089847d089e33c27d3c46b192533be1b3836b0532311461a8be318363e9c1e1805507ce08541fd87390dda1e323dcc7b90e81330e39c912e8127319c6998cc3180e3234677837b040a024c02a8113196644ba7d3cc45182e30d46138c3917c6306c611837b040e044c02a8097042a32ce0078740995f1aec0ec846108d61312656c36906d632ae2ba8069047d1c4601e81610e2132962d38fa69947021c650c01b0189327e30a84a2993b10147b64c9b865a09d263ad0651f15307e2af83a4969f12cc7d34a4b80be0eea522c5fb12371a7430d44778a5612721aac5f305b1034e0698ca28673017c7c240d398ea11dc6598559067200f47c587410e26454c096836703a207641b5836501a6327c1aa8c1f0362064c5228135066a114464d85a90532004c0558cab1eca32721aac0d3193e0d5419a829b19350d5619c80d3193e31d423b8cb30ab200f47c5873f0ef61ce43b0915306ce0d9416c83550bea065c6568caf08ce2d1409889f281a711dc6598c7506ce0d94173914f194232b412f8a4b01a6246a525cc7508ee32cc1738ca104be453c6568559067200f47c587410e26454c09681d103b20d9460f81b10326288c09a8457228a3292069cc7508ee32cc2ac8339007a3e2c3a0871322a6034c09a845708aa32948ab8cae81a731d423b8cb30ab20ce401e8f8b0e82065c1a98caf01a6115c8ab8ca4923709d454a490386d20dac1b28ae1062e279223bc33918ea04b4481855b194a246c5a78477149607440ec90270365292e1b28471149511de0e881d906ca455c23b81b114952d3e63a89030ab6329419c8b4f195e2f7623b8394969f065c651491b88a231d4481855b227d240e63a8339007a3e2c3a0873f0ef64554069915912060d6c65149039946065c34e8cae8a0f14ac28340d38e26454c63a803d04022f741b3835d06d20dac1b28133026a079c48d8b7b168a2bd459189030c2a05c40a48b7901a6441a48dc71318ea00f48a981350266079c1008bdd06ce0d741b4836b06ca185c30c8b9512362d3c5978b01220e05c40a480d38ed6072406980d1001d4556342915522b3456419c515b8bf6186a8acc4510cb2186c2fd8cad08ae44fa8aacc75067200f47c587410e26454c09a915508da0d9c1b28b4506a6328a8abc477073545562788caea2a704540898cad229e327a8a8c6c91005453e1b38369229b04a430382e2989b169c2de43398672313223cc52b09450ce619c82e9193d0ce61b3836b06720a6c2d48c1f053202ac23c8caa993b0fbc652447987e20fbc23c8cae8673328c19c804518ea326c19a829d193a0e5c652855b00823e2c39c873f0e9e1dec7e9828b06aa0d5c655809103161a148a74003800600141458f6305b1327619a8c750a6a14f42ce859f195602841f48c9d1f1601048a64c9d8e721cfc3b0877b05b20d541ab811709e232b42598cae86730ce464e4bef80f22d02355cb91062e2caa19ccc7517de00cc6518bdd06ce07841ae81d106d20dac1b28259041e1cf43af9151183e043c07889871352268c4ca82cb04e60ce42e1832d12da26ec31091070d9e1aaa8a8cc7517de00cc12c820f0e7e1dec39c874f1946012414d8c9b066a0d547e98357031632ac34280a1229f169c7d785bd082e03128a6c397194911e623c8ca4a29714ac286471182661c4410a51498786157c02a83aaa28f00f409987110425451689e8278a2870efc2af8fd8a283121c7f7513f872a329289ec047072d3ff62fd8ffca2770da41b5913980ba08da869c5c321a544de1af866b0e6d44d61058209056918063028600a26719ac34551318a561072897c03d041d44b605981e9034144ae15b82b9052208a42aa51298b86))) (q (q (ReplayFast.packedGroup 6 0xa0a000c0d3050200022e2cb21062e2d922d0c6590b2510ae1b3836906af17f41714283853a16a414c42818ad6026632c807f8bde164a025c65908f100060258001001f003c2ac85571909003e697855b192d000602580d3195a0004100800f1a5e34fc020809922b2304c02a83c10506084c39c87410e7e1bf43c3877b00fe01f41c98ce303da034c6568d3f009634bc8ac8c1300aa0c441bc8be106ce0d741b4836501de03c4622829b19963474140832d15122a540a485a085032f840698cad03be0d9c1b486bf06d60d941ab8b1d066a33dc8a78ae10502124c6a886eb08562c921abc36706ba0d940a485a106ae45445a645a1866a0cec17b85858ed21c0a141cc1304b2338a04ccd0b0132090412e913b182502666858041195a34fc1b3836504261d0437e8099182601541e0916100fa31c41748cf71a3a338c13e80f1188a2a5414d8282813332b402e809885070cd4665416381d6434204cc16301320a0c6a4416380863e1204cc6c303c20f341f683ef0822355462281092261003e069804b000232b41b4836b001e18e432e86150b8a161468f809902c60f0c2a08bff00ba08fa2c2c5c5195a0da41b580410426459c39d86ef0b0a01b42d0855d04fa08e22c2ccad06d20dac89f8c030b0a01742ee823f0cdb15042de45c58482097c130913b17f11686020821322ce1cec60186ef078a3f620b1ccad1a3e157c10885bd0e7617743778584801f034c0258001195a1aec0ec836906d60d9400781631a3e157c1e18bff227601748ac8241047e33f42a085430b42186c10885bd08a211d4231846d0e821cec2ee8c5f1a4e131469587130dde161401e8115026604d418b84db164d1686342869d1a1e34ac108873f0ef60d6c0cb819918be19b46184163995a0da41b58041077e0f14601913b00ba090411f82130a861cfc3bd81630c361a148b1869d18c6344c69d866d186a06641ad41638d760764231846d098a34ec1f983ed186a3294699400f81a6012c000800f08a2058c0208c7482c7012c069861901320904130913b17fd02660698cad0096347c2af820106d20dac10887390e821cec3a786fd0dde16242c385dd0d9e16f42a085a70b5208fc6918cbd00a201743f98bff0b8600cc04c807c801f034c025800102c6003c1ecc7ef0e8608420b1c36906ca090412f826122760cc45fc400f81a6012c656800f1a3e157c2c4858701a6012c00085dd07a21a7468782110e7e1dec695868506ca0d6c0cb816316b50f4630d83ab8a9216f20b1c04b01a6000462f85c51a1e34ac0b1803300722ffc618820780ba19b20b1c04b0bba034c6568d1f0abe0da41b582130e721d0439f86ed0dfa1dec0b18bff00ba08fc2a085bd0d0a13b41ad400f81a6012c0008cad0082084c3a0873f0f0e1dec1c9800f22be33041038c6305d217146768d131a760cd427684eb06b1081e22b84591a6e291469d400f81a6012c000804104261d043c383930e721bb41bc820106d20dac2af91670b0e1774103812d08ae11641ec831122b2003c0288055047e303c2a0814d8d3a16f2007c6cf07520eac2e0861f21f620343e387b1090607140a6840107a2003a1ecc5dd01a60da41b585a10a8216f4176869d229e3532103c5dd01a6012c00091670abe010410987410f0e0e4c37e87390dda07440ec836906d60d940b1820717ce017411f85410b7a1a740da8c6d09da291a103c2eb040e0da402e85c506ca0f647a98d0687b30fb41f983d90cdb042486843d998720a0e844829c840f171460783ed04fa1e320b1c6cf00aa459403e83a9075607b42e080991206052c87d80b19eee05a204cc2c121a61d5c4074001995a0da41b28c85192e32241df8099040e19b400087950dda1bfc3c083d918920bac63f914517d600d41349143191a4592000cc850132325c103866d195a32241df855f0002312401f83d90f121c5437f81631926116405882410506161a31dc2c115e90a0e6498c4906ce0da41b5863b047e150c6418197050604d231dc241192631240e881d906d6014402e8beb00fa320c0da8c79032e0b0451e4163990a026464b82070cda32b464483bf0abe0da41b5869d0c36150c2a482390b7a09042ee85868003321404c8c97040e19b400085c5192500060008cad19120efc2af82eb104231fc3c486ff228a2fac02a82690752450c2c3916500fa18ec2e08163019e240c16083f30ffd45166568c89077e0da41b2913b0482450c7a9c9f7191b0c5c5904001995a32241df80008cdb32b46448c97077e1fa43f686ed0f0e0f64624866d1042324a5fac5a71f5d20866568c8906d20dac7a9820900020e4c22983ed07e6323c6468c1b0bf6047c2d380a1009215540158051228900066568c8906d20dac000803b006a306c5f5805d047e45141f68c8c8cdb32b46448c97077e1fb43c383d9189217161b4836b05d61a7430d85430b4308e411f805d04f90f6601f839308ae11646478a451925081e6568c89077e0da41b58451016209041038beb00ba08fc2a083d90fd21fb437687870726000401d8c1b228a32341f68c9308f600fc62443d9877e157c2c385dd0c3216f2141c11102260b8c63d42078abe01541df845106f220443c086ed07520fec3c186ef0f121bfc01a807d17ea161a058c36906ca20041988c7e8133197431c8cad1912325c1df855f06d2) (ReplayFast.packedGroup 6 0x33a462f8113007a11443a08713026a065c2368d2a86ab000461c803d1a1e083c08984510e721d043b0871305ae04d42fa81971a4e119c695409f822e027a168c55b00823e2a04fc5f5086d0246164807b013e343c0488c2e8127024c3f1409198ba01042ad8ce70226064439c87410f0e02445fe882119761d143a7800104060bb46368d1d0492158466982a10fe6088468a80570142169c689840507cd02464108cbb06f2000410180530dd6024404b8d150b4e0f9c16883930782101468942d188ae116468b8b4f1a31064600082130486334a04fc2c900f6027c6188c27182e01042ad81131f161ce43a0873f0e861d84389877b05da064416c85f30cba246c30d8c410d0a065c1ac419182260a1409a845708b230f40c88c40850b0cd4611811306f20da41b58365032e0d4c620869d165e2c04168821f8002080c1b3836b043e087439a86eb0b3a024414c409f859201ec04f828486370bc418d428598be33a41768285104232f419a8cd5022600041b3836b04860a848978a770e720cb43b083550c350a1662f800106ce07440ec836b10421a7465e8d2b036a0cd40cb8903146d027e020855b05da3e2c3a08713013e3154142835d08ae1164678819119e50d7662a800106ce0dac32e835d0d3a186c2fd8cf1199a0454150813515da0d4c589435d98aa00040e881d906d633cc0da8197147a0a846664285904232e204fc0410ab63e2c39c87610e9e027c1ae8c75066a10ac14382850a7a003416c442b886a00021aec0410ab63e2c39f877b0e721d84089835d066a0b642f9865d0c361a14215835886bb20841ae43d7858208821aec45908ae331466481918bf6034632e891a813f156c0208b25164e3e2c08983790002080c1ae836906d60d9439c87410e2604d40c8818d17c62c8c57a82f305a2087c10e853f0dd616741eb80d1013e1bcc5ef873097c70d9c1b28b44964f0d9c1b2833516892c96000836706d62084628833515da10d61508c52859301ec60d82c918f510ae098836706ca27ca164cc8300020d9c1b58365104231dc63c833505910d6e08f814480f7453c03d8c851836323c1748c491906115c4108c7706b631e4000836706d60d941508ae915ea28e41a9861916010d6e4108c7703a207640da800106d60d9463c82a108da2bd2164c2a115d104ce3a2822080f7453c000807b0a6e003c2ad8d2705ce0ba42fe8cfd1a1e317c122803d085644bc39c87410f661c4c099845108aa2c9c6954133886a04d423e81971a561964236849e80f7453c000836706d20b241748c03008201ec1ad8c3d182e045422b85fd05ce0b8c6158015003a091410987410e2604cc0b0808717c50d6e1ad8b25229e354422b8115008200041b383690bfa0b9c1718d0b002a007412282130e821c4c0998161010e304a592c659229e2c94228845708b235342fe891a964b0b9c5f38041000208641b383690856084c3a08713026a062c5f882e30a862c94605c04319452fc600a802301892f9e5f3800086b731c462c8001048a0104109873f0ef60d9c1b485fd05c60054011865918ba03140e881d9031606d41ad846d0d0a186a03dcc0305d2302c03d8c1700020914075804104261cf43af8c5317e231d64108c5080f7302c60182c900f631d2593c659123501ee000804101d6091410987410dfa01ec593442b822210aa593c1090622000410c836906ca304c32c8b2699130d4c58e4c7586ce0da42fe82e30046034a605cc0305d20b246058c590082453c1738d0b1a0a045422b85fd042633ec3a08713026a065c683869d0cb211b430d4c5985ce3162636c27106d20d94631c6650661302e000824305ce3342601c2e9059234bc6188c5f1816300a61cc24319a9302e075803d00020b9c67e824504261cf43af8cd517e2302a03dc05302c201ea601cc031817208465e4c0380023354121803d04261ce43a7820305421fcc69180a1070a453c10686bb06ce07641b4836b06ca17f41718ca50b4e00542628555018a29e434e858f09f2186a5f8c2a105892f9e121824519a12f862f785bc813f0d9c1b5809e964f09cc4004b2584e61662164c2e905912916084808c85930b240208001049215e410c836706d2291460b85fd05c6005400e82e7042a316439d86ef164e2c945f34b27800215842bc821906d20d9403683c504f240247ec4a45948a0b2219cc043067129160208001049208543a0878706f215e48a7821906ce0da45228c3d08ae17f440882e317c6005400e82e704ea022a522c0410002092410a87410f0e1c4c522882106f2453c1b38369198a045422b85fd026a2044171818b17e200540118f94948b01040008249042a453c522842b002a00741738d05164e302c02983c522c12c9e2bc800104322c960848275011129163a0878706f215e41b3836908ae20442fe82e305ce007400a800104320dac1b2827501162fcc1508a7885930004124821118621ce439e874f0e8a1d7c5228bff0086208465e8b2519aa00042b0824905420884164805101d6021a592c821197a00042b082490406177466a82a104421fcc08480571a46347c202841e948b1ce43a28c310002158412480530442208465e890385423352410c36706d616a404f480f877e33623ffcc23211230e23d8c55f0b0d1e3602e90d08eaf0b044f247158bf63faa069c36706d6)) (q (ReplayFast.packedGroup 6 0x1b3c2be85df0efa40da7aec1ef1eb946260a4831722c640828c3c38b079546161129183863e09d2242c14b090946060e0881ca2ff3a5c12c8dcca2fb0754187517b82920be28bcc4c7098206047f5517787da37528bacb9114062e2c8b9c6d1221d12161cf861f090920163f38804a21f07bc88751718da614a27c9c6cf1f2545be1c584ed0262393a8b6c4f5098d200e2be88029d1f0f141e18e8ea2d715f47ae5169865240d28b3cb8d1f2a2ca27aec6d31eba14a28b2c12503c53dee31081491ef5458e7bb816aa2bf1b4c83450f9a1f2128a8acc56307593e660198355078601547cc515382b20c328a8c3291f95200e3678802a28b0104109413382661ce28a1c01d010d1df63be87fca28307c42948f619ec203da2f9c5630be5430e3ae873b0425425e84b810e837b048c22641a582e6430c86a41a3834606f40d2513f8382067a89dd0b300d2176463d51318946128422f8492a25705fc7ac426584ca092c73351218632280a88dd11b1b7a093c6c5511b84ce093475e510184c6092c6bb50df808e021a862c05b0925430618f823ea16701a411d50af9aee093c6c34f798c423de469350a780ce123c1dd509783f6106a849c6c91f7318840a48fb8a1071b44840c1ef0a511d1e0a4906884431d1c110507f881601a41dc506f892a0ed26a6c0131a991eb683f87ac8f2f0e7c81b84850f861e5a831d06f0a5141060ee810ea06b07e41ba503388da128a810c6210c893ff617281b09fc7017c7f14fbf869a04847ac4f958d9e18847c9c5df0c8a3e1e40387f69f0b036c1594f5d8fb61fc42ef4f538cca166a6a8c2af0bb5353600d80869a7f072c0eb810e8df300d41e2805317c61be403e4d3b83e606c23c4c4071f5d1e0e02f83b88dff07cc08743d780a61e043c487830e8a1bfc37783d69a6f0b042c3474d84121d32699c5d322551c9e0f787269a5f0b04840400d80f60032693c1ed214d207e89d881e9a3f15947f3486583d62192629c1f118a5346601e8212986b155c61a46f386ce1bca68bc0d5212534560ba90629a27135c81a4d078da2200a669c26f19a531d60aa8c7498ab18d462a428780820a1a682c353224520460fb90b286f30de4408446988d23ff228cc5191eb933de473891906a621f2679d11504ae09946c34cf180be3f92609c5570082304a669c659202133362b285670d890c6e122831a85f3188417c4ccb851a1d82662c525219a100a660c023002a042c0d680c4997705f42624cb980f20c4c87e4ca38a8a164a649c5830afa22b2647c067076d32360ea81cd036531ee2b683b898ef018c0f14c7584560c32638c26304d2446a636c321065a08e2633c00104920914685400d801a30c262ec001048e090c5f9451d8a3a03740f14c5984120e0c2ba867298ab118c880486589a21492431c86310ca15522e8c5d10aa9314e16080cd21be4002628c5fd0c35312628c90c48bcf05bc0eb85e6987b1b4487d4c398da207bc8579120986b0efc8104c2b858603f2613c03d1efe084a611c5dd08351e4e3c98740982f3efc7e9471184c21564388800b22c1120624084849827097c1094c038c2e127237cc7450df12f9e02091528b131bfc3ca43d987b2162237dc0530df5205602988148eff00e43bf4be38ac2014c12a822097bf43040b344ab8aae0f141308588895312ac2548fb8964f01141358b2580ba022a589c04d1ec92bb657685170a36185c2504aed8a2e146c24e4a3d83de28de3688525201a1912240c7c50e0511fe18c8f7c889f146c28e876287ff152422743fd890211fc1ff83fd1f71240e185830d05be208611685548fff1b4c80090330bc91fce1db8011072d1dee150822087af161c1eb807c8ecb169c1f1476380be0eda347c6cd0d1d1d863408187069d1d561a989f28ea7420c84b4735841209d2398c06920811bce36b8f928be7015c110459d8bde16f42a085a50b463ef403f453f84b633ba29ec6750981119e2d383e6886f16cc1f444358a56106a215c50502fa14321d4c5050a1a0d760be84c886b3128c314849c86ab09847c342d78abe0f0c02a83a885ab157c1e1858885a718d4880428b80360f9a143c03900663582142c29303060d2210fc03d066a044c14587550e9e1d9439c82d90a6e3e2a006c00d184d06461218212801b30bc17580410ab63e2c39c874f0ec206440068c230e8a000461582f1048a087c16b853b0be617d41118c3d00ae450461a421f841600040058117044630f42ae83870bf616a42aa400d80020cd400682f105d630aa006c2d505a614f4006828a832311a423d8c3d188217d408b83ed05b20cd43ff4091859201ec0488451050e01042ad8191184e305c61781131f161ce43a087430ec21c4c09a8197050a310416c84670bea30f20c8c3590ab60104228821f18ba064408987390e821ecc389813508a2118c2368d1706aa346210fc0410ab63e2c3a087130e721d3c3a18359043e208462883351fa6319c35d81d908c611b42628ca4843f18643b0837908a20dac1b28113026a065c23684631a9a17d416c82d7066a0d4c664821f16010d662ad804118aa339c7c587410e260d640cb846d19e50d662288135022a118c678435589b6027a143c091059201ec6188ce90002317c1aa8113007a343c1ac8f8b0a6a14dc4108cbd066a44bc16c821b0ec61d4c14343599a1e) (ReplayFast.packedGroup 6 0x45ac4fb5175862245d2829cfbf20a643be35891691405414e7df86b10b7e414c81a8a0113ee2814913916aa0a73efc35885bf062240568b489ed93ee28147ca89ec9f7f168c17b90ef03f63efc060841523aa3e1c0bc85bd0a0206da7dfd0ef0b4610547df831f22e93efe87782f70102472c90282750622414c2d180810106042420a85db1f0e4754358916903f601b435c829d202a3e7c7df81471f4e16f48b68a5303ce05ac38b87a915fa2dbc68b8b84a0a743bc17b91cb20a6020490282750622168c0408083021210542ed8f8723aa1ac48b481fb00da1ae42df829d202a3e7c0a38fbf1f4e16f48b691b702d6079c5238f95148146de36787170e3a1ea43f885df0afa46dc57850538d6245a452a85a321de0bdc08484150bb647540fd9053202b020c04086b9053a40547cf92330699414e87782f701021ac48b48915021210548ea81e72396481413a831100da1ae40a381d502d61c5c14e8fbf165a2bfc5a68b7106c205c482950efa1de03040f986b9053a47c48e990151fae3d5c879922ca3e343bc060829d03e60bdc8e580810d72481413a91ef9ffa3f5c8f850ef8d6245a491790ef05ee472c2d1808301021af48f7873522ea09d42ea92050212487c900829d244a009c3078554a43f48ac35e8a5312262e4c5c5921f221a459c5a5921b1ff147be8778b8b05ee01b4877922f063e47ba917c6b122d243bc5c84ff989d23fe28b3c2db050943be17b91cb01021ae48b381f301820a748778275240a474c7eb90f3036e48b634e83d0a1df459c060829d03e61ac48b482f700da1ae42df8311063e3ff480a814721de457c5c64ffd82f63ff41a651678d6245a417b91cb0b46020403685bf0d7a48b490991670e6a45d413a920524020424917829ca2cf0c4418f923122cd48ce106829305c23d62918d22722d643b4590522d8d6245a417b91cb0b46020403686bd171a295448a810924260a74916917504ea4814900922fa44a009c30785d0a45b1b4c188816d0c322de2909c5a30b7947f636186c1024245928d4c2930159405636186c1244a3f5c80a512b830644aa7dfc2931f7d3f5e05392248d571aac36186c10b7e04340f1815924562e2c57e921f16962e4c5bf850f0a520d8c335861f1fad43be8779166a2eb472c2ed856f04e9418e83183c89f0f151c2a685da969329445a48353171d0bde3588fc10b4617ac17b8415242510ee2be86cf1f0d0bde25182f70bd641042d186bd2426102c8fe42f7853602e406085a30d861ae436085bf0bd6040c08592132396175420a840b04fa09dc25084a30622082410c91a908760e1c091848b20b6078c115818906960b3417b916717190bde8ba86d305ee27dc5b2910f164145d68ba8b2a85ef489c8b8916b0fb228143b48b2d02920bda220c441099148ae3688b8a8883131c220850ca45301547cdc0331f351aae3558a02a44f07ac0f789d298eb31d488652258b5a0a62911c51d083548860f980c1021d487e5c581ef140548762b683b4a0830734820415581b20554035521b9726294c1a98b4aa3530b4c8d491cb04ed486613b827d063e4812598c14b02922cc290bca0103ce2942909c5db2396484a90ac565242715bc13b516797162d842be9166a2231b0c36086bd00d6124c1c39110a3ab15148ea52058d861ae436086b1240948462d583e6a41f15f46ec8f479e8e0f047a1520d81ba106a04ec09d0136078a905c011002603a2904c0630771481e2c18aa8a40b3fd411f5203871627ea900c2db1fda47fe0ea830aa3fb440c25051fb804605128fcd1cf11a944fe09884ef0d9a44fa8ccc4e3233147de268817310493ec62738fb0a01b0ca480651f589b22e1a8f9c3171f2947c687984a2a3df43b4595481d89ce20728f6c31104e547ae18b900ca3d30cac7e551e78ada41fa8f2c5650b2d478e00f83b8a3c3082413951df83e214a28eec5430a92176a8edc159093d46760a4862101614086185830902aa08ea806c1ef233a40343689020a3b3072c1b951d78a5645ba8eac54b0bb5474e0bd91d185b60d328e7c209041a0c2289fc1e70a4a1f643eb871b0e4a44fc0b451cd8a5639028e5c5650b25472619190348ba317542e8519f83da467a8e3c6c90c81408e27181310a46408c0b351c58d861b046b48144a17301240a250b5841a0e1c30385548fa70c8c85c82250fa5408688790ed216a40828e1c32906dd470616f830aa37f07bc8ce918b0fb140960f78131204a402a74dce9b07823a5a323c20b04123e12321c6470d42190a679ccf304c644528dec17d089946e636691b8a37703a40f151b989ca14828dbcb591a2e2d7a8dacd152367427468b51b1899207542494cb9829232e2201c0d5029e100a0cfc72d033d46be10c82749ff33fe489951ad892e2a82201c39f0c46100a8d3c4a1234e128a8d5c25b0486364a613c115184d11862308492a3531af483f823f00ca124a8d3c43b05a54696133824d04b2399a8d1c05d010d468627d9044a33f01d47c840b1816219028cec6d10a51466e011801d01d146668128522a32f0b6c7c4519582b20c3a8c9c4c92323117c286518f83ce1b24274868f9ff21a3a8c6c14f0905462e0a4871b100e05ac1339020a0db01cc8765067a0ce43b22c4c58900f93e562be8f949f0f177c7c38646880741b42014f91829612147c8816aa06f)))) (q (q (q (ReplayFast.packedGroup 6 0xc3a8ccc1eb02624662900c56d0816176a8fecd5d078a38028e5ceef1dce0f146d051c580f205aa6b1cd63077e359a8d5c5830b022f3a80ed01d08cd46966c88d85049237628bcc1f906e142be75182551cc91be615086f8a0cb46948d590aea0770b442ad804120c9362612e8d889ccf025c81d4d779cce3c0c6c38d7704a635f2781cf0304be09146c94f039e0636f2733d17904d2094412e8e66a2f3444472e82551d11444613082471d793fa62b7823a9e0709246c54ef5849211aa37cc2550df1324e77a8dad192635ea77acef51fd2396a77ac261048e3ad275fcdad04be35ea649c26104923622450c8a11b8a35fc1248d8c9143228474682551cbd228612382611d7d154e2dd82f723ca168c17b90a50aa6106c3c485d9081603048138f0311421a7430786150ba2245447c82091926227c8d28ef4a163280c15f89e4a0ff2e2c15f8afa9143228448982bf11813c0e6d38f02993f186464f4f03a14a16fc8738b630fa22d822a9c5a305ee1ae40fd86190d3a183c30a829b017e02e40818789082a41fc2a9917909820e1c8588f851f0e44422a9c29b037a3c0c3238f850ba6154c169849e9e0702e405f85a30d861ae436086b123aa3e1c2ed8ff52222127a77acdd922ee37326d3cef51b5a369c1df8da49deb3c0c1e183c51de941fe2b6907f1f0a176a888c1532221467610691fca2df181c90050b1841242c210fc097043d118623084a0a2d30c5c8ce50e7a44e485a49fc6c30d821a2e0918448837b1b0c36081bc85ef0bdc2e7868b0c32036c32385d90bae1af4060922108361e0c28092051eae0e1c30a90e68d170bdc2e7868b0c2a472a345c2f722de0a7432385d70b9e176406d90970106481489e82af0d6245a430a82750622106c2df81fb0c324714345869d127d45be17b80db0c8e17642eb85cf0d6245a4084810b204e02fc30c91c5240a185420d85bf23961a2c13e83110a5624fe47e843b111e21b48b7893e9dd73b9c77583ef1be10bde30a82f69c330f0470c50b18ade15523e8c6d30fa11bde37b85229257079c8584903863e473c4814821863e473c0ac91532382208221fc4a3087e12820cfc66b02e2067a345c86f125622448eb8940833f067c34552158bae48163078fe68883060422051ff8e3226f27ebc6c30d8216b414c8fd70146078a7d8c1f11f613e060f58f8120e13ec60598fb0a3df02cc82651b7810e09da8b1c20b0539443e0598f60834b13c40d241698bd605a285ed0bd0fa943ee0a5916321f5419e2928a0da21e1f5a0e3c46f094505a617b86b102d2407c3ab8f4f1fe2071c14e820b242646dc8a09067141a07dc87285011fae06da8dbc6c30d721b04358860f1fce347c7fa9182a0cf3d3c3078d1f20cd3e360a081b882d31ac48e1816896971b247c6416985ee3d3c0b481c70d7a0c7c14e91cf23de168c14c8013004648bc9028d1e8e3325dc1a989a882d3485417b8fc71fe21d5c8a09219245607b40a483170d7246dc30c91ff16ee02cc276813102d21c5c38c87670e4a45ec85882cd02de05c41a68b4aa36f485417b8fc71fe21d5c8a09219236e1b2431083171f7e349c38f880d0c8148ae7e385bf062e3e547df5219a4320bdc90a8fc71371486617b92151f8e3fc48a08757062e16fc7ca89aea42b1ac48e191cb05ee3fc4506875720ce45068a089a2a26f13648da4c7589ee41120e3c5eb21de0bdc358922b203e3d3c63a81c6a1cf124c24f4c758c1e31d490c9215003e3f9a63ad1b1083e007c2e841c7a46248ac17b86b1203e1d5c7a780bb018643bc35c8c7506220c7c14d914121ce1ac480f8ff10c4202bc2df9233236e1b247df81ed00ea349c38b871d0e1603dc0e380cd226e2bba919c6b1203e16fc1608f9515e148c691582f70d62407c7f890ef0d62407c7a780bb018631d4188831f134616fc4d78f95137118ee31d8b76a45f0c7c8c1822d0aaa481616f9204a45b079c4bb522b85ee43bc6508c0b243148161768611028931d639a86bd18ea09f413a805d2409443e3f38686a0cf1b44833910ea3fb47f4015521f84ea468e02191a29ec33d842925201825211328a0d14116551206311839f029e12028ffca5323e30b0451c51ef8d721af48e9c2db23fe0d328dbcb9305822c028acc05722b146c60218086a2eb26ec4b68317134545061608ae0a1df17a48e55053876201aa80ac6d100ea41ac0e291409f7f3efc5b14a0d936e28345c54ff193763fc45c8475794061d5c4b64a0d85822bea4f3c96f141a0b044f34fbf85822bc2012c017004a0312650c01119413e4e09b81b093db1ae435e91b08557035415546ab877e1ec217bc5eb05ed14763648b8e85ef168c8e589ed21de27b417b8fbf0d62405480f8a05018207cc8e5806d0d7216fc06e8415080e147418887351f2621b40bc91d3036e1a743554f93940a280436889f70afa177c3fb87fd0f321f741e5852113fb0fb41f98e1c8a3b3efc3589015203e280c80a82f70d62407c7df89ed140a07cc36185bf13ee15f47c9885d10b6187c0bc89fd02b214724f6d0151f7e168c82991750d62407c2df89ed1405414e17b9015018210540f98081240a472c35c827523de0a7280ad1cb0b46414c80a841521df176c2b79182a02b3efc87790530b4610548ba8fbf0d6216fc80a50539f7e1ac42df90532392280450292271406) (ReplayFast.packedGroup 6 0x284a67ec6390a3e128a674c6e506dd33560fc9118997b1b9481a4c89863a0db2642c245048e368262fcd891d5530c68b782d2983715641084bff8b4e0fa2006c00d18351c1635b84928dd7151c2c9468f8ab6156479045078a8e16521bec54d0b7908762a585bc840715042c9411386d205448b280b58c560c2a03dcd0f19aa0d9c1b5807b0d1e16a414d8299186202d464280390002090c107873905ce33a4175811282c715842c3411386d60d9c3478fa71a4602541be8001040607441b4836518be400c0c981130dd6087452040b586ce0dac66a807b0d1e16a414c8023053630c41b4835719aa000464282430072343c67e820f0e821c141b3836b0d1e3e9c691809506d20d940b180b503160664695850719d20bc46448bfe8a0f1aec1b381d906d24534264846f0a0d2ffe000836906ca0bc434e8b2e82c733541b3836b0d1e16a414c801b01d603c48688bfe80f733540008c850486343c10c836706d60d9403d8cbd0b520a6c14c8c31003600e494d82eb14f2083c94c816304e54a6e0e8836b06ca317c801819314714a6639e8adf8ebe0b1203dc00106ce0da41b5827f053a02bc03d809119d20cd456f82f105d633f2347c001054232f2299c6590b31100e2e3840285131b343474221a53214d4299822105114a6610981330e7214e43a78288a52f15641308355210e0b52099c13304254a562a980e71b0d4a4e27481eb1ffd4a460be81f709ee06d2947c1cd06e94a360f980c1036d4a2e2b483b4a51313d40474181830a0602936c04324d94a1e2368bc8a50b19e42aa83dd098d4a0e18e8fca997717e42fd8cbaa503061c340834ca4ff0c441ba45518aa2186a93bc38524ed06060c0802a9ef30c5c7bc527d83ba124a82ec569092519f60c3905c833f0d4c0cf46798cf219f42aa527b81520fa25ddc5150a22143c5e08495177500a600b8029028947ee00991faa4f3159c3168554a4ef169c2aa52758a2a144404b859f07b549ce28a8513173149c63a1926f8efe321a936c0a10055307e28a8513183d49ae12f8d188f0b1e14934c5110a26045421950df80aa0e9a7a6c6db06dd06462ad81909dbb1d0c1aa4ed98b6e155223fc1ed00e611fa21bc0ab086d361e0348d869d373d3411f4d979db23b741e18d969d1f387c70b83c3077e359486f8e109b07360c7478e9a9b0f15d41dc4d839b0e36041df8d82a25b08f418186c48e5705c4838872b2259499e0f680731ef9180e11e8f728bff180c2ff86c4a18718b436286030925037e2338f6d01be0ada163d0c3058d49962b5823ca4c717e42fb86c4a4c309ac046525f84da404292ec137027a406a92dc6270c4a155292cc5b90aa9495e196827ca4ab1b841958fcea4a717042f152518dc240d281cd0391f5143660f690d8a2bf01e48af524786560dba8efc6d323bd0f7e1ef8410a467491c554463b8c7626ca75ad2331d6a097c1298e5a958f2b1c558524f876a4874926c5710d89492e6668592a49349042cd4fbf9f7e26ba923ca790582261a922c7310572176490e5243a26a00ac80d805d05713af612182571d79022600b801f01113a6674c83bf1d453d067a184551e814906139856b0b2548fe2a18592a47b170c39b52398afa19128f1c54723c548262a192089df3116477c435786ae0bb2919ceef246639c2783cefb078a36aa563cac90afa2b1a407c80f19c538d677d8f0708ae38d291bc1cf03ae030469d8f93027a44921f1c5af07c548b62c58672a44b156c22b8115228d3c2e2b48596996732cc10745a1822a044c78545658aca168290ac42b1a761432884c0ab1f4e442401551c194922d0c1a98b72a34b288c556835315293e1e1578f86a3431b4c3668b92a0ff41fc553517b9e123c041df8efaa1c316042f04ead858243826a8c2931d5916b62d68d508a3b1b4428e517983da48b28b6c67522d9454e36d91c2a16718bc8e0505f862e45ea739c5c720bd1e2633a91a08d8318d48a945538aea42ca254c5ab0f110ff628884a885ef14541fe41bd85ee479430a82f70aa6327c30c849f082a14ac0848105246e43c42d185bb227a119c3078553234a0bdc8ea90f11ce61b0c36086bd053a35448a99179011600847dd90c5242a06f40c39224a2f30bdc73991790c2a20042a991d50032485491c8f271c12380c1df8e00a4773bbc77383bf1dd148e67f48752a18b017c862523783f6327a75aceb5048a39fa89dc56f227548d62058c7aa3cb17a48f2523384923aaa918c015003a022a739c5bb1ce5475600b801f0115469602f8c7a9ce7168c17b86bd1ce6186430a8c9f05ce127c20a90a5053a0cc46a891949fd32a745b182bf15e13f9e551840315113e1e02e8fe89d5b060c1a745db8bb63bca739c1090aa5176e73982491d59154e2f585db05ee154c64f81fb215e10548f291dd1f0e47547f38d770bb60bdc2a98c9f03f642bc20a8615214a1af48ee8f8723aa3f9c30c849f22a620042df8a9d155610ec5544fe78ade3f9a2edcc9f082a168c2a98c9f03f642bc30c90a505ee1b0c35c86c10d621af42ed8ff50c2a127c1988159246142be06d810e9d9346948578261048e3b22918d205066148be2b78238a4570a341a7506596520c4c50046f78da61bda649d0651925488e69f904124453a4e16d8e929aa315bc6a852199b423bbc12a8eaaa42f01e4501520585ce)) (q (ReplayFast.packedGroup 6 0x1374274894c9c1f223426788888bcf179c2e790aa8fbf410c84e87de8bcf3c2c48090ab21ee243c2f388e90a560e1c1c2867d12160f3c41d8e1b1c3a383c47e4e1d804e006406285bb2546247270dc0af0166438c43f45e7a156179c70ac5bb1239383e1c08383070a385470785ef077e38722f3d20721ee243c41d8f0b1202009c00c83850cd64a8c43f80c503d202cc2788353235a386c39183cf0ee2179c864890aa5470e041c1838520c6242c47e83cf09b23cec7a2929587160e7c4828495120d481e87b852b121d46b605981a0a3530e0c1c386210c3e235c1698906a23316ec85550f78a3e3c2c20e50cd84fe3e02855cf0b083d06fe7858901070e1464855890b11d213340df508f878223f2831c4f71a893c2e2ec8f0a9f2b23a4334867d12153c2e1c1838501ce104275ec1d5039a06d2731cf4b08ae3962730cf2b078a36ea6f1c383070a17342084d4582fa432263dc3c31e712f5e3738fc0978742b4852821c8fd7039c3f54b6985b602d2192c32506dd2c5e0bb813703692c4e1cd8b1303652c2e0fa81b48edb07bc5a5876d20bd2b9618e8ce8957f4a5415b4047808e017c1c1808d23aa036c55f8d870aea3d6c20a8ae506424ad457ec61109452b96023808d01b6491402f8abf1eb605646c3902d05224a8a55fd0c718f60ae234dc6c50972113a34ac69b0d2a1b12525c3210169011e023808c932f0afc4cb47ad880a119a227c5ff08990f2695f8ad2808f154c02f806d073a113c5b4808b0f9e43c402383c90f5a07e455f8417080a378c57286d114952b9656c86d314970dcc1b682830d5a0c745254abf8f5a429402f83b90a8242b42de4a4b86223ff4525874713ba277c4f08d4513a1292e5478a8b1522351451047ad8792017c87887cf089e154c0368f0b0f5a1d8c75e86c113b62aac8768a888f5b105c1e4844f1e162aac4ed8fe900da0e743d649e985b60c3a3d6c6d103de481c831477d8ae218d452543c9889e01b41ce89e907923c2c3be8aa708322aac7f48a9f0f5a2aa23bec415154d0f264f4844f00da0e748528fc715ca2b5c56a8ab50d922afc20b8ad30afa170c1e4877d0bbd2afe55a8ad500da0e7455f87ad215a2b4a3d6c57d0f592b962a9844f1f8e27a402f808b008e1f3c5b4806d073a398415f8ae5215a2f5c5d78bc30b061eb2572cb0b15f927a602f808b008e1f3c5b4844f0aa6423c7e38a81162e27a457e8e6106322b94585c40507de398a572cb03162e0994585831d215a2b9458a85c11f29423e53c8f0b80be43c43e78b69089e154c1328ebd0ec610542504ebd8662465416d82829a8b07ac6a24e89830646a26a2c6d30afa418a3d6c7ad1ce52da622785690b31113e5b48f0b089e35145b4839d24a23a243b189db0932433483f4e899a8a2da44ed8fe900da0e7420a907f03de3a2455491710fb21e641e391ac9d13105402f83bb0a8216f4309849c8b6316c46f4803b1d2116c601c80411c1d113e6f7810921e216c4331844e8b630d9c141444fa1e2082c7448b6900be48d422786c50b620a641a3908f0b793a262b88629149537be084829c9a8b154c6a28def1cc5099675e82651d1137be02f84050772150487883e69a8b154c6f78d451cc137be02f90f69a8b04246a24b69821a44645b44de39cc2398c6a2c3ef15fb35141218afc9a8b37bc12d8de296d3105c89e841916d133161f983ef1a892da63b184971fc6154c1ce85bb16d23312901c4e509be2b2a662ca79153e2ab44ed8cc5154d2da61ce8e6125864b14901838b16d22dec6628b74a58b2d9c5b089f716b233162728cc4a5872bc41c58af4878f0e2c1e352c194f239cc54f50cd83de2aa453c8a9f22e243347394cc58d9a07bc66252bf93160b0454045a38b46169436250fd82920c5c87e4cc581aa171c66251bb813a46ea95ec9d7058225a2847c6770706423c362857124b142160e681dd210a0dca95dc9db058625b295cc60f07a14ade146829ca56b174c2aa85a9056d4abe2d185a9207948468639211255d4ace3d48e72a563073c35882b6a55f3db415a52ad8c121552954caab17220b0c4dd529fa18e3db2763c2c315413b0e54282c113193a7e57a82bf16ed3a5e57a82bd1365110622085089cc33a7c730824f1d2d3a7e12d82431d85398e731825b04863b1a731ce9f049e398a6f6c549253d2bf61278dec8ff71fec9548afca557073c15c52a9857a26e2953cc5105d94a9606e80d707cd4a8e1c182090aea4a8c7ad4e899d7a39741278e889d7b096c75e4a138bf649da4fdca1313f54a8e859855497cf156c5f343bd8aa63d6c8168f8907794a8606d82b8a07316043699038a40f15f490351958c6a465294fc29110454a762d784b707d14a6e2028d86a533029420483e487c712dc1f15247880a0e5c008801319860ee291cc3fb05ad459630f92388b0b05242c2905e834305c41a981a09f3309847cc5095955a0b0c4de509388e601ea68ac2a117c51f360f390928f5f1524226451b95da498a258c51b2129100630082e2837f0f3c33781751a2a12c43e681bf0f5e100281ac353226503fe13790ef057103e607c81bf01fd36261b081490e5d2fae0008beb049a31e2695c1d50699348e31782df061d12c629290790961285e1958ce8865f1b84197836e9427284c50b8d0f8dc2491a67ec25104aa1912509ccfd1f8e) (ReplayFast.packedGroup 6 0x2474177890b0a2206842908f4f1226230441d80cd06c6132c28084fd10fe24140f4817301f63f5438384ad1f6a1f244838fc51026053c13f88e91d26235a2f3c0b310fd16c641d81f10342230429089130b863d3c3e84521837e38521fccd17079e1eac3d283f6837f06fc48784e50d9a0fe483381bf121e07bc42e41bf8a5606fc43f8685043a4a8c2098900895b0e0c1c382d311ae052442e43f9870a0e1c3358f94864b13a40f586cd1a2641e429241bf8d0a087419281bf083220ea0dfc387070a0c94342821d082624040df867d11d2068446080d509e207a405991ad0e461ca43d4870b0f4e39cc07b908f07f10c96342821d09e2243c19286cd03d6105c6f1883b018e02cc7b088fd00ea2172192c90f03d61b3427881a111820e141c389010a4a1f543eb87a90fce345c485867d206a23a20dfc90b09e2068446083cf23663eaa0d0c325043a06fc0d083251f4221fc20c890f205e09fc48e8f81206223a2210c94d1c1e224a192c1a11f420c942dd8912864b0c947858c22864b06fc43f8f0b12020e041c1838505de242c1e784db0a563cec7a2929511f90bbe27a853c83a712741ac8492837f06847d0838503a61e2448581f3018242bc0368f0b120203ac14f8021070216ec48983cf0b8206fc487850111fa1d4c8038fe504820b143ae85b10e760bbc26989050936125448b9037120d0bbe1c083851e763a741c68212837f3c2c0d08fa11202074c2dd89130b821b4c0df41d383423e8448e821d03423e8406d907711d219ac20c890f09ca1b3450691b88343179c0e981a108420bbc1928521095a3f1c8468893111a1b3470d8875109e01cc1898746895b0bbc290832509963c2c30181ed095a2214449888f0d9619bc43a8073106e1f8c19588908cdf0ca47e5888d201a0cbc44844ad864a132c92a814903da0d841778f0b004215141c18385070e3f1c7ed901f21c60c4419486af0d5a1ac411e835d210a0ae424980c72156143c29287d50fb61ea4380870b095a22bc8368960895b19bc45188a5114e22c482184ad187119be0f688348c070c942658f0b109e4954430886d10de17047e38fdb10d60ca442882c30e4d148630190290a42213a301c6db004215141b99153039e180a290c32509963c2c36d837322a61de2210c1a10bce074c19284cb0cde108436d85210fa63c2c18e8ae50ef20dd2210c383070e1ffc16987d3063a2b94210888f115e252492a8fcf00e6052c4b08fcb0d8e0c64834895688433c2c43d8899110a24c44519255084224e244cc87b106e3f6c43a4837819e07b403982c301fa20dc38587db0a4921ee36386cb1f9e224a41bc2c3019e170484d87e3110649547e5895a8ef307b40fa81fd110a21d4446888f019e01cc36987790a491ffe0f68f0b10f6236c47281f524aa238c3648fdb0652226403987e3211623823f1c0cf0b820b0c2bf902a8cdf19bc42b47278afe1ffa337c1a1109e32242f34521a05221ea0d0c5e703a60c9488c866f034241d47858383070e3f1c290893b11ee23944af80cf06be05c41698ae51296258c36987268a433c2c3f183530a42236c3e98ae51ff6228c49b80730586368a290c7e302e20d7c7e381e90a2a033c83e88df0a421f4c57287011156255c383883580e630aa3f1cfc720ea07a478588eb11a623c406787d315ca227447990bf21ad1de61618ff2834319bc83a832503d2132c78580210a8a0e141c382ef06c205247e38779034223ac4788515019e435c3ea870102de05cc47784c90d5a1ae48e18373047a4aaa0d0c1e909963c2c0d089350d9a415c29241a182e205241b081e90a2a033c38081c90e461ddc0d09071015e09fc14e477983d224ec47b895f0a2a033c0b88d890fc240048418963142e2592337c3251e1619bc06788608cdf3c2c3bc9075064a07a4265866f10e2215c42c866b06a605c47e38ae5063a0dbc435886d0d5e42f4800466f9e161de483a866f02e221623bcc51510c119be33787e110e23f1c86b886a8cdf0d84177907503d2153c010854b0a8a0e0c1c387790e5e051c0a7866f047a21c442c886320e2124c13f86bd056919be2a7854b0a8a0e0c1c3886309261abc8e1452187060e1c0a4814b11be0b4c4a34325864a3f1c4234325899614844158325109241d441b866f03d616ec87f884c864b148441581eb1e1620fc26585c10da614943ee912d10961b84785883f0a2a0e0c1c39075106e0d7c33787e30c3a0c941b98835039a188c2498840a25b1b4c2658521105607ac785883f0a4a1f742e0851507060e1c83a883706be19bc3f186210c3e20d416988408cdf0e141c386670cd619bc42688430db6476426450f783960dd2290cf0b107e14542658c89106a0d8492a884b0da2188484688490b8214843ea873721ee41d441b45218da2148287bc385070e199c337835d108532260fa8c88a1c7438c4ad86d312c1438e36786d112ad42ae455895b12ae21ac4a3857f24cd253e1948fda86e307d41b844cf915e253c4ab84cf1d91074e0e985e69c1f383c4af500d862e403284ec87b05a6221a70ec6ad06e5383e2688952884315fc23f41d39c1e3c2c21081d28a7b0e141c3853c83a7087437285cf20ea0dac2a780210a9615148458ce90396073c0e990c91ee61a0c8964e0f9c1e087470dc6e52385383e78584219f8e16ec210494d9c1e))) (q (q (ReplayFast.packedGroup 6 0x24cc26c8dd31bae37446b98dcb07aa0f4c217842d07420e8c01f838d0e6505762288381070a0574441870720c624941e784d91e76374c0398be71d390576228838107060e1403a815f073e05746e38dcf0e460fb46e8415f892a0e14443906309fe250c1e784d91ba5057603a81ed1f220c4433740d5804e008400c8383070a21c44b2889320c6254c24a892d129603544b18413083224ec4268087073e01d41e78dce81ab187c367857d0c7a203440587c70fe2121449d8f0b11a244a420a884c804f02c4013895f01aa06fa013c0b1037e03544ad86c910d6079c0c580d5070e0e1427880270a1219f4478821d215a47bc42340fb89e202bc826402781aa009c00c80fb1786031207dc1a1118e152c1c083850b7a2f0c674884706521d4c15e88aa81ab07f4845821c816302c4438896503de1b4406a846d1a8a254c07d84cd0a4903ee3ec880701f60c447ed81be81ab02c44b28871112611b436881ef0a1e0e0c1c381a1037e23441b1815d101a03ec18c8317116a2394169894b0296057c3ea818d23ee031c06680d5109a24ec35991c8831b0d8c4a984a7219247240b7884d019a1c020afc6d103de139c292415d8fba420a07dc6d107060e1c3208c3d0c420fd2058c1a101621d1c236851f070a0e1c17b84c1084206fc1c3838509821b3428787df01f61abc372815d10de219c427885510da19a4432835306c6170c3ea87370c3e1884267885682bb1b941c3838509821b3428781ef0a4a1f543eb87e702ba0d4c0c6815f12a219a4343415f83de14943ec88070dca1abc0af8c3d0c86190431084cf11c215f446c44cf87060e1c169831d23a623b20afc6af06220c5c0af84cf117a474c45c44cf8d5e0d8c41280c701aa1acc47591d311b5057644888791112223c3f183630cd248f207dc7df070e0e1426086cd01f607bc29287d9100e057444887e32386190418c887482bb0e1c1c284c10fbe03ec366818d1f82470c7fd815d099e20bc44b80cd06c62092267cffb02ba07bc29287d90e36133c4668833063201cc0b544cf86c607bc29287d9100e3fec0ae8825018e033406a884b107e0c643218de30afe21220aec12d004e00640ae80c51ad903ee3668867109e215443281eb0326470c7e087db10a220a438580fa85ef1b3428f86670d5a133c864842105ee204c433884f10aa21940f581930fb606fc38591c31f82214441480fb857a033407d48138cce1ffe36681ef20cd1f8e1c183870c3e188484e44cf8d72199c35b86cd0a1e0e0c1c2838702de07540eb84930822133c274884f112221e4443888503de0d8c0a5861f0125133e0e586ad0cce0bdc0df80210a8a0dd418e8329047e3f048458ffb1f5a3b244588851105e21d444b81ef1696133c1a9889c899f147c1c283870cfa3f2426740938b8e024a3efc385070e0bdc333866909822544444918f10cd1d1e058846d09ca351409686cd200e1d1c43388290cd207c48334747825a1f7c36681ef0a4a1f5c3f38d4502f61d1a3efcb0b037d02c6228846d0162050480384e50042152c1c080190706393c7298e2920760efc1e08be1010e35d2058c45108ea02c217bd2931ffe07bc42740b18d9a147c1c18385070e02c47238e4518b6392472584e9129a213c86484c103de05bc0ea81d70d6e199c35c84930822221c17b888481631b3428f80b108421f7c427888903de19a483347df8706394c1c08e4f0d9a07ac29287d90fae201c3f386870d4a19a44a886410c7a0efc3ef831910cd1f7e1c08e4f17ce38a2058c6cd07060e141c3867d219213040e581d50d6e1ab424987df06a6213c44880b1110d1f7e36688f510b223b4058c61f029607bc058927f037d1f4e403863e85b317d416c47a7883610943bcc0dd08211d1e343866b0cd223ba394c5c10b8624d478588c68e4f24bc27f88848e47250427f88908e0f248c27f88828dc302cc62946db879e3eaa34fc2470486367a337cfcb037d076e0ed86c48c07156c8a245e78c560c2216cc117066a0b647b18fd28b6305ec1a444398a26144421c431b8c720c6a29ed08d037d14860de903c89fb1b841b744ad85b60c2418386b71a55129e1c283870d5a1b6c260895287fb089413943f591ca0b4c4a542ef84ca3ad20dfc38307fa0bbc4808385037e247406e81bd08210bbe0df891d05de0fec2dd841a85df23f40df891d05de242c1fe81a111820e0c1c28419082a244c48085c301aa0f3c68b87ab0f521e943fa84a710fe136c3ef869f07ea177c1c583bf120a13f47a244a7894e06fc48e82ef12160684460850121ca23a430191b4894f0ff405780c1037e2474177890b10fe136c0df891d05de242c1fe81a1118210541fc890087fb23f4253890507fa12b40d085211e9e0e041c58efa894f0ff42d8890f095a129c290891300420e041c1849b2362245c651920f11f90ff60df891d0b62243c256853d1216129c0d088c10a42244c2e1883b019a0d8c010838509a6241424d8495122e328c47e885d2362241c8d486cf0afa01d40f6814b07fa3752256c4a7015e1484489883b0342230426584ad18a6243a253c83b037e24742d8890f094e19bc28085e68cdf06842908f4f07020e143a9460389a63e3448244a7837e24742d8890f05de242c0d085211e9e0e141c386031bee129c6fc46038b62243c25681a10a423d3c6fd44ad837e) (ReplayFast.packedGroup 6 0x144486a881b01ea21f43ba81a481eb458c0148165018220e4066837710b5024e1068093063e141c1764093841a082407a4025804a024a07ac3270bcd024e1068209005223548ca831f23f20c1c2f382ed0d6e07542a8915d08f61312012c02501130cb42a687350b2216f2012c029123219ac48a86c9004a1cd42bc8689102e1f4c42d40258052458c188885b004a07b40f38839018221f2012c02912321b248b180af004a20e4060911f10f90096014891901121b2433588190d11000e01491631232086c0b28363004a000c4738cf70cd603041be883905e60334188832d063e216c48a88d5029207b4364862101121dac17d82f9054a0cdc7dc80930a1e23fc209890c81131c7c69388f8800700a448c821b048205941b1820d04160ccc1a8834b069202240c58ca51212199c0b788d510fa144426e859500060a9415082a31d9e0bc476b832d10b61f3448a4003841a08241058ec51cca3a9c2cf8fd30e9e1ce4108820f0a6e000c75b4025841600a48b1821b048208240128e5b1d4a1edc47383510e663f4c3a787390dca180c75740258416458c014891902ca0d8c1068025107203041be8cf710fa0d441a5808909e23294484866711aa105c28888ff0b8e0f3c36d8ee31e0a1f2c17a85090a161f9424d86c912290096014816506c6083406680f5004a239c67b833506760df466782f3065a0c7c42d891511aa07b42c2402581d600948b140f581d6458c07a80258316009207ac029041608347658cb722c602bc4738cf7066e0df417980f510b601d447c42f3841a1cd417685910e2d03d60b280cd06c60c7c42d88d503da0bcc85080f4843700a40b2801f0416005c10d889f11ce458c2ed8cf7018220e415e87b70d3e0cd47348247010a365234fc20d003e005c73780850d3d1ede106820904163a9419a8ea88bb7458c014889f003e08242ed87b71cbe09643e78d8c8f6f059410582a1048639aa2edc029113e15341048be10bb51dd60f3885a843700a448c820d04160d240bd8029043621f2399cca51d611b9600b839684370594014820d04160d240bd889f0112235410d83511212137414e8351121205941048ca50b2a3b1475982bd057e20e44888417079e23fa2cac54d0b7a142420c802480531cdc0144089841a0824105834b06921adc8be40298112083417680290a0f11d42a840898652141c04486e50a8e1ccc01485948ecf07d485145078dca3f1c2838165105a22b445982c103e20e8a3acc6cd0a51141e42288a910d201cc372895d005225644548845003e005c4aa86cb010a21a40f68507041235dc1888165041a15fc7be8d93128a086c8ca88dc8dcb1b9480f854a8053495401445e58afe1792014c20d06560bb430b80288e6708246494729a32a127a323c66b09b20f3c82545b18412151c2cb866504e505960b283718c8e0824863820b1eea107a0b2c165117d0696105829d015e06920c5c20d041616c20b2c18b119e16ec46481650e661b4c0fe88c482cb1ca445d837110ee05c40c588cf214a20c40b2873303fa3ec4462473383163f0c46743718e66062e0b2818b10ee07d484588c90d961ca445d866b0d12205c3ac8371116e495438588ca8eb30dc445b8853062e0c4c465832f1129062e0c5820b0e6e009414e4747a0be1dd46824371863a08341048309060e1abc947416586e20c441958329063a214c45b8747119e1d6443b81650262186446147598e661d1e1b88329112a214c19588cb0e5222ec106801f0416005c1a9887703ea1cdc8458831010a232428380730afe367419a8db086e31ca445d820d05da0dc4467835310ee495438bc1410aa10dc630c83710051059642981491196225439488bb003e082c00b87371062021403981650e2e1d9c82f9107066a35e41218d948e6f4294856837c82cb07b403981648e6740a44674729841a082c1a481cb1c3a0d2a1a8c18706a11c9e35b86af21ee0d32391d29f1f091c2e31088070c811c1e2b5826f1fed1c0624387308def192432a86c48d6717ac2f892628cdf116422b8f288c87156c2ab8e7e8c7b189c2bb4351841a082c34083508a9f07ac273910e8a9700948b145458ff648ca29ec4c9098619d4286415982b218d489844cf96ee3b1c4d944a7a576280a0dfc1bf1b7e0f0c79841bf87820efc6e24019837e343c00c4485837a484a241c3c31e3110be70483bf1c0510b66db83bf1b7910861e083c51e490fd6295875287ab321462f43d3878a3b7a1d1c5c30743139437b439f8c560c321c3c7bf0eb1070624181c1202506867938e068033068400c43859e86384c1f88f3c870707b48b4438186223f2a049c51501250576367815c86ef07b46c442d58f6e0b5200cc01909450bde6e58dd1077e376210ec1bd254106867e381be8033186400c418d83e6030485740d5877e38ba058c2db05d9009e2c08fa88033009c058801901aa255c29e888c82bf1b947e740d5816200644ad89290e5221ac1c1838723e6128416988de8033009c06a8019043905762be8f788043484c208401987060e142098019083220ac41e883f20c613fc24a88430042210200cc4130a9e152c2a28383070a0064427885f10c2125483184ff10c6219c010c39f079e13647a2401981d6104c228802106ee0e0400c8383070a0e1c043849502ba1c9c4428931104e247c831814100ea)) (q (ReplayFast.packedGroup 6 0x5e487940d59c6e035471848e98db61bfa473c5a50d0522ce7e890f9092522a64c680751571226e86d8f7290ab21541394873913622cc454821110e52396367864491c71b443648bd891c307e41b2922291bf028420848558ad62152422c16124490abe15782728cf7211433d48dd827600aa46dcd5507da352246cc5a3106122ae362810d1156078a46bc70b02a6078a46ac5a30d0522b600d88ac91a73e2439848d18bfe3faa467c1d103c2043a466c86d046d232e463809d031123264268854918f042c08181e2918722bc362467d9186358c1e28e1888bf1434284845f0cf9231636c84a08e431c848c8867c9187383470983c31ac123062d2867b8cf6142a45fc4b10c62142a452cb29114a2e3245ecb2116ca44144fb48bb83de25b2248c49f0a6212440f148b98cfe142a45bc1231fd522d62b683b8916322c47288d7507823952458c8b1078a0efc6b848b19ade0f0c72648af8c6618bc28545af8b5e1b12456c02302b522ae24884a0914f194433186c4914b0c5c50048a39b663c441e08f12913b357470083c11c05226636084a0912f0edc3c1848f1f3e078a44ac07b17fa0f1468e488d876612821e9cd97111a0f4c6cc488d877e0f046ce412b85c204aa0dfc1bf111a3cb2449d1fd1c11224669f8d3a911f02a423347758006075c0e7877503610c1610c80010c020c142d1850a835b3b5c76983ed1da906a60d681a903c51bce3798fa30a09223679a83c51b8121f636b86b30d2221f2444c25b04b23712443c5930b0b1edc2c248858d2e146a441c48f076d21fe18f8caa90fb2134285487b85c200aa08ec11d005521e60a9849290ef19e42604599873e0c342b38592898f196c2cc83310ace48121bfc6bb098d0dee1bd837f1dfd21d615f8b00897b12f40ed487181c2035c211486f86c205245ef472785b61c9a240c51506c21202436c06500c2078a435c3c504c22f9a434d13b157e154a433c1a703c521962a98cab064e3e22308c6111035218e368863f1eee43f2430c1f521d516562ca85bc908f061c1a7834d1eda42d433e45f78c36217c2fb85f9108d217e91f861a90532bb4414456d95da15b2359caed0d651bde57686f690bb2bb48dd45a395da168a34dcaed0d35113e576844e8d2b2bb434a440195da1002089caed02251a2e576868a90b72bb4861485995da492a04ecaed013917fe57685fe90af2bb4927485595da3a6a429caed19991bce57686f28b3b2bb42ce460195da1802428caed21d1048e5768122909f2bb47dd484d95da3fd240fcaed103d176e57685da90972bb47de458595da1612424caed1edd211e5768f82908b2bb47d2484395da3dc22a6caed0a9921065768d688d8b2bb4362483f862231c46798ebe8f632bb441483b88df7150c2cb43d78e761bbc3d842478066091c37d424f849e0f141eb8378907b11b428243ff8ad6165a1f5c3ff07d520ee2be8581146520e601e8ef4906f050458548358e8a3452312c6270c4a1cda28bc3670a2e1b6433b856c84a7319c12948338d9a41aa3aac75513a5188e311918c8e4f0c7439391d306161ab494748318c16142a417c27501190b568a4826905a920b63b082e290571b2c86946e189ce1b821bbd1b306ed20a60338c76904f061c34091d0904b359c6ec8bf522ed208e072802a9043030c05d81528b8f3ed4155c5c705551d2e51c8a411492100c5264201840232ca2f9c56b04de165a2b6c56d2499015e2b1805705420eb43a585f280330064884481b80324ad2409c01925591fe600c90ca8fcb00646f647e3803249b23efc01924b11f4e00c92848cf3006433c47cf803249e20c0c01903011f3600c92428f97006485447c7803248da3dfc01924591ede00c925a8eeb006492e474d8032418239bc0191db11cce00c919c8e5b0064481471780322082385c019225505e600c81788ba300642e846e58032347a36dc01922491b5600c8d328d3f006488645d38032174a346c01920b51a2600c900e8ce7006441145db80321d322cac0190ff1161600c86d48aab00647db4551803219ca2a6c0191ed1152e00c8f5e82a700640a9454780323d62015c0190055142e00c85548a0f083410483210bcd137600081e395da078a129c001192e094c63f41db83b2076a108c1eb042105d63688174898b1b2c697437789b21b6a044c089113d0d46000851a8677090c64243378d9e459219ac1ef20710646020819081eb03d4781430786422da217dcc5d17d50be62ac926a85eb11c41ca42f380320a7c0b2901a854b0d847dc42a38626462a10dc1f11ec108463668ff8834b079c8114175862e46fa07ac25d222102160f38b4a804b05dc7c9401f87aa396c73882511af5000e01280030b7603d4001902902ea021400f8209002e46da042c89f003e082400b80851925068e841818b862e1c2c3ec41758006185437540f58a96009601280f522c6151c08485b10b2503d607a87370412227c13b810922c503d68b18241004a082404981091925024e2a385968113059415f89108053136c8da40258b76000e10d80291232000c01288e706a2062c484887d01120cb442d891503ce1b240d24089805224648b1802511ce0d4448484d9031621f4106820b0696199c057820d05da04b40d1872d0d1900960148919004a1b240448914804b00a448c80251212136404988d502ea) (ReplayFast.packedGroup 6 0x40c41b380a7197a16dc14d87b7120a1d8420b810b020617ac30b86c50cce113c24e81530df106160538cbd087a200401280a7197a40c40c284170bd6241414e85f106ce16dc00187b70d8a0d0c3338fa3208205ac176861708d21be655390e7093a137c291849312861f541ce8ac125662a1a21ec185014e241465e889f053a009421e85f10bd616dc053853d86ce128c25088bf068611d4176443d8006061405389050be217ac2db8417004a1edc7d1876505ea32f40b586170a7a2a720c2c185004a0a748189139014e17c42f580030b6e0d9c250843d117e0114177c34305d90616012903122721b741b38003053a17242db8831082e0434082863d0ada0d1c44140258df2009406082ef014e32f4075829b120a40bc8d288011d063c5c7688ee5030a36cc1aa8cab0e7220d475c46f982120092316c4a1117e1adc4594461a236486221ec08b0942128c02f86310e6e18b421e90c4804b0bbc053802508c217ac46789050be2029c65e91a50b6e12842a3d0e7155a21cc46c88bf0cce243229ec50d15423c9c1c58e0088c30bbc878893b014e32f41e7cff70a8648c45928045122900962db80a703e60094001829d0f8e17ac2f8922121e20a6406987cd0802011417642ef8b6e029c1e78003053640bc05f80b9018232f407586170a1a0e6c08581090206241430b849d154e054c53582ef0df201ea177c8310b921edc36e86c503c63f444a4818107660bba21fc911140d0f3e1e780a7120a233c2f5816b0b6e1b7465e90e7087e08243db86c50c2e199c55384df12862ab221fc0a70bd605ac65e83cf120a233c69f84170b6e1b7417791e3121215b42a186170cce1a0c24e84870a7a0f9c8fd8aa709be252a1e7c5eb02d60f3a177c63d05de20c467b8872879f029c30b860b2462172c489416b8b6e000c3db88310f8e185c91089391fca33c402e8576814f16ec20c80a6825713b42788bcc814f17bc09585b702d617ac2f8810904ee029c06090ad204e105c6c383cf08c210fc25044618432000400180bf017222fc0a988c1118e08bc0bf868c887f0cb40b543cf969206fc5b0416ba15a318c095841717ea0424813829b205e42b406080a702d6117c3b08b6114022e3c5538a5116da2e0c03c84f1079e374a0b5cb4916c206fc6558c93154d04ae20c800312a60cb414e84a3094216dc2308367052604ac82085eb082e17bc2f8816a8257128425180830e16151c0a9843f027604aa230c9530b6e029c85688eb065a2d8425084a300062d2445588cf208217ac20b85ef0be222fc13b86b71b0e11840df48ab8b6e0a74196800304e209ac0408083202e235c08685f10bd6405c14180d7053a3e9c2db8417227a42b45a4800311561aec4ad851b0d0522ae455895100f6331461748eb92a60cb447548d78e162552053c5bb11ae255c053829b205e16dc05f80b90006254c28f85ef0bd617c4250827702a60864655800110b622fc39b86b7045e124c21f868c91af0424053c5f10bd617bc20b89570b6e254c001851f0946128405388cf208205ae13b88bf1b0e1adc88140a7882e254c14e8f6d12ae147c2508961215a000c188806d04d644f4082810d202e235c14180a7120205aa46bc08306ce3a2446b49018a3e132c4808a6e82d7147c0b5814703c61aec03d8951128125864a9851f11d7000c3e384a311d648824a6c94d1b852566655827682d7489c4ac85230fb21c6c0b587558eaa281a4afc0830a8e25760a981230925256e35b81810cf2220c2bb49598a461f643eb871b0fce25640b58149165a2cbc58e86d12265256650389f30d9a44ca4abc32d12a52556053829892a71974856833092a3464c284494d9e6e3a2c94b8f32889f048c227494ba44e147c286894b155a46947ff494ba44e148c3ec871b1296281c5978cb916cd252e9138fff0eaa252c6ac835317dd252e5238cb9148125267ad8239092612f47e846f98002303c6aa8cdf0df233224a3c4e509ce295a4a2c07b198a02424a1c6cd20cd25066628c409277405c1414939a42a401a49bc3bf1e5524d6086810503c522fe45f86c484230d4c10843d58b0e421c301433b84ae39c46be824d1cb9095e1ea833b04b2095c6c540bd99a2090c63f40b7816e02f401548d582fa2352499c4b50a0924c609b813d005523560ec81db02f62352497c92f12623a3412e8dc49263097c1348d7e925f3c5c74182611b65172e0229231028917262e485cb106124b610c8239109b00044264929991e154c88b83b491eb23d44fb4925800606dc0dc80450f95248e0c084c286ff07641bf491f9d16370c1308f36921b2434553491d899a139c5164901a1f2130a46cc4e51201192e32588d8868b0d1409282e2830b3c4c6d98e831f323c5a006c00d0121060e0c281830d0524661b4854b0056078c092830e915b22b40f14917830249ea48ac33112270b8c1764911955a0c4c597490f9b763cac1308e86921b3ffc556490ba2ae0852484c3b50c52236226fc4e709be28a2483cacf09b628ba482c83f2229240e28d861a920313c451748ff807e376a318c6310aed05660ac84a091fb152c19848f78a86186a47ac31916c9220e414888303c523ce0f183470d8923c67798da3078a3bc2477c07b17e60f14671406b80d61f2a476cdfd1be60efc6fa45c58b8a27da170c2e10a8d23ae08681090006))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18b484145ab84ca0fa21e7c70f24a50ae695e89de852b477428d42658b5616ba045d13d011505667938e00821b13fc7c6408b8f8e0434046815924a2022c14a8fe921e20f3c32c8265057207ec4ed849b0a5614f432788350b96475a327cfdd05050ae60468485008e475431e8105083610442d38554852b023406d8159021a1f1c24288f50571056604687c721e247540ac848501a60a0c14e87f9052a19dc34b85f38c3222fc24f43cfa3aa02343e39049227215043ff4159811a1f1c0ac84852541056614e808d255e043488e91d50f8e0a343ff83ce8073010401c410d821a05622c1c4e10b7911ae2c188391721092641c8aa882b3475404687c710c216e43fc408b811604363e3846a81170234045911d0f8e166c086810521e209240ac846717fe10548d384a310021144773923b207639c20acceeb0ea610d4295841102b21ac41ba8800849343c43d687530a5640ca045c9130c721e0c8788467080e02345ff808b0f8e207c2f98249114e19d43fc45f388ce101c5ff864f0cc217cc7d187230505244e3e38783011a169c8ea88618b7a1a5c3ff8912903f0b94593891705391e0e43083210ea6023408690f10f061ac435c81bd103e14ac49c90c705063ff422f47838f8e1d4c045808d020a1e0a49cc7c7086a1d4a430c08b011a04143e388610ea61ac4489852b02b1244e7e0833082b305643a948618ea61e0e20884348efb10146618782811743c43e387ad08d6017c0458045011a43c43a9877d1f4242947e3828310c2117a3bec7c7011a0cc41b4877d122624e429688e292731df41b487c70dd31ba447148c386d2230a48bd211121924561688039041d20d641a8a52922706f434a47ff86d21fe434b8691115e06f4362429185221ffa47fc62b0a8d203e5549121172113862a08596807b138c2708a64807700ec47f4039807200f46f042498002338c03d880f049231e2488c05f2469243621b92811f4d24262eb883091eb48c4878808d164a0114176860b11e924065508b23062627ea47ac29d1f0e23d489c905105c523d614e82db055a0a0a475c6490caa238e2d185bc8a7b3a7c550446b8c2a1fe2124c561049214f423580391bb9235e305870a8c97195c325483b907629cc2c18a309113223444448c1858229d2459c8b3057e0b0c4d048b3939e0af458d48ab94622b6c56982111531223644682bf0586267a446cb19057a2732444cec315b121ce2e982b8909b23d454e48398b0215f4555483594460afc51c44ef83ce04c4277819e905b1adc4f4481b9fa21a7a156c23305591ffe119850a8ff316f42d4829c855b0ab438547c7804a02323adc25b08d518063008522858f156412d82c68e9b1d343ad8e9507e2379a3adc3ed07de37aa3a6cde91d220fcc74e473585b60d2a395c1cd03611c5e36491688e170dc440d412b89ce04aa2cac5a50b291be62fe882c8dab44d43fc45b389e216ca31ac6350e2d19ce1b886d4830b0dc433940bd830a02f2302c6cf11c50d1630283448d3f0864426462d8d9e444a2e3c025212d16c62d886ea8b670d4c3954547a39e1a7a29ec5611071148e00187370d1215da22ec12b09d629c220cca6b0256299a20bc2df05d90e1e18c89ba81d303a40f142ff8662073484540198b66245c00c42fd9d2e2a82144c9af057a2bc2089c0131f65009620c80250512044c1908f8918050aae4448d7f04ce3a32144c113004a105c25084a3232a361c62a416b85fe2a9a089c289055600942db816b0172083405f854b115e0c342fe810b02061cdc08982350d190aae0128321051305ac01280b9041a02fc2a585b7115e16ec1b482dd05be0b6c34687370d1208d414485ed0ad218b2144c88d0aed05ae20b8025041a16ec15582fd197a17bc22e85fd0e6e1a2417a82db0c2e05ac1c3849d120a439c36091a50aea06fc144445d85fa009410685b7115e16ec1b482df05b61cdc34485f1070e410418685750c590e1e1558025020a43c414182331ee50bfe500831917190bf62f7802505fa405c17f820d0b6e22bc8568d2313d20b9439b8689053a0a0c2bb89551a76006c2db85bb055600941b490f1076e324c2f891a50a8d0aae012831f004a0da42f78735055608b43598736855717bc8c14183a39e1d32053cf1f1e460f046dd40258bde0aac01280db0306029c39a8afd0da90aae01280a705560094053827d020a04342f885eb070e009404085b7014e1cd40c18275043232ac11f80010ae612844af802308ea0a74176853d08010e1e2518183804a029c2c887350c2a060c1b580db202e1acc114881a83070094053859103060aae084827c83070094053859104fa009405385910e6a18942db84170dba32f42e486170c1609d40868105093a08646c380010d8a257c33380230306078c245829d04fe3db4149868305c6130c17684cb025a1be42918b7515f62db41c582ab070e1172291c52303de279450389f905561d6c8dc45238a46250c3ea8b730b8e2c0237ccb6116ce1ffc4fb428996c229ac1448b66804b16ec01243438c4228f2177c12503c5091614e82ef050506160008245049631e205ec0bd000100962f78343004a061408480c1014e32f414d89050ec2200481386f882ff05fc46346f98a1210f478f8dbb1d0e3cac251845110d510f6537890686871b740018025030a042405f80b90182) (ReplayFast.packedGroup 6 0x304336831f10fe08fc0308021083d0196522829b0c220864000896906fa00f455181fb0cda29cc2de8c4d063e0b9c11f8f6b003a019446584f308c621da551c66d19424302522c9690ff118465228219000225a41be865d066208cc3084a7183f642ba522c229043200044b4837d0c23449c8168a730c22036c20f4a41a18e4a8420f49e9953a29044d74969914e04e4537421da18e087420f4437a05a10dc3f5491f9c6a115477c48a784ee04e60018a44807b247c538820b0536109401e8139114d247e538820b0536109401e8139051a18644b4403d94e20a6c212803d241a1bfa01ec03d114f2a8c8738fe913d100f65518a7105361094467827f031a0a3414784a3114e0f5450b8b612296247c01e8b5a914f106c86385d9114e19d462c8bff0fd51806300852895472a8c13b832d06220c7c5b3821916c246e43ec8769117904e669f81391a752a8e538827704162912193c277064e32aa53ece751dfa09846d24a7194fa106c8168a71154619b463684a295470a742128a7d083640b45388219000221fc08181bd0822329433a88a7094529f614e84250006106c081902d0c3229c443f8021875619b493b802094e719b432583d094e309dc537cc931539299605d8a51818600aa4c5c72b1315291634886970c1e26824a5c2190002252a43fc87f0aa525a65b38b6112d2291a4f4c9e916c121b681680db0b8d03a6436830101d129061618b628e33486c8d2909505861c62474d02d1b0e061490482b28a07140c0dc41b183ae073c0d8413f8432000209cc139027e23a251ece7d1e1209846d54a2d814a119a142c761050a0fa223fc6c908fd285e5b38b4106a6291a506c5c1238127a65b187d115e11ffe8d2921b0eaa1ffc5a449df8aa608dc917806108210b6674e8e6d1d020b64750491d8c0a1b343698bda9047038441149078b4648043624765923a241a2b8c57112e5195e80e87648adf0b9c24f91950ade195c2a949cf875e18c24e6c5c30b8229f24d0c69f0fbd15be8ca82d30bf6456c3ef85b90ade1caa4cfc5670d29262e45f863692d308445a047298e520cc2099c5610265206e40d823a850f1d3414382d11f1615641c249619b863cbc1e28f3692bf247c7458be71e5d24066eb8daf1b86366c16c8dd291b73c3476d8f3f05b23cea466c4ed09d628d239acf431c3e0fbc7a4467f8afe3ea2300c57f0c590d166578239119a0d1434f4571931e0d4c4c244dd816603e2264c60d0d2215b43ef44838d6e1af435f88be88c319fc39a442d84ba09a475143d5956a2a5c55d8f8114490e3e33c84c8871b0e2c17e433b944602cc4c343099dca36cc0788dfe85174534340916e849f20a40f187b101c200aa125d0591545018e001833b0dc617bc03185bb0b6e09ec14587b70936104c2f5852b1f96092c1b4824e8497009421f9019120213ac1c58dcb0496111c4c3428b8bde09ec2db806306761b8c00184130bd63f2c4008369115e093e184893b0c0108861da83b70a820a2a04bc499076d018e2f7833b0826018c04b88930a5614c40ac84670152029424181ad87e6398204bc06306763f2c2f584130bde09ec012852b02b2037c14480719dce37c41f98eec80c717bc230833b1f9617ac209827b0b761b8c012829b17ea0f547ba91cb13b614ac29881ad00c60bf41c58db51d76257c78d8e8500e20a8404b822080c710845fa8451092a0ed464783b70a8615742b8806319422354241882909ba236c1c6838f049e2fe2210c961084210b2241c07b1e4236d4441848284a309444c3469b89121a6a4b3c0f11b950cee19d85ef0b6e009400185c91062185c31e841d075e127246fc9f306262c7244cc15712cd0cee1398ce906762264400409b8136237a19dc0250bde09ec23089cd2396107425086c112d2224c19d80f11b6a36f41df89a1080a36da19dc4a10d820cea4b4c5bb004a02bc674899f1306263c4c6896913161b240d149cd8bde09ec2308ce915390f5601285dd05360f546748f7505110cee2dd8025067609cc674898d12d2262c4c1851d034526860788db507de36e21eacee71d563bbc73886430ac20f5248bc0ab122d267e4ed8aab202a2a9a4b3c0e520a5259652089d3062e29524b1c4e51285258679084831b69257e6da80531d75256e0f881eb12cd21ee6a8887b0695255e674884c92a7183428545ff813a0312144c2891539111e03a89da870f17fc2234251870e25b2125c2510496098c6c742519b4a0944757494b826e176a49dcd8712752526012841c889f499400f4257889e078a00fc01f0676095c880494190a6142a186c8af061924ee36083b5191e15c418649398bb2039c15d46378d8a15b431b4913915e0c2246ed0210f3d00fe01a803f1ad5210642090b88287050c46e48f590da411a3e8c5c30fa12186236850c9073469490d857f0f8f29545a683531729195e95c87c68b43195c28d85a0903f2d942bf8b628fff457c19a814b15ed1f1e2e9861b0b721caa341cb7115fe2e1c8da8b4c8b431a0c45341358b4204d23c1c7831c22065c6f047838332064c727472b8d2e1a4446141d583aa1caa045ca4501151c8e188839f1201198685889da85df0484177446b87e647320d0c5d10821056679381a102b20fb4702424988d60922327c77f04b645522e5c25b17cd12f671784531c65113e25e844e8b5f)) (q (ReplayFast.packedGroup 6 0xd2e7eb841086873ccc79b83bf1e5d0c9e00a914285e7431424f42578916122412b426b9dfa2f9c73f4239922e0a720c4c01b1222035c0c4801b02121fe20c4c01b00be46c46a6808b04d6035c3368425083e290485383bb0a5e14c4206848d0311087e14782f2837b39d477b8e2f043e3b820c4c29d01a623cc1414125974a15fc5d340d781ae06f400d8323024a08e400d412581ae327c00d808b04d6049200cc0190cee3e9a06bc0d70006093c20f40d78036022c19680d70036062436c8d4d000616e402f91b101a61a4419340d78036022c196808b04d6000c2dc84a30942035c318895281af353402f80d72362034a193c88513150c8e196808a849f183c2e84239811609ac30c8003093e18c410ec60f0fbd062600d80030db2022c1358d4d083e06248d88c0b00b2104465282eb252106262dc80d30d8e19dc2f9417f80062fc43f1412581064a84092810903b2105414e80d30ec6327421a8495128a4a348fd412583f6017c20a8109020a225c14e40d78006128c01ec6970991007624784a0803700f4092801b02fe007433685bd2426035c2c985a5109505fe01e801b024a007406b86651489035e03d8bf30782336200ec76b0037049410e803d1b4e035c33188ef02fe07ec20a8499012e0ed442b801b003a0364414866d0a2e19d4910818882ff00f409288ef01ae198c3288da7043a0d0c14d80c1017202fc08588e9000623c47e087ad064e154c6498907047219b48d28323214e05fc12742399b4e106c20588ef0d2a19d411c4343843a049401e80d70cc63f0447883431b4e106c06e84050dfe1d4c188850d08be125c148832d0ffd0d0e10e88cf024a00f406b86511b4e106c202840b06850c8e8d2818708be08e63b2865a81af049401e8da7043a08e420a8d8701ae0a6c13b88e91f8e0cc4173826c81af00f40928da7043a08e420a81fb119e34fc538810f0f62035c3368517050508e6092803d1b4e087418884a1091e0d2c14d80c10216040c474800311e2106c20583b10d1a08e40bf85af06ca0c8c62485530a12324c21e865a82ff0d9c0bf4239853623a4852823911890d2e092803d1b4e1284246834b043a369c46784a1091a2384374434b843a233c092803d1b4e16e443f841b240210141a1c6950ea508e614d8756824b049455181250cca049410e8239015e2b4c52281248473233c52241258cba00f41a58fc708c2106c10e8fc10d620a6c81e8103017e02e4852866d01821ab4357800303f20d941888329063a08e464984a111321a3443d88ab12ba03041a185c3000619b411c841b0536128444c868d01721eb42208487214e130446381250eca258446d890108760f1456a8f5d13c10d0e5438a851506275c53a8a8111b215f41a144418182000c220868d0e5722642504461843a0d2c7e388e08697000c395821d007a0c444538919015e0a6c060866d017202fc48e833111fa0d2c0df8d83105a11842de482da34a16bc41c8259082a14ac4128dcc8697154c649834b1142469420a852b076a258424a88cd0a790d2e16d882d0695247648c872b114e05a401e821d114e030414d83110c9606fc48e841512520b9c7b585bc941b3cec7a483bf1e8924a63e3921b141a10ea48ecc4d14e52286330883503ce41fc2d7891d0a5222841248aab0c5a2aa248cc72b0ff1229e10e92af0b7916be3e3921b0eaa2d242be85ae8e57229c00185b9043a0cc40de872a918b154c00185b906620da474988af053a030405c80bf0216040c47e81e31232348c187812503121f7c33a83b3118a230a43fc21d11d20a6c538861909451dae2b486650b251d5e474864a8e17373c6ea83bf1b9119c64598a8715b60b044c7426da32a24a210ec21d1ea60874332826d151e0872136c41f043a0cb42c9856921de09b452282eb06ce024405786c68c9721fc13b421d8cba08722b7c8d503690876338803d084a3f1c10e864b0a8a14ac32d8da70aa6000c2b7810d0176324c3d689db130e01d46d283ed1b5115be2b783308ce319c4325821d007a10947e385451b4e154c4788331192646942de85a908c119c630a821d007a10947e3864b0a8a369c2dc920100061cac198464b843a109401e8fc706220c7c13b832d043221fc6d391411fe21d5c40191070ed61c7c69389b88523491407180e7076d087610e861506d6000c336864a843b1094572821d0cda1c2a10ecfc7000616e436c841f043a40b42ec8331052219c44614ae584ee08a409c870b8756107c073870a8cb73c1c784403d807a199432d8a8e85f70d9c17d91a48cb700f4332865b015e00f45228ad385d6024255fca4709b62d7a32dc03d053a196c34e8a4500f64224662800c954716f43328202951f080c2de4a73820643d2522c6910d2e2162363d0c7053a0a0c52286c694df075c2084a45a53e3e9a363c0a3082100f601e8fc70d8d0bce17982b291970b0c465495995ba2b542748a328d8f00f42128fc10d621b1c852866d19aa238414d903d06520c7411c8c9313ba2ae455a81a315150c8e1918958947f3db414e49699d9a2f9c73448c191822a3a465ca3f057a28c2308c6d10c8113ce16182bd16290c0e3708a8480cb28cc059898c80c3099c12d8d80807b018401e8a6e80c309dc01ec61100c208640008969007a19b42de8239060614bc2d140618c2225a41be8a4500ca) (ReplayFast.packedGroup 6 0xd4000821906ce0dac13b8d4d050500d601a85ef0036167430c8394806b00d4191913d01ae000c00d841d0d661cdc93086c7094103a62dd801a81af00d489e849100da0c44001801b0b7617c42f584131f8e0c8c06b80af053649842988f752362302c427805f02fa05ec28d873711aa18c430e80e901de1a0c8fa8b9481df03bc4f28af115ee2bcc0f68f9081df0334077840316cd03be3648641101a1c343ce80f713e627e432389fe81d326d44de89a9136244dc4ca40d7806a44f400d83231f8e104c2db85eb0b761774248800324c214ac04683271a9a119c17586b30c3606c439b8463092a15743b185230d6e130406b829f0f9a00b43a98385058e1d3206bc24101ae09041c2874d0ab2245439d86ef0b0e10341a140d78ea60e143a68559122a1cf439d875f0dde161c3a582cb0f0602cc1df840d1c2d00d617582e70622000c06b80af0536409c00d85bb0d6617ac2db8737006a1074816865d0c361144236846301d20ca413b864b094215cc07784931d7a044450b895f128e2d82088c1bf16921f1c3aa901523fd03a6813801b0b76197430d80030e6e16dc07440ef850a29bc1a4403581ae409c00d86b300061cdc2f585f10b760a6c17582e71f8e104c5fa865d0a6214ac30d8463092a0444120831f04ee08bc11483eb043215cc2b7845117e217fc0ad802d10ba05bc09a9273029e00d40cb840d2502285c07787b0832f0b644af4035806a25a477b859f037904d61e981bf1162360c6d3820f0e721d043a78713040a47fc3aa807512021c2c0cb83ed026908160df833325023f4c3858a0d0902065c4bd84d912fd04462288bf50006006c39b85b70b760a6c0578703115e230c7e687490a460c0411a885d013a2354062802d02222a741e981bf1b0646944c3820f13b60ccc39c80750e9e3f4c38541118e6a0444144903b040a0fb473c41118e6a360c6d3825b04b2209206bc2e70006035c212841d0b7617c435985eb0b6e1cdc14e865d0c36118c088831f04ee08a42508cab121a1c12088c41d084a000c074c4630cba128423083af0926315417f40d785d6000c17a801b009e17742dd85f10d6617ac2db84130e6e0a74200855d0cba14c4295861b08a2125406b8241063e09dc117822907d6028c456802b022203a43a683850ed60a1a074cd5b0cfa06fc4588d8303263dfc48a40d78b76197430d84631f8e000c39b85b705ce1c0c45780e901ae226c136852283630bac0d881d5021a20440fb88510b42186a1a3ca97144a26242d98aba81d3000c45788c31fa20a348b3834701d11c163f5841103ae073c0ee870511911c0e24d833086c30d84590433b867619f2079c6c70cf103be4d7920b03c605bc57880f301de0d8c38187690cc51206077807501e61d2c27889f11432120450848b789e22ab20d1c6d10345092e1258a888e93154c13642a18ef60a8456f874888072cbc5b984031701207e813801a8fe70e5424a87f28e570094395841a8d2b122c45b414f966228240a789ee8127166c270809323ca160c3db86948493207c1248a9c840b28f471a8204915b0a4c14e48ab8ada0eea39ac06114f912fe32a86490b4615541e885d50d221bda1c2c73513fa0e120edc411015212fc0ed4125958e46ac09248a798623e2242ac85504f918de34886970c6d1a6634c869303b5228678f866f1c8110b6216890e897f12fc1f4473188c2124a21bc291086d027e3dc809e87d71cc4945827686970a4c055834a85771cc415d89392439049e09383ea90ff009443f43eb815212ec1f54897906a139c83f481f8482207a43fd20d021d207e124881e90fb1a34820487b8d1a043a43bc87703da26da2ffcbf11942056c2ff430f953229dc160898481d3000c2a580e9061d21de1bd8a0090e7130c51b43e589760f92030c06122fd190e3218e750ab23bf2425c225218d0dee0f888ba837b3bc40de8ecc840b3bec5f38e7c806b0dec5f38d7b1cfe388473b8e791cf639a401a837900aa04541028e66908f1574285483988aa3c72416c50f0a2614545df419f89e2067a3ffc2bd15fd1fe634f823e81ef07b407b47e58d921a1a2a3c2350a8d1ec66df8be71afd117646c87e514690b6646d903b05b110067d78a3e8683086400085f10bd61ec4200429982e20d02051c29912aa028c4564419883229ac22e47e589ce2b5a3f1cf1107e637fa3d8c22d060916162dc8584885b10b46ec825f1b091dae2ac8cee811f47ec1ad808f17fd0f662ac83d887a323ac1e847658c1a1a4434b89a08eaf141c418465b8b6a196a0bfcca102fd121601284848dd30c8447f437186e221ca013c6d3004d1b1e2ea89ce8d630dc43f24491863e022a08ec20d02390d6624883588c0b181450e46638b8a22f232dc20910f90c1610683048ca31a04423462f80061f7a300c36f25620db22f9c5170332065c6ef45db92ce38422d7c7cb036d145e71c8f15032a37fa264c6d10c01130e0f7895a80d73d447ab806b036d123e2a1862f2041060e86e82310d7a060a241c2190002176a230c6af0905117e4668418888345d4059896488771b3c2ef440d8876103452b443d9eb61fac4ef443b89b613c45c4440d89b2293a0c0d0951725035e43b84c3046a060200dc01b01ae0626138808a81af006c0c4810901ae1fe20c4c01b01ae062419387f90006010c20f88230041))) (q (q (ReplayFast.packedGroup 6 0x9f2163c5f30a2e381c0c98e4082a711840a940e98b5216f42d4820b0d2e0b242858953102603a410c83510b5a105425140e981d2082c2d482c912a60e6400c82c685931a5c34880e900321a7c89e82c681d3449c34b86910536233c2d4820b090a22fc07442c78036065a142c9c3160a0af455b4123969e12cc2a49299089a33040914255880a03ba129c5511085091e07584248447090404541638bde09da03ec0410ab2096c10a90870d5500ce12a856100a600cc10a87390e8a088c39d86ef0e821bf42ac83c5095601f40b182470d9e0e0a0f0c40517e9077e4f6835d08221adc93e41c783c21b0c20840f381e622fa0c6d0ef0b26267c336417ba362302c02c805b0351054e3db84a08123003c04841459f120c14360413f80d215d41dd848d077232b410486550b46142c2fc85fd09621764432411182a61cc2083c8c11305040652991f112ed020e04180250002086400a8473032e018a041c083000208641b48365038e11cc6318062810716342c8807e801f04fc00782eb0222342c63f800117f233440f99092801f0da417481070222003c175810104a6000410c81df0d760d9c35a836b06ca020c30a8617087e469439181af031a022c0bd854509d6337a080c25300020da41b28c831a3a33ec67385612012261c17883d913b201d40468bfc801f041c0a280830c2e0bac088861504a603ac000836706ca03048d2810108e6320c44a800f17f90516088810705d6094c075836706ca342c67d80c1234a11cc30c807b02020a141e28bf8827f041c0454111820e1aec35a836b038e11cc32c817b0b35041e0008219020e0bac0a281070cb211d4175800104321afc0248273027e0444251802922b5051600c8272820f0bac083413f8092051419380190201041e8d780008203041c0808841027e065a15dd1b100ba065a0a7c14f14890a6619391b1094642e402d805903ee219a143c4cd09b22b5a142c00118fe2fe4007c00f102909c616f848e84db413c404414b8b36022c6de413b8296079c26b813b02621a8a127c4db07f108be12e8844840b03ac34680511f35080e2cd901100c507ce2b081910e761bbc39c87450ab6090c1e28be31a6e20520ecc29b11d107462ac826106aa0f0c1eb41c7803202320dec01506e906860d08179838e06f400181790d3a4a320e3c08b037b00a42dd8425005207cc060887e837700a40d081f30182006443f41a1805216ec212418d81863d920bdc36905d624b4031416f8fe6361c031413d85761faa074c61902dd02f66c883c51d8100a62808029017a401c2dd841e817b02f401485310db21404209800303723af40da902703ae076407485b901861f2c09e803d0c1a068209ec003097e04f41278410827b01a420583b1061a146c31b40bd805214c428085a71eaa06d2014c0290b4e3d542988501017a2fd40db40bd8052169c7aa85310a0202f40db8cbb194902f60148407080a0fec00185a71eaa11cc0a085310db214040bd87df036e15740578ca50142012414d85190cea047c7f788c3117e1be4015847d000201ec05e82c900a2180c39c86ed0e8a0eb41118d0105e233b2035c69503c500a630a80030f1214c4280813d028211a40148f570b5e16e40c6813900d5063602f8731093d01ae2dc85bb0a0214c40db81d9000616bc36c806b093e226423083b3083e06342a640298f1214c42808b1708d2050409e861502f6000c05d894b005200aa0d8c899083d00a606080030b76107c24f8821005222640cbc275011501ae001806a82f711cc07441198232231a0b7c615093d056e120808b1209053e36b86910b6a17a44428940827705cc25741059292106a07fc14b21b1028e0a591c4813b3f1c0e3401d9f8e0cac25184650942022c05181f90276000c36d801d03760dcc357849302ae1a3200ec0a3094604ec00186db011607e40878fa10aa6007400184a303f20d9404e872b0285028e012804d0035020e1b28369100100ee01c803a803337bc04580190b1e082c2d480250aa90206314887880531bac10185930f9e417200cc08b04de0094014841b0212020404190c7004a1bac101859321de16f42b4877900320a72014c025082a10d432c82030b7a1b642c985671fc6042404582710052127c05181d903be124c8a7928d05da47ec06940a3804a080c2de869110b100a60128415086a1964101913d0052100423a8944805312540128415086a196410185bd0db2022c08280ff0dd604241388fcb03f609bc04080830af201b442c86670cea19dc14e85af12aa028c13f89351226051c166802902b6144c0a7868314aa136c5c3415b95e22d7c5ac8b41157e46d20a7c0290c3e1e5c5248b4316de2bcc1af82990d9e170c3b9402996d62bdc5a38b7d0052293209ac8050fc9044e012831119d2261a088c2f3010d03be2958949086902ae32c85f6802b00d41b2836903c21b0c1b381df0002086405585ef01de0e5c20f8015098e409c2f7832d247e01fc171856904721042077c0ab0bde006a055c0350156409c0578ad2815700d41b3836b01560e5c06bc013050502ae088841d01d200d406b81df0d7607840e881d906d6034c14e80ef01560d2c4a890f3093a121c1d4411181d200d406b852b01dd03de1c6828881df000410c836703a207641b280d3053a06dc089827f05f6324c44a834681af) (ReplayFast.packedGroup 6 0x18fc401880b04321fc495085bf0875089606d8225063e461495082b300320aba030c4a313f62d6c5508079004a166c20a808b01de29c46d680af07362094030446196f23e84588440185ae01542c4414f8006053a091c5310801000600081228647000419140f3800203ca14cc0010531094e0008252829f00040a7418d8002063222dc001110d02ae00080aa889b0004455444380021c12049c001012510d600084be8853000448143d180020f42213c0010b09095e0008256807b000401e4179800205e21c3c001070d06a600081a8883b000447a441b8002238a206c0010b550bbe00082ee84cb00041324403800222fa200c00111050fe600088b487d7000444243e58002196a1efc00110510f66000856c87af000435943bb80021bda1dcc0010b450ece000868a871b000442d43838002146a1bfc00110ad0dee000885286ef0004427437380021b120f1c00103c501ae000806a86d7000436b867510a50da603989f686cf00040d38931035620a200ec0c1223a022c00e889086cb15cc2a3436390ea2ab21afc00110910d7635b867a8233000408c40238026008a099c55902650d66307850a840308046f2421f83ee13fc801909914a206e2011c023043d0d460c580848693435c3ec8807062e18847b3407b865a01ea110c40504410b2e120808b19250a1612082850586265a13dc6fb06e21512136d0c705221264211411b878248a2069c5a7082a4a945fa85c68123000408d407b800618ac25691d3045a182c45c4053851a0d240eb826c8067000434e83d0801b0b2c8bc89d2800300041cb902701a50006006800101220d442bc821918f2065c048835119a201ec00685570af200044778bf300a645840194091812209ec1a8c01b004a005213dc00d0af2000410c8197001a15e4000821906d60d9413d8063119e1512006c07b06ce0dac0068091188a0fbc6a48fa705390036006809106a201ec1b3836b053a3e9c2f78c0719890246057809086a30064467400d812200321a5c52b08da1274077840b04aa14ac2368487091a0ebc1a5903306a21bdc0018693071e14121a8c46d0d76327c1d4434b8d3210aa1a1c56b11b90c8e34486f6860b121c38a430181e225da17fc0550ac609343bd417585fe0c0415f899b02ea2642180c9a702ea272a17fc4f3057a0b0c17f417782ee12ec3d78f5485ff2a0c57382fba1061f6440386d122e6188467e90ec85c71b3c2f242e186420e7a069c01301a50b7e863841e85030a04139417b8946127c7e58f890b89046e084817a823342e408d811917e104f62ab86aa81cf039c09e42a984121d9201dc38900750a5607083de849f0dec43b420b81520f92074c02501d1003e0d5800f10cd067635f835882f31a6c468402186fa00820b9c2411195051e90f827c81f71f547da87e106c61cbc1548147213d00d60b980fb006a2bc413b80c116be291c0578415049e2d620b9c03501f607ec4fb802516c623e47f48277015e030452381e702e62d9c365911f16820d9c3b09281030e209c10582e710a905ce13b80b9004a1b6433a84f5082a0424813801b08ce0dfc14a89a104e503ee01a8277006a009407d8b6702f2291c0b98b4102e22d8c5b086d313ee02bc40e81310c322d6a0b9c173006a0094074876082e700d401280fb16ce05e452389f716c207bc5b186d316be13440b982df16b604c480587d70e4a0674057827685bf03ec30c8b6681f703ec5a08685006a27dc0128b6103de2d8c369828904ee291c05784e90a4a1f5c3d283f7079a1c8416f40fb806a27dc0128b6103de2d8c369828904ee03ec5234277804a09da144c025018209de074829c81070094336403585123efc4d78af1010603345b285bb0b6e17bc5b382e1148e09dc01a841316be0ddc5ac42778d922d848dc854f0fb201b43b482770942086431a866285c3020c5b28fbf0b762d9c36482e316be00d45b082e123722c843ec8621100e171432042e39f7e16ec5b3808316ca2bc44d7866909b20b8c5ac841316c207c44a142e389b219a468b87ab0fce1f920e3c31f0161070686b90571681020e0418b671f7e0a242c881c716c2126c24c803513ee2d6c5ae8b5f09d610a417181c108b604c4523827d04ea14c429582bb00ba24920e0c6690f7a1f043e187c9102e0704350868685c70cb414441c781062d9c4d781f1038e0b7e5af866912c5071e4d781f101062d9c3ac87d70f4a139428f82df038e291c059821107ee2d041e6872085bf199c4b141c7935e3efc0f8808316ce1d643ea87a90006189436e8af1038e0f348488b590b9a3e8c16f41c7935e3efc0f8808316ce1d643ec87c50a3e16dc00186250dba41141ae84f9084e0b8c46186c5020a2c840e384870c462d72171c68908861272041c5bb1f7d00d67df828905c62d9436489af006a020c179c1ed13ed00d64d78fbf05120b8c5b286c9063e2c844fb81ed05e6291c059911f16820d9c01a42f3a52204b438b4083935e0bcc05782fb1682447c52392910282020c4a5829904e50bee14d876085e71b8c408829d0b6e17bc523827f04ea16cc2098b410ca21a0434f42e38dc6000c3128591065a17247d1827d1a9a0aec14142e196c2128c144831f135e07c40a080b105bf2d04335896285b31b3c3658bb88597079c0f4896c85271f14125420b84160a4c17042c9a482)) (q (ReplayFast.packedGroup 6 0x14ac6a3412b88ea169c095813f8d2e17c42de412b807a28fc203812b012a169c09f86910417000c20140958a26143c04a8baa827f28fc203812b0b4e0ba428785bd17c200941758ce904721e3413e8905154d04ae2d382e9082616f400186d90d220fac285869f04710256289850f07162f12047c69d08da17b42f48659085100f617a803c808f169c2388c4d0ca61554348837a807b00f469880470bde0e42023c033011e0254696403d811e00cc01e80470e7e082a023cd2d0de211d42318c61029a34a201ec08f1a5a00f4019804718020f0c690848f0129011e2bc8033008e348409583d119ae04fc09c8ca6827f0edc93887948257009400185eb07ae023c69680330a1e0fc469285a724ee35341f484670b76104c30d812b077618f425c878d1a5231840dc845514cd011e02f8911042e0f441eb861b19ae04fc12a8046842f1a5c348844d091a0dca0a6c45524d1023e34e808f0756053490981cf8b4a073a047c5f10bd600f4047869d042e1adc236852b01de0d2c28286f30fd60a5414142558bde009400a8274842f17ac1eb81cf8d3a11b41dd861a811f1a74626802507ae17ac2f78d31011e30042368d4d0c364a741dd41b3880a017c1f1408f87860954690403d807a00cc28a85110a26143c0478ba917562e6420a89bf0166296c08bc4f702fa07dc0d9408f807a0bd463080330a2a1444289850f011e073c696819514b2297c52e8881082a104c1f88d2507ba313434b8675022d073e295808f0a1e0bd401e8c610066297c0c98d10811f00f417a8c610a22143c047834b0a562eb427d84f9015634c48198d21183e1e543a1865d19fe0be4643408f85ea00cc28a850f1a5a023c10b81cf1739085e17a8d2d007a00cc28a851103ee06cc0be8b9b039f101404ac3f11a49023e01e85150a22023c01481f70366075c0be8b9b08260082047c03d191a1454288850f175a2e744938cbb02fa06cc0e787d30ba21504208873108c6128c25c83ba807b00cc01e834b012900f60198473190e11cc01e85dd0bde0f5c2db80031a62142c66b85590aba14fc3bf403d812a11cc69685150a1e0fc469284050f5a31344478b9d23c6004c01e8029011d025604a84731a410256239821704de02542f78d250723169c626814d0d221a5c001837b142649dc32b840707d509be28a8513076e016c1d38ca7180201441378fe4842f11cc6988c1f0f2a1d0c1c840958f1e1e8c3ca87430a2a144404a83db0a6a085c64343919a62082e9378cd6822f109420f8029080e100c52d40a5983e016c60a4033814a30640198473186501ae2fa8117087100ce01980a5183211d41c8838b00d602ac1e88c470bd617c41eb8003184a10a431c8649183a1d6c1dc884680d700cc0528c1908ea1a7434886971886000c1f68453187630fc2d38a1322ba100c2ea83e7034247ea019c0a5183211d428a850f006645742fd848907321a74348869718860dcc00183ed0ba230ec5168bbd041614c40354399814a30648ae8487186e11d428780ab22b6311c24c83bf174500ce0528c1908ea144c1cc8c3b0b4e00cc1d486910d2e195c00184071186100c1f5837316720ba493b857305d630a461082f118590ea60528c1908ea02ac6268c470be20f5c17582e9000630941b79277183a0a7411c825b154208a448640338a2a144c28780330a561a742f585ef0be224f42828bbd09562f121ccc0a5183211d428a85130a1e0f341f68c43006614ac34e83a90bd617bc2f8893d0a0a2ef45e281238b4a12aa052c0a508a2048c378926908c630fa091c73f183a30940918c330ab60e6461d85a7014a064468c8c2104b60aa45f08c4688e3169c0a78be0873302941cc846d18850e6609183ed1865048e23880a5814a311c054c0ab0cb2053a052c4b11886029461b82f51866116424940a58962310c052845508b230fc61985fb090e3f841cb40a5814a2f942588c4301520bd461940a9878a12d2052c4b118860e646198459073230cc28a850f07da30ec3be8405014a02a40918bbc896b14545cb83ed080a30ea258c4b117ba30ca258c4b108ae30fc259c52b0bf61a741e8891b126617ac1dd44b197ba30cc1a58c370d3a02ac6238493877e124c61a446f8b4a0d7a02dc5150a26437a007c05b00b2003a1efc12718d106be0d7846f02310ede28a851322b1049e2438405076e20b4093853107bd12be69883c3180111261df83c51a7a112460844ab880603cc25b8679096a15d416941798bd617c40bc4221890e0882249cf8f183d097e12f8bed04d2326212fc25f04ba3052248c3bf183d0f8e08283e30a5a0fe2247c7ad080a029405481230209121628a851300aa0f041d3421384b2084a224cd4d0ef9110e02085150a26096402a83c104261e4c1d342438a2a144c121805685a70b4c221440f80320094813801b04e615ac2ca8593090a0d7a1d9c5ef0032169c626841f084a101c36c8d4d08b62ffc33a837a870f0ecc1c3840f083e173c22444818d7212a463a4449927e466c224446980061cda230c53d099e0a7c030443b85fa164431d431f8c1e19ca159c6cb223d08967e584a280c301842308cd515ea009411283d0855f03a4816422581d21482030c9fb00c23e8459f82251f8e2c32112c1ef14fe0c6401284c9161d018631c89fb004a2bd45bb86cf16b615f403082251646) (ReplayFast.packedGroup 6 0x127a020c0910066010c0008c8b1a72042432e82230082118c0469261010e128c24f8ca900a20164298852f19b6095c0b4829f026502460008033012a322c084926101220bac6548d3d18ca336c0a687b90321026e02f809b014b0004602834b182200cc1f681e11811026e019809782120aea04ac3390065023e00080331a820ce460a405f800200cc02f913d0672348202fc033204e300202dc4570f0a0de202ac11f00920d6c00181a7035602dc36d815703c5012e1bc87810f6601ac1738c56801f003c868402b823e0124002802b00c606c2018c0310016000c372403186fa19b4004400b829e1a441af40098dca164c237850a800b047c2419054800300f400082f50066012c14d800519ae32fc64382430012329a002c00508c60004259800b077e352c1f68d568017002c018404b80960efc1e08c1480970bd4257403180020bd40188c01007a0f0c698403180020efc1e0805e801700140198463021205fc0bb84a9194a169c5fa84b9027e10241dd819d06e5002601981092345001600082f5000a34a41df803d1aa5000617a80050066000469480091a860a6c01e8cc71aa649d43d08490801300cc000800519220bd46948cdd0ab6110c60681091a9a000c021839d0a2605fc2d38111027e407c5ae400185ea00040048c0100b61e5437a878f0f460bd42fd803319ae0a6c65f82ff24ea329c6928209194a169c93b84b9027e1a7a004c00105ea00cc0848d4d0086118c2fd80c5001214c48d88327237a0dda004c0090066010c0848d4d018a000c23185110a26143c5d18bb3175604145d684eb0916111469688230351002601980430212353406284630a22144c287802917562eb4212844502f21e22000c463006600c402181091a9a031400081bb0155000600580310446326423185150a22144c3018be70e721bb43c583b7074e0e9404a80090a7211641ed80008063002c025803d014a1e543a180308097118c005804b22b61454288850f04820154299859b06d62eb42098b9a80ab002c60a8c9904b23392025c65d0cb234340528c150f2a1d0c018826319c900c63018c98801700c424886ed0fd2157c23185fb073a00cc02181090446000c005403189221e543a1804b00622fb41758c1317f5012e24886ed0f021e543a1846306f20d540258c4b08b212cc64a404b89221e543a183550aae118c28982e905d6320416a863902f500c62318be9092611642598c10801704f47ec85dd0c72109420f915b0052174404d80c4800300cc6a580011aad00160199027000a002c0258c608017002c00280330a2a49a43da8751007a00c4698810905ae3002018c03d076e329c01985151a620b5c60092610575002e002803308a2012c005811508aa34b4048805518021e543c880310e861bc421c85371f16321a02ac52b0066144c0488c01229234c432c903280970014019804b00d61ed43a883b7194e01541038c0080ab1454289805522920eb4698855d0131012e1748cea808f002c174847319d5002e019839b18c10016002845308ae1144005806b0f6a1d44047400b801612143ca8743008e012c1aa8c4a8097012c01940478066011c025c1af05d233d2023cc73009631ba005c0f3008e1ce437684910015011e0798033012e011a079c03317d206bc608400b8066002c023c09118dd002e00582e919f1002e019865900320a62002c0050f021bb43d99269011d001628a85110a26011c934806b086610c4002800b0a6e14ec1c983ad077e0f043ca874301e62fa41748bf681e7025c01e8c72812f022c17482410c0631f2023c7b50ea2011c047c491076e00cc04780950cb2334c00c8c4f08ea0a6204ac03318e6081c65a408f890a00f460a83bf0149011e3da8751090a124c023805f807a3052023c4930f761d0c01e8c990116156c1208d18807b19642f7807f029e19b2019c0470a5600cc01e83f3012a023c095803d18de03cc02f8d3d0926355c00183b280bf011c297808f080a017c91a8763012e0fe41c18495177619d430d40f3982232540958c6f007a156c09380f31a12097468c4127825631bc04a808f007a1ce437687b3090a49a469e82211a9d03ce32e803d06aa355c92f8ce1032232c204ac03d01e6116422b8d4f012a34f40938d57077e307c3ca8743006632543bf8ce0824f114405440f3825600f401983f318dd0256093808f847214ac023c03d0a22143c0238bad071614442878047179214442878047175a00f401983f3011e14442878515008e2f04202803d08da1444287851317a6315459e8d3d077e0f046ab8c11092e06245ea8a1b062e3422047c04703be08e2023c047011e1a744304047811e00f4019850f008e00940c9809501e6297a0c9c033004a00f428789c101e70fcc11c84490bde355a04ac0b30065011e047803d0a26143c082809514da297c445823907160f74203804714ce04fc2de82a901e5025604a803d00660fcc68d4095825600cc0c9819918dd023e09581b90d3a20f4082812b007a13e404a82170be20f5c2e6808f0006073c25542178d3a485421241df807a14442878bad07164a1a095c217020a11d410b812b047200f434e842b0a1a09bc04a800309660e3c1d781de84df04ac137847b047109be288850f042e2f2401e838b175908e601e803307de0fcc6a34217825600f401983ef07e6)))) (q (q (q (ReplayFast.packedGroup 6 0x18241d5412b914219bc41c412782a221ea091c4990849046e1af811986f601fa08aca41112d04461ca85ef0229026e143809b15a1042e9018ad709d62b12043c15500bf054443e405182e201443bb833e807f096c2ac890a803300fc00c8bdd1c7500667168e230ab6021c6ef80191ad603c402f83ef023638fc2478e3c810f00641c48e23010e390c08585dd00c638b413e807d053621a471e410b9c4600646b580871c8609841e2855b000638b413e81f31c560a6c04980eb0216040c102811b05de0ef471e4093884a3f2c4f440878bde00fc26591cd084a103c049403f807e377c72080871c4600fc6ef8e2d0232390c3bf87390dda39041cb801307e2044471f41199c5a00fc6ef8e41003217bc08c8397072a004c00b83f11c7e169c2338c4d07d2101c20485031e9a116c33a85430ad60dec1b882730db2225a08cc03f1bbe021c7204115806218341d54111803235ac9238467247238f2043c3f31c7500fe8138e3b1c8200646b58e2d07da38fc0f08bf50b4e38f41fd83c1007e390c5f0829b1e9a021a01fc0191ad638b401f855705ae1e543a182131c45006689e8e3b0032390c088808b021238b41208ddf07e60fbc7208e3f036638f41df8e230c9e2f9c31c8451239a128a088c08d0222006489e84251c76051c2358dde822344f471d8003003216dc6a6808d028e377c1f983ef1c8238fc2f885eb08ce4a74209815306e5008e011921081f73f2c01a4019a27a38ec00c80030bde10948e683b307da38fa07ac31d1e99010609884e3008102d62bc91868163199427e409583ae076a02fc25904c6388a025c0b1062217bc012804b028e17c42f5809500be1dd41c18672812b1b041168144809717bc058831104fa025418880b1004a17bc0a3804b03420954086805d21a24a9a04ac04b0941017e2f88311016200942f781470006095413e805f1a9a017449882448097012c00185490a8620c2025c6dd0bde000c0d085eb08d2189c1b9804b08da0252025c04b006606e2025c3110bde02c4012804a8163000c18885ef01621b742db87b70066057c0d085c90c2e182c1dd809511aa199c0dc8f571ea2078c17481e503ee02d40798963087d02c6045831101ea02c403180030b6e409c23981d5061902c618880f501f609c42a980030e6e08d42f880b10282252c24f88a71022128a058c55303420c4405892a71036087c8d340fb862203d41188233000603ec1478931082e1cda07dc5cf00060adc0ee90b30e6d03d61888fdb100103ce8328aa681a31efc1af40c581d240f205bc57f0c720b0c2ee82410b3602dc062807300ee27da062c5dd01d6109437381fd037902de0458dac815700942b240a5804a103c2cb40a184ca0f8436f81048137139456740958a5603bc23b81230a0902461b986790819023e28e8644801f003c6054087a05a00d2036c7ff155501ae14f81650ba5017e13a827d00ba1fe2000c00101f5016e000886e80b3000415240558002066a028c0010391012e13a878d04f9011e48f84bd1c69010e0be883680831b4c8c091988067409c32e80330bde1b7431c80250536056c045806307ca33a443480410086185c176914b008e1264209844b17ea012c4a681bf119a2d6a025caa1153a46944668e2707a622c45068333182e44ba023c2ed0116056c08281ff08be40b44a6834501624692021c0330116018c00185b700820f5c19187b7053621a439b83e50bd61b7405d80c311aa185c17683650516020423b849d0a6206d2020c47512960462019c5ef004a19740a3402b85962a72000c03d000200cc021802b204e3482015c001008600ac02082eb18c90106000804319163504020805b1a72011c69e845910d5011e23185fb01a200ae00080431a820104019802b1a7a11b40d78c6500b612cc69c402b8002010c6818d4100820f14645802b18ca1164388402b8002010c023846300820e24036803322ba015400183ed1a6a028401540478002010c6a08041191601ac69c40438086011c025804100da14541a5805100b2355c6868d5304be08bc2298c7308ea0fb46a58405253609e455e405980a20d2c02180470096010403680330a2a0f14130805f00b20a6c13e8ce110d207cc658405980b201ae229886a80bf101494d8279155d01661f68d4280a30d2c0218047008200cc28a85110a2632646488c95078a016c2298c4b009211d45cb8921173e2e841d884051245010e023804b008201b42898043193232042438701078a09a40284043808201b4025805f0086011c289834b090e1c0402c8d5680bf1c0407a4043808e012c020806d0a26010c68684870e0201661e2805184f22aca021c04308c60c12021c0470082047c094860300a21cfc1e2876f18e633e4380804302c20c6c65a405197ce11641f683de808f012c020806d0a260bd41a58d31190e33fc6968261008e34a42318487060a1c042258279194e433c67582f11519011e17a8d310082321c1308559009633fc02882f518c211d46988041190e0d5439c87b300d6011a028c161022a11548a3404b8082012c32e82f51a62321c1a582eb1a5a31840218d29029a3b743dd404b8696012c6ab803307da07846a5404b85d60d2c32e80410086014402d8c6f08a6012a028c041078a31ac6488d4f08b2172c66e404180be023c04d80a5012a0102021c463090e) (ReplayFast.packedGroup 6 0x1143ec84970525006e20a906e801f07a405982b2800b003c0d0800f0996006c021810b03ee02040be8049016a13ac4c789e301360604045804b16262aec1c580751b6a06dc00292908137278c4c7817d03ee2c4c55d808d0716026a05ac04900862a82024c081001e010c08584cb0091026e03a8da4809301247e540818086020456584d315a1020627584d91585010e0408fc7001e020426580430135020604084e5154e020426c800f154a0504948408180360204556849b008a278c4c7849515762b347e5831101fe467c38f8ac1101a104c05a4081801e132c04d817d106e2ab2024c1f502fa1d9c00281b480370a24007c01b08ba003c5eb804909e2288a024c01b08ba003c5eb8aac801f003c00d88cd145213c4565400f803611740408973001e288c512849b13a201d402440b5866e2b6a040c01b08ba3f1c45b801b8036020405a84ed0c322b1205acfc7010213b430c8aa081031854512801b145e274405a8973010201140ae8a232506288205acbd7144501261c081ed008a01247c88a310826289a040c5bb1461012636785dd03da01d441d8f7c8037139c26f85bb13a207bc5188a2522e2184c5188045107618b41888f4d1445003e24a8a2a800b0504002839b003600cc24f40058182003c0d581a7000620840f180bb00920204232811f000a0b9405a84991f8e1ca40b1881e816b128c01980b481030204060800f0356069c001882103c6012424c8fc7018e0cc409b894b02c6208c20f40c785ca252c8ca40818282000c05d804909460d9c04040b58006208c21140118022060a054c6cf0cfd00ee356835c806f00ec01b409d8bde0266326865f083501ee00a90d100ba065c23a80a880db01b472c8e5108a6395a036cf4108b2398a02dc05b00cb0bd4031405b8bde009441740538be21a7a026c38324ed011600e8ad51f8e2aaa00ec01d1466011456e804d04222a6a026c053009a2784542804515ba1b3400e851f12b2263403280cd1152086a029c053029a2aaa029c04d00a6263488e8aaa80a72a140228add003a28cc37080cd15b23e5c674806c809b41d45554045955601144c6804d0b762b6400e8a3320ea0c0a026c01d1466186456484e3153605c42dd8ad903d6149c3eb8725008a019449589e0808b4294555401d83422b745558fdb062200744c6831d13c22a440a48833157100b61f28428802f07b4501400b82f6002a006c8d30bcd002e00680450502003400991e50015004e2f78582801b004c024804d008a003402d802d008a2414026800d0022005c009893102860124029827d15622894276807b131202cc6fd8099013a213204ccd0f153901ee024827680b7369c3d6834b0ea5014e4828da11ce23bbc10a87391dd61bb43d6846724723ba2006c04904ee05ec00880170026050c022804900a6003403d809900b60a441748f888133012402280110026005c0a1817b00a60034498804d00f60a0c1fe80b50c6608cc2eb80990aed02d62cb821d016a3f2c68784a2816b27a438c81be80f71c9c95b84ad0a8a04e413e807b10bd026692483ff0b32343c0bc405b8092035a006c049008a05ec008805301ee343c0b292b7001a026402d8017002624c430a8659061209f48d24099802201140bd805301ee343c0b28049256e003404c8d0f02f6004400b801312620134024861523fe1f8a04cc01100a603dc6878049008a05ec0b292b7001a26bc0268099084a14ac053409982460a4202dc24102d1003609680450022005c0098143126205ec02980f71a1e059405a829f001a0134016805b1366268c4b6897713720c4c162875d0e76083c04c84ed029e3a5434e89bc81330e2c4d7405b825a011400880170026050c498817b00a603dc6878165016a003404c8b631406294c59580750626016c5544099808a05ec07b8d0f0586031c544809904f9031e09680450022005c0098143126205ec02980f7009a01246878165016a03cc16180cf0133163c04c405b82e2016c06381138c1619ca067c00d24ca27a42538a23218e01d40b88a9f019e016a079c2c3001a09f44f484a708c2288c03a814902e2069402d80f301da1264148867c816b343c006811316822d144d48b1d13e6052403a81670e3a1e6c13e8b4113e601d405a411391be2a5207bc05302f6004400b80130286011402682c901ee089416f816481ef08f47ad80f71e9a23da07bc59b13d220042104053808a05ec0bf804d00c633a40088017002624c40a1804900a603dc1018cf3022600d42a9833a822708cc39b91db216503de2f7817b002e16dc02985bb008a05fc026806319d200440098931028601246798831046615d48a5803505fa03dc21088cd0bb6044a029c5bb008a05ec0bf804d00c633a40088017002624c4024816924ca3d6c11b82e9053a014c13f91a5037e0d1a0c4c421153905fe2f7827c82f7012413b801482f3077413d4177976e271c1608b0882d3113c67941658a8a09f4139856b047d024620380908073031411f40378072379c01b8e2482bf009440f827682af3f1c0a8842482ab009455489cd153e200480c810509323f9c53c4087810e0e7a0a8c14d2239053e365819e829b0ca40fc802501163f1c40f887e827f170c15f83a0826718b48dc41318bc21c3c26e411b8156046a093c2b10d7a0824118830b039a049a018c031247e)) (q (ReplayFast.packedGroup 6 0xe6010801b0da60a240088cd521ce14943ec871b00462bc41d18b6680470cd4051849715ed006e01c81cd0042009400d8cd523420a2400890e70482012400685290fb21c6c1ff82e1004632e45954049804a2d8a01cc01b001a006c1208011004a138405580390f3e154c20e862b020a197c04a4039807200bc00f403980361994006401b82a20094120802f101e092400d803880870c7488e4023804a280a010c151004a008c0108583001900e600a85831b7900860088a010086008c0088aa7171a15fc0b5802f004a166c5b080790041008e0118015005e09cc13e856b00fd008e017832d04e6008c0349257015600440128c4d0f4d008e011802f24ae02ac19682730b1e00e2011c02f065a09cc8f082f500220094315822b0045010e00880251715008e02f8a4b0e5a0b743468d3f00920a5c050804c804300546de400d802a0034011802f0042141c0434021801a008c165802f24ae335417a80250086022401092a10d622422010c02519aa00bc92b82f500460b2c00680430c2a00d4210815501ba0082021cda715390036017925700460b2c66a8015001a2a72011c02f24ae008c8f380c50aa5008e0178615002a09f4011808304760364021404d90e202b2024c6e90132013a021c011004a0084082402381b603142eb88d68037009490b8b62802300bc00880150086008c00d80250a5e046c2ca91ec808700bc07b801b807a006c026804300222f5c20a802f004a012440780a701a6015a053c57d0b020112024c0250c2a0122026c0150022105400d804c80470444011404397ae010c01a82f5002200bc06983f4808700440fd802f215d004600a80a717ae00bc008804302b62a7400680de808700940184011804a00c40538bd702b600440ec800d00690046053815b204e2f5c0178189014e056c0128bd701121054008880100860552008c0a702b600140128081017e02e45eb80890182409c08181fb005e152c00880350cc220d429581e7241e0bdc02281610c2a0c1c063401181d203147c280110e66049a06fd0271b4d029e00a802f014b09f4139856b01490266005811c8127261c2238a9c80fb479414d8203056a00cc1ff4071802a065a026c0ef0099015e0778384805f042413b40238bde006434e8099031900660ac85a700320134011802f0bde2f840dd8425083e1b64202889d014e0fcc2988db5114606641ba830100e100be0118019005e06b4449402380ae013400181590b4e01c403e8425083e16f47e584070db2008c01a407d803205fc02bc04d003205642d3807100ae00bc04985dd00c64a6c03e40578bde2f847a689e8809b01c40ac85a7254a03a401280190b8e034c43686ff021e0fec203840503f200d444e8421014e2f841f988970b62094c78c8ed3048215ac2c78ebb094211f402b401984ee056406f8159080a0064018804d01e210bc1f989371e4503c60ac85a71a9a0fa400c84251f96204403d82c7148d00662f785dd02b2101400c807d81d60fcc6f28df11c0601f470440eb9dda3a1c791807d1e55006603d801902b2169c6a683e9011609042f885ef080e000c7008f1f032a016c742868f07061cdc02984b91e3a03cc613404d81be101c78f84250a6214bc6a685a707d2022c0018e0106ea3b9c03d8019022e06540808023804608a402640df9a9a119a017c1591c0236d401780eb01fe018c2f58ee7253603c4210810b01be03ec08240eb9c0236d401781590b4e03ac95285c7021736d479083fb080a3c64210840104ce3b9a07fcdb51e42107c07f87950e860d5474240ff87f6101416b8f1881ef005413e40f38256006206bc3cf1f39033e50a810b010203cc4e48073019e2f3c07f831501ae2f4436480f714d207a40928f7a81ff035c5e880cf179e042c04080f714d203cc4e48b3b142a2ddc18e872716ae0d4c0b8866b01fe2f1c7c482cd067a1ddc3ee80851f962f2a07fc31900e61b240f490fa81af033c50a8b7701ae2cec085808116ee2f3c17d80fe81af0c7406b40cf974a03dc53481151796139c07989c90216020406781e900ee41ec26e4115a3d22dda085cb770216454c5e8410b82162f3c5bb80f714d203cc4e48a1506523f1c5e591eb20fa2cec3938b5682170cbc5bb40f796ee03dc07fcfc7179503de28f9255094503ce5bb814d24a228545d280f701e6020403c814d024a052a079c14d01e503de188911d16ed03ce885822481af3d345bb40cf9a1e1182063c835152a053c1b1401582be005205ec08b1b4d002603f860b001102ee34e846d0bde08342fe8c510b1e002205ac4771bad026e31083170c21020604d80810849026e7e38aa881032aa488e814d155101d6364835080df04e4863406798360b448978e508093126c1e84043804a031495785d70aa9006e8138276801b44740128aa9011603a44748553073a00944ed8a79113e170c0218aa70da642047ae87d504921ea496080dd00360e7c00681cd00ce012200dc0e911d20e740218aa70da6276c84087d50f524b040458a7903de1f4406e92210aa6009420581150fb21f143cc85c31eba09242bd889f01d6092c1d7842700362a841ca850d078e0e2c05e806f05423b6a021c9db082a010c49d8a888093048443d4043804a10544e691f3008a126436f83b506fe1a44336401b8b860e7400d8aad13b62a2455391f32372) (ReplayFast.packedGroup 6 0x940118e8f2386185c4a388a48047470c02580250c2e1102010c451006e090400c80d511da45ec0ca91c30c2e259200cc64304d6161c3f687ef0f0e1d0c1c982151ce9001e00d82f5003a169c20985f10bde17341fd8011004a000c2ee8015000e10846a6814702a6006494e8372800f09040048ee71dde3ba409e87e90fde1bb43a18007042a39c200ec08b002217bc01082f5002a108402580110bde008417a801b002a2414002801f00c6104c0018509096e014c00e40218036104c2f785cd004a005401083bb0cce24144c48abb156a07c44b14021802a255c00485ef0022177400a8da11dde3ba40e88e70803f0bdc7a383c518f5006e00d801f001200442ee80150bde05fc482800501de39f46d58f0903a23c0200fc2f5002a006c0bf80110bba17bc0828d83084220fc295800505ee3d1c1e281d11e71006e2f78015004a0aec2f78015011609d402e85f1004a000c00d801f115a434400e82450d3d007e0128d4d0506006e2f780150041004600a80111b0e0bd40318fe3032d0046008857500060072008c01104aa022a008c0110bde03da008c0150022154c03240118b9a005414890c7075e3d6c2f8814480130004004801b002a002401180110116007c54e40118012008c00890110012008c046890515390046008824f0012008c04680350b9e009c2dd8b670776199c48289631569009e01a80090022173c001858b06be034401d8b67004e012c4d78b610382291a013c009006a173c1af80030b1619e40688011004602340138497086e0412013c3950a0a01f400c40118012008c0468035004e00f400885b7203208cc3ab40278012008c046884d202200462ee841302de14ac17a815b000a03ac78f4009802a00440208b2100122d944f489f7004e47ac5b04027802227a402080090b8a00545908b650c4200d40138b6700624adc5a0866b005e20440868b5f16b6471c26a8134805f004401a89e90082002400a8031004e17144fb8b6516420d844d78039005e291a018c29b028e48fc0068707030900be5b3814903da090447d8035256e2d0450b87470062015416780c901da032c0978200804f00444f480410012171400a8035005e009c89e82c880630d4c335817102921b3c028805904fe17048168b58801300444f4832d0022002430a8b66801300440188a4713ee00245a080390d9613bc30b8b5a806300444f480350062089c001804916c207dc0218a65129646c458b82ed017609f2024c01100122d040d08b670cd626bc4fb81ed12c5010e3ba8112801300444f48035006208a40018009002200d44f48015028e4ada018c01113d200c464d4041802200d44f480312309004601c8011008226241608a7b20ea010c7e380f5063a3f6c300827f07a9010e6878039002201040228a8b131227747e38ab523be1f64403809a8083004401c8d0f0586166c4e282cb0afe086402089a512de341c7e389c080830c7401c82c3050a41d44d58fcb1e9a3f6c4e089c712f24334300403993862d8c0088ab7050a41d45a980151f963d347ed8baf176e41f4530402f863e185407191b10591009e34e8018804700542f78011006a00860018275045200761eb87368023004400dc01519d100460089151084500464a7915306523f2c68791c306da1abc35681cb0042279c0bb801b003a084400891d3069a0b34011802705822ed43b68b34804f269403a89c480472c1c3b68ae28043431c42590b7043200845078bb90c0a45cc59b4021a05a09fc8638219109600845d88b5114be282c8398b32804340b413f884b00423e045318a4323d62752010c9f516aa47ac58f401d975e27041608b02803725e453082c1147500465a989ab05822baa006c015249100060008011193d000600d80250b06003401080230da600041448011003a009c0a890e714462a748b582110b7e170c54a905114f1009e55689e30086420c0c58a92804700940008081003700bc13b8015014900060088001055e0412000c0210512006c000802302a21b4c00890e7128e14943ec87db100e1fc40138039057e2bfc2bf81328073009c008803907462bfa01cc57f011e1aa41714027972a02a4580402380420a24188911d128e0a24010801b00020c4488e801121ce1b4c29287db0fe2008c18c8aff027e2e52011c9e501522812000c0010046335400d80210512009c503833516cd009e00890e7074500060008311051233541208021005e28e458089e509d20c4c570862b04222ba48cb882705b612b457b8af906860c94030846d0859008e00083110512335400d82410042009415f83630cc220d41898ae10046084457440238c560b6c2568343001900061448cd5003600840118001007213a42718b7a8003008c144801119aa439c010801b0da6090401285250fb61fc40008835004e00d2000c02100361b4c144801119aa439c29287db0fe2008c01c802713ee2d9c5788b5b0092170c0209025227e0c84315818f038a0002013c6d3004e2794030807902d90126369801121ce14943ed87f10fb21c6c02483a315e1012601389e519722b82011ccd50036008401184e516ce281c19a8b008073274c51c8335148d008e144801119aa439c010801b0da6090401285250fb21c6c01c8661004600d201cc02100361b4c144801119aa439c29287db0fe200e44f2802713ed))) (q (q (ReplayFast.packedGroup 6 0xbd46e540058006000401a8031002201dc002803f002e001c1c584eb011614ac01a8dcb204e11cc08b8d650166010a002c005000e005e24d8037006a005c000801100ee000c0188041009a013c3648f7d092a00ca002c0350002004403b80030062114426a808b000a011c02784791bb1001600880370116000c01884d508a219a42528035000201dc36f84990066012409d804303ee026c05a40018016007431c804f008e0004045852b000a376200ec00b008a126c5508025153a0004045838b072a3692004c0190045000e34880030c5e18641ca8015003a185436c81190d3e0f6400440038b72150c001400984ea006400480bd00550076037801c803f0084020804b169a00a452a800f172a18640258b4d008200840148a55001e2e5427a86d90cea2de427685b9072a04e401e800316ca0f64038801e8053008450281ed008200a45ca805115fe01560be84f703ee06dc58b92910186252c24086d480a3131405788108097061c34080512456012a028c04100a22e540c386810042332c57f85c3019a20ac3fa8fb5054e09fc1a74051830e1a0494486d922da3fb47ef85b90c0e04a47b680550416186438a4039941e015c0288b6700220cac16c803903da0044194832b063a2aec5dc8b370afe4622028c05116cd015e049805716cd01460288fcb1765015e02891511765014628f800a800f001c0674017800e005a027c00704910136003880e804b001c012404b800e015a024c0072009011e003859a806b001c01a4043800e294a020c007172100fe0038b84806f001c5014033800e2dfa018c00717250036003800d0c2a0272017c04900f2008a016c03b16ce2d945ae847f13ed009e01680271b7500b6295800a804f00f413e89050009009603180608037001c33640199f8e002e003801880130054004800b05820af400d400b80c6002c02280991f8e33a41b78fdb004a01fc04086af0d5a012c04383490122474c108808c801701ac005806319d2166a005c063001601140338ce90041002e0058685004e001c02480811f8e0dbc7ed836d00fe1abc356804b010e073404283490faa02443b891d30616023403e82cd2245009e00586c900120afc0358fc719d23f6c01b802d00ea022c028808505561f641a982a3008e1c9c013400b804a00bc02f85bb001500be6748f4d00d100960178f4d00910026003804d00b23f1c00484f3007d002602c8fc700c601940268025058627ac04a804d00b2013c0458025009a0b0c4f580730012016418e87271fb62bbc1a98172804b018c0328059009a0094018804300823224026806300ca0094018804300820164019804f81ea01a2021c57f10c609348b94033808600c40f7806300ca013418c80250afe1b4402c808509d21f643ea808f05461dc4352861f008200cc18e87271f12013c166817106a60cf2026c09f1502013403180450132001c04390830faa1dc40d188c1063a03d4393836f1fb60db4041808d0d5e287c0e6866b02e20d4c85d833c813f3f1c04cc00700b101ae003805e80c7001c0318d0f00b1018e031860b00d60eea031c03d0d72027c35880990c7a018a04cc0070132027e04f801d800e007204fd02d0bf2185400382ad189a10f2049ca0f157601cc01c40018002024a001c00306b101ee000807a813700041c34099800209b204ac00102e902460008106811f0004439408d80020c3a044c001064d021e00082b881070004338407f80020f2203ec0010ae101d600084c280db00041284069800222ca033c00111190196000888880c7000c418406180024aa202fc0010ff5016e000909480b300042a2405780023fc202ac0030ba1014e0008d4c80a300044b8404f8002264a026c0011301012e0008972809300044c34047800226b2021c00112e901060008990807f00044cd403b800226ba01cc001138d00de00089ca806b00044dc403380022662018c00112d500be000898e805b00044be40278002269a012c0011339008e000896c804300044dd401d8002107a005c0011379002600482f51b7d002600e8021002a24bc00380230016368c13e8081014e0022011c0330002000c20f8425093610d2010c021022236fa010cda30042001c00e80090162000414d841f084a40b41c5849b087500760038001003a357a010c007001900761f98c071b85004600380108037001c040401980021092008cb631f8e091c4e1815116c5002e0038001084a14ac0058f3705ea3cc41f98e0a8017001c00a80010536107c0ab8ef3205a051c2a240078b76006c2e68011000e10440ee8413000600640058823023e11d40e94019803617342f88003082616dc0a98373003200540088007082203843f582448033006c17a85f1002a17340088007082203940ee84130bde009401991b10942018c1c682d3091243e41b988e704fa465c21e4007803a00540bf80150036016c17a8007003a09042d384130be217bc2e68011004a000c2ee807b1a9a01741f4814702a6012c19384a5006e0dcc7d18091253a12e41a0855d004200b420c86390046011c8bd8018804700dc0048e8f004600fc0338f0f1e9601b404f4023804e3a52010c0150bde17c400d841305ea009403d80030b4e00746a685cd02a60dcc0a3805b012208b42ae929d000e012c02e80110bba008c010402787e63a62011c0090096) (ReplayFast.packedGroup 3 0x1374756800f0e122bc45a087a5051a0fdc1e6849901cd001e0018001000a00442c0803916b613ac365800900c6001c00987fd1032178c3538686802700ec179800300721c343ce80f901fa0fbc0e180cd207e2bc402a8b5e8023000c009808b0012018c6d64009800a000c023804f001200945ca801f00422d945c38007071604c426c8b7914aa13fc0458dd88013022c0048001063200540134009800a000405b8008800f022c0028001000e00442c083cb0f361e6440587f7002e0014001800100b6438200bc5810d9643842ef8063004a0b0c354806d11c900460018001007213ac5ad84950936013c01640078a56)) (q (ReplayFast.packedGroup 2 0x1400380150016000c01e80010112014c0cb809700ba00240e392b7003608fa004c283230a0d5a000c0190001001e00c8001002a01ec002c00d04f9000600580050002001c1b4803a800f000403b802e800b002424d8001000a00442c08003007200ec365800900c60bcc06b8b5916b613ac0038a470166) (ReplayFast.packedGroup 0 0x150002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27842 : (runProg 6 (evenMask 217) (s27842,get4 s27842 0) p27842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  intro h32 h38 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108 h118 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u118 (R u113 Z2572 113) 118) 122)
  have u54 := (R u118 Z2753 118)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5008 u32 32) u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2001 u40 40),Z5991,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),Z6972,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z173,(R Z4150 u100 100),Z173,Z173⟩,⟨Z1037,Z5218,Z1037,Z1037⟩,⟨Z2204,(R Z6187 u82 82),Z2204,Z2204⟩,⟨(R u127 Z3166 127),(R Z7223 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z380,(R Z4524 u32 32),Z380,Z380⟩,⟨Z1375,(R Z5463 u32 32),Z1375,Z1375⟩,⟨Z2390,Z6458,Z2390,Z2390⟩,⟨Z3366,(R Z7535 u88 88),Z3366,Z3366⟩⟩,⟨⟨(R u79 Z657 79),Z4769,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5742 u32 32),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2666,(R Z6754 u82 82),Z2666,Z2666⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,Z5060,Z940,Z940⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6039,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u63 Z3025 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4212 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1130,(R Z5261 u32 32),Z1130,Z1130⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6246,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u63 Z3233 63),(R Z7279 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4562 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1424 90),(R (R Z5598 u32 32) u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6535,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3439,Z7649,Z3439,Z3439⟩⟩,⟨⟨Z695,Z4812,Z695,Z695⟩,⟨Z1773,(R Z5769 u100 100),Z1773,Z1773⟩,⟨(R Z2724 u54 54),(R Z6794 u88 88),(R Z2724 u54 54),(R Z2724 u54 54)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4028,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z970,(R Z5116 u32 32),Z970,Z970⟩,⟨Z2116,Z6086,Z2116,Z2116⟩,⟨(R (R Z3094 u44 44) u58 58),Z7114,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4328 u32 32),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1192,Z5291,Z1192,Z1192⟩,⟨Z2342,Z6314,Z2342,Z2342⟩,⟨(R u127 Z3260 127),Z7358,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4668,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1473,(R (R Z5653 u32 32) u100 100),Z1473,Z1473⟩,⟨(R u113 Z2530 113),Z6591,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3495,Z7756,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z731 15),(R Z4864 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1822,Z5828,Z1822,Z1822⟩,⟨(R u63 Z2814 63),(R Z6830 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4092 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z986,(R Z5154 u100 100),Z986,Z986⟩,⟨(R u108 Z2164 108),Z6131,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3115,(R Z7178 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z341 79),Z4460,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1267 90),(R Z5432 u32 32),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2360,(R Z6387 u88 88),Z2360,Z2360⟩,⟨(R u127 Z3297 127),(R Z7491 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z579,Z4724,Z579,Z579⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5713 u32 32) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),Z6721,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3553⟩,⟨⟨(R u79 Z754 79),(R Z4935 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1913,Z5943,Z1913,Z1913⟩,⟨(R (R Z2882 u40 40) u54 54),Z6891,(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5015 u76 76) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2007 104),Z5999,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u122 Z2992 122),Z6979,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R Z190 u100 100),Z4172,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1046 u22 22),(R Z5236 u32 32),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2218 108),(R Z6198 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R Z3199 u54 54) u58 58),(R Z7235 u82 82),(R (R Z3199 u54 54) u58 58),(R (R Z3199 u54 54) u58 58)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4534 u32 32),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1389,(R Z5472 u100 100),Z1389,Z1389⟩,⟨(R Z2398 u102 102),Z6479,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3393,(R Z7561 u88 88),Z3393,Z3393⟩⟩,⟨⟨Z669,(R Z4774 u100 100),Z669,Z669⟩,⟨Z1712,(R Z5746 u32 32),Z1712,Z1712⟩,⟨Z2671,(R Z6765 u88 88),Z2671,Z2671⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3976 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z950,Z5066,Z950,Z950⟩,⟨Z2084,Z6051,Z2084,Z2084⟩,⟨(R u127 Z3050 127),(R Z7049 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4238,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1154,(R Z5265 u32 32),Z1154,Z1154⟩,⟨Z2303,Z6259,Z2303,Z2303⟩,⟨(R u63 Z3241 63),(R Z7307 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4576 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1431 90),(R Z5604 u32 32),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6547,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3455,Z7674,Z3455,Z3455⟩⟩,⟨⟨Z706,(R Z4838 u32 32),Z706,Z706⟩,⟨Z1788,(R Z5774 u100 100),Z1788,Z1788⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6798 u88 88),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4040,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z974,(R Z5140 u32 32),Z974,Z974⟩,⟨Z2131,(R Z6102 u82 82),Z2131,Z2131⟩,⟨(R u122 (R u108 Z3100 108) 122),(R Z7122 u94 94),(R u122 (R u108 Z3100 108) 122),(R u122 (R u108 Z3100 108) 122)⟩⟩,⟨⟨(R u15 Z302 15),Z4358,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1205 u22 22),Z5296,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2347,Z6334,Z2347,Z2347⟩,⟨(R u63 Z3265 63),Z7392,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4684,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1494 u94 94),(R Z5659 u32 32),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2534 113),Z6618,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3501,Z7812,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z741 15),Z4886,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5843,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2834 127),Z6840,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4106 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z990,Z5175,Z990,Z990⟩,⟨(R u122 Z2172 122),Z6139,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u63 Z3127 63),(R (R Z7188 u82 82) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z349,(R Z4472 u32 32),Z349,Z349⟩,⟨(R u122 (R u90 Z1324 90) 122),(R Z5443 u32 32),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2364,Z6410,Z2364,Z2364⟩,⟨Z3316,(R Z7503 u88 88),Z3316,Z3316⟩⟩,⟨⟨(R Z588 u44 44),(R Z4734 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5725 u32 32),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),(R Z6731 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3575⟩,⟨⟨(R u15 Z760 15),(R Z4962 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1922 u102 102),Z5959,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 Z2886 118),(R Z6909 u82 82),(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z5035 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2029,Z6015,Z2029,Z2029⟩,⟨(R u122 (R u90 Z3001 90) 122),Z6997,(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨Z194,Z4184,Z194,Z194⟩,⟨(R u86 Z1053 86),Z5245,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2225 108),(R Z6211 u82 82),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u122 (R u118 Z3208 118) 122),(R Z7249 u82 82),(R u122 (R u118 Z3208 118) 122),(R u122 (R u118 Z3208 118) 122)⟩⟩,⟨⟨Z406,(R Z4542 u32 32),Z406,Z406⟩,⟨Z1394,Z5492,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6495 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3417,(R Z7633 u94 94),Z3417,Z3417⟩⟩,⟨⟨Z683,Z4800,Z683,Z683⟩,⟨(R u38 Z1730 38),(R Z5750 u32 32),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2691,Z6775,Z2691,Z2691⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3990,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,Z5070,Z960,Z960⟩,⟨Z2104,Z6062,Z2104,Z2104⟩,⟨(R u127 Z3061 127),(R Z7086 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u38 Z251 38),Z4248,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1174,(R Z5270 u100 100),Z1174,Z1174⟩,⟨Z2319,Z6279,Z2319,Z2319⟩,⟨(R u127 Z3250 127),(R Z7312 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z472,Z4628,Z472,Z472⟩,⟨(R Z1445 u76 76),(R Z5611 u100 100),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6559,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3463,(R Z7694 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R Z718 u94 94),(R Z4851 u32 32),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1809,(R Z5784 u100 100),Z1809,Z1809⟩,⟨(R u113 Z2744 113),Z6815,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3686⟩⟩,⟨⟨⟨Z88,(R Z4056 u76 76),Z88,Z88⟩,⟨Z978,(R Z5144 u32 32),Z978,Z978⟩,⟨Z2136,Z6110,Z2136,Z2136⟩,⟨(R u108 Z3107 108),Z7134,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z314 15),Z4368,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1248,Z5306,Z1248,Z1248⟩,⟨Z2352,(R Z6354 u88 88),Z2352,Z2352⟩,⟨(R u63 Z3270 63),(R Z7423 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4704,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1499,(R Z5668 u100 100),Z1499,Z1499⟩,⟨(R u113 Z2538 113),Z6662,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3519⟩,⟨⟨(R u79 Z745 79),(R Z4904 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1875 38),Z5851,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2846 127),Z6852,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3741⟩⟩,⟨⟨⟨Z156,(R Z4120 u76 76),Z156,Z156⟩,⟨Z1016,Z5189,Z1016,Z1016⟩,⟨(R u122 (R u108 Z2176 108) 122),Z6158,(R u122 (R u108 Z2176 108) 122),(R u122 (R u108 Z2176 108) 122)⟩,⟨(R u127 Z3151 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z365,Z4500,Z365,Z365⟩,⟨Z1343,(R (R Z5454 u32 32) u100 100),Z1343,Z1343⟩,⟨(R u38 Z2368 38),Z6426,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3324,(R (R Z7512 u88 88) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z621 15),(R Z4748 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1655 u94 94),(R Z5730 u32 32),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2634 113),Z6739,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3589⟩,⟨⟨(R u15 Z767 15),(R Z4990 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1933 38),Z5970,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u118 (R u104 Z2899 104) 118),(R Z6947 u88 88),(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R Z5046 u76 76),Z917,Z917⟩,⟨(R u104 Z2076 104),Z6031,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u122 (R u90 Z3010 90) 122),Z7006,(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨Z218,Z4204,Z218,Z218⟩,⟨Z1075,Z5255,Z1075,Z1075⟩,⟨(R u108 Z2274 108),(R Z6223 u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u122 Z3215 122),(R Z7261 u82 82),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4550 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,Z5506,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6518 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3433,Z7643,Z3433,Z3433⟩⟩,⟨⟨Z691,Z4807,Z691,Z691⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5762 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2697 u100 100) u114 114),Z6784,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4006 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z965,(R Z5091 u32 32),Z965,Z965⟩,⟨Z2109,Z6070,Z2109,Z2109⟩,⟨Z3071,(R Z7107 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u86 Z276 86),Z4320,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1180 u88 88),(R Z5275 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2338,Z6298,Z2338,Z2338⟩,⟨(R u127 Z3254 127),(R Z7332 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z492,Z4644,Z492,Z492⟩,⟨Z1454,Z5632,Z1454,Z1454⟩,⟨(R u49 Z2514 49),Z6579,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3488,Z7737,Z3488,Z3488⟩⟩,⟨⟨(R Z722 u94 94),(R Z4856 u32 32),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1814 u100 100),(R Z5788 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6821,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4076 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z982,(R Z5149 u100 100),Z982,Z982⟩,⟨Z2154,Z6122,Z2154,Z2154⟩,⟨(R u122 (R u108 Z3111 108) 122),Z7167,(R u122 (R u108 Z3111 108) 122),(R u122 (R u108 Z3111 108) 122)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4432 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1260 u26 26),Z5310,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u38 Z2356 38),(R Z6366 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3293 127),Z7444,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4714,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5709 u32 32) u100 100),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2545 49),Z6713,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3538⟩,⟨⟨(R u79 Z749 79),(R Z4924 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1887,Z5870,Z1887,Z1887⟩,⟨(R u127 Z2852 127),Z6878,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3760⟩⟩,⟨⟨⟨Z161,Z4132,Z161,Z161⟩,⟨(R Z1020 u82 82),(R Z5211 u32 32),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2180,(R (R Z6178 u82 82) u88 88),Z2180,Z2180⟩,⟨(R u127 Z3162 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z4514 u32 32) u100 100),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1364,(R Z5459 u32 32),Z1364,Z1364⟩,⟨Z2381,Z6439,Z2381,Z2381⟩,⟨Z3351,(R Z7525 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z646 79),(R Z4758 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5736 u32 32),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,(R Z6749 u82 82),Z2647,Z2647⟩,Z3596⟩,⟨⟨(R u79 Z792 79),(R (R Z5004 u32 32) u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u54 54),Z5982,(R (R (R u38 Z1950 38) u40 40) u54 54),(R (R (R u38 Z1950 38) u40 40) u54 54)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6953 u88 88),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5009 u32 32) u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2002 u40 40),Z5994,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),Z6973,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z179,(R Z4152 u100 100),Z179,Z179⟩,⟨Z1043,Z5219,Z1043,Z1043⟩,⟨(R Z2212 u44 44),(R (R Z6190 u82 82) u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3175,(R (R Z7227 u82 82) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u104 Z383 104),(R Z4527 u32 32),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1376,(R Z5469 u100 100),Z1376,Z1376⟩,⟨Z2393,Z6459,Z2393,Z2393⟩,⟨Z3370,(R Z7536 u88 88),Z3370,Z3370⟩⟩,⟨⟨(R u79 Z658 79),Z4771,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5743 u32 32),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2667,(R Z6755 u82 82),Z2667,Z2667⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,(R Z5062 u32 32),Z941,Z941⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6042,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u63 Z3037 63),(R Z7041 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4224,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1135,(R Z5262 u32 32),Z1135,Z1135⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6250 u94 94),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u63 Z3234 63),(R Z7287 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4564 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1425,(R Z5601 u32 32),Z1425,Z1425⟩,⟨(R (R Z2476 u40 40) u44 44),Z6538,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3451,Z7656,Z3451,Z3451⟩⟩,⟨⟨Z696,(R Z4827 u32 32),Z696,Z696⟩,⟨Z1774,(R Z5770 u100 100),Z1774,Z1774⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z6795 u88 88) u94 94),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4032,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,(R Z5117 u100 100),Z971,Z971⟩,⟨Z2121,Z6087,Z2121,Z2121⟩,⟨(R (R Z3095 u44 44) u58 58),Z7115,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u86 Z290 86),Z4342,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1201,Z5293,Z1201,Z1201⟩,⟨Z2343,Z6318,Z2343,Z2343⟩,⟨(R u127 Z3261 127),Z7359,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4676,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1491,(R Z5655 u32 32),Z1491,Z1491⟩,⟨(R u113 Z2531 113),Z6607,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3496,Z7763,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z732 15),(R Z4865 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1828,Z5832,Z1828,Z1828⟩,⟨(R u63 Z2815 63),(R Z6835 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4098 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z987,(R Z5155 u100 100),Z987,Z987⟩,⟨(R u122 (R u108 Z2165 108) 122),Z6134,(R u122 (R u108 Z2165 108) 122),(R u122 (R u108 Z2165 108) 122)⟩,⟨(R u108 Z3116 108),(R Z7180 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z343 79),Z4464,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1287,(R Z5433 u100 100),Z1287,Z1287⟩,⟨Z2361,(R Z6390 u88 88),Z2361,Z2361⟩,⟨(R u127 Z3298 127),(R Z7493 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z582,Z4728,Z582,Z582⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5714 u32 32) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),Z6722,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3557⟩,⟨⟨(R u79 Z757 79),(R Z4936 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1918 u102 102),Z5954,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2883 u40 40) u54 54),(R Z6901 u82 82),(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3862,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5017 u76 76) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2009 104),Z6006,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u122 (R u90 Z2995 90) 122),(R Z6989 u94 94),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4174,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1048 u22 22),(R Z5237 u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2219 108),(R Z6199 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3201 u54 54),(R (R Z7244 u82 82) u94 94),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4536 u32 32),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1390,Z5484,Z1390,Z1390⟩,⟨(R Z2399 u102 102),Z6482,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3395,Z7591,Z3395,Z3395⟩⟩,⟨⟨Z671,Z4780,Z671,Z671⟩,⟨(R u38 Z1723 38),(R Z5747 u32 32),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2678,Z6767,Z2678,Z2678⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3980,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z951,Z5067,Z951,Z951⟩,⟨Z2087,Z6054,Z2087,Z2087⟩,⟨(R u127 Z3051 127),Z7056,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4240,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1155,(R Z5266 u32 32),Z1155,Z1155⟩,⟨Z2304,Z6262,Z2304,Z2304⟩,⟨(R u63 Z3247 63),(R Z7308 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z455,(R Z4584 u100 100),Z455,Z455⟩,⟨(R u90 Z1433 90),(R Z5605 u32 32),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6554,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3456,Z7682,Z3456,Z3456⟩⟩,⟨⟨Z708,(R Z4839 u100 100),Z708,Z708⟩,⟨Z1789,(R Z5775 u100 100),Z1789,Z1789⟩,⟨(R u113 Z2738 113),(R Z6802 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z975,(R Z5141 u32 32),Z975,Z975⟩,⟨Z2133,(R Z6103 u82 82),Z2133,Z2133⟩,⟨(R u122 Z3101 122),(R Z7124 u94 94),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u15 Z305 15),Z4362,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5297,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2348,Z6338,Z2348,Z2348⟩,⟨(R u63 Z3266 63),(R Z7398 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4692,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1495 u94 94),(R Z5660 u32 32),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2535 113),Z6619,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3505,Z7837,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z742 79),Z4898,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5847,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u127 Z2837 127),Z6844,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3735⟩⟩,⟨⟨⟨Z139,(R Z4108 u76 76),Z139,Z139⟩,⟨Z1004,Z5177,Z1004,Z1004⟩,⟨(R u108 Z2173 108),Z6147,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3128 63),(R (R Z7191 u82 82) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z353,Z4484,Z353,Z353⟩,⟨(R u122 (R u90 Z1330 90) 122),(R Z5444 u100 100),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨(R u38 Z2365 38),Z6411,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3317,(R Z7504 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z590 u44 44),(R Z4736 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5726 u32 32),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),Z6736,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3578⟩,⟨⟨(R u15 Z762 15),(R Z4963 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,(R Z5962 u82 82),Z1923,Z1923⟩,⟨(R u118 (R u104 Z2888 104) 118),(R Z6913 u82 82),(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z887 u22 22),(R Z5038 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 Z2064 104),Z6018,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u122 Z3003 122),Z6998,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u1 Z200 1),Z4188,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1057 86),Z5246,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2241,(R Z6218 u82 82),Z2241,Z2241⟩,⟨(R u122 Z3209 122),(R Z7251 u82 82),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4544 u32 32),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1402,Z5493,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6498 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3418,(R Z7634 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z688,Z4801,Z688,Z688⟩,⟨Z1736,(R Z5751 u32 32),Z1736,Z1736⟩,⟨(R (R Z2694 u100 100) u114 114),Z6776,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3992,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,Z5071,Z961,Z961⟩,⟨Z2105,Z6063,Z2105,Z2105⟩,⟨(R u127 Z3062 127),(R Z7089 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u38 Z262 38),Z4250,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1176 u88 88),(R Z5271 u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2326,Z6282,Z2326,Z2326⟩,⟨(R u127 Z3251 127),(R Z7316 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4632,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1447,(R Z5613 u100 100),Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z6570,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3464,(R Z7701 u94 94),Z3464,Z3464⟩⟩,⟨⟨Z719,(R Z4852 u32 32),Z719,Z719⟩,⟨Z1811,(R Z5785 u100 100),Z1811,Z1811⟩,⟨(R u113 Z2745 113),(R Z6818 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4062 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,(R Z5145 u32 32),Z979,Z979⟩,⟨Z2141,(R Z6114 u88 88),Z2141,Z2141⟩,⟨(R u122 Z3108 122),Z7141,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u15 Z317 15),Z4424,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1256 u26 26),Z5307,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u38 Z2353 38),(R (R Z6358 u88 88) u94 94),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3272 63),Z7424,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4708,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,(R Z5669 u100 100),Z1510,Z1510⟩,⟨(R u113 Z2539 113),Z6663,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3521⟩,⟨⟨(R u79 Z746 79),(R (R Z4910 u32 32) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1879 38),Z5853,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2847 127),Z6859,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3756⟩⟩,⟨⟨⟨Z158,Z4122,Z158,Z158⟩,⟨(R (R Z1017 u82 82) u88 88),Z5190,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u108 Z2177 108),Z6159,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3152 127),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z370,Z4504,Z370,Z370⟩,⟨Z1355,(R Z5456 u32 32),Z1355,Z1355⟩,⟨Z2375,Z6434,Z2375,Z2375⟩,⟨Z3325,(R (R Z7519 u88 88) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z622 15),Z4751,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5731 u32 32),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2635 113),Z6744,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3591⟩,⟨⟨(R u79 Z786 79),(R (R Z4991 u32 32) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1942 38),(R Z5974 u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2912,(R Z6949 u88 88),Z2912,Z2912⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,(R Z5047 u76 76),Z922,Z922⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z6034 u82 82),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u122 (R Z3012 u114 114) 122),Z7012,(R u122 (R Z3012 u114 114) 122),(R u122 (R Z3012 u114 114) 122)⟩⟩,⟨⟨(R u65 Z221 65),Z4206,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z5256,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u108 Z2280 108),Z6234,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u118 Z3217 118),(R Z7262 u82 82),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4551 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1418 u26 26),Z5507,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6519 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3434,Z7644,Z3434,Z3434⟩⟩,⟨⟨Z692,Z4809,Z692,Z692⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5763 u100 100),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R (R Z2699 u100 100) u114 114),Z6789,(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4008 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z966,(R Z5092 u100 100),Z966,Z966⟩,⟨Z2110,Z6071,Z2110,Z2110⟩,⟨Z3089,Z7108,Z3089,Z3089⟩⟩,⟨⟨(R u86 Z281 86),Z4322,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1181,(R Z5276 u100 100),Z1181,Z1181⟩,⟨Z2339,(R Z6306 u94 94),Z2339,Z2339⟩,⟨(R u127 Z3256 127),Z7333,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4648,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1455,Z5635,Z1455,Z1455⟩,⟨(R u49 Z2515 49),Z6586,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3489,Z7744,Z3489,Z3489⟩⟩,⟨⟨(R Z723 u94 94),(R Z4857 u32 32),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1815 u100 100),Z5818,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6825,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4078 u32 32) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z983,(R Z5151 u100 100),Z983,Z983⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z6125 u94 94),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u122 Z3112 122),(R (R Z7174 u82 82) u88 88),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u79 Z334 79),Z4440,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1262 90),Z5311,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u38 Z2357 38),(R Z6367 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3294 127),Z7449,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4716,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R Z5710 u32 32) u100 100),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨(R u49 Z2551 49),(R Z6714 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3542⟩,⟨⟨(R u79 Z750 79),(R (R Z4926 u32 32) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1897,Z5872,Z1897,Z1897⟩,⟨Z2855,(R Z6884 u82 82),Z2855,Z2855⟩,Z3761⟩⟩,⟨⟨⟨Z162,Z4140,Z162,Z162⟩,⟨(R Z1021 u88 88),(R Z5212 u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u122 Z2181 122),(R Z6182 u82 82),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3163 127),(R (R Z7209 u82 82) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4515 u32 32) u100 100),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1366,(R Z5460 u32 32),Z1366,Z1366⟩,⟨Z2384,(R Z6450 u94 94),Z2384,Z2384⟩,⟨Z3352,(R Z7527 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z647 79),Z4763,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5737 u32 32),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2653,(R (R Z6750 u82 82) u88 88),Z2653,Z2653⟩,Z3602⟩,⟨⟨(R u79 Z793 79),(R (R Z5005 u32 32) u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1977,Z5983,Z1977,Z1977⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6955 u88 88),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5010 u32 32) u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2004 104),Z5995,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2956 113),Z6974,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z188 u76 76),Z4160,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1044 u22 22),Z5220,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2214 u44 44),(R Z6194 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3177,(R Z7228 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u104 Z386 104),(R Z4528 u32 32),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1382,(R Z5470 u100 100),Z1382,Z1382⟩,⟨(R Z2395 u102 102),Z6470,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3378,(R Z7542 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z659 79),Z4772,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5744 u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2669,(R Z6760 u82 82),Z2669,Z2669⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z948,(R Z5063 u100 100),Z948,Z948⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z6047 u88 88),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u127 Z3045 127),(R Z7043 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4232,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1136,(R Z5263 u32 32),Z1136,Z1136⟩,⟨Z2295,Z6254,Z2295,Z2295⟩,⟨(R u63 Z3237 63),(R Z7293 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4572 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1427,(R Z5602 u32 32),Z1427,Z1427⟩,⟨(R Z2477 u44 44),Z6539,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3452,Z7657,Z3452,Z3452⟩⟩,⟨⟨Z697,(R Z4828 u100 100),Z697,Z697⟩,⟨Z1786,(R Z5771 u100 100),Z1786,Z1786⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6796 u88 88),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4034,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z972,(R Z5127 u32 32),Z972,Z972⟩,⟨Z2122,Z6090,Z2122,Z2122⟩,⟨(R Z3096 u44 44),(R Z7119 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z295 u102 102),Z4354,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5294,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2344,Z6326,Z2344,Z2344⟩,⟨(R u127 Z3263 127),Z7373,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4678,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1492,(R Z5656 u32 32),Z1492,Z1492⟩,⟨(R u113 Z2532 113),Z6614,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3498,Z7772,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z735 15),(R Z4866 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1834,Z5839,Z1834,Z1834⟩,⟨(R u63 Z2820 63),(R Z6836 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4100 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z988,(R Z5156 u100 100),Z988,Z988⟩,⟨(R u108 Z2166 108),Z6135,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3117 108),(R Z7184 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z344 79),Z4468,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1317 90),Z5439,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u38 Z2362 38),(R Z6391 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3299 127),(R (R Z7501 u88 88) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z586,Z4732,Z586,Z586⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5715 u32 32) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2621 113),Z6727,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3559⟩,⟨⟨Z758,(R (R Z4955 u32 32) u76 76),Z758,Z758⟩,⟨(R Z1919 u102 102),Z5955,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2884 u40 40),(R Z6905 u82 82),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5018 u76 76) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2010 104),Z6007,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u122 Z2997 122),Z6992,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4176,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1051 86),Z5241,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 Z2223 108),(R Z6202 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3202 u54 54) u58 58),(R (R Z7245 u82 82) u94 94),(R (R Z3202 u54 54) u58 58),(R (R Z3202 u54 54) u58 58)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4538 u32 32),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1392,Z5490,Z1392,Z1392⟩,⟨(R Z2400 u102 102),Z6483,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3397,Z7593,Z3397,Z3397⟩⟩,⟨⟨Z677,Z4782,Z677,Z677⟩,⟨(R u38 Z1724 38),(R Z5748 u32 32),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2680,(R Z6768 u94 94),Z2680,Z2680⟩,Z3644⟩⟩,⟨⟨⟨Z35,Z3982,Z35,Z35⟩,⟨Z952,Z5068,Z952,Z952⟩,⟨Z2095,Z6055,Z2095,Z2095⟩,⟨(R u127 Z3056 127),(R Z7083 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z244,Z4242,Z244,Z244⟩,⟨Z1167,(R Z5267 u32 32),Z1167,Z1167⟩,⟨Z2313,Z6270,Z2313,Z2313⟩,⟨(R u127 Z3248 127),(R (R Z7309 u88 88) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z459,(R Z4588 u100 100),Z459,Z459⟩,⟨(R u90 Z1435 90),(R Z5606 u32 32),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u104 Z2494 104),Z6555,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3458,(R Z7688 u94 94),Z3458,Z3458⟩⟩,⟨⟨Z712,Z4846,Z712,Z712⟩,⟨Z1791,(R Z5779 u100 100),Z1791,Z1791⟩,⟨(R u113 Z2739 113),(R Z6803 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4048,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,(R Z5142 u32 32),Z976,Z976⟩,⟨Z2134,Z6106,Z2134,Z2134⟩,⟨(R u108 Z3105 108),Z7128,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z308 15),Z4364,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,Z5302,Z1235,Z1235⟩,⟨(R u38 Z2350 38),(R Z6350 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3267 63),(R Z7401 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4696,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1496 u94 94),(R Z5661 u32 32),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2536 113),Z6658,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3506⟩,⟨⟨(R u79 Z743 79),Z4901,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,Z5849,Z1871,Z1871⟩,⟨(R u127 Z2840 127),Z6845,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3738⟩⟩,⟨⟨⟨Z141,(R Z4112 u76 76),Z141,Z141⟩,⟨Z1005,Z5179,Z1005,Z1005⟩,⟨(R u122 (R u108 Z2174 108) 122),Z6154,(R u122 (R u108 Z2174 108) 122),(R u122 (R u108 Z2174 108) 122)⟩,⟨(R u63 Z3139 63),(R Z7198 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z356,Z4492,Z356,Z356⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z5447,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u38 Z2366 38),Z6414,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3318,(R Z7508 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4740 u32 32) u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5728 u32 32),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2632 113),(R Z6737 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3579⟩,⟨⟨(R u15 Z763 15),(R (R Z4980 u32 32) u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1929 38),(R Z5963 u82 82),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u118 Z2896 118),(R Z6914 u82 82),(R u118 Z2896 118),(R u118 Z2896 118)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z888 u26 26),(R Z5039 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 Z2065 104),Z6019,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u122 (R u90 Z3004 90) 122),Z7001,(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u1 Z201 1),Z4194,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1058 86),(R Z5247 u32 32),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 Z2269 108),(R Z6219 u82 82),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u118 Z3211 118),(R Z7253 u82 82),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4546 u32 32),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1403,Z5503,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6502 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,(R Z7639 u94 94),Z3420,Z3420⟩⟩,⟨⟨Z689,(R Z4802 u32 32),Z689,Z689⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5752 u32 32),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R Z2695 u114 114),(R Z6779 u88 88),(R Z2695 u114 114),(R Z2695 u114 114)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4000,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z963,Z5072,Z963,Z963⟩,⟨Z2107,Z6066,Z2107,Z2107⟩,⟨(R u127 Z3063 127),(R Z7091 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4252,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1177 u88 88),(R Z5273 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2327,Z6283,Z2327,Z2327⟩,⟨(R u127 Z3252 127),(R Z7317 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4636,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1452,(R Z5614 u100 100),Z1452,Z1452⟩,⟨(R u49 Z2510 49),Z6571,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3465,(R Z7702 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R Z720 u94 94),(R Z4854 u32 32),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1812 u100 100),(R Z5786 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 Z2781 118),Z6819,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4064 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,(R Z5146 u32 32),Z980,Z980⟩,⟨Z2143,Z6118,Z2143,Z2143⟩,⟨(R u122 (R u108 Z3109 108) 122),Z7142,(R u122 (R u108 Z3109 108) 122),(R u122 (R u108 Z3109 108) 122)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4426 u32 32),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1257 u26 26),Z5308,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2354,(R Z6362 u88 88),Z2354,Z2354⟩,⟨(R u127 Z3291 127),Z7426,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4710,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),(R Z5670 u100 100),(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨(R (R u113 Z2540 113) u114 114),Z6690,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3522⟩,⟨⟨(R u79 Z747 79),(R (R Z4911 u76 76) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1880 38),Z5864,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u127 Z2849 127),Z6860,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3758⟩⟩,⟨⟨⟨Z159,Z4124,Z159,Z159⟩,⟨(R (R Z1018 u82 82) u88 88),Z5209,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u122 (R u108 Z2178 108) 122),(R Z6170 u82 82),(R u122 (R u108 Z2178 108) 122),(R u122 (R u108 Z2178 108) 122)⟩,⟨(R u127 Z3153 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z374,Z4508,Z374,Z374⟩,⟨Z1356,(R Z5457 u32 32),Z1356,Z1356⟩,⟨Z2377,Z6435,Z2377,Z2377⟩,⟨Z3328,(R Z7522 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z634 15),Z4753,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1657 u88 88),(R Z5734 u32 32),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2636 113),Z6745,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3593⟩,⟨⟨(R u79 Z787 79),(R (R Z4992 u76 76) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u54 54),Z5978,(R (R (R u38 Z1945 38) u40 40) u54 54),(R (R (R u38 Z1945 38) u40 40) u54 54)⟩,⟨(R u49 Z2932 49),(R Z6950 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,(R Z5053 u76 76),Z934,Z934⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z6035 u82 82),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨Z3018,Z7013,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z225 65),Z4208,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R Z5258 u32 32) u100 100),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6238 u88 88),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u122 (R u118 Z3220 118) 122),(R Z7268 u82 82),(R u122 (R u118 Z3220 118) 122),(R u122 (R u118 Z3220 118) 122)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4552 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1421 90),(R Z5587 u32 32),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6522 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3436,Z7646,Z3436,Z3436⟩⟩,⟨⟨Z693,Z4810,Z693,Z693⟩,⟨Z1765,(R Z5764 u100 100),Z1765,Z1765⟩,⟨Z2700,Z6790,Z2700,Z2700⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4012 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z967,Z5095,Z967,Z967⟩,⟨Z2112,Z6078,Z2112,Z2112⟩,⟨(R (R Z3092 u44 44) u58 58),Z7109,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨Z284,Z4324,Z284,Z284⟩,⟨Z1188,Z5285,Z1188,Z1188⟩,⟨Z2340,Z6310,Z2340,Z2340⟩,⟨(R u127 Z3257 127),Z7340,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4658,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1470,Z5643,Z1470,Z1470⟩,⟨(R u49 Z2518 49),Z6587,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3491,Z7745,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z726 15),(R Z4858 u32 32),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1817,Z5819,Z1817,Z1817⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),Z6826,(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4080 u32 32) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z984,(R Z5152 u100 100),Z984,Z984⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z6126 u94 94),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u122 (R u108 Z3113 108) 122),(R Z7176 u82 82),(R u122 (R u108 Z3113 108) 122),(R u122 (R u108 Z3113 108) 122)⟩⟩,⟨⟨(R u79 Z335 79),Z4454,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1264 90),Z5312,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2358,(R Z6379 u88 88),Z2358,Z2358⟩,⟨(R u127 Z3295 127),Z7450,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z567,Z4718,Z567,Z567⟩,⟨Z1553,(R (R Z5711 u32 32) u100 100),Z1553,Z1553⟩,⟨Z2594,Z6719,Z2594,Z2594⟩,Z3546⟩,⟨⟨(R u79 Z751 79),(R (R Z4927 u76 76) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,Z5891,Z1911,Z1911⟩,⟨Z2859,(R Z6887 u88 88),Z2859,Z2859⟩,Z3762⟩⟩,⟨⟨⟨Z164,(R Z4146 u32 32),Z164,Z164⟩,⟨(R (R Z1022 u82 82) u88 88),Z5214,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2189,(R Z6183 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3164 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4516 u32 32) u100 100),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1369,(R Z5461 u32 32),Z1369,Z1369⟩,⟨Z2386,Z6454,Z2386,Z2386⟩,⟨Z3357,(R Z7528 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z648 79),Z4765,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5738 u32 32),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2664,(R Z6752 u82 82),Z2664,Z2664⟩,Z3613⟩,⟨⟨(R u79 Z794 79),(R (R Z5006 u32 32) u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1989,(R Z5986 u94 94),Z1989,Z1989⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6956 u88 88),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5011 u32 32) u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2006 104),Z5998,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2958 113),Z6978,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4168,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1045 u22 22),Z5221,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 Z2217 108),(R Z6195 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3198 u54 54) u58 58),(R Z7234 u82 82),(R (R Z3198 u54 54) u58 58),(R (R Z3198 u54 54) u58 58)⟩⟩,⟨⟨Z390,(R Z4532 u32 32),Z390,Z390⟩,⟨Z1388,(R Z5471 u100 100),Z1388,Z1388⟩,⟨(R Z2396 u102 102),Z6478,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3392,(R Z7553 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z660 79),(R Z4773 u32 32),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5745 u32 32),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2670,(R Z6761 u82 82),Z2670,Z2670⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3942,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z949,Z5065,Z949,Z949⟩,⟨Z2083,Z6050,Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R Z7047 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4236,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1153,(R Z5264 u32 32),Z1153,Z1153⟩,⟨Z2300,Z6255,Z2300,Z2300⟩,⟨(R u63 Z3238 63),Z7303,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4574 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1429,(R Z5603 u32 32),Z1429,Z1429⟩,⟨(R Z2478 u40 40),Z6546,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3454,Z7663,Z3454,Z3454⟩⟩,⟨⟨Z702,Z4835,Z702,Z702⟩,⟨Z1787,(R Z5772 u100 100),Z1787,Z1787⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6797 u88 88),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,(R (R Z5138 u32 32) u100 100),Z973,Z973⟩,⟨Z2130,Z6091,Z2130,Z2130⟩,⟨(R (R Z3097 u44 44) u58 58),(R Z7120 u94 94),(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨Z300,Z4356,Z300,Z300⟩,⟨(R (R Z1204 u22 22) u32 32),Z5295,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2345,Z6327,Z2345,Z2345⟩,⟨Z3264,Z7374,Z3264,Z3264⟩⟩,⟨⟨Z512,Z4680,Z512,Z512⟩,⟨Z1493,(R Z5657 u32 32),Z1493,Z1493⟩,⟨(R u113 Z2533 113),Z6615,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3500,Z7791,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z739 15),(R Z4867 u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5840,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u63 Z2826 63),Z6839,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4104 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z989,Z5174,Z989,Z989⟩,⟨(R u122 Z2168 122),Z6138,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3124,(R Z7185 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z346 79),(R Z4470 u32 32),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u122 (R u90 Z1318 90) 122),Z5440,(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨(R u38 Z2363 38),(R Z6406 u94 94),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3300 127),(R Z7502 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4733 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5716 u32 32) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),Z6728,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3572⟩,⟨⟨(R u15 Z759 15),(R (R Z4956 u76 76) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1920 u102 102),Z5958,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2885 u40 40) u54 54),(R Z6907 u82 82),(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z5020 u76 76) u100 100),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u104 Z2013 104),Z6014,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u122 (R u90 Z2998 90) 122),Z6993,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4180,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 Z1052 86),Z5244,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2224 108),(R Z6210 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3203 u54 54) u58 58),(R Z7248 u82 82),(R (R Z3203 u54 54) u58 58),(R (R Z3203 u54 54) u58 58)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4540 u32 32),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1393,Z5491,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6494 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3399,Z7627,Z3399,Z3399⟩⟩,⟨⟨Z679,Z4783,Z679,Z679⟩,⟨(R u38 Z1725 38),(R Z5749 u32 32),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨Z2682,Z6769,Z2682,Z2682⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3984,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z953,Z5069,Z953,Z953⟩,⟨Z2096,(R Z6058 u94 94),Z2096,Z2096⟩,⟨(R u127 Z3057 127),(R Z7085 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z247,Z4244,Z247,Z247⟩,⟨Z1168,(R Z5269 u100 100),Z1168,Z1168⟩,⟨Z2318,Z6278,Z2318,Z2318⟩,⟨(R u127 Z3249 127),(R Z7310 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z470,Z4624,Z470,Z470⟩,⟨Z1438,(R Z5607 u32 32),Z1438,Z1438⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6558,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3460,(R Z7693 u94 94),Z3460,Z3460⟩⟩,⟨⟨Z715,(R (R Z4849 u32 32) u100 100),Z715,Z715⟩,⟨Z1808,(R Z5783 u100 100),Z1808,Z1808⟩,⟨(R u113 Z2743 113),Z6814,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3684⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4052 u76 76),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z977,(R Z5143 u32 32),Z977,Z977⟩,⟨Z2135,Z6107,Z2135,Z2135⟩,⟨Z3106,Z7133,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z309 15),Z4366,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1247,Z5303,Z1247,Z1247⟩,⟨Z2351,(R Z6351 u88 88),Z2351,Z2351⟩,⟨(R u63 Z3269 63),Z7419,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4700,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1497 u94 94),(R Z5662 u32 32),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2537 113),Z6659,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3517⟩,⟨⟨(R u79 Z744 79),Z4902,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1873 38),Z5850,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2841 127),Z6848,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3739⟩⟩,⟨⟨⟨Z150,(R Z4116 u76 76),Z150,Z150⟩,⟨Z1006,Z5186,Z1006,Z1006⟩,⟨(R u108 Z2175 108),Z6155,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3140 63),(R (R Z7202 u82 82) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z359,Z4496,Z359,Z359⟩,⟨Z1341,Z5451,Z1341,Z1341⟩,⟨Z2367,Z6418,Z2367,Z2367⟩,⟨Z3320,(R Z7509 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z618,(R (R Z4741 u76 76) u100 100),Z618,Z618⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5729 u32 32),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2633 113),Z6738,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3585⟩,⟨⟨(R u15 Z765 15),(R (R Z4981 u76 76) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1931 38),Z5966,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u118 (R u104 Z2897 104) 118),Z6929,(R u118 (R u104 Z2897 104) 118),(R u118 (R u104 Z2897 104) 118)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5040 u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 Z2066 104),Z6030,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u122 (R u90 Z3007 90) 122),Z7005,(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨(R u1 Z213 1),Z4196,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1059 86),(R Z5248 u100 100),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u108 Z2271 108),(R Z6222 u82 82),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u122 (R u118 Z3214 118) 122),(R Z7254 u82 82),(R u122 (R u118 Z3214 118) 122),(R u122 (R u118 Z3214 118) 122)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4548 u32 32),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,Z5504,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6510 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3432,(R Z7640 u94 94),Z3432,Z3432⟩⟩,⟨⟨Z690,(R Z4803 u100 100),Z690,Z690⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5761 u100 100),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R (R Z2696 u100 100) u114 114),Z6783,(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4004,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z964,Z5090,Z964,Z964⟩,⟨Z2108,Z6067,Z2108,Z2108⟩,⟨Z3068,(R Z7092 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z275,Z4318,Z275,Z275⟩,⟨(R Z1179 u88 88),(R Z5274 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2329,(R Z6295 u88 88),Z2329,Z2329⟩,⟨(R u127 Z3253 127),Z7328,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4640,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1453,(R Z5616 u100 100),Z1453,Z1453⟩,⟨(R u49 Z2511 49),Z6578,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3467,(R Z7727 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R Z721 u94 94),(R Z4855 u32 32),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1813 u100 100),(R Z5787 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6820,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4072 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z981,(R Z5147 u32 32),Z981,Z981⟩,⟨Z2145,Z6119,Z2145,Z2145⟩,⟨(R u122 Z3110 122),Z7160,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4428 u32 32),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1259 u26 26),Z5309,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2355,(R Z6363 u88 88),Z2355,Z2355⟩,⟨(R u127 Z3292 127),Z7430,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4712,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),Z5690,(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R u49 Z2544 49),Z6691,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3536⟩,⟨⟨(R u79 Z748 79),(R Z4922 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1881 38),Z5869,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u127 Z2850 127),Z6870,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3759⟩⟩,⟨⟨⟨Z160,Z4130,Z160,Z160⟩,⟨(R (R Z1019 u82 82) u88 88),Z5210,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u122 Z2179 122),(R Z6174 u82 82),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3154 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4512,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1362,(R Z5458 u32 32),Z1362,Z1362⟩,⟨Z2378,Z6438,Z2378,Z2378⟩,⟨Z3335,(R Z7523 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z645 79),(R Z4757 u32 32),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1659,(R Z5735 u32 32),Z1659,Z1659⟩,⟨Z2645,(R Z6748 u82 82),Z2645,Z2645⟩,Z3595⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5002 u32 32) u76 76) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u54 54),Z5979,(R (R (R u38 Z1948 38) u40 40) u54 54),(R (R (R u38 Z1948 38) u40 40) u54 54)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6951 u88 88),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z5058,Z935,Z935⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6038,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u63 Z3024 63),Z7031,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4210 u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,(R Z5260 u32 32),Z1129,Z1129⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6242,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u63 Z3232 63),(R Z7269 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4560 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1422 90),(R Z5588 u100 100),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2454,Z6534,Z2454,Z2454⟩,⟨Z3437,Z7648,Z3437,Z3437⟩⟩,⟨⟨Z694,Z4811,Z694,Z694⟩,⟨Z1770,(R Z5768 u100 100),Z1770,Z1770⟩,⟨(R u49 Z2719 49),(R Z6793 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4020,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,Z5099,Z969,Z969⟩,⟨Z2113,Z6079,Z2113,Z2113⟩,⟨(R Z3093 u58 58),Z7110,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4326 u32 32),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1189,Z5288,Z1189,Z1189⟩,⟨Z2341,Z6311,Z2341,Z2341⟩,⟨(R u127 Z3259 127),(R Z7350 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z503,Z4664,Z503,Z503⟩,⟨Z1471,Z5649,Z1471,Z1471⟩,⟨(R u49 Z2524 49),Z6590,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3493,Z7755,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z728 15),(R Z4862 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1821,Z5824,Z1821,Z1821⟩,⟨Z2806,(R Z6829 u94 94),Z2806,Z2806⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4084 u76 76) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z985,(R Z5153 u100 100),Z985,Z985⟩,⟨(R u108 Z2163 108),Z6130,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3114 108),(R (R Z7177 u82 82) u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z340 79),Z4456,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1265 90),Z5431,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u38 Z2359 38),(R Z6386 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3296 127),Z7458,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z568,Z4720,Z568,Z568⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5712 u32 32) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6720 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3547⟩,⟨⟨(R u79 Z752 79),(R Z4934 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1912,Z5895,Z1912,Z1912⟩,⟨(R (R Z2880 u40 40) u54 54),Z6889,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,Z3763⟩⟩,⟨⟨⟨Z165,(R Z4148 u32 32),Z165,Z165⟩,⟨Z1023,Z5215,Z1023,Z1023⟩,⟨Z2203,(R Z6186 u82 82),Z2203,Z2203⟩,⟨(R u127 Z3165 127),(R (R Z7212 u82 82) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4522 u32 32),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1370,(R Z5462 u32 32),Z1370,Z1370⟩,⟨Z2387,Z6455,Z2387,Z2387⟩,⟨Z3359,(R Z7533 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z656 79),Z4767,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5740 u32 32),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2665,(R (R Z6753 u82 82) u94 94),Z2665,Z2665⟩,Z3620⟩,⟨⟨(R Z810 u76 76),(R (R Z5007 u32 32) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1990,Z5990,Z1990,Z1990⟩,⟨(R u113 Z2952 113),(R Z6971 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27842 ok27842)
